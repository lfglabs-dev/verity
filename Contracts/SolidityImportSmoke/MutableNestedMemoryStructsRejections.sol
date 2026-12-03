// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract MutableNestedMemoryStructsRejections {
    struct PairCfg {
        uint256 alpha;
        uint256 beta;
    }

    struct FrameContext {
        PairCfg cfg;
        uint256 flags;
    }

    struct DynInner {
        uint256[] items;
    }

    struct DynOuter {
        DynInner inner;
        uint256 tag;
    }

    function _panic(uint256 code) internal pure {
        assembly ("memory-safe") {
            mstore(0x00, 0x4e487b71)
            mstore(0x20, code)
            revert(0x1c, 0x24)
        }
    }

    function _reassignWholeParam(PairCfg memory cfg) private pure returns (uint256) {
        cfg = PairCfg(9, 10);
        return cfg.alpha;
    }

    function rejectReassignedParam(uint256 x) external pure returns (uint256) {
        PairCfg memory localCfg = PairCfg(x, 1);
        return _reassignWholeParam(localCfg);
    }

    function _returnParamAlias(PairCfg memory cfg) private pure returns (PairCfg memory) {
        return cfg;
    }

    function rejectReturnedParamAlias(uint256 x) external pure returns (uint256) {
        PairCfg memory localCfg = PairCfg(x, 2);
        PairCfg memory aliasCfg = _returnParamAlias(localCfg);
        aliasCfg.alpha = 5;
        return localCfg.alpha;
    }

    function _openFrame(PairCfg memory cfg) private pure returns (FrameContext memory ctx) {
        ctx.cfg = cfg;
    }

    function _bumpCfg(PairCfg memory cfg, uint256 v) private pure {
        cfg.alpha = v;
    }

    function rejectMutatedEscapedSubstructAlias(uint256 x) external pure returns (uint256) {
        PairCfg memory c = PairCfg(x, 8);
        FrameContext memory ctx = _openFrame(c);
        _bumpCfg(ctx.cfg, 77);
        return ctx.cfg.alpha + c.alpha;
    }

    function _rebindSubWhileInnerAliased(FrameContext memory ctx, PairCfg memory inner) private pure {
        ctx.cfg = PairCfg(100, 200);
        inner.alpha += 1;
    }

    function rejectRebindSubWhileInnerAliased(uint256 x) external pure returns (uint256) {
        FrameContext memory ctx = FrameContext(PairCfg(x, 2), 0);
        _rebindSubWhileInnerAliased(ctx, ctx.cfg);
        return ctx.cfg.alpha;
    }

    function _makeDynOuter() private pure returns (DynOuter memory out) {
        out.tag = 1;
    }

    function rejectDynNestedReturn() external pure returns (uint256) {
        DynOuter memory out = _makeDynOuter();
        return out.tag;
    }

    function rejectDynNestedUninitLocal() external pure returns (uint256) {
        DynOuter memory out;
        return out.tag;
    }

    function _missingReturnAfterNestedGuard(uint256 a, bool flag) private pure returns (uint256) {
        if (flag) {
            unchecked {
                if (a > 100) {
                    _panic(0x11);
                }
            }
        }
    }

    function rejectMissingReturnPath(uint256 a, bool flag) external pure returns (uint256) {
        return _missingReturnAfterNestedGuard(a, flag);
    }

    struct DualFrame {
        PairCfg left;
        PairCfg right;
    }

    struct AltFrame {
        PairCfg cfg;
        uint256 tag;
    }

    struct SingleOuter {
        PairCfg sub;
    }

    function _selfAliasCallee(PairCfg memory c) private pure returns (uint256) {
        FrameContext memory f;
        f.cfg = c;
        f.cfg.alpha = 99;
        return c.alpha;
    }

    function rejectSelfAliasCallee(uint256 x) external pure returns (uint256) {
        return _selfAliasCallee(PairCfg(x, 20));
    }

    function _dupSub(PairCfg memory c) private pure returns (DualFrame memory d) {
        d.left = c;
        d.right = c;
    }

    function rejectDupSubstructCallee(uint256 x) external pure returns (uint256) {
        DualFrame memory d = _dupSub(PairCfg(x, 2));
        d.left.alpha = 99;
        return d.right.alpha;
    }

    function _openAlt(PairCfg memory cfg) private pure returns (AltFrame memory alt) {
        alt.cfg = cfg;
    }

    function rejectTwoHelperEscape(uint256 x) external pure returns (uint256) {
        PairCfg memory c = PairCfg(x, 4);
        FrameContext memory f1 = _openFrame(c);
        AltFrame memory f2 = _openAlt(c);
        f2.cfg.alpha = 77;
        return f1.cfg.alpha;
    }

    function _rebindSingleWhileInnerAliased(SingleOuter memory outer, PairCfg memory inner) private pure {
        outer.sub = PairCfg(100, 200);
        inner.alpha += 1;
    }

    function rejectSingleFieldWrapperInnerAlias(uint256 x) external pure returns (uint256) {
        SingleOuter memory outer = SingleOuter(PairCfg(x, 2));
        _rebindSingleWhileInnerAliased(outer, outer.sub);
        return outer.sub.alpha;
    }

    function _aliasedWhile(PairCfg memory a, PairCfg memory b) private pure returns (uint256 i) {
        while (i < a.alpha) {
            if (i == 0) {
                b.alpha += 3;
            }
            i += 1;
        }
    }

    function rejectAliasedWhileBound(uint256 x) external pure returns (uint256) {
        PairCfg memory s = PairCfg((x % 4) + 1, 2);
        return _aliasedWhile(s, s);
    }

    struct DeepFrame {
        SingleOuter mid;
        uint256 mark;
    }

    function _helperNamedRet(uint256 x) private pure returns (PairCfg memory c) {
        FrameContext memory f = _openFrame(c);
        f.cfg.alpha = x + 99;
    }

    function rejectNamedReturnSubstructAlias(uint256 x) external pure returns (uint256) {
        PairCfg memory out = _helperNamedRet(x);
        return out.alpha;
    }

    function _mutateDeep(DeepFrame memory df) private pure {
        df.mid.sub.alpha = 99;
    }

    function _makeDeepViaHelper(PairCfg memory c) private pure returns (DeepFrame memory) {
        DeepFrame memory d = DeepFrame(SingleOuter(c), 7);
        _mutateDeep(d);
        return d;
    }

    function rejectDeepAncestorHelperWrite(uint256 x) external pure returns (uint256) {
        PairCfg memory localC = PairCfg(x, 20);
        DeepFrame memory out = _makeDeepViaHelper(localC);
        return localC.alpha + out.mid.sub.alpha;
    }

    function rejectArrayElemIntoSubstruct(uint256 x) external pure returns (uint256) {
        PairCfg[] memory arr = new PairCfg[](1);
        arr[0] = PairCfg(x, 20);
        FrameContext memory f = _openFrame(arr[0]);
        arr[0].alpha = 99;
        return f.cfg.alpha;
    }

    function rejectReturnedMemParamAlias(PairCfg memory rootCfg) external pure returns (uint256) {
        rootCfg.beta += 1;
        PairCfg memory aliasCfg = _returnParamAlias(rootCfg);
        aliasCfg.alpha = 99;
        return rootCfg.alpha;
    }

    function _setFrameCfg(FrameContext memory ctx, PairCfg memory cfg) private pure {
        ctx.cfg = cfg;
    }

    function _setAltCfg(AltFrame memory alt, PairCfg memory cfg) private pure {
        alt.cfg = cfg;
    }

    function rejectVoidHelperSubstructRewrap(uint256 x) external pure returns (uint256) {
        PairCfg memory c = PairCfg(x, 8);
        FrameContext memory f1 = _openFrame(c);
        AltFrame memory f2;
        _setAltCfg(f2, f1.cfg);
        f2.cfg.alpha = 99;
        return c.alpha;
    }

    function rejectExprStmtSubstructRewrap(uint256 x) external pure returns (uint256) {
        PairCfg memory c = PairCfg(x, 8);
        FrameContext memory f1;
        _setFrameCfg(f1, c);
        AltFrame memory f2 = _openAlt(f1.cfg);
        f2.cfg.alpha = 99;
        return c.alpha;
    }

    function rejectYulHashAfterSubstructMutate(uint256 x) external pure returns (bytes32) {
        PairCfg memory c = PairCfg(x, 8);
        FrameContext memory ctx = _openFrame(c);
        ctx.cfg.alpha = 99;
        bytes32 h;
        assembly ("memory-safe") {
            h := keccak256(c, 0x40)
        }
        return h;
    }

    function _bumpCfgAndRead(PairCfg memory s, uint256 by) private pure returns (uint256) {
        s.alpha += by;
        return s.alpha;
    }

    function _retStructAndBump(uint256 x) private pure returns (PairCfg memory, uint256) {
        PairCfg memory localS = PairCfg(x, 0);
        return (localS, _bumpCfgAndRead(localS, 5));
    }

    function rejectMultiRetStructBeforeMemWrite(uint256 x) external pure returns (uint256, uint256) {
        (PairCfg memory outS, uint256 v) = _retStructAndBump(x);
        return (outS.alpha, v);
    }

    function _returnViaLocalAlias(PairCfg memory cfg) private pure returns (PairCfg memory) {
        PairCfg memory localAlias = cfg;
        return localAlias;
    }

    function rejectLocalMemParamAliasReturn(PairCfg memory rootCfg) external pure returns (uint256) {
        rootCfg.beta += 1;
        PairCfg memory aliasCfg = _returnViaLocalAlias(rootCfg);
        aliasCfg.alpha = 99;
        return rootCfg.alpha;
    }

    using RejectFrameLib for FrameContext;

    mapping(uint256 => mapping(uint256 => uint256)) private twoKeyMap;

    function _trampolineSmash(FrameContext memory p) private pure {
        p.smashCfg();
    }

    function rejectUsingForTrampolineSubstructEscape(uint256 x) external pure returns (uint256) {
        PairCfg memory c = PairCfg(x, 8);
        FrameContext memory f1 = _openFrame(c);
        _trampolineSmash(f1);
        return c.alpha;
    }

    function _dupCalldataConverted(PairCfg calldata cdCfg)
        private
        pure
        returns (PairCfg memory, PairCfg memory)
    {
        PairCfg memory memCfg = cdCfg;
        PairCfg memory aliasCfg = memCfg;
        return (aliasCfg, memCfg);
    }

    function rejectMemSubstructLocalCoAlias(PairCfg calldata cdCfg)
        external
        pure
        returns (uint256)
    {
        (PairCfg memory a, PairCfg memory b) = _dupCalldataConverted(cdCfg);
        a.alpha = 99;
        return b.alpha;
    }

    function rejectNestedMapMemWriteInnerKey(uint256 x) external view returns (uint256) {
        PairCfg memory s = PairCfg(x, 0);
        return twoKeyMap[s.alpha][_bumpCfgAndRead(s, 5)];
    }

    function _growBoundOnce(PairCfg memory b) private pure returns (bool) {
        if (b.alpha < 5) {
            b.alpha += 2;
        }
        return true;
    }

    function rejectWhileCondMutatesBound(uint256 x) external pure returns (uint256) {
        PairCfg memory b = PairCfg((x % 2) + 1, 0);
        uint256 i = 0;
        while (i < b.alpha && _growBoundOnce(b)) {
            i += 1;
        }
        return i;
    }
}

library RejectFrameLib {
    function smashCfg(MutableNestedMemoryStructsRejections.FrameContext memory ctx) internal pure {
        ctx.cfg.alpha = 99;
    }
}
