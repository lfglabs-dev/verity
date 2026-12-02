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
}
