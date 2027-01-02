// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;

/// Abstract base with inherited modifiers calling private view helpers (including
/// `msg.sender == address(this)`) and a virtual public function called via `super.` and
/// qualified base syntax.
abstract contract LegacyModifierBase {
    address internal actor;
    uint256 internal total;
    uint8 internal small;
    uint8 internal lockFlag;
    uint256 internal limit;

    event BaseStep(uint256 total);

    function checkSelf() private view { require(msg.sender == address(this), "self"); }
    function checkActor() private view {
        require(msg.sender == actor || msg.sender == address(this), "actor");
    }

    modifier onlySelf() { checkSelf(); _; }
    modifier onlyActor() { checkActor(); _; }

    function baseAdd(uint256 delta) public virtual returns (uint256) {
        total += delta;
        emit BaseStep(total);
        return total;
    }
}

/// Solidity 0.7.6 modifiers (pre-body guards, trailing post-body writes/events/reverts,
/// stacked/parameterized modifiers, branched/repeated `_;`, view roots) and internal calls
/// to public mutating and view functions (including `super.` and qualified base calls).
contract LegacyModifiers is LegacyModifierBase {
    mapping(address => address) private links;
    uint256 private count;
    uint256 private traceLog;

    event Inserted(address indexed key);
    event LimitSet(uint256 next);
    event Audited(uint8 beforeVal, uint8 afterVal);
    event AfterBody(uint8 value);

    modifier nonReentrant() { require(lockFlag == 0, "reenter"); lockFlag = 1; _; lockFlag = 0; }
    modifier trace(uint256 preTag, uint256 postTag) {
        traceLog = traceLog * 10 + preTag;
        _;
        traceLog = traceLog * 10 + postTag;
    }
    modifier wrapArg(uint8 step) {
        step += 1;
        uint8 prev = small;
        small += step;
        _;
        emit Audited(prev, small);
    }
    modifier postInc() { _; ++small; emit AfterBody(small); }
    modifier postCap(uint8 maxAllowed) { _; require(small <= maxAllowed, "cap"); }
    modifier whenFlag(bool ok) { if (ok) { _; } }
    modifier runTwice() { small += 1; _; small += 10; _; }
    modifier nonzero(uint8 x) { require(x != 0, "zero"); _; }

    function setLimit(uint256 next) public onlyActor {
        require(next <= count, "bound");
        require(next != 0, "zero");
        limit = next;
        emit LimitSet(next);
    }

    function insert(address key, uint256 next) public onlyActor {
        require(key != address(0) && key != address(1) && key != address(this), "key");
        require(links[key] == address(0), "duplicate");
        links[key] = links[address(1)];
        links[address(1)] = key;
        ++count;
        emit Inserted(key);
        if (limit != next) setLimit(next);
    }

    function selfOnlyWrite(uint256 delta) public onlySelf { total += delta; }
    function selfOnlyRead() external view onlySelf returns (uint256) { return total; }

    function stacked(uint8 a, uint8 b) external onlyActor nonReentrant
        trace(1, 9) trace(2, 8) wrapArg(a + b) returns (uint8)
    {
        traceLog = traceLog * 10 + 5;
        return small;
    }

    function postReturn(uint8 next, bool early) external onlyActor postInc returns (uint8) {
        small = next;
        if (early) return small;
        small += 1;
        return small;
    }

    function postNamed(uint8 next) external onlyActor postInc returns (uint8 out) {
        small = next;
        out = small;
    }

    function postRevert(uint8 addend, uint8 maxAllowed) external onlyActor postCap(maxAllowed) {
        small += addend;
        emit AfterBody(small);
    }

    function baseAdd(uint256 delta) public override onlyActor returns (uint256) {
        return super.baseAdd(delta + 1);
    }

    function callBaseDirect(uint256 delta) external onlyActor returns (uint256) {
        return LegacyModifierBase.baseAdd(delta);
    }

    function stepPair(uint8 a) public onlyActor postInc returns (uint256, uint8) {
        total += uint256(a);
        small += a;
        return (total, small);
    }

    function callPairAndRollback(uint8 a, bool failLate) external onlyActor returns (uint256, uint8) {
        (uint256 t, uint8 s) = stepPair(a);
        baseAdd(uint256(a));
        require(!failLate, "late");
        return (t, s);
    }

    function guardedView(uint8 x) public view nonzero(x) returns (uint8) { return small + x; }
    function callGuardedView(uint8 x) external view returns (uint8) { return guardedView(x); }
    function branched(bool ok, uint8 delta) external whenFlag(ok) returns (uint8) {
        small += delta;
        return small;
    }
    function repeated(uint8 delta) external runTwice returns (uint8 out) {
        small += delta;
        out += small;
    }

    function state() external view returns (uint256, uint8, uint8, uint256, uint256, uint256) {
        return (total, small, lockFlag, limit, count, traceLog);
    }
}

/// Negative controls for modifier and internal-public-call boundaries on 0.7.6.
contract LegacyModifiersRejected {
    uint256 private total;
    uint256 private constant BAD_QUOTIENT = uint256(10) / (uint256(1) << 256);
    uint256 internal immutable BAD_SIGNED = uint256(int8(200));

    event NarrowBytes(bytes4 tag);

    modifier mPostAssert(uint256 x) { _; assert(x != 0); }
    modifier mPostGas() { _; total = gasleft(); }
    modifier mPostDiv(uint256 x) { _; total = 12 / x; }
    modifier mHelperAssert() { hAssert(); _; }
    modifier mHelperGas() { hGas(); _; }
    modifier mBadConst() { require(BAD_QUOTIENT > 0); _; }
    modifier mBadImmut() { require(BAD_SIGNED > 0); _; }
    modifier mEmitNarrow() { _; emit NarrowBytes(0x12345678); }
    modifier mSignedParam(int8 x) { require(x >= 0); _; }
    modifier mBytes4Param(bytes4 x) { require(x != bytes4(0)); _; }
    modifier mBalance() { require(address(this).balance > 0); _; }
    modifier mReturn() { return; _; }
    modifier mLoop() { for (uint256 i = 0; i < 2; i++) { total += 1; } _; }
    modifier mVirt() virtual { _; }
    modifier mTwice() { _; _; }

    function hAssert() private { total = 1; assert(total == 0); }
    function hGas() private { total = 1; total = gasleft(); }
    function pubTarget() external { total += 1; }
    function pubPayable() public payable { total += 1; }
    function pubDiv(uint256 x) public { total = 12 / x; }
    function pubTwice() public mTwice { total += 1; }

    function postAssert(uint256 x) external mPostAssert(x) {}
    function postGas() external mPostGas {}
    function postDiv(uint256 x) external mPostDiv(x) {}
    function helperAssert() external mHelperAssert {}
    function helperGas() external mHelperGas {}
    function badConstant() external mBadConst {}
    function badImmutable() external mBadImmut {}
    function emitNarrow() external mEmitNarrow {}
    function signedParam() external mSignedParam(1) {}
    function bytes4Param() external mBytes4Param(0x12345678) {}
    function balanceGuard() external mBalance {}
    function returnInMod() external mReturn {}
    function loopInMod() external mLoop {}
    function callPayable() external { pubPayable(); }
    function callPubDiv(uint256 x) external { pubDiv(x); }
    function callPubTwice() external { pubTwice(); }
    function externalSelfCall() external { this.pubTarget(); }
}

contract LegacyModifiersOverrideRejected is LegacyModifiersRejected {
    modifier mVirt() override { _; }
    function overrideMod() external mVirt {}
}
