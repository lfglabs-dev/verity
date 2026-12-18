// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Base contract assigning an immutable self-address in its constructor.
abstract contract ImmutableOriginBase {
    address internal immutable BASE_SELF;

    constructor() {
        BASE_SELF = address(this);
    }
}

/// Self-address immutables across inherited and derived constructor assignments,
/// a public getter, inline initializers, and `address payable` forms, guarded
/// against execution behind a `DELEGATECALL` proxy.
contract ImmutableSelfAddressFixture is ImmutableOriginBase {
    address private immutable OWN_SELF;
    address public immutable PUBLIC_SELF;
    address private immutable INLINE_SELF = address(this);
    address payable private immutable INLINE_PAYABLE = payable(address(this));
    address payable private immutable CTOR_PAYABLE;

    uint256 private count;

    error DelegatedCall(address current, address expected);

    modifier onlyDirect() {
        require(address(this) == BASE_SELF, DelegatedCall(address(this), BASE_SELF));
        _;
    }

    constructor() {
        OWN_SELF = address(this);
        PUBLIC_SELF = address(this);
        CTOR_PAYABLE = payable(address(this));
    }

    function origins() external view returns (address, address, address, address, address) {
        return (BASE_SELF, OWN_SELF, INLINE_SELF, INLINE_PAYABLE, CTOR_PAYABLE);
    }

    function flags() external view returns (bool, bool, bool) {
        return (address(this) == BASE_SELF, address(this) == OWN_SELF, address(this) == INLINE_SELF);
    }

    function current() external view returns (address) {
        return address(this);
    }

    function increment(uint256 delta) external onlyDirect returns (uint256) {
        count += delta;
        return count;
    }

    function incrementOwn(uint256 delta) external returns (uint256) {
        require(address(this) == OWN_SELF, "delegated");
        count += delta;
        return count;
    }

    function read() external view returns (uint256) {
        return count;
    }
}
