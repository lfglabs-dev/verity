// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Deployment code the model's constructor does not run (#3265 B01). Each contract is imported
/// whole by `UnmodelledDeploymentChecks.lean`, which pins the sites its report lists.

/// The constructor writes two storage variables.
contract CtorWrites {
    address public owner;
    uint256 public cap;

    constructor(uint256 initialCap) {
        owner = msg.sender;
        cap = initialCap;
    }

    function raise(uint256 v) external {
        require(msg.sender == owner);
        cap = v;
    }
}

/// An empty constructor has no effect.
contract EmptyCtor {
    uint256 public value;

    constructor() {}

    function set(uint256 v) external {
        value = v;
    }
}

/// An initializable base whose constructor locks initialization through an internal call.
abstract contract LockedInitializable {
    uint64 internal initializedVersion;

    function disableInitializers() internal {
        initializedVersion = type(uint64).max;
    }
}

contract DisabledInitializers is LockedInitializable {
    uint256 public value;

    constructor() {
        disableInitializers();
    }

    function set(uint256 v) external {
        value = v;
    }
}

/// Only an inherited constructor writes storage; the derived contract declares none.
abstract contract SeededBase {
    uint256 public seed;

    constructor() {
        seed = 11;
    }
}

contract InheritedOnly is SeededBase {
    function set(uint256 v) external {
        seed = v;
    }
}

/// A constructor modifier, base-constructor arguments with an effect, and a deployment
/// `require`.
abstract contract CountingBase {
    uint256 public count;

    constructor(uint256 start) {
        count = count + start;
    }
}

contract GuardedCtor is CountingBase(bumpedStart()) {
    uint256 public value;

    modifier nonZero(uint256 v) {
        require(v != 0);
        _;
    }

    constructor(uint256 v) nonZero(v) {
        require(v < 100);
    }

    function set(uint256 v) external {
        value = v;
    }
}

function bumpedStart() pure returns (uint256) {
    return 3;
}

/// State variable initializers: a non-zero one is a deployment write, a zero one is not, a
/// constant is not state.
contract Initializers {
    uint256 public first = 7;
    uint256 public zero = 0;
    bool public off = false;
    uint256 public constant LIMIT = 9;

    function set(uint256 v) external {
        first = v + LIMIT + zero;
    }
}

/// Every deployment effect is an immutable the importer binds: constructor arguments (one
/// conditionally), `address(this)` and an environment initializer. Nothing is reported.
contract ImmutablesOnly {
    uint256 private immutable START;
    uint8 private immutable DECIMALS;
    address private immutable SELF;
    uint256 private immutable CHAIN = block.chainid;
    uint256 public value;

    constructor(uint256 start, uint8 decimals) {
        START = start;
        if (decimals > 18) {
            DECIMALS = 18;
        } else {
            DECIMALS = decimals;
        }
        SELF = address(this);
    }

    function set(uint256 v) external returns (uint256) {
        value = v;
        return START + DECIMALS + CHAIN + uint256(uint160(SELF));
    }
}

/// A bound immutable whose computation also writes storage.
contract ImmutableWithEffect {
    uint256 private immutable START;
    uint256 public writes;

    constructor(uint256 start) {
        START = record(start);
    }

    function record(uint256 v) internal returns (uint256) {
        writes = writes + 1;
        return v;
    }

    function get() external view returns (uint256) {
        return START + writes;
    }
}

/// String literals whose text is `0` or `false` are not zero: both write storage.
contract TextInitializers {
    string public label = "0";
    bytes32 public tag = "false";

    function set(bytes32 v) external {
        tag = v;
    }
}
