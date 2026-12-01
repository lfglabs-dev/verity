// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.9.0;

interface IExternalStepPeer {
    function nextWord() external returns (uint256);
}

library ExternalStepLib {
    function scalePublic(uint256 a) public pure returns (uint256) {
        return a + 1;
    }
}

type WrapStepWord is uint256;

function addWrapDelegate(WrapStepWord a, WrapStepWord b) pure returns (WrapStepWord) {
    return WrapStepWord.wrap(
        ExternalStepLib.scalePublic(WrapStepWord.unwrap(a)) + WrapStepWord.unwrap(b)
    );
}

using {addWrapDelegate as +} for WrapStepWord global;

abstract contract StepHookRoot {
    function _hook(address peer) internal virtual returns (uint256) {
        return IExternalStepPeer(peer).nextWord();
    }
}

abstract contract StepHookMiddle is StepHookRoot {
    uint256 internal hookCount;

    function _hook(address) internal virtual override returns (uint256) {
        hookCount += 1;
        return hookCount;
    }

    modifier withSuperHook(address peer) {
        super._hook(peer);
        _;
    }
}

library ReceiverStepMath {
    function combine(uint256 recv, uint256 arg) internal pure returns (uint256) {
        return recv + arg;
    }
}

/// Fail-closed near-miss boundaries outside the #3050 internal arithmetic/scalar-arg slice.
contract StatefulBinaryAndCallArgsRejections is StepHookMiddle {
    using ReceiverStepMath for uint256;

    uint256 internal counter;

    function _step(uint256 tag) internal returns (uint256) {
        counter += tag;
        return counter;
    }

    function _writeMemStateful(uint256[2] memory arr, uint256 tag) internal returns (uint256) {
        counter += tag;
        arr[0] = counter;
        return arr[0];
    }

    function _writeMemPure(uint256[2] memory arr) internal pure returns (uint256) {
        arr[0] += 1;
        return arr[0];
    }

    function _pair(uint256 a, uint256 b) internal pure returns (uint256) {
        return a + b;
    }

    function _readMemPair(uint256[2] memory arr, uint256 b) internal pure returns (uint256) {
        return arr[0] + b;
    }

    function binaryStatefulMemoryHazard(uint256 x) external returns (uint256) {
        uint256[2] memory arr;
        arr[0] = x;
        return arr[0] + _writeMemStateful(arr, 1);
    }

    function binaryPureMemoryHazard(uint256 x) external pure returns (uint256) {
        uint256[2] memory arr;
        arr[0] = x;
        return arr[0] + _writeMemPure(arr);
    }

    function binaryInlineAssignmentAndStateful(uint256 x) external returns (uint256) {
        uint256 y = x;
        return (y = x + 1) + _step(1);
    }

    function binaryBitwiseStateful(uint256 x) external returns (uint256) {
        return x | _step(2);
    }

    function binaryExternalInterfaceCall(address peer) external returns (uint256) {
        return counter + IExternalStepPeer(peer).nextWord();
    }

    function callStatefulMemoryHazard(uint256 x) external returns (uint256) {
        uint256[2] memory arr;
        arr[0] = x;
        return _pair(arr[0], _writeMemStateful(arr, 2));
    }

    function callInlineAssignmentAndStateful(uint256 x) external returns (uint256) {
        uint256 y = x;
        return _pair(y = x + 2, _step(3));
    }

    function callNonScalarSiblingStateful(uint256 x) external returns (uint256) {
        uint256[2] memory arr;
        arr[0] = x;
        return _readMemPair(arr, _step(4));
    }

    function callUsingReceiverStateful(uint256 x) external returns (uint256) {
        return x.combine(_step(5));
    }

    function _stepViaModifierSuper(address peer)
        internal
        withSuperHook(peer)
        returns (uint256)
    {
        counter += 1;
        return counter;
    }

    function binaryModifierSuperExternalCall(address peer) external returns (uint256) {
        return counter + _stepViaModifierSuper(peer);
    }

    function _stepViaUdvtDelegate(uint256 x) internal returns (uint256) {
        counter += 1;
        return WrapStepWord.unwrap(WrapStepWord.wrap(x) + WrapStepWord.wrap(counter));
    }

    function binaryHelperUdvtDelegateCall(uint256 x) external returns (uint256) {
        return counter + _stepViaUdvtDelegate(x);
    }
}
