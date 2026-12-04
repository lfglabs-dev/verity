// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface IMultiArgTarget {
    function pair(uint256 a, uint256 b) external view returns (uint256, bool);
}

interface IScalarProbe {
    function one(uint256 x) external view returns (uint256);
    function two(uint256 a, uint256 b) external view returns (uint256);
}

contract InterfaceMultiReturnArgRejections {
    error FirstBad();
    error SecondBad();

    uint256 internal counter;

    function _bump() internal returns (uint256) {
        counter += 1;
        return counter;
    }

    function _checkFirst(uint256 x) internal pure returns (uint256) {
        if (x > 10) revert FirstBad();
        return x;
    }

    function _checkSecond(uint256 x) internal pure returns (uint256) {
        if (x > 10) revert SecondBad();
        return x;
    }

    function statefulArg(address src, uint256 x) external returns (uint256, bool) {
        return IMultiArgTarget(src).pair(_bump(), x);
    }

    function assignmentArg(address src, uint256 x) external view returns (uint256, bool) {
        return IMultiArgTarget(src).pair(x++, x);
    }

    function nestedExternalArg(address src, address probe, uint256 x) external view returns (uint256, bool) {
        return IMultiArgTarget(src).pair(IScalarProbe(probe).one(x), x);
    }

    function reorderedRevertingNamedArgs(address src, uint256 a, uint256 b)
        external
        view
        returns (uint256, bool)
    {
        return IMultiArgTarget(src).pair({b: _checkSecond(b), a: _checkFirst(a)});
    }

    function reorderedRevertingSingleNamedArgs(address probe, uint256 a, uint256 b)
        external
        view
        returns (uint256)
    {
        return IScalarProbe(probe).two({b: _checkSecond(b), a: _checkFirst(a)});
    }
}
