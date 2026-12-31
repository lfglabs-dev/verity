// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {MultilineImportHelper} from
    "./MultilineImportHelper.sol";

/// Exercises a multi-line `import {Sym} from\n "path";` directive where the quoted path
/// appears on a continuation line.
contract MultilineImport {
    function bump(uint256 x) external pure returns (uint256) {
        return MultilineImportHelper.inc(x);
    }
}
