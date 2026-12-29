// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// import "./NotThere1.sol";
/* import "./NotThere2.sol"; */
import {One} from
    "./One.sol";
import {Two as Second, TwoBis}
    from /* between */ './Two.sol';
import * as Three from "./Thr\x65e.sol";
import "./Four.sol" as Four;
import
    // a comment between the tokens: import "./NotThere3.sol";
    "./Five.sol";

/// Every import form solc accepts (#3265): the path on the next line, comments between the
/// tokens, aliases, `*`, a unit alias, single quotes and a string escape. The word import in
/// comments, a string, identifiers and inline assembly names no file.
contract Entry {
    function value() external pure returns (uint256) {
        return One.v() + Second.v() + TwoBis.v() + Three.L.v() + Four.L.v() + Five.v();
    }

    function notes() external pure returns (string memory importer) {
        importer = "import \"./NotThere4.sol\";";
        assembly {
            let import_ := 0
        }
    }
}
