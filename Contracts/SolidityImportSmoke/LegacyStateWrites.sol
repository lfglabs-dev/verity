// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;

/// Nonpayable state-changing roots under solc 0.7.6: scalar and address-keyed mapping writes,
/// narrow fields packed into one slot, `++`/`--`/`+=`/`-=` wrapping at the type width (0.7.6
/// has no checked arithmetic), `delete`, events with indexed and non-indexed arguments, a
/// private helper that writes storage, and a revert after writes and an emitted event.
contract LegacyStateWrites {
    mapping(address => uint256) private balances;
    mapping(address => address) private links;
    uint256 private total;
    uint8 private small;
    uint64 private stamp;
    address private last;

    event Credited(address indexed account, uint256 amount, uint256 total);
    event Small(uint8 value);
    event Linked(address indexed key, address indexed next);

    function credit(address account, uint256 amount) external returns (uint256) {
        balances[account] += amount;
        total += amount;
        last = account;
        emit Credited(account, amount, total);
        return balances[account];
    }

    function debit(address account, uint256 amount) external returns (uint256) {
        balances[account] -= amount;
        total -= amount;
        return balances[account];
    }

    function setSmall(uint8 value) external {
        small = value;
        emit Small(small);
    }

    function increment() external returns (uint8) {
        uint8 next = ++small;
        emit Small(next);
        return next;
    }

    function decrement() external returns (uint8) {
        uint8 prev = small--;
        emit Small(small);
        return prev;
    }

    function stepPostAndPre() external returns (uint8, uint8) {
        return (small++, --small);
    }

    function adjustSmall(uint8 addend, uint8 subtrahend) external returns (uint8) {
        small += addend;
        small -= subtrahend;
        return small;
    }

    function advance(uint64 delta) external returns (uint64) {
        stamp += delta;
        return stamp;
    }

    function retreat(uint64 delta) external returns (uint64) {
        stamp -= delta;
        return stamp;
    }

    function link(address key) external {
        require(key != address(0) && key != address(1), "key");
        require(links[key] == address(0), "duplicate");
        links[key] = links[address(1)];
        links[address(1)] = key;
        emit Linked(key, links[key]);
    }

    function reset(address account) external {
        clear(account);
        delete small;
    }

    function failAfterWrite(uint256 amount, uint8 nextSmall) external {
        total = amount;
        small = nextSmall;
        emit Credited(msg.sender, amount, total);
        require(amount == 0, "rollback");
    }

    function balanceOf(address account) external view returns (uint256) {
        return balances[account];
    }

    function state() external view returns (uint256, uint8, uint64, address) {
        return (total, small, stamp, last);
    }

    function clear(address account) private {
        total -= balances[account];
        delete balances[account];
    }
}

/// Negative controls for constructs kept outside the 0.7.6 nonpayable scalar slice.
contract LegacyStateWritesRejected {
    uint256 private total;

    event NarrowBytes(bytes4 tag);
    event Signed(int8 value);
    event Text(string value);
    event Raw(bytes value);

    function emitNarrowBytes() external { emit NarrowBytes(0x12345678); }
    function emitSigned() external { emit Signed(1); }
    function emitText() external { emit Text("x"); }
    function emitRaw() external { emit Raw(hex"12"); }
    function divAssign(uint256 x) external { total /= x; }
    function modAssign(uint256 x) external { total %= x; }
    function readGas() external returns (uint256) { total = gasleft(); return total; }
    function helperAssert() external { checkAssert(); }
    function checkAssert() private { total = 1; assert(total == 0); }
    function helperGas() external { checkGas(); }
    function checkGas() private { total = 1; total = gasleft(); }
}
