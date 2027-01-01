#!/usr/bin/env python3
"""default_config.py TEMPLATE XLEN VLEN_EXP ELEN_EXP OUT

Fills the official configuration template config/config.json.in of riscv/sail-riscv in the way config/CMakeLists.txt does it
(release 0.17.1), without needing CMake.
"""
import re, sys

tpl, xlen, vexp, eexp, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
r32 = xlen == 32
elen, vlen = 1 << eexp, 1 << vexp
v = {
    "CONFIG__BASE__XLEN": xlen, "CONFIG__V__ELEN_EXP": eexp, "CONFIG__V__VLEN_EXP": vexp,
    "CONFIG_XLEN_IS_32": str(r32).lower(), "CONFIG_XLEN_IS_64": str(not r32).lower(), "CONFIG_XLEN_MINUS_ONE": xlen - 1,
    "CONFIG_MIDELEG_DELEGATABLE_BITS_VALUE": "0x0000_2222" if r32 else "0x0000_0000_0000_2222",
    "CONFIG_MIDELEG_READ_ONLY_ONE_BITS_VALUE": "0x0000_0000" if r32 else "0x0000_0000_0000_0000",
    "CONFIG_SDTRIG_SUPPORTED_ETRIGGERS_VALUE": "0x00fd_bfff" if r32 else "0x0000_0000_00fd_bfff",
    "CONFIG_SDTRIG_SUPPORTED_ITRIGGERS_VALUE": "0x0000_3eee" if r32 else "0x0000_0000_0000_3eee",
    "CONFIG_SDTRIG_HCONTEXT_WIDTH": 7 if r32 else 14, "CONFIG_SDTRIG_SCONTEXT_WIDTH": 16 if r32 else 32,
    "CONFIG_ELEN_IS_32": str(elen == 32).lower(), "CONFIG_ELEN_IS_64": str(elen == 64).lower(),
    "CONFIG__V__SUPPORT": "Float_single" if elen == 32 else ("Full" if vlen > 64 else "Float_double"),
    "CONFIG__PHYSADDR__BITS": 34 if r32 else 56, "CONFIG__ASID__LEN": 9 if r32 else 16, "CONFIG__VMID__LEN": 7 if r32 else 14,
    "CONFIG__SDTRIG__MHVALUE__LEN": 6 if r32 else 13, "CONFIG__SDTRIG__SVALUE__LEN": 16 if r32 else 32,
    "CONFIG__STATEEN__P1P13": "CSRBit_Writable" if r32 else "CSRBit_ReadOnlyZero", "CONFIG__H__GEILEN": xlen - 1,
}
s = open(tpl).read()
used = set(re.findall(r"@([A-Z0-9_]+)@", s))
missing = {u for u in used if u not in v and u != "VARIABLE"}
if missing:
    sys.exit(f"placeholders without a value: {sorted(missing)}")
s = re.sub(r"@([A-Z0-9_]+)@", lambda m: str(v[m.group(1)]) if m.group(1) in v else m.group(0), s)
open(out, "w").write(s)
print("filled", len(used), "placeholders ->", out)
