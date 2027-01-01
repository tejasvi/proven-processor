#!/usr/bin/env python3
"""machine_config.py DEFAULT.json OUT.json CHANGES.txt

Takes the official default configuration of riscv/sail-riscv for RV32 (the template config/config.json.in filled for xlen 32) and
sets it to a plain RV32IM + Zba processor: machine mode only, no other extension, no physical memory protection, no address
translation, no interrupts from devices, and the memory map of the machine (32 KB of RAM, 4 KB with the text buffer, 128 KB of read-only data, 256 KB of code).
Every change is written to CHANGES.txt as   path: old -> new.   Nothing else is touched.
"""
import json, re, sys

src, out, log = sys.argv[1:4]
text = open(src).read()
text = re.sub(r'^\s*//.*$', '', text, flags=re.M)        # whole-line comments
text = re.sub(r'(?m)(?<=[\s,{\[}\]"0-9])//[^"\n]*$', '', text)
c = json.loads(text)
changes = []


def put(path, new, optional=False):
    d = c
    *head, last = path.split(".")
    for k in head:
        if optional and k not in d:
            return                                        # a setting that this release does not have
        d = d[k]
    if optional and last not in d:
        return
    if last not in d:
        sys.exit(f"no such setting: {path}")
    if d[last] != new:
        old = json.dumps(d[last])
        changes.append(f"{path}: {old if len(old) < 160 else '(' + str(len(old)) + ' characters)'} -> {json.dumps(new) if len(json.dumps(new)) < 160 else '(see the file)'}")
        d[last] = new


KEEP = {"M", "Zba", "Ziccif"}                            # Ziccif: a fetch of an aligned word is one 4-byte read
for name, e in c["extensions"].items():
    if "supported" in e:
        put(f"extensions.{name}.supported", name in KEEP)
    if "mutable_misa" in e:
        put(f"extensions.{name}.mutable_misa", False)
put("extensions.V.support_level", "Disabled")
put("extensions.V.vlen_exp", 3)
put("extensions.V.elen_exp", 3)
put("extensions.V.max_index_eew_exp", 3)
put("extensions.S.interrupts.software.supported", False, True)
put("extensions.S.interrupts.external.supported", False, True)
put("extensions.S.interrupts.timer.supported", False, True)
for n in ("Smstateen", "Ssstateen"):
    put(f"extensions.Stateen.{n}.supported", False, True)
for r in ("mstateen0", "mstateen1", "mstateen2", "mstateen3", "hstateen0", "sstateen0"):
    for b, v in c["extensions"].get("Stateen", {}).get(r, {}).items():
        if isinstance(v, str):
            put(f"extensions.Stateen.{r}.{b}", "CSRBit_ReadOnlyZero")
put("extensions.Sdtrig.num_triggers", 1, True)                  # the model needs at least one place, also when Sdtrig is off
put("extensions.Sdtrig.breakpoint_reentrancy", "No_reentrancy_support", True)
for r in ("tcontrol", "mcontext", "hcontext", "scontext", "textra"):
    put(f"extensions.Sdtrig.{r}.supported", False, True)
put("extensions.Sdtrig.triggers", [], True)
for k in c["extensions"].get("H", {}).get("hgatp_modes", {}):
    put(f"extensions.H.hgatp_modes.{k}", False)
for k in c["extensions"].get("H", {}).get("vsatp_modes", {}):
    put(f"extensions.H.vsatp_modes.{k}", False)

put("base.mstatus.fs_legal_states", "ExtContext_Off")     # no floating point and no vector unit: these fields read 0
put("base.mstatus.vs_legal_states", "ExtContext_Off")
put("memory.physaddr_bits", 32)
put("memory.pmp.count", 0)
put("memory.pmp.usable_count", 0)
put("memory.misaligned.exceptions.load_store", {"Some": "AlignmentException"})
put("platform.clint.supported", False)
put("platform.simple_interrupt_generator.supported", False, True)
for k in ("software", "external", "timer"):
    put(f"platform.interrupts.machine.{k}.supported", False, True)
put("platform.event_selectors", [], True)


def region(base, size, kind, x, r, w):
    return {"base": {"len": 64, "value": f"0x{base:08x}"}, "size": {"len": 64, "value": f"0x{size:08x}"},
            "attributes": {"mem_type": kind, "cacheable": False, "coherent": True, "executable": x, "readable": r, "writable": w,
                           "read_idempotent": True, "write_idempotent": True,
                           "misaligned_exceptions": {"load_store": {"Some": "AlignmentException"}, "vector": {"Some": "AccessFault"},
                                                     "amo": "AccessFault", "lrsc": "AccessFault"},
                           "atomic_support": "AMONone", "misaligned_atomicity_granule_size_exp": 0,
                           "vector_misaligned_atomicity_granule_size_exp": 0, "reservability": "RsrvNone",
                           "supports_cbo_zero": False, "supports_pte_read": False, "supports_pte_write": False},
            "include_in_device_tree": False}


put("memory.regions", [region(0x00000, 0x8000, "MainMemory", False, True, True),      # RAM
                       region(0x08000, 0x1000, "IOMemory", False, True, False),        # the text buffer, 2 KB in a page of 4 KB (a region has whole pages); only the host writes it, between two runs
                       region(0x20000, 0x20000, "IOMemory", False, True, False),       # read-only data
                       region(0x40000, 0x40000, "IOMemory", True, False, False)])      # code
json.dump(c, open(out, "w"), indent=2)
open(log, "w").write("\n".join(changes) + "\n")
print(len(changes), "settings changed ->", out)
