#!/usr/bin/env python3
"""
Hardened Binary Disassembly FMA Auditor for Tao 102b v2 RC1.
Usage:
  python3 -I -S -B audit_fma.py <binary_path> [objdump_cmd]
  python3 -I -S -B audit_fma.py --test

Checks objdump disassembly of the actual compiled executable for:
  - x86 / x86_64 FMA3 & FMA4: v?f(n)?m(add|sub|addsub|subadd).*
  - AArch64 scalar / NEON / SVE: fmadd, fmsub, fnmadd, fnmsub, fmla*, fmls*, fmad, fmsb, fnmad, fnmsb
  - POWER VSX: x[sv](n)?m(add|sub).*
  - s390x: maeb*, madb*, mseb*, msdb*, wfn?m[as]db
  - RISC-V scalar & vector: f(n)?m(add|sub).*, vfw?n?m(acc|sac|add|sub).*
  - Software libm FMA calls: call/bl/jmp to _?fma[fl]?(@plt)?
Eliminates false positives on AArch64 fmax/fmaxnm/fmaxp/fmaxv/fmin* instructions.
Note: This is a disassembly mnemonic check, complemented by the runtime IEEE-754
FE_UPWARD startup self-test inside each C++ binary.
"""
import hashlib
import re
import subprocess
import sys
from pathlib import Path

if not __debug__:
    sys.exit("Run without -O / -OO")

FMA_RE = re.compile(
    r"^(?:"
    r"v?fn?m(?:add|sub|addsub|subadd)[0-9a-z.]*"   # x86 FMA3/FMA4, AArch64 fmadd/fmsub/fnmadd/fnmsub, RISC-V scalar
    r"|vfw?n?m(?:acc|sac)[0-9a-z.]*"               # RISC-V vector vfmacc/vfnmacc/vfmsac/vfnmsac/vfwmacc/...
    r"|fn?m(?:ad|sb)(?:\.[a-z0-9]+)?"              # AArch64 SVE fmad/fmsb/fnmad/fnmsb
    r"|v?fn?ml[as][a-z0-9.]*"                      # AArch64 NEON/SVE fmla/fmls/fmlal/fmlsl
    r"|x[sv]n?m(?:add|sub)[a-z0-9.]*"              # POWER VSX
    r"|(?:m[as][ed]b[r]?|wfn?m[as]db)"             # s390x
    r")$"
)

SW_FMA_RE = re.compile(
    r"^\s*(?:0x)?[0-9a-f]+:\s+(?:callq?|bl|b|jmp|j|jal)\s+.*<\s*_?fma[fl]?(?:@plt)?\s*>",
    re.I | re.M,
)

MUL_RE = re.compile(
    r"^(?:"
    r"v?mul[ps][dsh]"                              # x86 scalar/packed FP mul
    r"|fmulx?(?:\.[0-9]*[dsh])?"                   # AArch64 scalar/NEON/SVE FP mul
    r"|fmul\.[dsq]"                                # RISC-V
    r"|x[sv]mul[sd]p"                              # POWER VSX
    r")$"
)


def inspect(text):
    ops = re.findall(r"^\s*(?:0x)?[0-9a-f]+:\s+([a-z][a-z0-9_.]*)\b", text.lower(), re.M)
    fused = [op for op in ops if FMA_RE.match(op)]
    if SW_FMA_RE.search(text):
        fused.append("call:fma")
    mul = [op for op in ops if MUL_RE.match(op)]
    print("instructions", len(ops), "FP mul", len(mul), "FMA candidates", len(fused), sorted(set(fused)))
    if not ops or not mul or fused:
        raise ValueError(
            f"FMA audit failed: ops={len(ops)}, mul={len(mul)}, fused={sorted(set(fused))}"
        )


def run_self_tests():
    # Positive controls: non-FMA FP multiplications AND AArch64 fmax/fmaxnm (must NOT false-positive!)
    for snippet in [
        "  1b: mulss xmm0, xmm1",
        "  1b: vmulpd ymm0, ymm1, ymm2",
        "  1b: fmul d0, d1, d2",
        "  1b: fmul.2d v0, v1, v2",
        "  1b: fmul d0, d1, d2\n  1f: fmax d0, d1, d2\n  23: fmaxnm d0, d1, d2\n  27: fmaxv s0, v1.4s",
    ]:
        inspect(snippet)

    # Negative controls: every FMA family MUST raise ValueError
    bad_ops = (
        "vfmadd132pd", "vfmadd213sd", "vfmsub231pd", "vfnmadd132sd", "vfnmsub231ss",
        "vfmaddsub213pd", "vfmsubadd132pd", "fmaddpd", "fmsubsd",
        "fmadd", "fmsub", "fnmadd", "fnmsub",
        "fmla", "fmla.2d", "fmls", "fmls.2d", "fmlal",
        "fmad", "fmsb", "fnmad", "fnmsb",
        "xvmaddadp", "xvnmaddmdp", "xsmaddadp", "xsnmsubmdp",
        "madbr", "msdb", "wfmadb", "wfnmsdb",
        "fmadd.d", "fnmsub.d",
        "vfmacc.vv", "vfnmacc.vf", "vfmsac.vv", "vfnmsac.vf", "vfwmacc.vv", "vfwnmsac.vv",
    )
    bad_snippets = (
        ["", "  3: add rax, rbx"]
        + [f"  b: fmul d0, d1, d2\n  2: {op} x" for op in bad_ops]
        + [
            "  b: fmul d0, d1, d2\n  10: bl 0x1000 <_fma>",
            "  b: mulpd xmm0, xmm1\n  10: callq 0x401000 <fma@plt>",
        ]
    )
    for bad in bad_snippets:
        try:
            inspect(bad)
        except ValueError:
            continue
        raise RuntimeError(f"Negative control was erroneously accepted: {bad!r}")
    print(f"Controls OK ({len(bad_ops) + 2} FMA negative controls rejected, fmax/fmaxnm accepted)")


def main():
    if sys.argv[1:] == ["--test"]:
        run_self_tests()
        return
    if len(sys.argv) < 2:
        sys.exit("Usage: audit_fma.py <binary> [objdump]  OR  audit_fma.py --test")
    p = Path(sys.argv[1]).resolve(strict=True)
    print("sha256", hashlib.sha256(p.read_bytes()).hexdigest())
    objdump = sys.argv[2] if len(sys.argv) > 2 else "objdump"
    out = subprocess.run(
        [objdump, "-d", "--no-show-raw-insn", str(p)],
        text=True,
        stdout=subprocess.PIPE,
        check=True,
    )
    inspect(out.stdout)


if __name__ == "__main__":
    main()
