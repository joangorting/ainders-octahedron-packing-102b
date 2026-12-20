#!/usr/bin/env python3
"""
Master Verification Orchestrator for Tao Constant 102b v2 RC2.
Runs all static, exact-Q, symbolic algebraic, constructive collar-coverage,
Gauss-Hermite quadrature, zero-FMA, negative-control/mutation, and optional
proof-log checks in a single command.
"""
import argparse
import os
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Run without -O / -OO")


def run_step(label, cmd, env=None):
    print(f"\n>>> [{label}] {' '.join(cmd)}", flush=True)
    r = subprocess.run(cmd, env=env)
    if r.returncode != 0:
        raise SystemExit(f"VERIFY_ALL FAIL at [{label}] (exit={r.returncode})")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sym-python", default=sys.executable, help="Python interpreter with sympy/numpy for symbolic + quadrature proofs")
    ap.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    ap.add_argument("--logdir", default=None, help="Optional certification log directory to audit")
    ap.add_argument("--skip-symbolic", action="store_true")
    ap.add_argument("--skip-neg", action="store_true")
    args = ap.parse_args()

    base = os.path.dirname(os.path.abspath(__file__))
    py = sys.executable
    env = dict(os.environ)
    env["CXX"] = args.cxx

    run_step("1. Exact-Q Verifier (7/7 Gates)", [
        py, "-I", os.path.join(base, "verify_exact_102b_f4.py"),
        os.path.join(base, "cert_102b_f4_record_d0.json"),
        os.path.join(base, "oh_f4_fold_exact.json"),
        os.path.join(base, "cert_102b_f4_record_d0.h"),
        os.path.join(base, "cert_102b_f4_record_bulk_eps01.h"),
        "1/100",
    ])
    run_step("2. Self-Contained 2-Chart Collar Coverage", [
        py, "-I", os.path.join(base, "verify_2chart_collar_coverage.py"), "8000",
    ])
    if not args.skip_symbolic:
        run_step("3. Zero-Sampling Symbolic F4->E3 Polynomial Proof (46/46 + 10/10)", [
            args.sym_python, "-I", os.path.join(base, "prove_oh_f4_fold_symbolic.py"),
            os.path.join(base, "oh_f4_fold_exact.json"),
        ])
    run_step("4. Independent 22^3 Gauss-Hermite Quadrature Cross-Check + Machin pi^3", [
        args.sym_python, "-I", os.path.join(base, "verify_quadrature_crosscheck.py"),
        os.path.join(base, "cert_102b_f4_record_d0.json"),
    ])
    run_step("5. Disassembly Zero-FMA Audit (Self-Test)", [
        py, "-I", "-S", "-B", os.path.join(base, "audit_fma.py"), "--test",
    ])

    with tempfile.TemporaryDirectory(prefix="tao102b_verify_") as td:
        col_bin = os.path.join(base, "certify_102b_f4_collar")
        blk_bin = os.path.join(base, "certify_102b_f4_bulk")
        cxx_flags = ["-O3", "-std=c++17", "-Wall", "-Wextra", "-frounding-math", "-ffp-contract=off", "-pthread", f"-I{base}"]
        if not os.path.isfile(col_bin):
            col_bin = os.path.join(td, "certify_102b_f4_collar")
            run_step("5a-build. Compile Collar Binary (temp)", [
                args.cxx, *cxx_flags, '-DCERT_HEADER="cert_102b_f4_record_d0.h"',
                os.path.join(base, "certify_102b_collar.cpp"), "-o", col_bin, "-lm",
            ])
        if not os.path.isfile(blk_bin):
            blk_bin = os.path.join(td, "certify_102b_f4_bulk")
            run_step("5b-build. Compile Bulk Binary (temp)", [
                args.cxx, *cxx_flags, '-DCERT_HEADER="cert_102b_f4_record_bulk_eps01.h"',
                os.path.join(base, "certify_102b_bulk.cpp"), "-o", blk_bin, "-lm",
            ])
        run_step("5b. FMA Audit Collar Binary", [py, "-I", "-S", "-B", os.path.join(base, "audit_fma.py"), col_bin])
        run_step("5c. FMA Audit Bulk Binary", [py, "-I", "-S", "-B", os.path.join(base, "audit_fma.py"), blk_bin])

        tst_col = os.path.join(td, "test_soundness_collar")
        tst_blk = os.path.join(td, "test_soundness_bulk")
        run_step("5d-build. Compile External Collar Soundness Harness", [
            args.cxx, *cxx_flags, '-DCERT_HEADER="cert_102b_f4_record_d0.h"',
            os.path.join(base, "test_soundness_collar.cpp"), "-o", tst_col, "-lm",
        ])
        run_step("5d. External Collar Soundness Harness (27/27 paths)", [tst_col])
        run_step("5e-build. Compile External Bulk Soundness Harness", [
            args.cxx, *cxx_flags, '-DCERT_HEADER="cert_102b_f4_record_bulk_eps01.h"',
            os.path.join(base, "test_soundness_bulk.cpp"), "-o", tst_blk, "-lm",
        ])
        run_step("5e. External Bulk Soundness Harness (29/29 paths + slem>=50)", [tst_blk])

    if not args.skip_neg:
        run_step("6. Adversarial Negative Controls & C++ Mutation Suite (49 tests)", [
            py, "-I", os.path.join(base, "test_negative_controls.py"),
        ], env=env)
    if args.logdir:
        run_step("7. Full Certification Proof-Log & Provenance Audit", [
            py, "-I", os.path.join(base, "verify_full_cert_logs_102b.py"),
            base, args.logdir, "cert_102b_f4_record_bulk_eps01.h",
        ])

    print("\n" + "=" * 78)
    omitted = [s for s, inactive in (
        ("symbolic", args.skip_symbolic), ("negative controls", args.skip_neg),
        ("production log audit", not args.logdir),
    ) if inactive]
    if omitted:
        print("VERIFY_ALL: PARTIAL PASS (skipped: " + ", ".join(omitted) + ")")
    else:
        print("VERIFY_ALL: PASS (full suite with archived log audit)")
    print("=" * 78)


if __name__ == "__main__":
    main()
