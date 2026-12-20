#!/usr/bin/env python3
"""
Adversarial Negative-Control & Mutation Test Suite for Tao Constant 102b v2 RC2.
Closes MAJOR 6 (and verifies closures of MAJOR 1, 3, 4, 5, 8 and MINOR 9).

Tests 49 concrete adversarial attacks — EVERY SINGLE ONE must FAIL CLOSED (exit != 0),
except positive control audit_fma.py --test which verifies 40 FMA controls + fmax acceptance.
Includes ALL bypasses & C++ mutations from both claude-fable-5-2 referee audits:
  - Header verifier bypasses (NC01-NC08): appended #define forgery, T_OH_HI tamper,
    SQRT2_M1_IV tamper, block-comment smuggling, JSON eff_ceil_9 spoof, V_Q tamper,
    pi32_lo_Q tamper, fold tamper
  - Log auditor bypasses (NC09-NC15): trailing FAIL line (L9), duplicate summary line (L9b),
    ValueError + stale FMA token (L10b), mismatched bin_sha256, mismatched hdr_sha256,
    1-ULP radial gap, off-by-one binary-tree identity
  - Strict CLI parsing (NC16-NC19): bulk --threads 0, --threads -1, 1.165x, collar --threads 0
  - Compiled C++ startup-audit mutations on certify_102b_collar.cpp (NC20a-NC20e):
    M1 (inv_sqrt2 rem), M2 (mul5 hi_ord), M3 (radial rem), M5 (upper_bound cubic), M8 (grid shrink)
  - Compiled external-harness collar sibling mutations (NC21a-NC21i, all 9 classes)
    tested via unmodified `test_soundness_collar.cpp` against mutated copies of `certify_102b_collar.cpp`
  - Compiled external-harness bulk sibling mutations (NC22a-NC22p, all 16 classes)
    tested via unmodified `test_soundness_bulk.cpp` against mutated copies of `certify_102b_bulk.cpp`
"""
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Run without -O / -OO")


def check(cond, msg):
    if not cond:
        print(f"NEGATIVE CONTROL SUITE FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def sha256_file(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def run_cmd(cmd, cwd=None):
    return subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def expect_fail(name, cmd, cwd=None):
    r = run_cmd(cmd, cwd=cwd)
    check(r.returncode != 0, f"[{name}] ERRONEOUSLY SUCCEEDED (exit 0)! stdout={r.stdout[-300:]!r}")
    print(f"  [CAUGHT] {name:52s} (exit={r.returncode})")


def mutate_log(path, old, new, count=-1):
    # Read before opening for writing. Reject empty, absent or inert edits.
    with open(path, encoding="utf-8") as file:
        before = file.read()
    check(bool(before) and old in before, f"Missing target in {path}")
    after = before.replace(old, new, count)
    check(bool(after) and after != before, f"Empty or inert mutation in {path}")
    with open(path, "w", encoding="utf-8") as file:
        file.write(after)


def make_valid_synthetic_logdir(base, logdir, col_bin_sha, blk_bin_sha):
    """Build a syntactically valid, consistent synthetic logdir so each log-auditor mutation
    isolates EXACTLY ONE tampered invariant."""
    os.makedirs(logdir, exist_ok=True)
    col_hdr_sha = sha256_file(os.path.join(base, "cert_102b_f4_record_d0.h"))
    blk_hdr_sha = sha256_file(os.path.join(base, "cert_102b_f4_record_bulk_eps01.h"))
    col_cpp_sha = sha256_file(os.path.join(base, "certify_102b_collar.cpp"))
    blk_cpp_sha = sha256_file(os.path.join(base, "certify_102b_bulk.cpp"))

    open(os.path.join(logdir, "FMA_COLLAR.log"), "w").write(
        f"sha256 {col_bin_sha}\ninstructions 30000 FP mul 2000 FMA candidates 0 []\n"
    )
    open(os.path.join(logdir, "FMA_BULK.log"), "w").write(
        f"sha256 {blk_bin_sha}\ninstructions 30000 FP mul 2000 FMA candidates 0 []\n"
    )

    for chart in ("FV", "EE_pos", "EE_neg"):
        # nodes = 2*(neg + pruned) - 1152 => neg=1000, pruned=152 => nodes=1152
        open(os.path.join(logdir, f"collar_{chart}.log"), "w").write(
            "COLLAR SOUNDNESS AUDIT PASS: synthetic\n"
            f"COLLAR_{chart} tau=[0.000000, 0.010001] hex=[0x0p+0, 0x1.47b677f6b1a2bp-7] "
            f"(1152/1152 roots, 4 threads): wall=1.000s (est_full=1.00s) | nodes=1152 (1152/s) maxD=10 | "
            f"neg=1000 pruned=152 uncert=0 tree_ok=1 | hdr={col_hdr_sha} src={col_cpp_sha} -> PASS\n"
            f"PROVENANCE: header=cert_102b_f4_record_d0.h hdr_sha256={col_hdr_sha} src_sha256={col_cpp_sha} bin_sha256={col_bin_sha}\n"
        )

    R_pts = [1.165, 1.35, 1.55, 1.75, 1.95, 2.15, 2.40, 2.70, 3.05, 3.50, 4.20, 5.50]
    for si in range(11):
        rlo, rhi = R_pts[si], R_pts[si + 1]
        # nodes + dom == 2*(neg + ov + sym + dom) - 32*640; neg=20480, ov=0, sym=0, dom=0 => nodes=20480
        open(os.path.join(logdir, f"slab_{si}.log"), "w").write(
            "SOUNDNESS AUDIT PASS (synthetic)\n"
            f"COVERED_R_HEX=[{rlo.hex()}, {rhi.hex()}] (dec=[{rlo:.9f}, {rhi:.9f}])\n"
            f"SLAB [{rlo:.6f}, {rhi:.6f}] (640/640 roots, shard 0/1, 4 threads): wall=1.000s (est_full=1.00s) | "
            f"nodes=20480 (20480/s) maxD=5 | neg=20480 ov=0 sym=0 skip=0 dom=0 uncert=0 tree_ok=1 -> PASS\n"
            f"PROVENANCE: header=cert_102b_f4_record_bulk_eps01.h hdr_sha256={blk_hdr_sha} src_sha256={blk_cpp_sha} bin_sha256={blk_bin_sha}\n"
        )
    tau_hi = 1.0 / 5.50
    while tau_hi * 5.50 < 1.0:
        import math
        tau_hi = math.nextafter(tau_hi, math.inf)
    open(os.path.join(logdir, "slab_11.log"), "w").write(
        "SOUNDNESS AUDIT PASS (synthetic)\n"
        f"COVERED_TAU_HEX=[0x0p+0, {tau_hi.hex()}] (strictly covers r in [{(5.50).hex()}, inf], dec=[5.500000000, inf])\n"
        f"TAIL_TAU [0.000000, {tau_hi:.6f}] (640/640 roots, shard 0/1, 4 threads): wall=1.000s (est_full=1.00s) | "
        f"nodes=20480 (20480/s) maxD=5 | neg=20480 ov=0 sym=0 skip=0 dom=0 uncert=0 tree_ok=1 -> PASS\n"
        f"PROVENANCE: header=cert_102b_f4_record_bulk_eps01.h hdr_sha256={blk_hdr_sha} src_sha256={blk_cpp_sha} bin_sha256={blk_bin_sha}\n"
    )


def main():
    base = os.path.dirname(os.path.abspath(__file__))
    py = sys.executable
    exact_py = os.path.join(base, "verify_exact_102b_f4.py")
    log_py = os.path.join(base, "verify_full_cert_logs_102b.py")
    fma_py = os.path.join(base, "audit_fma.py")
    json_p = os.path.join(base, "cert_102b_f4_record_d0.json")
    fold_p = os.path.join(base, "oh_f4_fold_exact.json")
    col_h = os.path.join(base, "cert_102b_f4_record_d0.h")
    blk_h = os.path.join(base, "cert_102b_f4_record_bulk_eps01.h")
    col_bin = os.path.join(base, "certify_102b_f4_collar")
    blk_bin = os.path.join(base, "certify_102b_f4_bulk")
    col_cpp = os.path.join(base, "certify_102b_collar.cpp")
    blk_cpp = os.path.join(base, "certify_102b_bulk.cpp")
    col_harness = os.path.join(base, "test_soundness_collar.cpp")
    blk_harness = os.path.join(base, "test_soundness_bulk.cpp")
    cxx = os.environ.get("CXX", "c++")

    print("=" * 78)
    print("RUNNING ADVERSARIAL NEGATIVE-CONTROL & MUTATION TEST SUITE (49 CONTROLS)")
    print("=" * 78)

    # 0) Verify audit_fma.py internal self-test (40 FMA ops + fmax/fmaxnm)
    r_fma = run_cmd([py, "-I", "-S", "-B", fma_py, "--test"])
    check(r_fma.returncode == 0 and "Controls OK" in r_fma.stdout, f"audit_fma --test failed: {r_fma.stdout} {r_fma.stderr}")
    print("  [PASS]   NC00: audit_fma.py --test (40 FMA ops rejected, fmax/fmaxnm accepted)")

    with tempfile.TemporaryDirectory(prefix="tao102b_nc_") as td:
        # ---- Part 1: Exact-Q Verifier & Header Grammar Bypasses (NC01 - NC08) ----
        # NC01: Fable's macro forgery appended to header
        h_forged = os.path.join(td, "forged_macro.h")
        open(h_forged, "w").write(open(blk_h).read() + "\n#define N_STEIN_GROUPS 0\n")
        expect_fail("NC01: Appended #define macro forgery in header",
                    [py, "-I", exact_py, json_p, fold_p, col_h, h_forged, "1/100"])

        # NC02: Fable's T_OH_HI -> 0.41 tamper
        h_toh = os.path.join(td, "bad_toh.h")
        open(h_toh, "w").write(re.sub(r"T_OH_HI = [^;]+;", "T_OH_HI = 4.10000000000000000e-01;", open(blk_h).read()))
        expect_fail("NC02: T_OH_HI tampered to 0.41",
                    [py, "-I", exact_py, json_p, fold_p, col_h, h_toh, "1/100"])

        # NC03: Fable's SQRT2_M1_IV -> {0.40, 0.40} tamper
        h_s2 = os.path.join(td, "bad_s2.h")
        open(h_s2, "w").write(re.sub(r"SQRT2_M1_IV = \{[^}]+\};", "SQRT2_M1_IV = {4.0e-01, 4.0e-01};", open(blk_h).read()))
        expect_fail("NC03: SQRT2_M1_IV tampered to {0.40, 0.40}",
                    [py, "-I", exact_py, json_p, fold_p, col_h, h_s2, "1/100"])

        # NC04: Fable's eff_ceil_9 -> "0.900000000" spoof
        j_c9 = os.path.join(td, "bad_c9.json")
        c = json.load(open(json_p)); c["eff_ceil_9"] = "0.900000000"; json.dump(c, open(j_c9, "w"))
        expect_fail("NC04: JSON eff_ceil_9 spoofed to 0.900000000",
                    [py, "-I", exact_py, j_c9, fold_p, col_h, blk_h, "1/100"])

        # NC05: Fable's V_Q -> "1/3" tamper
        j_vq = os.path.join(td, "bad_vq.json")
        c = json.load(open(json_p)); c["V_Q"] = "1/3"; json.dump(c, open(j_vq, "w"))
        expect_fail("NC05: JSON V_Q tampered to 1/3",
                    [py, "-I", exact_py, j_vq, fold_p, col_h, blk_h, "1/100"])

        # NC06: Block comment smuggling in header
        h_bc = os.path.join(td, "bad_bc.h")
        open(h_bc, "w").write(open(blk_h).read() + "\n/* smuggled */\n")
        expect_fail("NC06: Block comment smuggling in header",
                    [py, "-I", exact_py, json_p, fold_p, col_h, h_bc, "1/100"])

        # NC07: pi32_lo_Q raised above pi^{3/2}
        j_pi = os.path.join(td, "bad_pi.json")
        c = json.load(open(json_p)); c["pi32_lo_Q"] = "5568327996831709/1000000000000000"; json.dump(c, open(j_pi, "w"))
        expect_fail("NC07: pi32_lo_Q raised above exact Machin pi_lo^3",
                    [py, "-I", exact_py, j_pi, fold_p, col_h, blk_h, "1/100"])

        # NC08: Fold entry perturbed
        f_bad = os.path.join(td, "bad_fold.json")
        fd = json.load(open(fold_p)); fd["fold_Q"]["0,0,0"]["0"] = "17"; json.dump(fd, open(f_bad, "w"))
        expect_fail("NC08: F4->E3 fold table entry tampered",
                    [py, "-I", exact_py, json_p, f_bad, col_h, blk_h, "1/100"])

        # ---- Part 2: Log Auditor Bypasses (NC09 - NC15) ----
        fake_col_sha = "a" * 64
        fake_blk_sha = "b" * 64
        base_logs = os.path.join(td, "logs_valid")
        make_valid_synthetic_logdir(base, base_logs, fake_col_sha, fake_blk_sha)
        # First confirm synthetic baseline PASSES (positive control!)
        r_ok = run_cmd([py, "-I", log_py, base, base_logs, "cert_102b_f4_record_bulk_eps01.h", "--skip-live-coverage"])
        check(r_ok.returncode == 0, f"Synthetic baseline log audit failed unexpectedly:\n{r_ok.stdout}\n{r_ok.stderr}")
        print("  [PASS]   Baseline synthetic logdir accepted by verify_full_cert_logs_102b.py")

        def test_log_attack(label, mutator):
            ld = os.path.join(td, f"logs_{label.split(':')[0]}")
            shutil.copytree(base_logs, ld)
            mutator(ld)
            expect_fail(label, [py, "-I", log_py, base, ld, "cert_102b_f4_record_bulk_eps01.h", "--skip-live-coverage"])

        # NC09: Fable's L9 trailing FAIL line
        test_log_attack("NC09: Trailing FAIL line after PASS in slab_2.log",
                        lambda ld: open(os.path.join(ld, "slab_2.log"), "a").write("SLAB ... -> FAIL\n"))

        # NC10: Duplicate summary line in collar_FV.log
        def dup_col(ld):
            p = os.path.join(ld, "collar_FV.log")
            t = open(p).read()
            line = [ln for ln in t.splitlines() if ln.startswith("COLLAR_FV")][0]
            open(p, "a").write(line + "\n")
        test_log_attack("NC10: Duplicate COLLAR summary line in collar_FV.log", dup_col)

        # NC11: Fable's L10b ValueError + stale FMA token
        test_log_attack("NC11: ValueError + stale FMA token in FMA_BULK.log",
                        lambda ld: open(os.path.join(ld, "FMA_BULK.log"), "a").write("ValueError: boom\n"))

        # NC12: Mismatched bin_sha256 in slab_0.log
        def bad_bin_sha(ld):
            p = os.path.join(ld, "slab_0.log")
            mutate_log(p, fake_blk_sha, "c" * 64)
        test_log_attack("NC12: Mismatched bin_sha256 vs FMA_BULK.log", bad_bin_sha)

        # NC13: Mismatched hdr_sha256 in collar_FV.log
        def bad_hdr_sha(ld):
            p = os.path.join(ld, "collar_FV.log")
            h = sha256_file(col_h)
            mutate_log(p, "hdr_sha256=" + h, "hdr_sha256=" + "d" * 64)
        test_log_attack("NC13: Mismatched hdr_sha256 in collar_FV.log", bad_hdr_sha)

        # NC14: 1-ULP radial gap between slab_0 and slab_1
        def ulp_gap(ld):
            import math
            p = os.path.join(ld, "slab_1.log")
            r_old = (1.35).hex()
            r_new = math.nextafter(1.35, math.inf).hex()
            mutate_log(p, r_old, r_new, 1)
        test_log_attack("NC14: 1-ULP radial hex gap between slab_0 & slab_1", ulp_gap)

        # NC15: Off-by-one tree identity in slab_0.log
        def bad_tree(ld):
            p = os.path.join(ld, "slab_0.log")
            mutate_log(p, "nodes=20480", "nodes=20481")
        test_log_attack("NC15: Off-by-one binary-tree node count in slab_0", bad_tree)

        # ---- Part 3: Strict CLI Parsing Controls (NC16 - NC19) ----
        if not os.path.exists(col_bin):
            col_bin = os.path.join(td, "certify_102b_f4_collar_tmp")
            rc = run_cmd([cxx, "-O2", "-std=c++17", "-frounding-math", "-ffp-contract=off", "-pthread",
                          f"-I{base}", '-DCERT_HEADER="cert_102b_f4_record_d0.h"', col_cpp, "-o", col_bin, "-lm"])
            check(rc.returncode == 0, f"Failed to build temp collar binary: {rc.stderr}")
        if not os.path.exists(blk_bin):
            blk_bin = os.path.join(td, "certify_102b_f4_bulk_tmp")
            rc = run_cmd([cxx, "-O2", "-std=c++17", "-frounding-math", "-ffp-contract=off", "-pthread",
                          f"-I{base}", '-DCERT_HEADER="cert_102b_f4_record_bulk_eps01.h"', blk_cpp, "-o", blk_bin, "-lm"])
            check(rc.returncode == 0, f"Failed to build temp bulk binary: {rc.stderr}")

        expect_fail("NC16: Bulk CLI --threads 0 rejected", [blk_bin, "1.165", "1.35", "--threads", "0"])
        expect_fail("NC17: Bulk CLI --threads -1 rejected", [blk_bin, "1.165", "1.35", "--threads", "-1"])
        expect_fail("NC18: Bulk CLI invalid float 1.165x rejected", [blk_bin, "1.165x", "1.35", "--threads", "2"])
        expect_fail("NC19: Collar CLI --threads 0 rejected", [col_bin, "FV", "--threads", "0"])

        # Helper to replace `tgt` ONLY inside the function starting at `anchor`
        def mutate_in_fn(src, anchor, tgt, rep, label):
            idx_a = src.find(anchor)
            check(idx_a >= 0, f"Anchor not found for {label}: {anchor!r}")
            idx_t = src.find(tgt, idx_a)
            check(idx_t >= 0, f"Target not found after anchor for {label}: {tgt!r}")
            return src[:idx_t] + rep + src[idx_t + len(tgt):]

        col_src = open(col_cpp).read()
        blk_src = open(blk_cpp).read()

        # ---- Part 4: Compiled C++ Startup-Audit Mutations (NC20a - NC20e) ----
        startup_mutations = [
            ("NC20a (M1): Drop inv_sqrt2 Lagrange remainder",
             "static TM3_2D inv_sqrt2(",
             "r.rlo=add_dn(r.rlo,rem4.lo); r.rhi=add_up(r.rhi,rem4.hi); return r;",
             "return r;"),
            ("NC20b (M2): Zero hi_ord in mul5",
             "static inline TM3_5D mul5(",
             "double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));",
             "double hi_ord=0.0;"),
            ("NC20c (M3): Drop radial 4th-order remainder in collar",
             "static TM3_6D eval_102b_poly_collar(",
             "P.rlo = add_dn(P.rlo, rem_rad.lo);\n    P.rhi = add_up(P.rhi, rem_rad.hi);",
             "// dropped rem_rad"),
            ("NC20d (M5): Ignore cubic terms in TM3_6D::upper_bound",
             "inline double upper_bound() const {",
             "for (int c=0;c<56;++c) u = add_up(u, std::fabs(c3[c]));",
             "// dropped cubic terms"),
            ("NC20e (M8): Shrink collar root grid r_u_hi by 10%",
             "double r_u_hi = sqrt_up(2.0);",
             "double r_u_hi = sqrt_up(2.0);",
             "double r_u_hi = 0.9 * sqrt_up(2.0);"),
        ]

        # ---- Part 5: ALL 9 Collar Sibling Mutations via test_soundness_collar.cpp (NC21a - NC21i) ----
        hi_ord_std = "double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));"
        rem_std = "double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));"
        collar_harness_mutations = [
            ("NC21a: Collar mul_2d_3d hi_ord=0",
             "static inline TM3_5D mul_2d_3d(", hi_ord_std, "double hi_ord=0.0;"),
            ("NC21b: Collar mul_3d_5d hi_ord=0",
             "static inline TM3_5D mul_3d_5d(", hi_ord_std, "double hi_ord=0.0;"),
            ("NC21c: Collar acc_mul_5d_6d hi_ord=0",
             "static inline void acc_mul_5d_6d(", hi_ord_std, "double hi_ord=0.0;"),
            ("NC21d: Collar mul5 cross-remainder dropped",
             "static inline TM3_5D mul5(", rem_std, "double rem=add_up(hi_ord,re);"),
            ("NC21e: Collar mul3 cross-remainder dropped",
             "static inline TM3_3D mul3(", rem_std, "double rem=add_up(hi_ord,re);"),
            ("NC21f: Collar fold_coeff error dropped",
             "static inline void fold_coeff(", "rerr = add_up(rerr, e);", "// dropped rerr"),
            ("NC21g: Collar partial radial remainder (E_HAS[0] r4)",
             "if (E_HAS[0]) {", "rem_rad = iv_add(rem_rad, r4);", "// dropped E0 r4"),
            ("NC21h: Collar EE pruner loosened by +0.3",
             "if (best_a >= 0) {", "if (std::isfinite(r_hi) && r_hi < r_chart_iv.lo) return true;",
             "if (std::isfinite(r_hi) && r_hi < r_chart_iv.lo + 0.3) return true;"),
            ("NC21i: Collar face pruner loosened by +0.002",
             "static bool other_facet_strictly_dominates(", "if (std::isfinite(r_hi) && r_hi < r_chart_iv.lo) return true;",
             "if (std::isfinite(r_hi) && r_hi < r_chart_iv.lo + 0.002) return true;"),
        ]

        # ---- Part 6: ALL 16 Bulk Sibling Mutations via test_soundness_bulk.cpp (NC22a - NC22p) ----
        hi_ord_ang = "double hi_ord=add_up(add_up(mul_up(a1,g3),mul_up(a3,g1)),add_up(mul_up(a2,g2),add_up(mul_up(a2,g3),add_up(mul_up(a3,g2),mul_up(a3,g3)))));"
        rem_ang = "double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),gt),add_up(mul_up(at,g.rmag()),mul_up(a.rmag(),g.rmag()))));"
        bulk_harness_mutations = [
            ("NC22a: Bulk mul_2d_3d hi_ord=0",
             [("static inline TM3_5D mul_2d_3d(", hi_ord_std, "double hi_ord=0.0;")]),
            ("NC22b: Bulk mul_2d_5d hi_ord=0",
             [("static inline TM3_5D mul_2d_5d(", hi_ord_std, "double hi_ord=0.0;")]),
            ("NC22c: Bulk mul_3d_5d hi_ord=0",
             [("static inline TM3_5D mul_3d_5d(", hi_ord_std, "double hi_ord=0.0;")]),
            ("NC22d: Bulk add_ang5_rad1 hi_ord=0",
             [("inline void add_ang5_rad1(", hi_ord_ang, "double hi_ord=0.0;")]),
            ("NC22e: Bulk add_ang5_rad1 cross-remainder dropped",
             [("inline void add_ang5_rad1(", rem_ang, "double rem=add_up(hi_ord,re);")]),
            ("NC22f: Bulk RadCtx::eval_poly_raw rem4 dropped",
             [("inline TM3_1D eval_poly_raw(", "rem4 = iv_mul(d4, h4);", "rem4 = Iv(0.0);")]),
            ("NC22g: Bulk RadCtx::eval_poly_slab rem4 dropped",
             [("inline TM3_1D eval_poly_slab(", "rem4 = iv_mul(d4, h4);", "rem4 = Iv(0.0);")]),
            ("NC22h (M3): Bulk BOTH raw & slab rem4 dropped",
             [("inline TM3_1D eval_poly_raw(", "rem4 = iv_mul(d4, h4);", "rem4 = Iv(0.0);"),
              ("inline TM3_1D eval_poly_slab(", "rem4 = iv_mul(d4, h4);", "rem4 = Iv(0.0);")]),
            ("NC22i: Bulk tm1_inv rem2 dropped",
             [("static TM1 tm1_inv(", "r.rlo=add_dn(sub_dn(rr.lo,re),rem2.lo); r.rhi=add_up(add_up(rr.hi,re),rem2.hi);",
               "r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re);")]),
            ("NC22j: Bulk tm1_inv_sqrt rem2 dropped",
             [("static TM1 tm1_inv_sqrt(", "r.rlo=add_dn(sub_dn(rr.lo,re),rem2.lo); r.rhi=add_up(add_up(rr.hi,re),rem2.hi);",
               "r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re);")]),
            ("NC22k: Bulk overlap lim loosened by +0.05",
             [("static bool box_wholly_inside_overlap(", "double lim = add_dn(1.0, OCT_EPS_CERT_LO);",
               "double lim = add_dn(1.05, OCT_EPS_CERT_LO);")]),
            ("NC22l: Bulk overlap lim loosened by +0.003",
             [("static bool box_wholly_inside_overlap(", "double lim = add_dn(1.0, OCT_EPS_CERT_LO);",
               "double lim = add_dn(1.003, OCT_EPS_CERT_LO);")]),
            ("NC22m: Bulk S-lemma fast-pass loosened (+0.001)",
             [("static bool certify_contact_slemma(", "if (add_up(add_up(g0, g_rem), gb1) < 0.0) continue;",
               "if (add_up(add_up(g0, g_rem), gb1) < 0.001) continue;")]),
            ("NC22n: Bulk domain prune shrunk in |t_i|",
             [("static inline bool box_outside_fundamental_domain(",
               "if (B.lo[d] > SQRT2_M1_IV.hi || B.hi[d] < -SQRT2_M1_IV.hi) return true;",
               "if (B.lo[d] > SQRT2_M1_IV.hi - 0.001 || B.hi[d] < -(SQRT2_M1_IV.hi - 0.001)) return true;")]),
            ("NC22o: Bulk domain prune shrunk in sum |t_i|",
             [("static inline bool box_outside_fundamental_domain(",
               "if (l1_lo > 1.0) return true;", "if (l1_lo > 0.995) return true;")]),
            ("NC22p: Bulk fold_coeff error dropped",
             [("static inline void fold_coeff(", "rerr = add_up(rerr, e);", "// dropped rerr")]),
        ]

        # Build & run all 30 compiled mutation controls in parallel (max 4 workers)
        def run_startup_mut(args):
            idx_m, (label, anchor, tgt, rep) = args
            mut_src = mutate_in_fn(col_src, anchor, tgt, rep, label)
            mut_cpp = os.path.join(td, f"mut_start_{idx_m}.cpp")
            mut_bin = os.path.join(td, f"mut_start_{idx_m}")
            open(mut_cpp, "w").write(mut_src)
            rc = run_cmd([cxx, "-O2", "-std=c++17", "-frounding-math", "-ffp-contract=off", "-pthread",
                          f"-I{base}", '-DCERT_HEADER="cert_102b_f4_record_d0.h"', mut_cpp, "-o", mut_bin, "-lm"])
            check(rc.returncode == 0, f"Failed to compile mutation {label}: {rc.stderr}")
            rm = run_cmd([mut_bin, "FV", "--tau-lo", "0.0", "--tau-hi", "0.010001", "--bench", "1", "--threads", "1"])
            check(rm.returncode == 2, f"[{label}] MUST fail startup audit with exit=2, got exit={rm.returncode}! stdout={rm.stdout[-200:]!r} stderr={rm.stderr[-200:]!r}")
            return (label, "exit=2, startup audit")

        def run_harness_mut(args):
            kind, idx_m, label, edits = args
            sub = os.path.join(td, f"mut_{kind}_{idx_m}")
            os.makedirs(sub, exist_ok=True)
            if kind == "collar":
                ms = col_src
                for anchor, tgt, rep in edits:
                    ms = mutate_in_fn(ms, anchor, tgt, rep, label)
                open(os.path.join(sub, "certify_102b_collar.cpp"), "w").write(ms)
                harness_dst = os.path.join(sub, "test_soundness_collar.cpp")
                shutil.copy2(col_harness, harness_dst)
                hdr_flag = '-DCERT_HEADER="cert_102b_f4_record_d0.h"'
            else:
                ms = blk_src
                for anchor, tgt, rep in edits:
                    ms = mutate_in_fn(ms, anchor, tgt, rep, label)
                open(os.path.join(sub, "certify_102b_bulk.cpp"), "w").write(ms)
                harness_dst = os.path.join(sub, "test_soundness_bulk.cpp")
                shutil.copy2(blk_harness, harness_dst)
                hdr_flag = '-DCERT_HEADER="cert_102b_f4_record_bulk_eps01.h"'
            mut_bin = os.path.join(sub, "harness_mut")
            rc = run_cmd([cxx, "-O2", "-std=c++17", "-frounding-math", "-ffp-contract=off", "-pthread",
                          f"-I{sub}", f"-I{base}", hdr_flag, harness_dst, "-o", mut_bin, "-lm"])
            check(rc.returncode == 0, f"Failed to compile harness mutation {label}: {rc.stderr}")
            rm = run_cmd([mut_bin])
            check(rm.returncode == 2, f"[{label}] MUST fail {kind} soundness harness with exit=2, got exit={rm.returncode}! stdout={rm.stdout[-200:]!r} stderr={rm.stderr[-200:]!r}")
            return (label, f"exit=2, {kind} harness")

        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
            futs_start = [ex.submit(run_startup_mut, (i, m)) for i, m in enumerate(startup_mutations)]
            futs_col = [ex.submit(run_harness_mut, ("collar", i, lbl, [(a, t, r)]))
                        for i, (lbl, a, t, r) in enumerate(collar_harness_mutations)]
            futs_blk = [ex.submit(run_harness_mut, ("bulk", i, lbl, edits))
                        for i, (lbl, edits) in enumerate(bulk_harness_mutations)]
            for f in futs_start + futs_col + futs_blk:
                lbl, note = f.result()
                print(f"  [CAUGHT] {lbl:52s} ({note})")

    print("=" * 78)
    print("ALL 49 ADVERSARIAL NEGATIVE CONTROLS & C++ MUTATION GUARDS PASSED!")
    print("=" * 78)


if __name__ == "__main__":
    main()
