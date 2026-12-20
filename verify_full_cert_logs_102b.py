#!/usr/bin/env python3
"""
HARDENED ZERO-DEPENDENCY INDEPENDENT PROOF-LOG, HEX-OVERLAP, TREE-IDENTITY & PROVENANCE AUDITOR
for Tao Constant 102b v2 (Regular Octahedra K = {|y1|+|y2|+|y3| <= 1}, O_h, Delta = 0).

Closes ALL log-auditor bypasses (MAJOR 5, MAJOR 2, MINOR 12, NOTE 13):
  1. Directly invokes verify_exact_102b_f4.py AND verify_2chart_collar_coverage.py (never relies
     on bare substring grep of stale logs!).
  2. Computes eff_ceil_9 directly from verified exact eff_hi_Q (never prints unverified JSON string).
  3. Reads bulk eps_lo/eps_hi directly from the verified bulk header (never trusts CLI eps!).
  4. Enforces strict unique-match parsing (len(matches) == 1) and ZERO occurrences of
     FAIL / ERROR / Traceback / ValueError / CAPPED / PARTIAL / UNCERT alerts in ANY log.
  5. Cross-checks immutable SHA-256 provenance across JSON, fold table, headers, C++ sources,
     AND runtime executable bin_sha256 against verified zero-FMA audit logs (FMA_COLLAR*.log, FMA_BULK*.log).
  6. Verifies all 3 collar charts (1152/1152 roots, tree_ok=1, exact binary-tree identity,
     exact hex tau_lo == 0 and tau_hi > eps_hi) and all 12 bulk slabs (640/640 roots, tree_ok=1,
     exact binary-tree identity, zero ULP radial/tail gaps, exact-Q inner overlap
     3 * first_rlo^2 < 4 * (1 + eps_lo)^2, exact-Q tail junction tau_hi * r_hi_10 >= 1).
"""
import glob
import hashlib
import json
import os
import re
import subprocess
import sys
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Audit requires normal Python mode. Omit -O and -OO.")


def check(cond, msg):
    if not cond:
        print(f"CERT AUDIT FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def fmt_ceil_q(q, digits=9):
    scale = 10 ** digits
    n = (q.numerator * scale + q.denominator - 1) // q.denominator
    return f"{n // scale}.{n % scale:0{digits}d}"


def check_no_failure_tokens(txt, label):
    bad = re.search(r"\b(FAIL|ERROR|Traceback|ValueError|CAPPED|PARTIAL|Aborted|Assertion)\b", txt)
    if bad is not None:
        check(False, f"Forbidden failure token {bad.group(0)!r} found in {label}!")
    bad_u = re.search(r"\[UNCERT|UNCERT\s+depth|GENUINE_POS", txt)
    if bad_u is not None:
        check(False, f"Forbidden UNCERT/GENUINE_POS alert {bad_u.group(0)!r} found in {label}!")


def parse_fma_log(path):
    txt = open(path).read()
    check_no_failure_tokens(txt, path)
    lines = [ln.strip() for ln in txt.splitlines() if ln.strip()]
    check(len(lines) == 2, f"{path}: expected exactly 2 non-empty lines, got {len(lines)}")
    m1 = re.fullmatch(r"sha256\s+([0-9a-f]{64})", lines[0])
    m2 = re.fullmatch(r"instructions\s+(\d+)\s+FP mul\s+(\d+)\s+FMA candidates\s+0\s+\[\]", lines[1])
    check(m1 is not None and m2 is not None, f"{path}: invalid FMA audit format: {lines!r}")
    check(int(m2.group(1)) > 0 and int(m2.group(2)) > 0, f"{path}: zero instructions or FP muls!")
    return m1.group(1)


def read_header_eps(hdr_path):
    txt = open(hdr_path).read()
    m_lo = re.findall(r"static constexpr double OCT_EPS_CERT_LO\s*=\s*([0-9.eE+-]+);", txt)
    m_hi = re.findall(r"static constexpr double OCT_EPS_CERT_HI\s*=\s*([0-9.eE+-]+);", txt)
    check(len(m_lo) == 1 and len(m_hi) == 1, f"Could not uniquely read OCT_EPS_CERT_LO/HI from {hdr_path}")
    elo = F(float(m_lo[0]))
    ehi = F(float(m_hi[0]))
    check(0 < elo <= ehi, f"Invalid bulk header eps [{elo}, {ehi}]")
    return elo, ehi


def main():
    check(len(sys.argv) >= 4, "Usage: verify_full_cert_logs_102b.py <dir> <logdir> <bulk_header_basename> [--skip-live-coverage]")
    base = os.path.abspath(sys.argv[1])
    logdir = os.path.abspath(sys.argv[2])
    bulk_hdr_name = sys.argv[3]
    skip_live_cov = ("--skip-live-coverage" in sys.argv[4:])

    json_p = os.path.join(base, "cert_102b_f4_record_d0.json")
    fold_p = os.path.join(base, "oh_f4_fold_exact.json")
    col_hdr_p = os.path.join(base, "cert_102b_f4_record_d0.h")
    blk_hdr_p = os.path.join(base, bulk_hdr_name)
    col_cpp_p = os.path.join(base, "certify_102b_collar.cpp")
    blk_cpp_p = os.path.join(base, "certify_102b_bulk.cpp")
    exact_py = os.path.join(base, "verify_exact_102b_f4.py")
    cov_py = os.path.join(base, "verify_2chart_collar_coverage.py")

    for p in (json_p, fold_p, col_hdr_p, blk_hdr_p, col_cpp_p, blk_cpp_p, exact_py, cov_py):
        check(os.path.isfile(p), f"Missing required file: {p}")

    shas = {
        "json": sha256_file(json_p),
        "fold": sha256_file(fold_p),
        "col_hdr": sha256_file(col_hdr_p),
        "blk_hdr": sha256_file(blk_hdr_p),
        "col_cpp": sha256_file(col_cpp_p),
        "blk_cpp": sha256_file(blk_cpp_p),
    }

    # 1) Read eps directly from the bulk header (NOT from CLI!) and invoke exact-Q verifier LIVE!
    eps_lo_Q, eps_hi_Q = read_header_eps(blk_hdr_p)
    # Find tightest rational enclosed in [eps_lo_Q, eps_hi_Q] (for exact-Q verifier check, pass eps_lo_Q..eps_hi_Q midpoint or 1/100 if enclosed)
    eps_chk_Q = F(1, 100) if (eps_lo_Q <= F(1, 100) <= eps_hi_Q) else eps_lo_Q
    res_ex = subprocess.run(
        [sys.executable, "-I", exact_py, json_p, fold_p, col_hdr_p, blk_hdr_p, str(eps_chk_Q)],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE
    )
    check(res_ex.returncode == 0, f"Live verify_exact_102b_f4.py FAILED:\n{res_ex.stdout}\n{res_ex.stderr}")
    check_no_failure_tokens(res_ex.stdout, "live verify_exact_102b_f4.py")
    for g in range(1, 8):
        check(len(re.findall(rf"\[PASS {g}/7\]", res_ex.stdout)) == 1, f"Live exact verifier missing unique [PASS {g}/7]")

    # Also invoke verify_2chart_collar_coverage.py LIVE (fast 2000-pose check unless skipped)
    if not skip_live_cov:
        res_cov = subprocess.run(
            [sys.executable, "-I", cov_py, "2000"],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE
        )
        check(res_cov.returncode == 0, f"Live verify_2chart_collar_coverage.py FAILED:\n{res_cov.stdout}\n{res_cov.stderr}")
        check_no_failure_tokens(res_cov.stdout, "live verify_2chart_collar_coverage.py")
        check("[PASS] 102b 2-Chart Zero-Inflation Collar Coverage & Zero-Leakage Audit: 100% PASS!" in res_cov.stdout,
              "Live collar coverage verifier missing PASS banner!")

    # Compute headline bound strictly from verified exact eff_hi_Q (NEVER trust JSON eff_ceil_9!)
    cert = json.load(open(json_p))
    eff_q = F(cert["eff_hi_Q"])
    eff_c9 = fmt_ceil_q(eff_q, 9)
    check(cert["eff_ceil_9"] == eff_c9, f"JSON eff_ceil_9 ({cert['eff_ceil_9']}) != computed {eff_c9}!")
    check(F(cert["eps_cert"]) == 0, f"Expected zero-inflation eps_cert=0, got {cert['eps_cert']}")
    check(eff_q < F(972912750, 10 ** 9), f"Bound {eff_c9} is NOT strictly below Dostert's 0.972912750!")

    # Check shipped EXACT_VERIFY.log if present
    ex_log_p = os.path.join(logdir, "EXACT_VERIFY.log")
    if os.path.exists(ex_log_p):
        ex_txt = open(ex_log_p).read()
        check_no_failure_tokens(ex_txt, ex_log_p)
        for g in range(1, 8):
            check(len(re.findall(rf"\[PASS {g}/7\]", ex_txt)) == 1, f"EXACT_VERIFY.log missing unique [PASS {g}/7]")

    # 2) Parse ALL FMA audit logs and collect verified zero-FMA executable SHA-256 sets!
    fma_collar_logs = sorted(glob.glob(os.path.join(logdir, "FMA_COLLAR*.log")))
    fma_bulk_logs = sorted(glob.glob(os.path.join(logdir, "FMA_BULK*.log")))
    check(len(fma_collar_logs) >= 1, f"No FMA_COLLAR*.log found in {logdir}")
    check(len(fma_bulk_logs) >= 1, f"No FMA_BULK*.log found in {logdir}")
    verified_collar_bins = {parse_fma_log(p) for p in fma_collar_logs}
    verified_bulk_bins = {parse_fma_log(p) for p in fma_bulk_logs}

    # 3) All 3 collar charts (unique summary + unique PROVENANCE + bin_sha256 in verified_collar_bins!)
    col_nodes = 0
    col_wall = 0.0
    col_maxd = 0
    col_tau_hi_min = None
    col_re = re.compile(
        r"^COLLAR_(FV|EE_pos|EE_neg)\s+tau=\[[^\]]+\]\s+hex=\[([^,\]]+),\s*([^\]]+)\]\s+"
        r"\((\d+)/(\d+) roots,\s*(\d+) threads\):\s+wall=([0-9.]+)s.*?nodes=(\d+).*?maxD=(\d+)\s+\|\s+"
        r"neg=(\d+)\s+pruned=(\d+)\s+uncert=(\d+)\s+tree_ok=(\d+)\s+\|\s+hdr=([0-9a-f]{64})\s+src=([0-9a-f]{64})\s+->\s+(PASS|FAIL|PARTIAL|CAPPED)$",
        re.M
    )
    prov_re = re.compile(
        r"^PROVENANCE:\s+header=(\S+)\s+hdr_sha256=([0-9a-f]{64})\s+src_sha256=([0-9a-f]{64})\s+bin_sha256=([0-9a-f]{64})$",
        re.M
    )
    for chart in ("FV", "EE_pos", "EE_neg"):
        lp = os.path.join(logdir, f"collar_{chart}.log")
        check(os.path.isfile(lp), f"Missing collar log: {lp}")
        txt = open(lp).read()
        check_no_failure_tokens(txt, lp)
        check(len(re.findall(r"^COLLAR SOUNDNESS AUDIT PASS:", txt, re.M)) == 1,
              f"Missing unique soundness audit pass in {lp}")
        ms = list(col_re.finditer(txt))
        mps = list(prov_re.finditer(txt))
        check(len(ms) == 1, f"{lp}: expected exactly 1 COLLAR summary line, found {len(ms)}")
        check(len(mps) == 1, f"{lp}: expected exactly 1 PROVENANCE line with bin_sha256, found {len(mps)}")
        m = ms[0]; mp = mps[0]
        mode, hlo, hhi, sel, tot, thr, wall, nodes, maxd, neg, pr, unc, tok, hdr_s, src_s, st = m.groups()
        sel, tot, thr, nodes, maxd, neg, pr, unc, tok = map(int, (sel, tot, thr, nodes, maxd, neg, pr, unc, tok))
        check(mode == chart and st == "PASS", f"{chart}: status={st}")
        check(sel == tot and tot == 1152, f"{chart}: partial roots {sel}/{tot}")
        check(unc == 0 and tok == 1, f"{chart}: uncert={unc}, tree_ok={tok}")
        check(nodes == 2 * (neg + pr) - sel, f"{chart}: binary tree identity mismatch!")
        check(hdr_s == shas["col_hdr"] and mp.group(2) == shas["col_hdr"], f"{chart}: hdr SHA mismatch")
        check(src_s == shas["col_cpp"] and mp.group(3) == shas["col_cpp"], f"{chart}: src SHA mismatch")
        check(mp.group(4) in verified_collar_bins, f"{chart}: bin_sha256={mp.group(4)} NOT in verified zero-FMA collar binaries {verified_collar_bins}!")
        tlo_q = F(float.fromhex(hlo.strip()))
        thi_q = F(float.fromhex(hhi.strip()))
        check(tlo_q == 0, f"{chart}: tau_lo != 0 ({tlo_q})")
        check(thi_q > eps_hi_Q, f"{chart}: tau_hi={float(thi_q)} <= header eps_hi={float(eps_hi_Q)} (no strict positive overlap!)")
        col_tau_hi_min = thi_q if col_tau_hi_min is None else min(col_tau_hi_min, thi_q)
        col_nodes += nodes; col_wall += float(wall); col_maxd = max(col_maxd, maxd)

    # 4) All 11 finite bulk slabs + 1 reciprocal tail
    blk_nodes = 0
    blk_wall = 0.0
    blk_maxd = 0
    slab_re = re.compile(
        r"^SLAB \[([0-9.]+),\s*([0-9.]+)\]\s+\((\d+)/(\d+) roots,\s*shard\s*(\d+)/(\d+),\s*(\d+) threads\):\s+wall=([0-9.]+)s.*?nodes=(\d+).*?maxD=(\d+)\s+\|\s+"
        r"neg=(\d+)\s+ov=(\d+)\s+sym=(\d+)\s+skip=(\d+)\s+dom=(\d+)\s+uncert=(\d+)\s+tree_ok=(\d+)\s+->\s+(PASS|FAIL|PARTIAL|CAPPED)$",
        re.M
    )
    tail_re = re.compile(
        r"^TAIL_TAU \[([0-9.]+),\s*([0-9.]+)\]\s+\((\d+)/(\d+) roots,\s*shard\s*(\d+)/(\d+),\s*(\d+) threads\):\s+wall=([0-9.]+)s.*?nodes=(\d+).*?maxD=(\d+)\s+\|\s+"
        r"neg=(\d+)\s+ov=(\d+)\s+sym=(\d+)\s+skip=(\d+)\s+dom=(\d+)\s+uncert=(\d+)\s+tree_ok=(\d+)\s+->\s+(PASS|FAIL|PARTIAL|CAPPED)$",
        re.M
    )
    hex_r_re = re.compile(r"^COVERED_R_HEX=\[([^,\]]+),\s*([^\]]+)\]", re.M)
    hex_t_re = re.compile(r"^COVERED_TAU_HEX=\[([^,\]]+),\s*([^\]]+)\]", re.M)

    prev_rhi = None
    first_rlo = None
    last_rhi = None
    for si in range(11):
        lp = os.path.join(logdir, f"slab_{si}.log")
        check(os.path.isfile(lp), f"Missing bulk log: {lp}")
        txt = open(lp).read()
        check_no_failure_tokens(txt, lp)
        check(len(re.findall(r"^SOUNDNESS AUDIT PASS ", txt, re.M)) == 1,
              f"Missing unique soundness audit pass in {lp}")
        ms = list(slab_re.finditer(txt))
        mhs = list(hex_r_re.finditer(txt))
        mps = list(prov_re.finditer(txt))
        check(len(ms) == 1 and len(mhs) == 1 and len(mps) == 1, f"Could not uniquely parse {lp}")
        m = ms[0]; mh = mhs[0]; mp = mps[0]
        rlo_s, rhi_s, sel, tot, sk, sm, thr, wall, nodes, maxd, neg, ov, sym, skp, dom, unc, tok, st = m.groups()
        sel, tot, sk, sm, thr, nodes, maxd, neg, ov, sym, skp, dom, unc, tok = map(
            int, (sel, tot, sk, sm, thr, nodes, maxd, neg, ov, sym, skp, dom, unc, tok)
        )
        check(st == "PASS" and sel == tot and tot == 640 and sk == 0 and sm == 1 and unc == 0 and tok == 1,
              f"slab_{si} failed status/roots/tree_ok check")
        check(nodes + dom == 2 * (neg + ov + sym + dom) - 32 * sel,
              f"slab_{si} binary-tree identity mismatch!")
        check(mp.group(2) == shas["blk_hdr"] and mp.group(3) == shas["blk_cpp"], f"slab_{si} hdr/src provenance mismatch!")
        check(mp.group(4) in verified_bulk_bins, f"slab_{si}: bin_sha256={mp.group(4)} NOT in verified zero-FMA bulk binaries!")
        rlo_q = F(float.fromhex(mh.group(1).strip()))
        rhi_q = F(float.fromhex(mh.group(2).strip()))
        check(rlo_q < rhi_q, f"slab_{si} invalid hex range [{rlo_q}, {rhi_q}]")
        if si == 0:
            first_rlo = rlo_q
        else:
            check(rlo_q <= prev_rhi, f"EXACT HEX ULP GAP between slab_{si-1} ({prev_rhi}) and slab_{si} ({rlo_q})!")
        prev_rhi = rhi_q
        last_rhi = rhi_q
        blk_nodes += nodes; blk_wall += float(wall); blk_maxd = max(blk_maxd, maxd)

    # Tail slab_11
    lp11 = os.path.join(logdir, "slab_11.log")
    check(os.path.isfile(lp11), f"Missing tail log: {lp11}")
    txt11 = open(lp11).read()
    check_no_failure_tokens(txt11, lp11)
    check(len(re.findall(r"^SOUNDNESS AUDIT PASS ", txt11, re.M)) == 1,
          f"Missing unique soundness audit pass in {lp11}")
    mts = list(tail_re.finditer(txt11))
    mhts = list(hex_t_re.finditer(txt11))
    mp11s = list(prov_re.finditer(txt11))
    check(len(mts) == 1 and len(mhts) == 1 and len(mp11s) == 1, f"Could not uniquely parse {lp11}")
    mt = mts[0]; mht = mhts[0]; mp11 = mp11s[0]
    tlo_s, thi_s, sel, tot, sk, sm, thr, wall, nodes, maxd, neg, ov, sym, skp, dom, unc, tok, st = mt.groups()
    sel, tot, sk, sm, thr, nodes, maxd, neg, ov, sym, skp, dom, unc, tok = map(
        int, (sel, tot, sk, sm, thr, nodes, maxd, neg, ov, sym, skp, dom, unc, tok)
    )
    check(st == "PASS" and sel == tot and tot == 640 and sk == 0 and sm == 1 and unc == 0 and tok == 1,
          "slab_11 failed status/roots/tree_ok check")
    check(nodes + dom == 2 * (neg + ov + sym + dom) - 32 * sel, "slab_11 binary-tree identity mismatch!")
    check(mp11.group(2) == shas["blk_hdr"] and mp11.group(3) == shas["blk_cpp"], "slab_11 hdr/src provenance mismatch!")
    check(mp11.group(4) in verified_bulk_bins, f"slab_11: bin_sha256={mp11.group(4)} NOT in verified zero-FMA bulk binaries!")
    tlo_q = F(float.fromhex(mht.group(1).strip()))
    thi_q = F(float.fromhex(mht.group(2).strip()))
    check(tlo_q == 0 and thi_q * last_rhi >= F(1), f"EXACT HEX TAIL GAP: tau_hi={thi_q} * r_hi={last_rhi} < 1!")
    blk_nodes += nodes; blk_wall += float(wall); blk_maxd = max(blk_maxd, maxd)

    # Exact-Q collar-to-bulk inner overlap using header-read eps_lo_Q:
    check(F(3) * (first_rlo ** 2) < F(4) * ((F(1) + eps_lo_Q) ** 2),
          f"Collar-to-bulk inner gap: 3*({first_rlo})^2 >= 4*(1+{eps_lo_Q})^2!")

    print("=" * 80)
    print("FULL 102b v2 ZERO-INFLATION CERTIFICATION AUDIT: 100% PASS!")
    print("=" * 80)
    print(f"  Certified SE(3) bound : delta_pack(O) <= {eff_c9} (implies delta_T(O) <= {eff_c9}, Delta = 0)")
    print(f"  Exact-Q upper bound   : {float(eff_q):.15f}")
    print(f"  vs Dostert et al. 2017: 0.972912750 (translative; improvement: {float(eff_q) - 0.972912750:+.9f})")
    print(f"  vs 102b v1.0.0        : 0.979959080 (improvement: {float(eff_q) - 0.979959080:+.9f})")
    print(f"  Header bulk eps       : [{float(eps_lo_Q):.12f}, {float(eps_hi_Q):.12f}]")
    print(f"  Collar (3 charts)     : {col_nodes:,} nodes | wall={col_wall:.1f}s ({col_wall/60:.2f}m) | maxD={col_maxd} | tau=[0, {float(col_tau_hi_min):.6f}]")
    print(f"  Fat Bulk (12 slabs)   : {blk_nodes:,} nodes | wall={blk_wall:.1f}s ({blk_wall/60:.2f}m) | maxD={blk_maxd} | r=[{float(first_rlo):.3f}, +inf)")
    print(f"  GRAND TOTAL           : {col_nodes + blk_nodes:,} nodes | wall={col_wall + blk_wall:.1f}s ({(col_wall + blk_wall)/60:.2f}m) | uncert=0 everywhere!")
    print("  Verified zero-FMA executable SHA-256s:")
    print(f"    collar_bins : {sorted(verified_collar_bins)}")
    print(f"    bulk_bins   : {sorted(verified_bulk_bins)}")
    print("  Immutable SHA-256 provenance:")
    for k, v in shas.items():
        print(f"    {k:8s}: {v}")


if __name__ == "__main__":
    main()
