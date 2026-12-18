# Adapted from Chucheng Xiang, dodecahedron-packing-bounds v1.0.0,
# proof_s28_s5/verify_shards_dod_s28_s5.py
# https://github.com/xccElephant/dodecahedron-packing-bounds/tree/8ee13e80c7379ed272e8237c00f8a4f1a500e9bd
# Copyright (c) 2026 Chucheng Xiang. MIT license, see LICENSE.
# Modifications copyright (c) 2026 Anders Houlberg (Ainders Math Lab, Copenhagen, Denmark).
"""
Standalone Zero-Dependency Exact Rational IEEE-754 Hex Slab-Coverage & Provenance Verifier
(Python stdlib ONLY: fractions, hashlib, json, math, os, re, sys)
for the 12-Slab Zero-FMA FE_UPWARD Exact-Q Slab-Recentered Tao 102b (O_h) Proof.

Usage:
  python3 -I verify_shards_102b.py cert_102b_record.json logs_rc1 cert_102b_record.h certify_102b_tm3.cpp
"""
import fractions
import hashlib
import json
import math
import os
import re
import sys

if not __debug__:
    raise SystemExit("Verification requires normal Python mode. Omit -O and -OO.")

F = fractions.Fraction

PLANNED_EDGES = [
    F(x) for x in "1.159 1.35 1.55 1.75 1.95 2.15 2.40 2.70 3.05 3.50 4.20 5.50".split()
]
N_SLABS = 12
TOTAL_ROOTS = 640
PRE_SPLIT_FACTOR = 32  # unconditional depth-5 pre-split => 20,480 tasks per slab


def check(cond, msg):
    if not cond:
        raise SystemExit(f"VERIFY FAIL: {msg}")


def sha256_file(path):
    with open(path, "rb") as fp:
        return hashlib.sha256(fp.read()).hexdigest()


def hex_to_frac(h):
    m = re.fullmatch(r"0x([01])(?:\.([0-9a-f]{1,13}))?p([+-][0-9]{1,4})", h)
    check(m is not None, f"Invalid nonnegative binary64 hex literal: {h}")
    a, b, p = m.groups()
    b = b or ""
    p = int(p)
    check(-1022 <= p <= 1023 and (a == "1" or p == -1022 or (p == 0 and not b)),
          f"Invalid binary64 exponent: {h}")
    return int(a + b, 16) * (F(2) ** (p - 4 * len(b)))


def main():
    check(len(sys.argv) >= 5,
          "Usage: python3 -I verify_shards_102b.py <cert.json> <log_dir> <cert.h> <certify.cpp>")
    cert_json, log_dir, hdr_path, src_path = sys.argv[1:5]

    J = json.load(open(cert_json))
    eps_Q = F(J["eps_cert"])
    live_json_sha = sha256_file(cert_json)
    live_hdr_sha = sha256_file(hdr_path)
    live_src_sha = sha256_file(src_path)

    prov_path = os.path.join(log_dir, "RUN_PROVENANCE.json")
    check(os.path.isfile(prov_path), f"Missing {prov_path}")
    prov = json.load(open(prov_path))
    check(prov.get("json_sha256") == live_json_sha, "RUN_PROVENANCE json_sha256 mismatch")
    check(prov.get("header_sha256") == live_hdr_sha, "RUN_PROVENANCE header_sha256 mismatch")
    check(prov.get("source_sha256") == live_src_sha, "RUN_PROVENANCE source_sha256 mismatch")
    check(type(prov.get("fma_count")) is int and prov["fma_count"] == 0, f"Nonzero/invalid FMA count in RUN_PROVENANCE: {prov.get('fma_count')!r}")
    check(int(prov.get("fma_audit_parsed_insns", 0)) > 5000, "Suspiciously small FMA instruction audit count")
    check(prov.get("n_slabs") == N_SLABS, f"Expected {N_SLABS} slabs in RUN_PROVENANCE")

    slabs = []
    for k in range(N_SLABS):
        p = os.path.join(log_dir, f"slab_{k}.log")
        check(os.path.isfile(p), f"Missing slab log {p}")
        lines = [ln.rstrip("\r\n") for ln in open(p).read().splitlines() if ln.strip()]
        check(len(lines) == 4, f"Expected strictly 4 non-empty lines in {p}, got {len(lines)}")
        check(
            lines[0] == "SOUNDNESS AUDIT PASS (1000 finite + 1000 TAIL_TAU = 2000 randomized 6D points across C_{O_h} x V_O verified inside [lb, ub]!)",
            f"Audit line mismatch in {p}: {lines[0]}",
        )
        expected_mode = "SLAB" if k < N_SLABS - 1 else "TAIL_TAU"
        if k < N_SLABS - 1:
            m_hex = re.fullmatch(r"COVERED_R_HEX=\[([^,]+),\s*([^\]]+)\]\s+\([^\r\n]+\)", lines[1])
            check(m_hex is not None, f"Malformed COVERED_R_HEX line in {p}")
            r_lo_Q = hex_to_frac(m_hex.group(1))
            r_hi_Q = hex_to_frac(m_hex.group(2))
            check(0 < r_lo_Q < r_hi_Q, f"Bad radial order in {p}")
            hex_str = f"[{m_hex.group(1)}, {m_hex.group(2)}]"
        else:
            m_hex = re.fullmatch(r"COVERED_TAU_HEX=\[([^,]+),\s*([^\]]+)\]\s+\([^\r\n]+\)", lines[1])
            check(m_hex is not None, f"Malformed COVERED_TAU_HEX line in {p}")
            t_lo_Q = hex_to_frac(m_hex.group(1))
            t_hi_Q = hex_to_frac(m_hex.group(2))
            check(t_lo_Q == 0 and t_hi_Q > 0, f"Tail must start at tau=0 in {p}")
            r_lo_Q = F(1) / t_hi_Q
            r_hi_Q = None
            hex_str = f"[{m_hex.group(1)}, {m_hex.group(2)}]"

        m_res = re.fullmatch(
            expected_mode
            + r"\s+\[[0-9., ]+\]\s+\((\d+)/(\d+) roots, shard 0/1, ([1-9]\d*) threads\):\s+"
            + r"wall=([0-9.]+)s \(est_full=[0-9.]+s\) \| nodes=(\d+) \([0-9.]+/s\) maxD=(\d+) \| "
            + r"neg=(\d+) ov=(\d+) sym=(\d+) skip=(\d+) dom=(\d+) uncert=(\d+) -> (PASS|FAIL|PARTIAL|CAPPED)",
            lines[2],
        )
        check(m_res is not None, f"Malformed result line in {p}: {lines[2]}")
        r_run, r_tot, n_thr = int(m_res.group(1)), int(m_res.group(2)), int(m_res.group(3))
        wall, nodes, maxd = float(m_res.group(4)), int(m_res.group(5)), int(m_res.group(6))
        neg, ov, sym, skip, dom, uncert, status = (
            int(m_res.group(7)), int(m_res.group(8)), int(m_res.group(9)),
            int(m_res.group(10)), int(m_res.group(11)), int(m_res.group(12)), m_res.group(13),
        )
        check(r_run == TOTAL_ROOTS and r_tot == TOTAL_ROOTS, f"Incomplete roots in {p}: {r_run}/{r_tot}")
        check(uncert == 0 and status == "PASS", f"Slab {k} FAILED: uncert={uncert}, status={status}")
        check(5 <= maxd < 72, f"Invalid maxD={maxd} in {p}")
        n_work = PRE_SPLIT_FACTOR * r_run
        leaves = neg + ov + sym + dom
        check(nodes >= 1000, f"Trivial/zero node count in {p}: {nodes}")
        check(0 <= skip <= leaves - n_work, f"Invalid skip={skip} in {p}")
        check(nodes + dom == 2 * leaves - n_work,
              f"Full binary tree identity failed in {p}: {nodes}+{dom} != 2*{leaves}-{n_work}")
        check(k < N_SLABS - 1 or (ov == 0 and skip == 0), f"Unexpected overlap/skip on tail in {p}")

        m_prov = re.fullmatch(
            r"PROVENANCE: header=(\S+) hdr_sha256=([0-9a-f]{64}) src_sha256=([0-9a-f]{64})",
            lines[3],
        )
        check(m_prov is not None, f"Missing or malformed PROVENANCE line in {p}")
        check(m_prov.group(2) == live_hdr_sha, f"Header SHA-256 mismatch in {p}")
        check(m_prov.group(3) == live_src_sha, f"Source SHA-256 mismatch in {p}")

        check(0 < r_lo_Q <= PLANNED_EDGES[k], f"Slab {k} starts after planned edge {PLANNED_EDGES[k]}")
        if k < N_SLABS - 1:
            check(PLANNED_EDGES[k + 1] <= r_hi_Q, f"Slab {k} ends before planned edge {PLANNED_EDGES[k+1]}")

        slabs.append({
            "k": k, "mode": expected_mode, "hex": hex_str, "r_lo": r_lo_Q, "r_hi": r_hi_Q,
            "wall": wall, "nodes": nodes, "maxD": maxd, "neg": neg, "ov": ov, "sym": sym,
            "skip": skip, "dom": dom, "threads": n_thr,
        })

    # Exact rational inner analytic overlap check: 3 * r0_lo^2 < 4 * (1 + eps_Q)^2
    r0_lo = slabs[0]["r_lo"]
    check(3 * r0_lo * r0_lo < 4 * ((1 + eps_Q) ** 2),
          f"GAP between analytic inner ball and Slab 0: 3*r0_lo^2 >= 4*(1+{eps_Q})^2")
    r_inner_approx = (2.0 / math.sqrt(3.0)) * float(1 + eps_Q)

    print("=== EXACT RATIONAL ZERO-ULP-GAP SLAB CHAIN & PROVENANCE VERIFICATION ([0, +inf)) FOR TAO 102b ===")
    print(f"  Certificate    : {os.path.basename(cert_json)} (sha256={live_json_sha[:16]}..., raw<={J['raw_ceil_9']}, eff<={J['eff_ceil_9']})")
    print(f"  Header         : {os.path.basename(hdr_path)} (sha256={live_hdr_sha[:16]}...)")
    print(f"  C++ Source     : {os.path.basename(src_path)} (sha256={live_src_sha[:16]}...)")
    print(f"  Binary         : sha256={prov['binary_sha256'][:16]}... (RECORDED in RUN_PROVENANCE.json; NOT re-verified here; FMA=0 and {prov['fma_audit_parsed_insns']} insns are self-reported, {prov['arch']})")
    print(f"  Inner Analytic : [0, {r_inner_approx:.9f})  (exact Q: 3*r0_lo^2 < 4*(1+{eps_Q})^2 PASS)")

    prev_hi = None
    tot_nodes = tot_neg = tot_ov = tot_sym = tot_skip = tot_dom = 0
    tot_wall = 0.0; max_d = 0
    for idx, s in enumerate(slabs):
        if idx > 0:
            overlap = prev_hi - s["r_lo"]
            check(overlap >= 0, f"GAP DETECTED before Slab {s['k']}: prev_hi={prev_hi}, r_lo={s['r_lo']}")
            ov_str = f"{float(overlap):+.3e}"
        else:
            ov_str = f"{r_inner_approx - float(s['r_lo']):+.3e}"
        r_hi_disp = "+inf" if s["r_hi"] is None else f"{float(s['r_hi']):.9f}"
        print(
            f"  Slab {s['k']:2d} ({s['mode']:8s}): r in [{float(s['r_lo']):.9f}, {r_hi_disp:>11s}] | "
            f"hex={s['hex']} | Q-overlap={ov_str} | nodes={s['nodes']:10d} | maxD={s['maxD']:2d} | wall={s['wall']:7.2f}s -> PASS"
        )
        prev_hi = s["r_hi"]
        tot_nodes += s["nodes"]; tot_wall += s["wall"]; max_d = max(max_d, s["maxD"])
        tot_neg += s["neg"]; tot_ov += s["ov"]; tot_sym += s["sym"]; tot_skip += s["skip"]; tot_dom += s["dom"]

    check(prev_hi is None, "Final slab must be TAIL_TAU covering to +inf")
    tot_leaves = tot_neg + tot_ov + tot_sym + tot_dom
    print(f"\n[ALL {N_SLABS}/{N_SLABS} SLABS PASS] ZERO ULP GAPS ON [0, +inf) x C_{{O_h}} x V_O (2,304x exact fundamental domain)!")
    print(f"  Startup soundness audits  : {N_SLABS}/{N_SLABS} slabs passed same fixed-seed 2,000-point sanity audit")
    print(f"  Total certified B&B nodes : {tot_nodes:,} (terminal leaves={tot_leaves:,}, maxD={max_d} < 72, uncert=0)")
    print(f"  Leaf breakdown            : neg={tot_neg:,}, ov={tot_ov:,}, sym={tot_sym:,}, dom={tot_dom:,}, internal_skip={tot_skip:,}")
    print(f"  Total wall time           : {tot_wall:.2f}s ({tot_wall/60.0:.2f} min)")


if __name__ == "__main__":
    main()
