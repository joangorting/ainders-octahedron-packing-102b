#!/usr/bin/env python3
"""
Self-Contained Exact-Q Slab-Midpoint Re-Centered Certificate Header Generator
for Tao 102b v2 (Regular Octahedra, O_h).

Uses ONLY Python stdlib exact rational arithmetic (fractions.Fraction) for all
polynomial re-centering, algebraic constant enclosure (sqrt(2) - 1), and
outward rounding verification.

Produces canonical, grammar-strict headers matching verify_exact_102b_f4.py.
"""
import argparse
import fractions
import json
import math
import os
import sys

if not __debug__:
    raise SystemExit("FATAL: Run without -O / -OO (optimization flags disabled for safety)")


def check(cond, msg):
    if not cond:
        raise SystemExit(f"GEN_RECENTERED_ERROR: {msg}")


F = fractions.Fraction
E_TAGS = ["RAD", "AI4", "AI6", "AI4sq", "P44", "P46", "P66", "P4_4sq", "P6_4sq", "P4sq_4sq"]


def outward_iv(q: F):
    if q == 0:
        return 0.0, 0.0
    x = float(q)
    lo = x
    hi = x
    while F(lo) > q:
        lo = math.nextafter(lo, -math.inf)
    while F(hi) < q:
        hi = math.nextafter(hi, math.inf)
    check(F(lo) <= q <= F(hi), f"Outward rounding failed for {q}")
    return lo, hi


def outward_sqrt2_minus_1():
    x = math.sqrt(2.0) - 1.0
    lo = x
    hi = x
    while (F(lo) + 1) ** 2 > 2:
        lo = math.nextafter(lo, -math.inf)
    while (F(hi) + 1) ** 2 < 2:
        hi = math.nextafter(hi, math.inf)
    check(lo > 0 and (F(lo) + 1) ** 2 <= 2 <= (F(hi) + 1) ** 2, "sqrt(2)-1 outward enclosure failed")
    return lo, hi


def fmt_iv(lo, hi):
    if lo == 0.0 and hi == 0.0:
        return "{0.0, 0.0}"
    return f"{{{lo:.17e}, {hi:.17e}}}"


def recenter_poly_even_Q(c_list, sa_sq_Q, r0_Q, max_kt):
    M = 2 * max_kt
    a = [F(0)] * (M + 1)
    p_sa = F(1)
    for k in range(max_kt + 1):
        if c_list[k] != 0:
            a[2 * k] = c_list[k] * p_sa
        p_sa *= sa_sq_Q
    r0_pow = [F(1)] * (M + 1)
    for m in range(1, M + 1):
        r0_pow[m] = r0_pow[m - 1] * r0_Q
    b = [F(0)] * (M + 1)
    for j in range(M + 1):
        acc = F(0)
        for m in range(j, M + 1):
            if a[m] != 0:
                acc += a[m] * math.comb(m, j) * r0_pow[m - j]
        b[j] = acc
    for delta in (F(1, 7), F(-3, 11)):
        r = r0_Q + delta
        lhs = sum(a[m] * (r ** m) for m in range(M + 1))
        rhs = sum(b[j] * (delta ** j) for j in range(M + 1))
        check(lhs == rhs, f"Exact recentering identity failed at delta={delta}!")
    return b


def generate_header_text(cert_json_path, slab_bounds, eps_override=None, source_label=None):
    with open(cert_json_path) as fp:
        J = json.load(fp)
    sa_Q = F(J["sa"])
    sa_sq_Q = sa_Q * sa_Q
    eps_Q = F(eps_override) if eps_override is not None else F(J["eps_cert"])
    max_kt = int(J["max_kt"])
    max_m = 2 * max_kt

    e_polys = []
    e_has = []
    for etag in E_TAGS:
        arr = [F(x) for x in J["e_polys_Q"][etag]]
        check(len(arr) == max_kt + 1, f"Unexpected E-poly length {len(arr)} != {max_kt + 1}")
        e_polys.append(arr)
        e_has.append(1 if any(q != 0 for q in arr) else 0)

    s_groups = []
    max_p_seen = 6
    for key, kd in sorted(J["s_groups_Q"].items(), key=lambda kv: tuple(int(z) for z in kv[0].split(","))):
        a_, b_, d_ = (int(z) for z in key.split(","))
        max_p_seen = max(max_p_seen, a_, b_, d_)
        arr = [F(0)] * (max_kt + 1)
        for ks, val in kd.items():
            arr[int(ks)] = F(val)
        nz = [k for k, v in enumerate(arr) if v != 0]
        if not nz:
            continue
        s_groups.append((a_, b_, d_, 1 if a_ != b_ else 0, min(nz), max(nz), arr))

    max_ang_p = max(6, max_p_seen)
    eps_lo, eps_hi = outward_iv(eps_Q)
    sa_lo, sa_hi = outward_iv(sa_Q)
    check(sa_lo == sa_hi, "sa must be an exact dyadic double!")
    sa_sq_lo, sa_sq_hi = outward_iv(sa_sq_Q)
    check(sa_sq_lo == sa_sq_hi, "sa_sq must be an exact dyadic double!")
    s2m1_lo, s2m1_hi = outward_sqrt2_minus_1()

    slabs_info = []
    for (r_lo_f, r_hi_f) in slab_bounds:
        mid = 0.5 * (r_lo_f + r_hi_f)
        r0_num = round(mid * 256.0)
        r0_Q = F(r0_num, 256)
        r0_d = float(r0_Q)
        check(F(r0_d) == r0_Q, "r0 must be exact dyadic double")
        slabs_info.append((r_lo_f, r_hi_f, r0_Q, r0_d))

    src_name = source_label if source_label is not None else os.path.basename(cert_json_path)
    lines = []
    lines.append("// AUTO-GENERATED EXACT-Q OUTWARD-ROUNDED + SLAB-MIDPOINT RE-CENTERED 102b (O_h) HEADER")
    lines.append(f"// Source: {src_name}")
    lines.append(f"// sa={sa_Q}, eps={eps_Q}, MAX_KT={max_kt}, OCT_MAX_ANG_P={max_ang_p}, N_STEIN_GROUPS={len(s_groups)}, N_SLABS={len(slabs_info)}")
    lines.append("#pragma once")
    lines.append("struct CertIv { double lo, hi; };")
    lines.append(f"#define OCT_MAX_ANG_P {max_ang_p}")
    lines.append(f"static constexpr double OCT_EPS_CERT_LO = {eps_lo:.17e};")
    lines.append(f"static constexpr double OCT_EPS_CERT_HI = {eps_hi:.17e};")
    lines.append(f"static constexpr double OCT_SA = {sa_lo:.17e};")
    lines.append(f"static constexpr double OCT_SA_SQ = {sa_sq_lo:.17e};")
    lines.append(f"static constexpr CertIv SQRT2_M1_IV = {fmt_iv(s2m1_lo, s2m1_hi)};")
    lines.append(f"static constexpr double T_OH_HI = {s2m1_hi:.17e};")
    lines.append(f"static constexpr int MAX_KT = {max_kt};")
    lines.append(f"static constexpr int MAX_M = {max_m};")
    lines.append(f"static constexpr int N_E_GROUPS = {len(E_TAGS)};")
    lines.append(f"static constexpr int E_HAS[N_E_GROUPS] = {{{', '.join(str(x) for x in e_has)}}};")
    lines.append("static constexpr CertIv E_POLYS[N_E_GROUPS][MAX_KT + 1] = {")
    for etag, epoly in zip(E_TAGS, e_polys):
        ivs = [fmt_iv(*outward_iv(q)) for q in epoly]
        lines.append(f"  {{{', '.join(ivs)}}}, // {etag}")
    lines.append("};")
    lines.append("")
    lines.append("struct SteinGroup { int p, q, d, is_pair, min_kt, max_kt; CertIv c[MAX_KT + 1]; };")
    lines.append(f"static constexpr int N_STEIN_GROUPS = {len(s_groups)};")
    lines.append("static constexpr SteinGroup STEIN_GROUPS[N_STEIN_GROUPS] = {")
    for (a_, b_, d_, is_pair, mn, mx, arr) in s_groups:
        ivs = [fmt_iv(*outward_iv(q)) for q in arr]
        lines.append(f"  {{{a_}, {b_}, {d_}, {is_pair}, {mn}, {mx}, {{{', '.join(ivs)}}}}},")
    lines.append("};")
    lines.append("")
    lines.append(f"static constexpr int N_RECENTER_SLABS = {len(slabs_info)};")
    lines.append("struct SlabRecenterTable {")
    lines.append("  double r_lo, r_hi, r0;")
    lines.append("  CertIv e_poly[N_E_GROUPS][MAX_M + 1];")
    lines.append("  CertIv s_poly[N_STEIN_GROUPS][MAX_M + 1];")
    lines.append("};")
    lines.append("static constexpr SlabRecenterTable RECENTER_SLABS[N_RECENTER_SLABS] = {")
    n_recenter_ivs = 0
    for (r_lo_f, r_hi_f, r0_Q, r0_d) in slabs_info:
        lines.append(f"  {{ {r_lo_f:.17e}, {r_hi_f:.17e}, {r0_d:.17e}, {{")
        for epoly in e_polys:
            if all(q == 0 for q in epoly):
                b_ivs = ["{0.0, 0.0}"] * (max_m + 1)
            else:
                b_q = recenter_poly_even_Q(epoly, sa_sq_Q, r0_Q, max_kt)
                b_ivs = [fmt_iv(*outward_iv(q)) for q in b_q]
                n_recenter_ivs += len(b_q)
            lines.append(f"    {{{', '.join(b_ivs)}}},")
        lines.append("  }, {")
        for (_, _, _, _, _, _, arr) in s_groups:
            b_q = recenter_poly_even_Q(arr, sa_sq_Q, r0_Q, max_kt)
            b_ivs = [fmt_iv(*outward_iv(q)) for q in b_q]
            n_recenter_ivs += len(b_q)
            lines.append(f"    {{{', '.join(b_ivs)}}},")
        lines.append("  }},")
    lines.append("};")
    return "\n".join(lines) + "\n", (max_kt, max_ang_p, sum(e_has), len(s_groups), len(slabs_info), n_recenter_ivs)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert_in")
    ap.add_argument("hdr_out")
    ap.add_argument("--eps-override", default=None, help="Optional rational override for OCT_EPS_CERT (e.g. 1/100 for bulk)")
    ap.add_argument("--slabs", default="1.159:1.35,1.35:1.55,1.55:1.75,1.75:1.95,1.95:2.15,2.15:2.40,2.40:2.70,2.70:3.05,3.05:3.50,3.50:4.20,4.20:5.50")
    args = ap.parse_args()
    slab_bounds = [tuple(float(x) for x in s.split(":")) for s in args.slabs.split(",")]
    txt, meta = generate_header_text(args.cert_in, slab_bounds, eps_override=args.eps_override)
    with open(args.hdr_out, "w") as fp:
        fp.write(txt)
    max_kt, max_ang_p, e_nz, n_sg, n_slabs, n_rec = meta
    print(f"[GEN PASS] Wrote {args.hdr_out}: MAX_KT={max_kt}, ANG_P={max_ang_p}, E_NZ={e_nz}/10, N_SG={n_sg}, N_SLABS={n_slabs}, {n_rec} exact-Q recentered intervals verified!", flush=True)


if __name__ == "__main__":
    main()
