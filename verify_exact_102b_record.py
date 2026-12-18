# Adapted from Chucheng Xiang, dodecahedron-packing-bounds v1.0.0,
# proof_s28_s5/verify_exact_dod_s28_s5.py
# https://github.com/xccElephant/dodecahedron-packing-bounds/tree/8ee13e80c7379ed272e8237c00f8a4f1a500e9bd
# Copyright (c) 2026 Chucheng Xiang. MIT license, see LICENSE.
# Modifications copyright (c) 2026 Anders Houlberg (Ainders Math Lab, Copenhagen, Denmark).
"""
Standalone Zero-Dependency Exact Rational Verifier
(Python stdlib ONLY: fractions, json, math, os, re, sys)
for Multi-Spin O_h Regular Octahedron (Tao 102b) Certificates + Exact-Q Slab-Recentered Headers.
"""
import fractions
import json
import math
import os
import re
import sys
if not __debug__:
    raise SystemExit("Verification requires normal Python mode. Omit -O and -OO.")

def check(cond, msg):
    if not cond:
        raise SystemExit(f"VERIFY FAIL: {msg}")

F = fractions.Fraction
E_TAGS = ["RAD", "AI4", "AI6", "AI4sq", "P44", "P46", "P66", "P4_4sq", "P6_4sq", "P4sq_4sq"]

def double_fact(n):
    r = 1
    while n > 1:
        r *= n
        n -= 2
    return r

def add_d(d, k, v):
    if v == 0: return
    nv = d.get(k, F(0)) + v
    if nv == 0: d.pop(k, None)
    else: d[k] = nv

def exact_rational_ldlt(M):
    n = len(M)
    L = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [F(0)] * n
    for j in range(n):
        s = M[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0: return False, D
        D[j] = s
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    for i in range(n):
        for j in range(n):
            check(sum(L[i][k] * D[k] * L[j][k] for k in range(n)) == M[i][j], 'sum(L[i][k] * D[k] * L[j][k] for k in range(n)) == M[i][j]')
    return True, D

def poly1d_F(m):
    return {m - 2 * k: F(math.comb(m, 2 * k) * double_fact(2 * k - 1), 2 ** k) for k in range(m // 2 + 1)}

def poly1d_deriv(P, d):
    cur = dict(P)
    for _ in range(d):
        cur = {p - 1: v * F(p) for p, v in cur.items() if p > 0}
    return cur

def stein_reduce(init_st):
    st = dict(init_st)
    while True:
        nxt = {}
        ch = False
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            if atu > 0:
                ch = True
                if atu >= 2: add_d(nxt, (ks + 1, p, q, d, atu - 2, bt2, mm, nn), F(atu - 1, 2) * v)
                if bt2 >= 1: add_d(nxt, (ks, p, q, d, atu, bt2 - 1, mm, nn), F(bt2) * v)
                if mm >= 1: add_d(nxt, (ks, p + 1, q, d, atu - 1, bt2, mm - 1, nn), F(mm, 2) * v)
                if nn >= 1: add_d(nxt, (ks, p, q + 1, d, atu - 1, bt2, mm, nn - 1), F(-nn, 2) * v)
            elif bt2 > 0:
                ch = True
                add_d(nxt, (ks, p, q, d, 0, bt2 - 1, mm, nn), F(3 + 2 * (bt2 - 1) + mm + nn, 2) * v)
                if mm >= 1: add_d(nxt, (ks, p + 1, q, d, 0, bt2 - 1, mm - 1, nn), F(-mm, 2) * v)
                if nn >= 1: add_d(nxt, (ks, p, q + 1, d, 0, bt2 - 1, mm, nn - 1), F(-nn, 2) * v)
            else:
                add_d(nxt, (ks, p, q, d, 0, 0, mm, nn), v)
        st = nxt
        if not ch: break
    out = {}
    for (ks, p0, q0, d0, _, _, mm, nn), v in st.items():
        Fm = poly1d_F(mm); Fn = poly1d_F(nn)
        for dd in range(min(mm, nn) + 1):
            fac = F(1, (2 ** dd) * math.factorial(dd))
            for pm, vpm in poly1d_deriv(Fm, dd).items():
                for qn, vqn in poly1d_deriv(Fn, dd).items():
                    add_d(out, (ks, p0 + pm, q0 + qn, d0 + dd), v * fac * vpm * vqn)
    return out

def mul_r2_factors(st, a_pow, b_pow):
    for _ in range(a_pow):
        nxt = {}
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            add_d(nxt, (ks + 1, p, q, d, atu, bt2, mm, nn), v)
            add_d(nxt, (ks, p, q, d, atu + 1, bt2, mm, nn), F(2) * v)
            add_d(nxt, (ks, p, q, d, atu, bt2 + 1, mm, nn), v)
        st = nxt
    for _ in range(b_pow):
        nxt = {}
        for (ks, p, q, d, atu, bt2, mm, nn), v in st.items():
            add_d(nxt, (ks + 1, p, q, d, atu, bt2, mm, nn), v)
            add_d(nxt, (ks, p, q, d, atu + 1, bt2, mm, nn), F(-2) * v)
            add_d(nxt, (ks, p, q, d, atu, bt2 + 1, mm, nn), v)
        st = nxt
    return st

def monic_legendre_coeffs(ell):
    res = []
    for t in range(ell // 2 + 1):
        denom = (2 ** t) * math.factorial(t)
        for j in range(1, t + 1):
            denom *= (2 * ell - 2 * j + 1)
        res.append((ell - 2 * t, F((-1)**t * math.factorial(ell), math.factorial(ell - 2 * t) * denom)))
    return res

def contract_oh_s0(a1, m1, a2, m2):
    red = stein_reduce(mul_r2_factors({(0, 0, 0, 0, 0, 0, m1, m2): F(1)}, a1, a2))
    fac = (F(1, 3) if m1 == 0 else F(1)) * (F(1, 3) if m2 == 0 else F(1))
    return {k: v * fac for k, v in red.items()}

def contract_oh_s1(sp1, sp2):
    t1, a1, m1 = sp1; t2, a2, m2 = sp2
    if t1 == "g" and t2 == "g": st = {(0, 0, 0, 1, 0, 0, m1, m2): F(1)}
    elif t1 == "eg1" and t2 == "eg1": st = {(0, 0, 0, 0, 0, 1, m1, m2): F(1), (1, 0, 0, 0, 0, 0, m1, m2): F(-1)}
    elif t1 == "eg1" and t2 == "g": st = {(0, 0, 0, 0, 0, 0, m1, m2 + 1): F(1), (0, 0, 1, 0, 0, 0, m1, m2): F(-2)}
    else: st = {(0, 0, 0, 0, 0, 0, m1 + 1, m2): F(1), (0, 1, 0, 0, 0, 0, m1, m2): F(-2)}
    return stein_reduce(mul_r2_factors(st, a1, a2))

def contract_oh_spin(ell, sp1, sp2):
    a1, k1 = sp1; a2, k2 = sp2
    check(k1 % 2 == ell % 2 and k2 % 2 == ell % 2, 'k1 % 2 == ell % 2 and k2 % 2 == ell % 2')
    st = {}
    for d0, alpha_t in monic_legendre_coeffs(ell):
        add_d(st, (0, 0, 0, d0, 0, 0, k1, k2), alpha_t)
    return stein_reduce(mul_r2_factors(st, a1, a2))

def eval_gram_oh(Tdict):
    acc = F(0)
    for (ks, p, q, d), c in Tdict.items():
        if ks == 0 and p == 0 and q == 0:
            check(d % 2 == 0, 'd % 2 == 0')
            acc += c * (F(9) if d == 0 else F(3))
    return acc

def eval_v0_oh(a, m):
    acc = F(0)
    for i in range(a + 1):
        for j in range(a + 1 - i):
            k = a - i - j
            mc = math.factorial(a) // (math.factorial(i) * math.factorial(j) * math.factorial(k))
            acc += F(mc * double_fact(2 * i + m - 1) * double_fact(2 * j - 1) * double_fact(2 * k - 1))
    return acc * (F(1) if m == 0 else F(3))

def fold_oh_entry(Tdict):
    out = {}
    def expand_single(p):
        if p == 0: return [("1", 0, F(3))]
        elif p == 2: return [("1", 1, F(1))]
        elif p == 4: return [("I4", 0, F(1))]
        elif p == 6: return [("I6", 0, F(1))]
        elif p == 8:
            return [("I6", 1, F(4, 3)), ("I4sq", 0, F(1, 2)), ("I4", 2, F(-1)), ("1", 4, F(1, 6))]
        raise ValueError(f"Unsupported p={p}")
    def add_single(p, ks, c):
        for tp, es, cc in expand_single(p):
            v = c * cc
            if tp == "1": add_d(out, ("RAD", ks + es), v)
            elif tp == "I4": add_d(out, ("AI4", ks + es + 2), F(1, 2) * v)
            elif tp == "I6": add_d(out, ("AI6", ks + es + 3), F(1, 2) * v)
            elif tp == "I4sq": add_d(out, ("AI4sq", ks + es + 4), F(1, 2) * v)
    deg_map = {"1": 0, "I4": 2, "I6": 3, "I4sq": 4}
    for (ks, p, q, d), c in Tdict.items():
        if c == 0: continue
        check((p + d) % 2 == 0 and (q + d) % 2 == 0, f"O_h sign-parity violation: {(ks, p, q, d)}")
        if d == 0:
            for tu, esu, cu in expand_single(p):
                for tv, esv, cv in expand_single(q):
                    v = c * cu * cv
                    kt_tot = ks + esu + esv + deg_map[tu] + deg_map[tv]
                    pair = tuple(sorted([tu, tv]))
                    if pair == ("1", "1"): add_d(out, ("RAD", kt_tot), v)
                    elif pair == ("1", "I4"): add_d(out, ("AI4", kt_tot), F(1, 2) * v)
                    elif pair == ("1", "I6"): add_d(out, ("AI6", kt_tot), F(1, 2) * v)
                    elif pair == ("1", "I4sq"): add_d(out, ("AI4sq", kt_tot), F(1, 2) * v)
                    elif pair == ("I4", "I4"): add_d(out, ("P44", kt_tot), v)
                    elif pair == ("I4", "I6"): add_d(out, ("P46", kt_tot), F(1, 2) * v)
                    elif pair == ("I6", "I6"): add_d(out, ("P66", kt_tot), v)
                    elif pair == ("I4", "I4sq"): add_d(out, ("P4_4sq", kt_tot), F(1, 2) * v)
                    elif pair == ("I4sq", "I6"): add_d(out, ("P6_4sq", kt_tot), F(1, 2) * v)
                    elif pair == ("I4sq", "I4sq"): add_d(out, ("P4sq_4sq", kt_tot), v)
        elif d == 1 and (p == 1 or q == 1):
            if p == 1 and q == 1: add_d(out, ("RAD", ks + 1), F(-1) * c)
            elif p == 1: add_single(q + 1, ks, F(-1) * c)
            else: add_single(p + 1, ks, F(-1) * c)
        elif d == 2 and (p == 0 or q == 0):
            if p == 0 and q == 0: add_d(out, ("RAD", ks), F(3) * c)
            elif p == 0: add_single(q, ks, c)
            else: add_single(p, ks, c)
        else:
            a, b = min(p, q), max(p, q)
            add_d(out, (("S", a, b, d), ks + (p + q) // 2), c if a == b else F(1, 2) * c)
    return out

def recenter_poly_even_Q(c_list, sa_sq_Q, r0_Q, max_kt):
    M = 2 * max_kt
    a = [F(0)] * (M + 1)
    p_sa = F(1)
    for k in range(max_kt + 1):
        if c_list[k] != 0: a[2 * k] = c_list[k] * p_sa
        p_sa *= sa_sq_Q
    r0_pow = [F(1)] * (M + 1)
    for m in range(1, M + 1): r0_pow[m] = r0_pow[m - 1] * r0_Q
    return [sum(a[m] * math.comb(m, j) * r0_pow[m - j] for m in range(j, M + 1) if a[m] != 0) for j in range(M + 1)]

def fmt_ceil_q(q, digits=9):
    scale = 10 ** digits
    n, d = q.numerator * scale, q.denominator
    c = (n + d - 1) // d if n >= 0 else -((-n) // d)
    whole, frac = divmod(c, scale)
    return f"{whole}.{frac:0{digits}d}"

def main():
    json_path = sys.argv[1]
    hdr_path = sys.argv[2]
    with open(json_path) as fp: J = json.load(fp)
    DEN = int(J["DEN"])
    sa_Q = F(J["sa"]); sa_sq_Q = sa_Q * sa_Q
    eps_Q = F(J["eps_cert"])
    max_kt = int(J["max_kt"])
    blocks_spec = J["blocks_spec"]
    W_int = J["W_int"]

    # [1/5] Exact rational LDL^T on ALL blocks (zero floats!)
    W_Q = {}
    piv_summary = []
    total_pivs = 0
    for b, sp_list in blocks_spec.items():
        Wq = [[F(x, DEN) for x in row] for row in W_int[b]]
        ok, D = exact_rational_ldlt(Wq)
        check(ok, f"Exact rational LDL^T FAILED on {b}")
        W_Q[b] = Wq
        total_pivs += len(D)
        piv_summary.append(f"{b}({len(D)}/{len(D)}>0, min={float(min(D)):.2e})")
    print(f"[PASS 1/5] Exact rational LDL^T PSD ({total_pivs}/{total_pivs} pivots > 0): " + ", ".join(piv_summary))

    # [2/5] Independent Stein contraction, symmetry/parity check, exact Q volume (4/3) + bound
    f0_num_Q = F(0)
    T_total = {}
    for b, sp_list in blocks_spec.items():
        n = len(sp_list); Wq = W_Q[b]
        for i in range(n):
            for j in range(n):
                if b == "S0": T = contract_oh_s0(sp_list[i][0], sp_list[i][1], sp_list[j][0], sp_list[j][1])
                elif b == "S1": T = contract_oh_s1(tuple(sp_list[i]), tuple(sp_list[j]))
                else: T = contract_oh_spin(int(b[1:]), tuple(sp_list[i]), tuple(sp_list[j]))
                f0_num_Q += Wq[i][j] * eval_gram_oh(T)
                if Wq[i][j] != 0:
                    for key, val in T.items():
                        add_d(T_total, key, Wq[i][j] * val)

    # Explicit symmetry check BEFORE folding: T_total(ks,p,q,d) == T_total(ks,q,p,d) & parity!
    for (ks, p, q, d), v in T_total.items():
        check(T_total.get((ks, q, p, d), F(0)) == v, f"Asymmetry detected at {(ks,p,q,d)}!")
        check((p + d) % 2 == 0 and (q + d) % 2 == 0, f"Parity failure at {(ks,p,q,d)}!")
    folded_Q = fold_oh_entry(T_total)

    v0_Q = [eval_v0_oh(a, m) for a, m in blocks_spec["S0"]]
    n0 = len(v0_Q)
    lam_den_Q = sum(v0_Q[i] * W_Q["S0"][i][j] * v0_Q[j] for i in range(n0) for j in range(n0))
    check(lam_den_Q > 0 and f0_num_Q > 0, 'lam_den_Q > 0 and f0_num_Q > 0')

    V_Q = F(4, 3)
    check(F(J["V_Q"]) == V_Q, 'F(J["V_Q"]) == V_Q')
    pi_lo = F(3141592653589793, 10**15)
    pi32_lo_Q = F(J["pi32_lo_Q"])
    check(pi32_lo_Q > 0 and pi32_lo_Q * pi32_lo_Q < pi_lo * pi_lo * pi_lo, 'pi32_lo_Q > 0 and pi32_lo_Q * pi32_lo_Q < pi_lo * pi_lo * pi_lo')

    raw_hi_Q = V_Q * (sa_Q ** 3) * f0_num_Q / (lam_den_Q * pi32_lo_Q)
    eff_hi_Q = raw_hi_Q * ((1 + eps_Q) ** 3)
    check(raw_hi_Q == F(J["raw_hi_Q"]) and eff_hi_Q == F(J["eff_hi_Q"]), 'raw_hi_Q == F(J["raw_hi_Q"]) and eff_hi_Q == F(J["eff_hi_Q"])')
    check(fmt_ceil_q(raw_hi_Q, 9) == J["raw_ceil_9"] and fmt_ceil_q(eff_hi_Q, 9) == J["eff_ceil_9"], 'fmt_ceil_q(raw_hi_Q, 9) == J["raw_ceil_9"] and fmt_ceil_q(eff_hi_Q, 9) == J["eff_ceil_9"]')
    print(f"[PASS 2/5] Exact Q volume (4/3) + bound: raw <= {fmt_ceil_q(raw_hi_Q, 9)}, eff (eps={eps_Q}) <= {fmt_ceil_q(eff_hi_Q, 9)}")

    # [3/5] Independent Stein contraction matches JSON bit-for-bit
    e_polys = [[folded_Q.get((etag, kt), F(0)) for kt in range(max_kt + 1)] for etag in E_TAGS]
    for etag, qpoly in zip(E_TAGS, e_polys):
        check([str(c) for c in qpoly] == J["e_polys_Q"][etag], f"Mismatch on E-group {etag}")
    s_groups = {}
    for (tg, kt), c in folded_Q.items():
        if isinstance(tg, tuple) and tg[0] == "S":
            s_groups.setdefault(tg[1:], {})[kt] = c
    check({f"{a},{b},{d}": {str(kt): str(c) for kt, c in sorted(kd.items())} for (a, b, d), kd in sorted(s_groups.items())} == J["s_groups_Q"], '{f"{a},{b},{d}": {str(kt): str(c) for kt, c in sorted(kd.items())} for (a, b, d), kd in sorted(s_groups.items())} == J["s_groups_Q"]')
    e_nz = sum(1 for qp in e_polys if any(c != 0 for c in qp))
    print(f"[PASS 3/5] Independent exact-Q Stein contraction + u<->v symmetry + O_h parity matches JSON bit-for-bit ({e_nz}/10 non-zero E-groups + {len(s_groups)} S-groups)")

    # [4/5] Outward-rounding soundness of ALL constants, raw & exact-Q slab-recentered intervals in header
    hdr = open(hdr_path).read()
    def get_dbl(name): return float(re.search(rf"{name}\s*=\s*([^;]+);", hdr).group(1))
    def get_iv(name):
        m = re.search(rf"{name}\s*=\s*\{{([^,]+),\s*([^}}]+)\}};", hdr)
        return float(m.group(1)), float(m.group(2))
    def get_int_macro(name):
        m = re.search(rf"#define\s+{name}\s+(\d+)", hdr)
        check(m is not None, f"Missing macro {name}")
        return int(m.group(1))
    def get_int_const(name):
        m = re.search(rf"{name}\s*=\s*(\d+)\s*;", hdr)
        check(m is not None, f"Missing int constant {name}")
        return int(m.group(1))
    check(get_int_macro("OCT_MAX_ANG_P") >= 8, "OCT_MAX_ANG_P too small")
    check(get_int_const("MAX_KT") == max_kt, "MAX_KT mismatch")
    check(get_int_const("MAX_M") == 2 * max_kt, "MAX_M mismatch")
    check(get_int_const("N_E_GROUPS") == len(E_TAGS), "N_E_GROUPS mismatch")
    check(get_int_const("N_STEIN_GROUPS") == len(s_groups), "N_STEIN_GROUPS mismatch")
    check(F(get_dbl("OCT_SA")) == sa_Q and F(get_dbl("OCT_SA_SQ")) == sa_sq_Q, 'F(get_dbl("OCT_SA")) == sa_Q and F(get_dbl("OCT_SA_SQ")) == sa_sq_Q')
    check(F(get_dbl("OCT_EPS_CERT_LO")) <= eps_Q <= F(get_dbl("OCT_EPS_CERT_HI")), 'F(get_dbl("OCT_EPS_CERT_LO")) <= eps_Q <= F(get_dbl("OCT_EPS_CERT_HI"))')
    s2lo, s2hi = get_iv("SQRT2_M1_IV")
    check(s2lo > 0 and (F(s2lo) + 1) ** 2 <= 2 <= (F(s2hi) + 1) ** 2, 's2lo > 0 and (F(s2lo) + 1) ** 2 <= 2 <= (F(s2hi) + 1) ** 2')
    check(F(get_dbl("T_OH_HI")) >= F(s2hi), 'F(get_dbl("T_OH_HI")) >= F(s2hi)')

    # Check E_HAS & E_POLYS
    e_has_m = re.search(r"E_HAS\[N_E_GROUPS\]\s*=\s*\{([^}]+)\};", hdr)
    e_has_hdr = [int(x.strip()) for x in e_has_m.group(1).split(",")]
    check(len(e_has_hdr) == len(E_TAGS), 'len(e_has_hdr) == len(E_TAGS)')
    ep_block = hdr.split("E_POLYS[N_E_GROUPS][MAX_KT + 1] = {")[1].split("};")[0]
    ep_ivs = [(float(a), float(b)) for a, b in re.findall(r"\{([^,{]+),\s*([^}]+)\}", ep_block)]
    check(len(ep_ivs) == len(E_TAGS) * (max_kt + 1), 'len(ep_ivs) == len(E_TAGS) * (max_kt + 1)')
    n_raw = 0
    pos = 0
    for ei, qpoly in enumerate(e_polys):
        if any(q != 0 for q in qpoly):
            check(e_has_hdr[ei] == 1, f"E_HAS[{ei}] must be 1")
        for q in qpoly:
            lo, hi = ep_ivs[pos]; pos += 1
            check(F(lo) <= q <= F(hi), 'Raw interval containment failed'); n_raw += 1

    # Check STEIN_GROUPS
    s_sorted = sorted(s_groups.items())
    sg_block = hdr.split("STEIN_GROUPS[N_STEIN_GROUPS] = {")[1].split("};")[0]
    sg_matches = list(re.finditer(r"\{(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*\{(\{.+?\})\}\}", sg_block))
    check(len(sg_matches) == len(s_sorted), 'len(sg_matches) == len(s_sorted)')
    s_arrays = []
    for m, ((a_, b_, d_), kd) in zip(sg_matches, s_sorted):
        check((int(m.group(1)), int(m.group(2)), int(m.group(3))) == (a_, b_, d_), '(int(m.group(1)), int(m.group(2)), int(m.group(3))) == (a_, b_, d_)')
        check(int(m.group(4)) == (1 if a_ != b_ else 0), f"is_pair mismatch on {(a_, b_, d_)}")
        min_kt_h, max_kt_h = int(m.group(5)), int(m.group(6))
        nz_kts = [kt for kt, v in kd.items() if v != 0]
        check(0 <= min_kt_h <= max_kt_h <= max_kt, f"Bad min_kt/max_kt range on {(a_, b_, d_)}")
        if nz_kts:
            check(min_kt_h <= min(nz_kts) and max_kt_h >= max(nz_kts), f"min_kt/max_kt truncates nonzero coeff on {(a_, b_, d_)}")
        ivs = [(float(x), float(y)) for x, y in re.findall(r"\{([^,]+),\s*([^}]+)\}", m.group(7))]
        arr = [kd.get(kt, F(0)) for kt in range(max_kt + 1)]
        s_arrays.append(arr)
        check(len(ivs) == len(arr), "STEIN_GROUPS truncated interval array")
        for (lo, hi), q in zip(ivs, arr):
            check(F(lo) <= q <= F(hi), 'Raw interval containment failed'); n_raw += 1

    # Check ALL exact-Q slab-midpoint re-centered intervals
    rec_block = hdr.split("RECENTER_SLABS[N_RECENTER_SLABS] = {")[1].split("};")[0]
    slab_headers = list(re.finditer(r"\{\s*([0-9eE.+-]+),\s*([0-9eE.+-]+),\s*([0-9eE.+-]+),\s*\{", rec_block))
    check(get_int_const("N_RECENTER_SLABS") == len(slab_headers) and len(slab_headers) >= 1, "N_RECENTER_SLABS mismatch")
    n_rec = 0
    r_first_lo = None
    for si, sm in enumerate(slab_headers):
        s_lo_Q, s_hi_Q, s_mid_Q = F(float(sm.group(1))), F(float(sm.group(2))), F(float(sm.group(3)))
        check(0 < s_lo_Q < s_mid_Q < s_hi_Q, f"Bad recenter slab bounds on slab {si}")
        start = sm.end()
        end = slab_headers[si + 1].start() if si + 1 < len(slab_headers) else len(rec_block)
        chunk = rec_block[start:end]
        if si == 0:
            r_first_lo = F(float(sm.group(1)))
        r0_Q = F(float(sm.group(3)))
        all_ivs = [(float(x), float(y)) for x, y in re.findall(r"\{([^,{]+),\s*([^}]+)\}", chunk)]
        expected_polys = e_polys + s_arrays
        M = 2 * max_kt
        check(len(all_ivs) == len(expected_polys) * (M + 1), f"Slab {si} iv count mismatch: {len(all_ivs)}")
        pos = 0
        for qpoly in expected_polys:
            if all(q == 0 for q in qpoly):
                b_q = [F(0)] * (M + 1)
            else:
                b_q = recenter_poly_even_Q(qpoly, sa_sq_Q, r0_Q, max_kt)
            for j in range(M + 1):
                lo, hi = all_ivs[pos]; pos += 1
                check(F(lo) <= b_q[j] <= F(hi), f"Slab {si} recenter interval failed at j={j}")
                n_rec += 1
    print(f"[PASS 4/5] Outward-rounding soundness verified on {n_raw} raw + {n_rec} exact-Q slab-recentered intervals ({len(slab_headers)} slabs) + sqrt(2)-1!")

    # [5/5] Exact analytic inner overlap radius: r < (2/sqrt(3)) * (1 + eps)  <=>  3*r^2 < 4*(1 + eps)^2
    check(r_first_lo is not None and 3 * r_first_lo * r_first_lo < 4 * ((1 + eps_Q) ** 2), f"First slab r_lo={float(r_first_lo)} NOT strictly inside analytic inner overlap ball!")
    r_in_approx = (2.0 / math.sqrt(3.0)) * float(1 + eps_Q)
    print(f"[PASS 5/5] Analytic inner overlap proved for all r < (2/sqrt(3))*(1+{eps_Q}) ~= {r_in_approx:.9f} (exact Q: 3*r_lo^2 < 4*(1+eps)^2 for r_lo={float(r_first_lo):.6f}); ALL 5/5 EXACT GATES PASS!")

if __name__ == "__main__":
    main()
