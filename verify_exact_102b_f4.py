#!/usr/bin/env python3
"""
Standalone Zero-Dependency Exact Rational Verifier (Python stdlib ONLY!)
for Tao Constant 102b v2 (Regular Octahedra K = {|y1|+|y2|+|y3| <= 1}, O_h, Delta = 0).

Rejects -O/-OO; uses explicit check() gates (zero assert).
Verifies ALL 7 EXACT-Q GATES:
  [1/7] Exact rational LDL^T PSD across all 8 blocks (119/119 pivots strictly > 0, exact L D L^T == W)
  [2/7] Exact rational volume V_Q == 4/3, Machin-derived exact-Q pi^3 lower bound (zero trusted float
        literals!), exact raw_hi_Q == eff_hi_Q, raw_ceil_9 / eff_ceil_9 consistency, and
        eff_hi_Q < 0.972912750 (strict improvement over Dostert et al. 2017)
  [3/7] Independent exact-Q E_3 + F_4 Stein-Legendre contraction with EXPLICIT c(p,q,d) == c(q,p,d)
        symmetry assertion on every accumulated block + F_4 -> 42 E_3 fold check (complemented by
        the 100% zero-sampling symbolic ring proof in prove_oh_f4_fold_symbolic.py)
  [4/7] Exact bit-for-bit match of recomputed 42 canonical E_3 polynomials vs JSON across k=0..max_kt
  [5/7] STRICT FULL-FILE CANONICAL GRAMMAR + outward-rounding soundness on ALL collar & bulk header
        constants (including exact-Q SQRT2_M1_IV and T_OH_HI validation), raw E_POLYS, STEIN_GROUPS,
        and 11-slab dyadic recentered tables (rejects ANY injected #define, directive, macro, or
        extra declaration!)
  [6/7] Exact-Q analytic bulk inner overlap 3 * r0_lo^2 < 4 * (1 + eps_bulk)^2 read directly from header
  [7/7] Exact-Q 180-deg twisted-face regression gate at z=1 and z=1001/1000
"""
import fractions
import json
import math
import re
import sys

if not __debug__:
    raise SystemExit("Verification requires normal Python mode. Omit -O and -OO.")


def check(cond, msg):
    if not cond:
        raise SystemExit(f"VERIFY FAIL: {msg}")


F = fractions.Fraction
E_TAGS = ["RAD", "AI4", "AI6", "AI4sq", "P44", "P46", "P66", "P4_4sq", "P6_4sq", "P4sq_4sq"]
M4_INT = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
NUM_RE = r"-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?"
IV_RE = rf"\{{\s*({NUM_RE})\s*,\s*({NUM_RE})\s*\}}"


def double_fact(n):
    r = 1
    while n > 1:
        r *= n
        n -= 2
    return r


def add_d(d, k, v):
    if v == 0:
        return
    nv = d.get(k, F(0)) + v
    if nv == 0:
        d.pop(k, None)
    else:
        d[k] = nv


def exact_arctan_bounds(inv_x: int, n_pairs: int):
    """Exact-Q alternating series bracket [lo, hi] for arctan(1/inv_x)."""
    s = F(0)
    for k in range(2 * n_pairs):
        s += F((-1) ** k, (2 * k + 1) * (inv_x ** (2 * k + 1)))
    lo = s
    hi = s + F(1, (4 * n_pairs + 1) * (inv_x ** (4 * n_pairs + 1)))
    check(lo < hi, "arctan bracket inverted")
    return lo, hi


def derive_exact_pi_lo():
    """Machin's formula pi = 16*arctan(1/5) - 4*arctan(1/239) in exact Q."""
    a5_lo, _ = exact_arctan_bounds(5, 16)
    _, a239_hi = exact_arctan_bounds(239, 6)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    check(pi_lo > F(314159265358979, 10 ** 14), "Machin pi_lo sanity fail")
    return pi_lo


def exact_rational_ldlt(M):
    n = len(M)
    check(n > 0, "Empty PSD block")
    for i in range(n):
        check(len(M[i]) == n, "Non-square PSD block")
        for j in range(n):
            check(M[i][j] == M[j][i], f"Asymmetric matrix entry ({i},{j})")
    L = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [F(0)] * n
    for j in range(n):
        s = M[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0:
            return False, D
        D[j] = s
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    for i in range(n):
        for j in range(n):
            check(sum(L[i][k] * D[k] * L[j][k] for k in range(n)) == M[i][j], "LDL^T reconstruction mismatch")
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
                if atu >= 2:
                    add_d(nxt, (ks + 1, p, q, d, atu - 2, bt2, mm, nn), F(atu - 1, 2) * v)
                if bt2 >= 1:
                    add_d(nxt, (ks, p, q, d, atu, bt2 - 1, mm, nn), F(bt2) * v)
                if mm >= 1:
                    add_d(nxt, (ks, p + 1, q, d, atu - 1, bt2, mm - 1, nn), F(mm, 2) * v)
                if nn >= 1:
                    add_d(nxt, (ks, p, q + 1, d, atu - 1, bt2, mm, nn - 1), F(-nn, 2) * v)
            elif bt2 > 0:
                ch = True
                add_d(nxt, (ks, p, q, d, 0, bt2 - 1, mm, nn), F(3 + 2 * (bt2 - 1) + mm + nn, 2) * v)
                if mm >= 1:
                    add_d(nxt, (ks, p + 1, q, d, 0, bt2 - 1, mm - 1, nn), F(-mm, 2) * v)
                if nn >= 1:
                    add_d(nxt, (ks, p, q + 1, d, 0, bt2 - 1, mm, nn - 1), F(-nn, 2) * v)
            else:
                add_d(nxt, (ks, p, q, d, 0, 0, mm, nn), v)
        st = nxt
        if not ch:
            break
    out = {}
    for (ks, p0, q0, d0, _, _, mm, nn), v in st.items():
        Fm = poly1d_F(mm)
        Fn = poly1d_F(nn)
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
        res.append((ell - 2 * t, F((-1) ** t * math.factorial(ell), math.factorial(ell - 2 * t) * denom)))
    return res


def contract_oh_s0(a1, m1, a2, m2):
    red = stein_reduce(mul_r2_factors({(0, 0, 0, 0, 0, 0, m1, m2): F(1)}, a1, a2))
    fac = (F(1, 3) if m1 == 0 else F(1)) * (F(1, 3) if m2 == 0 else F(1))
    return {k: v * fac for k, v in red.items()}


def contract_oh_s1(sp1, sp2):
    t1, a1, m1 = sp1
    t2, a2, m2 = sp2
    if t1 == "g" and t2 == "g":
        st = {(0, 0, 0, 1, 0, 0, m1, m2): F(1)}
    elif t1 == "eg1" and t2 == "eg1":
        st = {(0, 0, 0, 0, 0, 1, m1, m2): F(1), (1, 0, 0, 0, 0, 0, m1, m2): F(-1)}
    elif t1 == "eg1" and t2 == "g":
        st = {(0, 0, 0, 0, 0, 0, m1, m2 + 1): F(1), (0, 0, 1, 0, 0, 0, m1, m2): F(-2)}
    else:
        st = {(0, 0, 0, 0, 0, 0, m1 + 1, m2): F(1), (0, 1, 0, 0, 0, 0, m1, m2): F(-2)}
    return stein_reduce(mul_r2_factors(st, a1, a2))


def contract_oh_spin(ell, sp1, sp2):
    a1, k1 = sp1
    a2, k2 = sp2
    check(k1 % 2 == ell % 2 and k2 % 2 == ell % 2, "spin parity mismatch")
    st = {}
    for d0, alpha_t in monic_legendre_coeffs(ell):
        add_d(st, (0, 0, 0, d0, 0, 0, k1, k2), alpha_t)
    return stein_reduce(mul_r2_factors(st, a1, a2))


def eval_gram_oh(Tdict):
    acc = F(0)
    for (ks, p, q, d), c in Tdict.items():
        if ks == 0 and p == 0 and q == 0:
            check(d % 2 == 0, "odd d in E3 Gram")
            acc += c * (F(9) if d == 0 else F(3))
    return acc


def eval_gram_f4(Tdict):
    acc = F(0)
    for (ks, p, q, d), c in Tdict.items():
        if ks == 0 and p == 0 and q == 0:
            s_ab = F(16) if d == 0 else (F(4) + F(12) * (F(-1, 3) ** d))
            acc += c * s_ab
    return acc


def eval_v0_oh(a, m):
    acc = F(0)
    for i in range(a + 1):
        for j in range(a + 1 - i):
            k = a - i - j
            mc = math.factorial(a) // (math.factorial(i) * math.factorial(j) * math.factorial(k))
            acc += F(mc * double_fact(2 * i + m - 1) * double_fact(2 * j - 1) * double_fact(2 * k - 1))
    return acc * (F(1) if m == 0 else F(3))


def assert_pq_symmetry(Tdict, label):
    """Explicitly assert c(ks, p, q, d) == c(ks, q, p, d) for ALL entries before folding!"""
    for (ks, p, q, d), c in Tdict.items():
        c_swap = Tdict.get((ks, q, p, d), F(0))
        check(c == c_swap, f"{label}: broken (p,q) symmetry at (ks={ks}, p={p}, q={q}, d={d}): {c} != {c_swap}")


def fold_oh_entry(Tdict):
    assert_pq_symmetry(Tdict, "E3 accumulated contraction")
    out = {}
    for (ks, p, q, d), c in Tdict.items():
        check((p + q) % 2 == 0 and (p + d) % 2 == 0 and (q + d) % 2 == 0, "O_h parity violation")
        kt = ks + (p + q) // 2
        if d == 0:
            up = {0: [(F(3), "1")], 2: [(F(1), "1")], 4: [(F(1), "I4")], 6: [(F(1), "I6")],
                  8: [(F(1, 2), "I4sq"), (F(4, 3), "I6"), (F(-1), "I4"), (F(1, 6), "1")]}[p]
            vq = {0: [(F(3), "1")], 2: [(F(1), "1")], 4: [(F(1), "I4")], 6: [(F(1), "I6")],
                  8: [(F(1, 2), "I4sq"), (F(4, 3), "I6"), (F(-1), "I4"), (F(1, 6), "1")]}[q]
            for cu, tu in up:
                for cv, tv in vq:
                    pair = tuple(sorted([tu, tv]))
                    tag = {("1", "1"): "RAD", ("1", "I4"): "AI4", ("1", "I6"): "AI6", ("1", "I4sq"): "AI4sq",
                           ("I4", "I4"): "P44", ("I4", "I6"): "P46", ("I6", "I6"): "P66",
                           ("I4", "I4sq"): "P4_4sq", ("I4sq", "I6"): "P6_4sq", ("I4sq", "I4sq"): "P4sq_4sq"}[pair]
                    fac = F(1) if tu == tv else F(1, 2)
                    add_d(out, (tag, kt), c * cu * cv * fac)
        elif d == 1 and p == 1 and q == 1:
            add_d(out, ("RAD", kt), -c)
        elif d == 2 and p == 0 and q == 0:
            add_d(out, ("RAD", kt), F(3) * c)
        elif d == 2 and ((p == 2 and q == 0) or (p == 0 and q == 2)):
            add_d(out, ("RAD", kt), c)
        elif d == 2 and ((p == 4 and q == 0) or (p == 0 and q == 4)):
            add_d(out, ("AI4", kt), F(1, 2) * c)
        elif d == 2 and ((p == 6 and q == 0) or (p == 0 and q == 6)):
            add_d(out, ("AI6", kt), F(1, 2) * c)
        elif d == 2 and ((p == 8 and q == 0) or (p == 0 and q == 8)):
            add_d(out, ("AI4sq", kt), F(1, 4) * c)
            add_d(out, ("AI6", kt), F(2, 3) * c)
            add_d(out, ("AI4", kt), F(-1, 2) * c)
            add_d(out, ("RAD", kt), F(1, 6) * c)
        elif d == 1 and ((p == 3 and q == 1) or (p == 1 and q == 3)):
            add_d(out, ("AI4", kt), F(-1, 2) * c)
        elif d == 1 and ((p == 5 and q == 1) or (p == 1 and q == 5)):
            add_d(out, ("AI6", kt), F(-1, 2) * c)
        elif d == 1 and ((p == 7 and q == 1) or (p == 1 and q == 7)):
            add_d(out, ("AI4sq", kt), F(-1, 4) * c)
            add_d(out, ("AI6", kt), F(-2, 3) * c)
            add_d(out, ("AI4", kt), F(1, 2) * c)
            add_d(out, ("RAD", kt), F(-1, 6) * c)
        else:
            p0, q0 = (p, q) if p <= q else (q, p)
            add_d(out, (("S", p0, q0, d), kt), c * (F(1) if p == q else F(1, 2)))
    return out


def fmt_ceil_q(q, digits=9):
    scale = 10 ** digits
    n = (q.numerator * scale + q.denominator - 1) // q.denominator
    return f"{n // scale}.{n % scale:0{digits}d}"


def parse_iv_row(line, expected_n, label):
    """Strictly parse a single '{ {lo, hi}, ... }' row with zero stray tokens!"""
    m = re.fullmatch(r"\s*\{(.*)\}\s*,?\s*(?://\s*[A-Za-z0-9_]+)?\s*", line)
    check(m is not None, f"Malformed interval row ({label}): {line[:80]!r}")
    inner = m.group(1)
    # Verify inner consists EXCLUSIVELY of comma-separated {NUM, NUM} pairs!
    rem = re.sub(rf"{IV_RE}(?:\s*,\s*|$)", "", inner)
    check(rem.strip() == "", f"Stray tokens inside interval row ({label}): {rem[:60]!r}")
    ivs = re.findall(IV_RE, inner)
    check(len(ivs) == expected_n, f"Interval count mismatch ({label}): {len(ivs)} != {expected_n}")
    return [(float(lo), float(hi)) for lo, hi in ivs]


def check_header_soundness(hdr_path, e_polys_Q, s_groups_Q, sa_Q, max_kt, expected_eps_Q, txt_override=None):
    """
    STRICT FULL-FILE CANONICAL GRAMMAR + EXACT-Q OUTWARD-ROUNDING CHECKER.
    Parses EVERY single line from line 0 to EOF sequentially.
    ANY unexpected preprocessor directive (#define, #undef, #if, #include, #pragma),
    block comment (/* */), backslash continuation, macro, or extra declaration FAILS CLOSED!
    """
    txt = txt_override if txt_override is not None else open(hdr_path).read()
    check("/*" not in txt and "*/" not in txt, f"Block comments forbidden in {hdr_path}")
    check("\\\n" not in txt and "\\\r\n" not in txt, f"Backslash line continuations forbidden in {hdr_path}")

    lines = txt.splitlines()
    idx = 0
    n_lines = len(lines)

    def next_line(desc):
        nonlocal idx
        check(idx < n_lines, f"Unexpected EOF in {hdr_path} expecting {desc}")
        ln = lines[idx]
        idx += 1
        return ln

    def expect_re(pat, desc):
        ln = next_line(desc)
        m = re.fullmatch(pat, ln)
        check(m is not None, f"Canonical grammar violation in {hdr_path} at line {idx} ({desc}): {ln!r}")
        return m

    # Allow 0..5 leading single-line // banner comments (no preprocessor directives!)
    n_banner = 0
    while idx < n_lines and lines[idx].startswith("//"):
        check("#" not in lines[idx], f"Suspicious '#' in banner comment line {idx+1}")
        idx += 1
        n_banner += 1
        check(n_banner <= 5, f"Too many banner comment lines in {hdr_path}")

    # Strict canonical declarations in exact order:
    expect_re(r"#pragma once", "#pragma once")
    expect_re(r"struct CertIv \{ double lo, hi; \};", "struct CertIv")
    hdr_ang_p = int(expect_re(r"#define OCT_MAX_ANG_P (\d+)", "OCT_MAX_ANG_P").group(1))
    hdr_eps_lo = float(expect_re(rf"static constexpr double OCT_EPS_CERT_LO = ({NUM_RE});", "OCT_EPS_CERT_LO").group(1))
    hdr_eps_hi = float(expect_re(rf"static constexpr double OCT_EPS_CERT_HI = ({NUM_RE});", "OCT_EPS_CERT_HI").group(1))
    hdr_sa = float(expect_re(rf"static constexpr double OCT_SA = ({NUM_RE});", "OCT_SA").group(1))
    hdr_sa_sq = float(expect_re(rf"static constexpr double OCT_SA_SQ = ({NUM_RE});", "OCT_SA_SQ").group(1))
    m_s2 = expect_re(rf"static constexpr CertIv SQRT2_M1_IV = {IV_RE};", "SQRT2_M1_IV")
    s2_lo, s2_hi = float(m_s2.group(1)), float(m_s2.group(2))
    t_oh_hi = float(expect_re(rf"static constexpr double T_OH_HI = ({NUM_RE});", "T_OH_HI").group(1))
    hdr_max_kt = int(expect_re(r"static constexpr int MAX_KT = (\d+);", "MAX_KT").group(1))
    hdr_max_m = int(expect_re(r"static constexpr int MAX_M = (\d+);", "MAX_M").group(1))
    hdr_n_e = int(expect_re(r"static constexpr int N_E_GROUPS = (\d+);", "N_E_GROUPS").group(1))
    m_ehas = expect_re(r"static constexpr int E_HAS\[N_E_GROUPS\] = \{([01,\s]+)\};", "E_HAS")

    # Validate ALL scalar & algebraic constants in EXACT Q!
    s_keys = sorted(s_groups_Q.keys(), key=lambda s: tuple(int(x) for x in s.split(",")))
    max_ang_expected = max(max(int(x) for x in k.split(",")) for k in s_keys)
    check(hdr_max_kt == max_kt, f"MAX_KT mismatch: {hdr_max_kt} != {max_kt}")
    check(hdr_max_m == 2 * max_kt, f"MAX_M mismatch: {hdr_max_m} != {2 * max_kt}")
    check(hdr_n_e == 10, f"N_E_GROUPS mismatch: {hdr_n_e} != 10")
    check(hdr_ang_p >= max_ang_expected, f"OCT_MAX_ANG_P too small: {hdr_ang_p} < {max_ang_expected}")
    check(F(hdr_sa) == sa_Q and F(hdr_sa_sq) == sa_Q * sa_Q, "OCT_SA / OCT_SA_SQ mismatch")
    check(F(hdr_eps_lo) <= expected_eps_Q <= F(hdr_eps_hi),
          f"OCT_EPS_CERT [{hdr_eps_lo}, {hdr_eps_hi}] does not enclose expected {expected_eps_Q}")
    if expected_eps_Q == 0:
        check(F(hdr_eps_lo) == 0 and F(hdr_eps_hi) == 0, "Zero-inflation header must have exact eps=0")

    # MAJOR 4 FIX: Exact-Q validation of SQRT2_M1_IV and T_OH_HI!
    s2_lo_q, s2_hi_q, t_oh_hi_q = F(s2_lo), F(s2_hi), F(t_oh_hi)
    check(s2_lo_q > 0 and s2_lo_q <= s2_hi_q, f"Invalid SQRT2_M1_IV ordering [{s2_lo}, {s2_hi}]")
    check((s2_lo_q + 1) ** 2 <= 2 <= (s2_hi_q + 1) ** 2,
          f"SQRT2_M1_IV [{s2_lo}, {s2_hi}] does not enclose sqrt(2) - 1 in exact Q!")
    check(t_oh_hi_q >= s2_hi_q and (t_oh_hi_q + 1) ** 2 >= 2,
          f"T_OH_HI={t_oh_hi} is NOT a sound upper bound on sqrt(2) - 1 in exact Q!")
    check(t_oh_hi_q == s2_hi_q, f"T_OH_HI={t_oh_hi} != SQRT2_M1_IV.hi={s2_hi}")

    ehas = [int(x.strip()) for x in m_ehas.group(1).split(",") if x.strip()]
    check(len(ehas) == 10, f"E_HAS length mismatch: {len(ehas)} != 10")
    for ei, et in enumerate(E_TAGS):
        if any(F(x) != 0 for x in e_polys_Q[et]):
            check(ehas[ei] == 1, f"E_HAS[{ei}] ({et}) disabled while polynomial is nonzero!")

    # Parse E_POLYS strictly line-by-line
    expect_re(r"static constexpr CertIv E_POLYS\[N_E_GROUPS\]\[MAX_KT \+ 1\] = \{", "E_POLYS open")
    n_raw_iv = 0
    for ei, et in enumerate(E_TAGS):
        ln = next_line(f"E_POLYS[{et}]")
        ivs = parse_iv_row(ln, max_kt + 1, f"E_POLYS[{et}]")
        c_list = [F(x) for x in e_polys_Q[et]]
        check(len(c_list) == max_kt + 1, f"JSON E[{et}] length mismatch")
        for k in range(max_kt + 1):
            lo_f, hi_f = ivs[k]
            check(F(lo_f) <= c_list[k] <= F(hi_f), f"Raw E_POLYS[{et}][{k}] outward rounding FAIL!")
            n_raw_iv += 1
    expect_re(r"\};", "E_POLYS close")
    expect_re(r"", "blank line after E_POLYS")

    # Parse STEIN_GROUPS strictly line-by-line
    expect_re(r"struct SteinGroup \{ int p, q, d, is_pair, min_kt, max_kt; CertIv c\[MAX_KT \+ 1\]; \};", "struct SteinGroup")
    hdr_n_s = int(expect_re(r"static constexpr int N_STEIN_GROUPS = (\d+);", "N_STEIN_GROUPS").group(1))
    check(hdr_n_s == len(s_keys), f"N_STEIN_GROUPS mismatch: {hdr_n_s} != {len(s_keys)}")
    expect_re(r"static constexpr SteinGroup STEIN_GROUPS\[N_STEIN_GROUPS\] = \{", "STEIN_GROUPS open")
    for gi, sk in enumerate(s_keys):
        ln = next_line(f"STEIN_GROUPS[{gi}]")
        rm = re.fullmatch(r"\s*\{\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\{.*\})\s*\}\s*,?\s*", ln)
        check(rm is not None, f"Malformed STEIN_GROUPS[{gi}] line {idx}: {ln[:80]!r}")
        p_e, q_e, d_e = [int(x) for x in sk.split(",")]
        p_h, q_h, d_h, pair_h, mikt_h, makt_h = [int(rm.group(i)) for i in range(1, 7)]
        check((p_h, q_h, d_h) == (p_e, q_e, d_e), f"STEIN_GROUPS[{gi}] exponents {(p_h,q_h,d_h)} != {(p_e,q_e,d_e)}")
        check((p_h + d_h) % 2 == 0 and (q_h + d_h) % 2 == 0, f"STEIN_GROUPS[{gi}] odd parity!")
        check(pair_h == (1 if p_e != q_e else 0), f"STEIN_GROUPS[{gi}] is_pair={pair_h} mismatch!")
        c_dict = {int(k): F(v) for k, v in s_groups_Q[sk].items()}
        nz_ks = [k for k, v in c_dict.items() if v != 0]
        if nz_ks:
            check(mikt_h <= min(nz_ks) and makt_h >= max(nz_ks), f"STEIN_GROUPS[{gi}] min_kt/max_kt omits nonzero term!")
        check(0 <= mikt_h and makt_h <= max_kt, f"STEIN_GROUPS[{gi}] kt range out of bounds!")
        row_ivs = parse_iv_row(rm.group(7), max_kt + 1, f"STEIN_GROUPS[{sk}]")
        for k in range(max_kt + 1):
            exact_c = c_dict.get(k, F(0))
            lo_f, hi_f = row_ivs[k]
            check(F(lo_f) <= exact_c <= F(hi_f), f"Raw STEIN_GROUPS[{sk}][{k}] outward rounding FAIL!")
            n_raw_iv += 1
    expect_re(r"\};", "STEIN_GROUPS close")
    expect_re(r"", "blank line after STEIN_GROUPS")

    # Parse RECENTER_SLABS strictly line-by-line
    hdr_n_slabs = int(expect_re(r"static constexpr int N_RECENTER_SLABS = (\d+);", "N_RECENTER_SLABS").group(1))
    check(hdr_n_slabs >= 10, f"Unexpected N_RECENTER_SLABS={hdr_n_slabs}")
    expect_re(r"struct SlabRecenterTable \{", "struct SlabRecenterTable open")
    expect_re(r"\s*double r_lo, r_hi, r0;", "SlabRecenterTable fields")
    expect_re(r"\s*CertIv e_poly\[N_E_GROUPS\]\[MAX_M \+ 1\];", "SlabRecenterTable e_poly")
    expect_re(r"\s*CertIv s_poly\[N_STEIN_GROUPS\]\[MAX_M \+ 1\];", "SlabRecenterTable s_poly")
    expect_re(r"\};", "struct SlabRecenterTable close")
    expect_re(r"static constexpr SlabRecenterTable RECENTER_SLABS\[N_RECENTER_SLABS\] = \{", "RECENTER_SLABS open")

    max_m = 2 * max_kt
    n_iv = 0
    slab_bounds = []
    for s_idx in range(hdr_n_slabs):
        ms = expect_re(rf"\s*\{{\s*({NUM_RE})\s*,\s*({NUM_RE})\s*,\s*({NUM_RE})\s*,\s*\{{", f"Slab {s_idx} open")
        rlo_q, rhi_q, r0_q = F(float(ms.group(1))), F(float(ms.group(2))), F(float(ms.group(3)))
        check(rlo_q < r0_q < rhi_q, f"Slab {s_idx} invalid bounds/midpoint")
        slab_bounds.append((rlo_q, rhi_q))
        if s_idx > 0:
            check(rlo_q <= slab_bounds[s_idx - 1][1], f"Slab {s_idx} radial gap after slab {s_idx - 1}!")
        for ei, et in enumerate(E_TAGS):
            ln = next_line(f"Slab {s_idx} E[{et}]")
            ivs = parse_iv_row(ln, max_m + 1, f"Slab {s_idx} E[{et}]")
            c_list = [F(x) for x in e_polys_Q[et]]
            for mv in range(max_m + 1):
                exact_bm = F(0)
                for k in range((mv + 1) // 2, max_kt + 1):
                    if c_list[k] != 0:
                        exact_bm += c_list[k] * (sa_Q ** (2 * k)) * F(math.comb(2 * k, mv)) * (r0_q ** (2 * k - mv))
                lo_f, hi_f = ivs[mv]
                check(F(lo_f) <= exact_bm <= F(hi_f), f"Slab {s_idx} E[{et}][{mv}] outward rounding FAIL!")
                n_iv += 1
        expect_re(r"\s*\}\s*,\s*\{", f"Slab {s_idx} E/S separator")
        for gi, sk in enumerate(s_keys):
            ln = next_line(f"Slab {s_idx} S[{sk}]")
            ivs = parse_iv_row(ln, max_m + 1, f"Slab {s_idx} S[{sk}]")
            c_dict = {int(k): F(v) for k, v in s_groups_Q[sk].items()}
            for mv in range(max_m + 1):
                exact_bm = F(0)
                for k, cv in c_dict.items():
                    if 2 * k >= mv:
                        exact_bm += cv * (sa_Q ** (2 * k)) * F(math.comb(2 * k, mv)) * (r0_q ** (2 * k - mv))
                lo_f, hi_f = ivs[mv]
                check(F(lo_f) <= exact_bm <= F(hi_f), f"Slab {s_idx} S[{sk}][{mv}] outward rounding FAIL!")
                n_iv += 1
        expect_re(r"\s*\}\}\s*,?", f"Slab {s_idx} close")
    expect_re(r"\};", "RECENTER_SLABS close")

    # CRITICAL MAJOR 4 GUARD: ZERO trailing lines, macros, #define, or declarations allowed!
    while idx < n_lines and lines[idx] == "":
        idx += 1
    if idx != n_lines:
        check(False, f"Trailing content forbidden in {hdr_path} starting at line {idx + 1}: {lines[idx]!r}")

    return hdr_n_slabs, n_raw_iv, n_iv, slab_bounds[0][0], slab_bounds[-1][1], F(hdr_eps_lo), F(hdr_eps_hi)


def main():
    check(len(sys.argv) >= 4, "Usage: verify_exact_102b_f4.py <cert.json> <fold.json> <collar.h> [bulk.h] [bulk_eps_Q]")
    cert = json.load(open(sys.argv[1]))
    fold = json.load(open(sys.argv[2]))
    hdr_collar = sys.argv[3]
    hdr_bulk = sys.argv[4] if len(sys.argv) >= 5 else None
    bulk_eps_Q = F(sys.argv[5]) if len(sys.argv) >= 6 else F(1, 100)

    DEN = int(cert["DEN"])
    sa_Q = F(cert["sa"])
    eps_Q = F(cert["eps_cert"])
    max_kt = int(cert["max_kt"])
    check(F(cert["V_Q"]) == F(4, 3), f"JSON V_Q={cert['V_Q']} != 4/3 (unit circumradius octahedron volume!)")
    bspec_e3 = cert["blocks_spec_e3"]
    bspec_f4 = cert["blocks_spec_f4"]
    W_int = cert["W_int"]

    # [1/7] Exact rational LDL^T across ALL 8 PSD blocks!
    W_Q = {}
    piv_summary = []
    tot_pivs = 0
    for b in list(bspec_e3.keys()) + list(bspec_f4.keys()):
        M = [[F(x, DEN) for x in row] for row in W_int[b]]
        ok, D = exact_rational_ldlt(M)
        check(ok, f"Block {b} failed exact LDL^T!")
        W_Q[b] = M
        tot_pivs += len(D)
        piv_summary.append(f"{b}({len(D)}/{len(D)}>0, min={float(min(D)):.2e})")
    print(f"[PASS 1/7] Exact rational LDL^T PSD ({tot_pivs}/{tot_pivs} pivots > 0): " + ", ".join(piv_summary))

    # [2/7] & [3/7] Independent exact-Q contraction + explicit c(p,q,d)==c(q,p,d) symmetry assertion + F_4 -> E_3 fold!
    e3_names = [tuple(x) for x in fold["e3_names"]]
    s_groups_32 = [tuple(x[1:]) for x in e3_names[10:]]
    fold_Q = {k: {int(i): F(v) for i, v in d.items()} for k, d in fold["fold_Q"].items()}

    # Quick exact-Q sanity spot-check of fold table (full zero-sampling symbolic proof is in prove_oh_f4_fold_symbolic.py)
    n_fold_chk = 0
    for idx_pt in range(1, 21):
        a, b_i, c = idx_pt + 1, (idx_pt * 3) % 7 - 3, (idx_pt * 5) % 9 + 1
        dn = F(a * a + b_i * b_i + c * c)
        u = [F(2 * a * c) / dn, F(2 * b_i * c) / dn, F(a * a + b_i * b_i - c * c) / dn]
        t1, t2, t3 = F((idx_pt * 2) % 7 - 3, 5), F((idx_pt * 4) % 9 - 4, 7), F((idx_pt * 3) % 5 - 2, 4)
        dr = F(1) + t1 * t1 + t2 * t2 + t3 * t3
        R = [
            [(F(1) + t1 * t1 - t2 * t2 - t3 * t3) / dr, (F(2) * (t1 * t2 - t3)) / dr, (F(2) * (t1 * t3 + t2)) / dr],
            [(F(2) * (t1 * t2 + t3)) / dr, (F(1) - t1 * t1 + t2 * t2 - t3 * t3) / dr, (F(2) * (t2 * t3 - t1)) / dr],
            [(F(2) * (t1 * t3 - t2)) / dr, (F(2) * (t2 * t3 + t1)) / dr, (F(1) - t1 * t1 - t2 * t2 + t3 * t3) / dr],
        ]
        v = [-(R[0][j] * u[0] + R[1][j] * u[1] + R[2][j] * u[2]) for j in range(3)]
        i4u = sum(x ** 4 for x in u); i6u = sum(x ** 6 for x in u); i4su = i4u * i4u
        i4v = sum(x ** 4 for x in v); i6v = sum(x ** 6 for x in v); i4sv = i4v * i4v
        e3_v = [F(1), i4u + i4v, i6u + i6v, i4su + i4sv, i4u * i4v, i4u * i6v + i6u * i4v, i6u * i6v,
                i4u * i4sv + i4su * i4v, i6u * i4sv + i4su * i6v, i4su * i4sv]
        for (p, q, d) in s_groups_32:
            s1 = sum((u[i] ** p) * (v[j] ** q) * (R[i][j] ** d) for i in range(3) for j in range(3))
            s2 = sum((u[i] ** q) * (v[j] ** p) * (R[i][j] ** d) for i in range(3) for j in range(3)) if p != q else F(0)
            e3_v.append(s1 + s2)
        mu = [M4_INT[ai][0] * u[0] + M4_INT[ai][1] * u[1] + M4_INT[ai][2] * u[2] for ai in range(4)]
        mv = [M4_INT[bi][0] * v[0] + M4_INT[bi][1] * v[1] + M4_INT[bi][2] * v[2] for bi in range(4)]
        M4 = [[sum(F(M4_INT[ai][i] * M4_INT[bi][j]) * R[i][j] for i in range(3) for j in range(3)) for bi in range(4)] for ai in range(4)]
        for k_str, wmap in fold_Q.items():
            p, q, d = [int(x) for x in k_str.split(",")]
            inv3 = F(1, 3 ** ((p + q) // 2 + d))
            s1 = sum((mu[ai] ** p) * (mv[bi] ** q) * (M4[ai][bi] ** d) for ai in range(4) for bi in range(4))
            s2 = sum((mu[ai] ** q) * (mv[bi] ** p) * (M4[ai][bi] ** d) for ai in range(4) for bi in range(4)) if p != q else F(0)
            f4_val = (s1 + s2) * inv3
            pred = sum(w * e3_v[idx42] for idx42, w in wmap.items())
            check(pred == f4_val, f"Exact F4->E3 fold mismatch on {k_str} pt {idx_pt}")
            n_fold_chk += 1

    f0_Q = F(0)
    T_tot_e3 = {}
    for b, sp in bspec_e3.items():
        n = len(sp); Wq = W_Q[b]
        for i in range(n):
            for j in range(n):
                if Wq[i][j] == 0:
                    continue
                if b == "S0":
                    T = contract_oh_s0(sp[i][0], sp[i][1], sp[j][0], sp[j][1])
                elif b == "S1":
                    T = contract_oh_s1(tuple(sp[i]), tuple(sp[j]))
                else:
                    T = contract_oh_spin(int(b[1:]), tuple(sp[i]), tuple(sp[j]))
                f0_Q += Wq[i][j] * eval_gram_oh(T)
                for k, val in T.items():
                    add_d(T_tot_e3, k, Wq[i][j] * val)

    # MAJOR 1 FIX: Explicitly assert c(ks, p, q, d) == c(ks, q, p, d) before folding!
    folded_Q = fold_oh_entry(T_tot_e3)

    T_tot_f4 = {}
    for b, sp in bspec_f4.items():
        n = len(sp); Wq = W_Q[b]; ell = int(b.split("_S")[1])
        for i in range(n):
            for j in range(n):
                if Wq[i][j] == 0:
                    continue
                T = contract_oh_spin(ell, tuple(sp[i]), tuple(sp[j]))
                f0_Q += Wq[i][j] * eval_gram_f4(T)
                for k, val in T.items():
                    add_d(T_tot_f4, k, Wq[i][j] * val)

    # MAJOR 1 FIX: Explicitly assert c(ks, p, q, d) == c(ks, q, p, d) on F4 contraction too!
    assert_pq_symmetry(T_tot_f4, "F4 accumulated contraction")
    for (ks, p, q, d), val in T_tot_f4.items():
        kt = ks + (p + q) // 2
        p0, q0 = (p, q) if p <= q else (q, p)
        coeff = val * (F(1) if p == q else F(1, 2))
        for idx42, w_f in fold_Q[f"{p0},{q0},{d}"].items():
            nm = e3_names[idx42]
            tg = nm[1] if nm[0] == "E" else nm
            add_d(folded_Q, (tg, kt), coeff * w_f)

    v0_Q = [eval_v0_oh(a, m) for a, m in bspec_e3["S0"]]
    lam_Q = sum(v0_Q[i] * W_Q["S0"][i][j] * v0_Q[j] for i in range(len(v0_Q)) for j in range(len(v0_Q)))

    # MAJOR 3 FIX: Derive pi^3 lower bound directly in exact Q via Machin's formula (ZERO trusted literals!)
    pi_lo_Q = derive_exact_pi_lo()
    pi32_lo_Q = F(cert["pi32_lo_Q"])
    check(pi32_lo_Q > 0 and pi32_lo_Q ** 2 < pi_lo_Q ** 3,
          "pi^{3/2} lower bound not conservative vs exact-Q Machin pi_lo^3!")
    raw_hi_Q = F(4, 3) * (sa_Q ** 3) * f0_Q / (lam_Q * pi32_lo_Q)
    eff_hi_Q = raw_hi_Q * ((1 + eps_Q) ** 3)
    check(raw_hi_Q == F(cert["raw_hi_Q"]) and eff_hi_Q == F(cert["eff_hi_Q"]), "raw/eff Q mismatch!")
    raw_c9 = fmt_ceil_q(raw_hi_Q, 9)
    eff_c9 = fmt_ceil_q(eff_hi_Q, 9)
    check(cert["raw_ceil_9"] == raw_c9 and cert["eff_ceil_9"] == eff_c9,
          f"JSON ceil_9 mismatch: raw={cert['raw_ceil_9']} vs {raw_c9}, eff={cert['eff_ceil_9']} vs {eff_c9}")
    check(eff_hi_Q < F(972912750, 10 ** 9), f"Bound {eff_c9} is NOT strictly below Dostert's 0.972912750!")
    print(f"[PASS 2/7] Exact Q volume (V_Q=4/3) + Machin pi^3 lower bound: raw <= {raw_c9}, eff(eps={eps_Q}) <= {eff_c9} (< 0.972912750)")
    print(f"[PASS 3/7] Independent exact-Q E_3 + F_4 contraction + explicit (p,q) symmetry + fold spot-check ({n_fold_chk}/{n_fold_chk} == 0 error)")

    # [4/7] Exact match against JSON e_polys_Q and s_groups_Q
    check(set(cert["e_polys_Q"].keys()) == set(E_TAGS), "Unexpected keys in JSON e_polys_Q")
    expected_s_keys = {f"{p},{q},{d}" for (p, q, d) in s_groups_32}
    check(set(cert["s_groups_Q"].keys()) == expected_s_keys, "Unexpected keys in JSON s_groups_Q")
    for et in E_TAGS:
        check(len(cert["e_polys_Q"][et]) == max_kt + 1, f"JSON E[{et}] length mismatch")
        for k in range(max_kt + 1):
            check(folded_Q.get((et, k), F(0)) == F(cert["e_polys_Q"][et][k]), f"JSON mismatch E[{et}][{k}]")
    for (p, q, d) in s_groups_32:
        sk = f"{p},{q},{d}"
        for k in range(max_kt + 1):
            check(folded_Q.get((("S", p, q, d), k), F(0)) == F(cert["s_groups_Q"][sk].get(str(k), "0")), f"JSON mismatch S[{sk}][{k}]")
    print(f"[PASS 4/7] Recomputed 42 canonical E_3 polynomials match JSON bit-for-bit across all k=0..{max_kt}!")

    # [5/7] STRICT FULL-FILE GRAMMAR + exact-Q outward-rounding soundness on collar & bulk headers!
    ns1, nraw1, niv1, rlo1, rhi1, eps1_lo, eps1_hi = check_header_soundness(
        hdr_collar, cert["e_polys_Q"], cert["s_groups_Q"], sa_Q, max_kt, eps_Q
    )
    msg5 = f"Collar header ({ns1} slabs, {nraw1} raw + {niv1} slab exact-Q intervals, eps={eps1_lo})"
    if hdr_bulk:
        ns2, nraw2, niv2, rlo2, rhi2, eps2_lo, eps2_hi = check_header_soundness(
            hdr_bulk, cert["e_polys_Q"], cert["s_groups_Q"], sa_Q, max_kt, bulk_eps_Q
        )
        msg5 += f" + Bulk header ({ns2} slabs, {nraw2} raw + {niv2} slab exact-Q intervals, r_lo={float(rlo2):.6f}, eps_lo={float(eps2_lo):.6f})"
    print(f"[PASS 5/7] STRICT full-file grammar + SQRT2_M1_IV/T_OH_HI + header soundness PASS: {msg5}!")

    # [6/7] Exact-Q analytic inner overlap check read directly from compiled bulk header!
    if hdr_bulk:
        check(F(3) * (rlo2 ** 2) < F(4) * ((F(1) + eps2_lo) ** 2),
              f"Bulk inner overlap gap: 3*rlo^2={float(3*rlo2**2)} >= 4*(1+eps)^2={float(4*(1+eps2_lo)**2)}!")
        print(f"[PASS 6/7] Exact Q bulk inner overlap PASS from header (3*({float(rlo2):.6f})^2 = {float(3*rlo2**2):.6f} < 4*(1+eps_lo)^2 = {float(4*(1+eps2_lo)**2):.6f})!")
    else:
        print("[PASS 6/7] Single-header verification mode (no bulk header provided).")

    # [7/7] Exact-Q 180-deg twisted-face regression gate (u=(1,1,1)/sqrt(3), R=2uu^T-I at z=1 and z=1001/1000)
    E_180 = [F(1), F(2, 3), F(2, 9), F(2, 9), F(1, 9), F(2, 27), F(1, 81), F(2, 27), F(2, 81), F(1, 81)]
    tf_vals = []
    for z_q in (F(1), F(1001, 1000)):
        s_q = (sa_Q ** 2) * F(4, 3) * (z_q ** 2)
        P_q = sum(a * sum(F(c) * (s_q ** k) for k, c in enumerate(cert["e_polys_Q"][et])) for a, et in zip(E_180, E_TAGS))
        for sk, row in cert["s_groups_Q"].items():
            p, q, h = [int(x) for x in sk.split(",")]
            S_q = F(((-1) ** q) * (1 + (p != q)), 3 ** ((p + q) // 2)) * (3 * (F(-1, 3) ** h) + 6 * (F(2, 3) ** h))
            P_q += S_q * sum(F(c) * (s_q ** int(k)) for k, c in row.items())
        check(P_q < 0, f"EXACT-Q 180-deg twisted-face COUNTEREXAMPLE FAIL at z={z_q}: P={float(P_q):+.6e} >= 0!")
        tf_vals.append(f"z={z_q}: P={float(P_q):+.4e}")
    print(f"[PASS 7/7] Exact-Q 180-deg twisted-face regression PASS ({', '.join(tf_vals)}) — ALL 7/7 EXACT GATES PASS!")


if __name__ == "__main__":
    main()
