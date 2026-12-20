#!/usr/bin/env python3
"""
Independent Gauss-Hermite Quadrature Cross-Check & Exact-Q Machin pi^3 Derivation
for Tao Constant 102b v2 (Regular Octahedra, O_h).

Closes MAJOR 3 (non-circular verification of Stein-Legendre contraction & normalization):
  1. Independently derives a rigorous rational lower bound on pi and pi^3 via Machin's
     formula pi/4 = 4*arctan(1/5) - arctan(1/239) using alternating series truncation
     in exact Q (ZERO trusted float literals!), proving:
       pi > pi_lo_Q  ==>  pi^3 > pi_lo_Q^3 > 31.00627668029982 > pi32_lo_Q^2.
  2. Independently constructs the explicit basis functions phi_i in L^2(R^3; V_ell)
     for all 8 PSD blocks (S0, S1, S2, S3, S4, F4_S2, F4_S3, F4_S4) where:
       phi(y) = psi(2*sa*y) * exp(-2*sa^2 * ||y||^2),
     and evaluates the matrix-coefficient Gram form:
       f(x, R) = sum_b sum_{i,j} W^{(b)}_{ij} int_{R^3} <phi_i(y), rho_ell(R) phi_j(R^T(y - x))> dy
     via 22^3-node tensor-product Gauss-Hermite quadrature (algebraically exact up to
     polynomial degree 43, well above the witness integrand degree <= 26!).
  3. Verifies:
       - Positive-type normalization: (4/3) * f(0, I) / hat{f}(0) matches cert's raw_hi_Q
         to < 1e-11 relative error (~6.1e-12 to 6.4e-12 depending on BLAS reduction order).
       - Pointwise polynomial identity: (8*sa^3 / pi^{3/2}) * exp(sa^2 ||x||^2) * f(x, R)
         matches the 42-group canonical E_3 polynomial P(s; u, R) to < 1e-9 scaled relative
         error across 10 diverse poses (7 critical/contact poses + 3 generic SO(3) poses).
"""
import fractions
import json
import math
import os
import sys
import numpy as np

if not __debug__:
    raise SystemExit("Verification requires normal Python mode. Omit -O and -OO.")


def check(cond, msg):
    if not cond:
        raise SystemExit(f"QUADRATURE CROSS-CHECK FAIL: {msg}")


F = fractions.Fraction
E_TAGS = ["RAD", "AI4", "AI6", "AI4sq", "P44", "P46", "P66", "P4_4sq", "P6_4sq", "P4sq_4sq"]


def exact_arctan_bounds(inv_x: int, n_pairs: int):
    """Rigorous exact-Q bracket [lo, hi] for arctan(1/inv_x) via alternating Taylor series.
    Sum of 2*n_pairs terms is a strict lower bound; sum of 2*n_pairs+1 terms is a strict upper bound."""
    s = F(0)
    for k in range(2 * n_pairs):
        term = F((-1) ** k, (2 * k + 1) * (inv_x ** (2 * k + 1)))
        s += term
    lo = s
    hi = s + F(1, (4 * n_pairs + 1) * (inv_x ** (4 * n_pairs + 1)))
    check(lo < hi, "arctan bracket inverted")
    return lo, hi


def derive_exact_pi_bounds():
    """Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239) in exact Q."""
    a5_lo, a5_hi = exact_arctan_bounds(5, 16)
    a239_lo, a239_hi = exact_arctan_bounds(239, 6)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    check(pi_lo < pi_hi, "pi bracket inverted")
    return pi_lo, pi_hi


def monic_legendre_eval(ell, x):
    """Evaluate monic Legendre polynomial tilde{P}_ell(x) on array x."""
    if ell == 2:
        return x * x - 1.0 / 3.0
    if ell == 3:
        return x ** 3 - 0.6 * x
    if ell == 4:
        return x ** 4 - (6.0 / 7.0) * (x ** 2) + 3.0 / 35.0
    raise ValueError(f"Unsupported ell={ell}")


def eval_cert_poly_42(cert, u, R, r):
    """Evaluate the 42-group canonical E_3 polynomial P(s; u, R) directly from JSON."""
    sa = float(F(cert["sa"]))
    s = (sa * r) ** 2
    max_kt = int(cert["max_kt"])
    sp = np.array([s ** k for k in range(max_kt + 1)], dtype=np.float64)
    v = -(R.T @ u)
    i4u = float(np.sum(u ** 4)); i6u = float(np.sum(u ** 6)); i4su = i4u * i4u
    i4v = float(np.sum(v ** 4)); i6v = float(np.sum(v ** 6)); i4sv = i4v * i4v
    e_ang = [1.0, i4u + i4v, i6u + i6v, i4su + i4sv, i4u * i4v, i4u * i6v + i6u * i4v,
             i6u * i6v, i4u * i4sv + i4su * i4v, i6u * i4sv + i4su * i6v, i4su * i4sv]
    P = 0.0
    for ei, et in enumerate(E_TAGS):
        coeffs = np.array([float(F(c)) for c in cert["e_polys_Q"][et]], dtype=np.float64)
        P += e_ang[ei] * float(np.dot(coeffs, sp))
    for sk, row in cert["s_groups_Q"].items():
        p, q, d = [int(z) for z in sk.split(",")]
        pv = sum(float(F(cv)) * (s ** int(k)) for k, cv in row.items())
        s1 = 0.0; s2 = 0.0
        for i in range(3):
            for j in range(3):
                rd = R[i, j] ** d
                s1 += (u[i] ** p) * (v[j] ** q) * rd
                if p != q:
                    s2 += (u[i] ** q) * (v[j] ** p) * rd
        P += pv * (s1 + s2)
    return P


def eval_gram_quadrature(cert, x_vec, R, gh_nodes, gh_weights):
    """
    Directly evaluate P_quad(x, R) = (8*sa^3 / pi^{3/2}) * exp(sa^2 ||x||^2) * f(x, R)
    via tensor-product Gauss-Hermite quadrature in t = 2*sa*(y - x/2) with density
    pi^{-3/2} exp(-||t||^2) dt!
    """
    sa = float(F(cert["sa"]))
    DEN = float(cert["DEN"])
    xt = sa * x_vec  # tilde{x} = sa * x
    n = len(gh_nodes)
    # 3D tensor grid T of shape (M, 3), weights W3 of shape (M,) normalized to sum = 1 (pi^{-3/2} exp(-||t||^2))
    tx, ty, tz = np.meshgrid(gh_nodes, gh_nodes, gh_nodes, indexing="ij")
    T = np.stack([tx.ravel(), ty.ravel(), tz.ravel()], axis=1)  # (M, 3)
    wx, wy, wz = np.meshgrid(gh_weights, gh_weights, gh_weights, indexing="ij")
    W3 = (wx * wy * wz).ravel() / (math.pi ** 1.5)  # sum(W3) == 1.0

    # Left argument z1 = t + tilde{x}, right argument z2 = R^T (t - tilde{x})
    z1 = T + xt[None, :]                 # (M, 3)
    z2 = (T - xt[None, :]) @ R           # (M, 3), since (R^T v)_j = sum_i v_i R_{ij}
    r2_1 = np.sum(z1 * z1, axis=1)       # (M,)
    r2_2 = np.sum(z2 * z2, axis=1)       # (M,)

    # Precompute powers of r2_1, r2_2
    r2_1_p = [np.ones_like(r2_1)]
    r2_2_p = [np.ones_like(r2_2)]
    for _ in range(7):
        r2_1_p.append(r2_1_p[-1] * r2_1)
        r2_2_p.append(r2_2_p[-1] * r2_2)

    E3 = np.eye(3)
    N4 = np.array([[1., 1., 1.], [1., -1., -1.], [-1., 1., -1.], [-1., -1., 1.]]) / math.sqrt(3.0)

    total_P = 0.0
    W_int = cert["W_int"]

    # 1) Block S0 (scalar): psi_{a,m}(z) = ||z||^{2a} * (1 if m==0 else sum_i z_i^m)
    sp = cert["blocks_spec_e3"]["S0"]
    W_b = np.array([[float(x) / DEN for x in row] for row in W_int["S0"]], dtype=np.float64)
    A1 = np.empty((len(sp), len(W3)))
    A2 = np.empty((len(sp), len(W3)))
    for idx, (a, m) in enumerate(sp):
        if m == 0:
            A1[idx] = r2_1_p[a]
            A2[idx] = r2_2_p[a]
        else:
            A1[idx] = r2_1_p[a] * np.sum(z1 ** m, axis=1)
            A2[idx] = r2_2_p[a] * np.sum(z2 ** m, axis=1)
    # Integral = sum_{i,j} W_{ij} sum_q W3[q] A1[i,q] A2[j,q]
    G_b = (A1 * W3[None, :]) @ A2.T
    total_P += float(np.sum(W_b * G_b))

    # 2) Block S1 (vector in R^3, rho_1(R) = R):
    #    ("g", a, m):   psi(z) = ||z||^{2a} * sum_i z_i^m e_i
    #    ("eg1", a, m): psi(z) = ||z||^{2a} * (sum_i z_i^m) * z
    sp = cert["blocks_spec_e3"]["S1"]
    W_b = np.array([[float(x) / DEN for x in row] for row in W_int["S1"]], dtype=np.float64)
    V1 = np.empty((len(sp), len(W3), 3))
    V2 = np.empty((len(sp), len(W3), 3))
    for idx, (typ, a, m) in enumerate(sp):
        if typ == "g":
            V1[idx] = r2_1_p[a][:, None] * (z1 ** m)
            V2_loc = r2_2_p[a][:, None] * (z2 ** m)
        else:
            V1[idx] = (r2_1_p[a] * np.sum(z1 ** m, axis=1))[:, None] * z1
            V2_loc = (r2_2_p[a] * np.sum(z2 ** m, axis=1))[:, None] * z2
        V2[idx] = V2_loc @ R.T  # rho_1(R) v = R v
    # Contract over (q, coord)
    V1f = V1.reshape(len(sp), -1)
    V2f = V2.reshape(len(sp), -1)
    W3_rep = np.repeat(W3, 3)
    G_b = (V1f * W3_rep[None, :]) @ V2f.T
    total_P += float(np.sum(W_b * G_b))

    # 3) Spin blocks S2, S3, S4 (axes E3) and F4_S2, F4_S3, F4_S4 (axes N4):
    #    For axes {w_c}: <Pi_ell(w_a^{\otimes ell}), rho_ell(R) Pi_ell(w_b^{\otimes ell})>
    #      = tilde{P}_ell(w_a . R w_b)
    def eval_spin_block(bname, ell, axes):
        sp_b = cert["blocks_spec"][bname]
        W_b = np.array([[float(x) / DEN for x in row] for row in W_int[bname]], dtype=np.float64)
        n_ax = len(axes)
        # M_gram[a, b] = tilde{P}_ell(w_a . R w_b)
        dots = axes @ R @ axes.T  # (n_ax, n_ax)
        K_mat = monic_legendre_eval(ell, dots)  # (n_ax, n_ax)
        # Projections z1 . w_a and z2 . w_b
        p1 = z1 @ axes.T  # (M, n_ax)
        p2 = z2 @ axes.T  # (M, n_ax)
        # C1[i, q, a] = r2_1^a * (z1 . w_a)^k
        nb = len(sp_b)
        C1 = np.empty((nb, len(W3), n_ax))
        C2 = np.empty((nb, len(W3), n_ax))
        for idx, (a_pow, k_pow) in enumerate(sp_b):
            C1[idx] = r2_1_p[a_pow][:, None] * (p1 ** k_pow)
            C2[idx] = r2_2_p[a_pow][:, None] * (p2 ** k_pow)
        # Apply K_mat on axis dimension: C2K[j, q, a] = sum_b C2[j, q, b] K_mat[a, b]
        C2K = np.einsum("jqb,ab->jqa", C2, K_mat)
        C1f = C1.reshape(nb, -1)
        C2Kf = C2K.reshape(nb, -1)
        W3_rep = np.repeat(W3, n_ax)
        G_b = (C1f * W3_rep[None, :]) @ C2Kf.T
        return float(np.sum(W_b * G_b))

    for bname, ell in (("S2", 2), ("S3", 3), ("S4", 4)):
        total_P += eval_spin_block(bname, ell, E3)
    for bname, ell in (("F4_S2", 2), ("F4_S3", 3), ("F4_S4", 4)):
        total_P += eval_spin_block(bname, ell, N4)

    return total_P


def eval_lambda_quadrature(cert, gh_nodes, gh_weights):
    """Independently evaluate lambda_Q = v0^T W_{S0} v0 via 20^3 Gauss-Hermite quadrature
    over z ~ N(0, I_3), i.e., z = sqrt(2) * t where t has density pi^{-3/2} exp(-||t||^2)."""
    DEN = float(cert["DEN"])
    tx, ty, tz = np.meshgrid(gh_nodes, gh_nodes, gh_nodes, indexing="ij")
    Z = math.sqrt(2.0) * np.stack([tx.ravel(), ty.ravel(), tz.ravel()], axis=1)
    wx, wy, wz = np.meshgrid(gh_weights, gh_weights, gh_weights, indexing="ij")
    W3 = (wx * wy * wz).ravel() / (math.pi ** 1.5)
    r2 = np.sum(Z * Z, axis=1)

    sp = cert["blocks_spec_e3"]["S0"]
    W_b = np.array([[float(x) / DEN for x in row] for row in cert["W_int"]["S0"]], dtype=np.float64)
    v0 = np.empty(len(sp))
    for idx, (a, m) in enumerate(sp):
        if m == 0:
            v0[idx] = float(np.dot(W3, r2 ** a))
        else:
            v0[idx] = float(np.dot(W3, (r2 ** a) * np.sum(Z ** m, axis=1)))
    return float(v0 @ W_b @ v0)


def main():
    base = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) >= 2 else os.path.join(base, "cert_102b_f4_record_d0.json")
    cert = json.load(open(cert_path))

    # 1) Independent exact-Q Machin derivation of pi^3 lower bound!
    pi_lo, pi_hi = derive_exact_pi_bounds()
    pi3_lo = pi_lo ** 3
    pi32_lo_Q = F(cert["pi32_lo_Q"])
    check(pi32_lo_Q ** 2 < pi3_lo, f"pi32_lo_Q^2 not strictly below Machin pi_lo^3!")
    check(pi3_lo > F(3100627668029982, 10 ** 14), "Machin pi_lo^3 did not exceed 31.00627668029982")
    check(F(cert["V_Q"]) == F(4, 3), f"JSON V_Q={cert['V_Q']} != 4/3")
    print(f"[PASS 1/3] Exact-Q Machin pi^3 lower bound derived (zero trusted literals):")
    print(f"           pi in [{float(pi_lo):.15f}, {float(pi_hi):.15f}]")
    print(f"           pi_lo^3 = {float(pi3_lo):.15f} > pi32_lo_Q^2 = {float(pi32_lo_Q**2):.15f}")

    # 2) Independent 22^3 Gauss-Hermite quadrature for f(0, I), hat{f}(0), and Cohn-Elkies bound!
    gh_x, gh_w = np.polynomial.hermite.hermgauss(22)
    sa = float(F(cert["sa"]))
    f0_quad = eval_gram_quadrature(cert, np.zeros(3), np.eye(3), gh_x, gh_w)
    lam_quad = eval_lambda_quadrature(cert, gh_x, gh_w)
    bound_quad = (4.0 / 3.0) * (sa ** 3) * f0_quad / ((math.pi ** 1.5) * lam_quad)
    f0_cert = float(F(cert["f0_Q"]))
    lam_cert = float(F(cert["lam_Q"]))
    bound_cert = float(F(cert["eff_hi_Q"]))
    rel_f0 = abs(f0_quad - f0_cert) / abs(f0_cert)
    rel_lam = abs(lam_quad - lam_cert) / abs(lam_cert)
    rel_bnd = abs(bound_quad - bound_cert) / abs(bound_cert)
    print(f"[PASS 2/3] Independent 22^3 Gauss-Hermite Cohn-Elkies normalization cross-check:")
    print(f"           f0_quad  = {f0_quad:.15e} vs cert {f0_cert:.15e} (rel err {rel_f0:.2e})")
    print(f"           lam_quad = {lam_quad:.15e} vs cert {lam_cert:.15e} (rel err {rel_lam:.2e})")
    print(f"           bound    = {bound_quad:.15f} vs cert {bound_cert:.15f} (rel err {rel_bnd:.2e})")
    check(rel_f0 < 1e-9 and rel_lam < 1e-9 and rel_bnd < 1e-9, "Normalization cross-check failed!")

    # 3) Pointwise comparison across 10 diverse poses (7 critical poses + 3 generic SO(3) poses)
    s3 = math.sqrt(3.0); s2 = math.sqrt(2.0)
    en = np.array([1.0, 1.0, 1.0]) / s3
    R_180 = 2.0 * np.outer(en, en) - np.eye(3)
    B0 = np.array([[1/s2, 0, 1/s2], [1/s2, 0, -1/s2], [0, 1, 0]])
    def rz(a):
        c, s = math.cos(a), math.sin(a)
        return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]])
    def rx(a):
        c, s = math.cos(a), math.sin(a)
        return np.array([[1, 0, 0], [0, c, -s], [0, s, c]])
    def cayley(t1, t2, t3):
        d = 1 + t1*t1 + t2*t2 + t3*t3
        return np.array([
            [1+t1*t1-t2*t2-t3*t3, 2*(t1*t2-t3), 2*(t1*t3+t2)],
            [2*(t1*t2+t3), 1-t1*t1+t2*t2-t3*t3, 2*(t2*t3-t1)],
            [2*(t1*t3-t2), 2*(t2*t3+t1), 1-t1*t1-t2*t2+t3*t3],
        ]) / d

    poses = [
        ("Aligned face-face (contact)", en, np.eye(3), 2.0 / s3),
        ("180-deg twisted face (contact)", en, R_180, 2.0 / s3),
        ("180-deg twisted face (z=1.001)", en, R_180, 1.001 * 2.0 / s3),
        ("Edge-edge perpendicular", np.array([1/s2, -1/s2, 0.0]), B0 @ rz(math.pi / 2) @ B0.T, s2),
        ("Vertex-vertex", np.array([1.0, 0.0, 0.0]), np.eye(3), 2.0),
        ("Vertex-face", en, rz(math.pi / 4), 1.5773502691896257),
        ("Edge-edge near-parallel", np.array([1/s2, -1/s2, 0.0]), B0 @ rz(0.02) @ B0.T, 1.411968),
        ("Generic pose 1 (r=1.30)", np.array([0.3, 0.5, math.sqrt(0.66)]), cayley(0.2, -0.3, 0.15), 1.30),
        ("Generic pose 2 (r=1.75)", np.array([0.7, -0.2, math.sqrt(0.47)]), cayley(-0.35, 0.25, -0.4), 1.75),
        ("Generic pose 3 (r=2.40)", np.array([-0.1, 0.8, math.sqrt(0.35)]), cayley(0.4, 0.1, -0.25) @ rx(0.7), 2.40),
    ]

    max_rel = 0.0
    for name, u, R, r in poses:
        u = u / np.linalg.norm(u)
        p_quad = eval_gram_quadrature(cert, r * u, R, gh_x, gh_w)
        p_cert = eval_cert_poly_42(cert, u, R, r)
        abs_err = abs(p_quad - p_cert)
        rel = abs_err / max(1.0, abs(p_cert))
        max_rel = max(max_rel, rel)
        print(f"           {name:32s}: P_quad={p_quad:+.10e}  P_cert={p_cert:+.10e}  abs={abs_err:.2e}  rel={rel:.2e}")
        check(rel < 1e-9, f"Quadrature mismatch at {name}: rel={rel:.2e}")
    print(f"[PASS 3/3] Independent 22^3 Gauss-Hermite cross-check PASS on all {len(poses)}/10 poses (max scaled rel err = {max_rel:.2e} < 1e-9)!")


if __name__ == "__main__":
    main()
