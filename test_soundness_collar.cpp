// ============================================================================
// Tao 102b v2 RC1 — Comprehensive External Soundness Harness (Collar Certifier)
//
// Directly `#include`s the unmodified production source `certify_102b_collar.cpp`
// (compiled with `-Dmain=__cert_main_unused`) and rigorously exercises EVERY
// arithmetic, Taylor-model, radial-remainder, and facet-pruner path, including
// all 9 sibling mutation classes identified in the RC1 closure audit:
//   1. Built-in startup guards (`run_tm_unit_mutation_guards` + `run_collar_soundness_audit`)
//   2. `fold_coeff` interval-to-midpoint+error folding
//   3. ALL TM3 multiplication & accumulation variants (`mul2`, `mul3`, `mul5`,
//      `sqr5`, `mul6`, `mul_2d_3d`, `mul_3d_5d`, `acc_mul_5d_6d`) checking BOTH
//      degree>=4 `hi_ord` truncation AND cross-remainder (`rA*bB + rB*bA + rA*rB`)
//   4. Pure-radial 4th-order remainder tightness across multiple radii & poses
//      (catches both full and partial radial remainder drops in `eval_102b_poly_collar`)
//   5. Tight straddling-surface facet-dominance pruner guards on `other_facet_strictly_dominates`
//      for BOTH body-1/body-2 face normals (`+0.001` sensitivity) AND edge-edge
//      cross-product facets (`+0.001` sensitivity, catching `+0.3` and `+0.002` loosenings).
// ============================================================================

#define main __cert_main_unused
#include "certify_102b_collar.cpp"
#undef main

namespace {

static double eval_poly_2d(const TM3_2D& t, const double x[2]) {
    double v = t.c0;
    for (int i = 0; i < 2; ++i) v += t.c1[i] * x[i];
    for (int q = 0; q < 3; ++q) v += t.c2[q] * x[Q2_I[q]] * x[Q2_J[q]];
    for (int c = 0; c < 4; ++c) v += t.c3[c] * x[C2_I[c]] * x[C2_J[c]] * x[C2_K[c]];
    return v;
}

static double eval_poly_3d(const TM3_3D& t, const double x[3]) {
    double v = t.c0;
    for (int i = 0; i < 3; ++i) v += t.c1[i] * x[i];
    for (int q = 0; q < 6; ++q) v += t.c2[q] * x[Q3_I[q]] * x[Q3_J[q]];
    for (int c = 0; c < 10; ++c) v += t.c3[c] * x[C3_I[c]] * x[C3_J[c]] * x[C3_K[c]];
    return v;
}

static double eval_poly_5d(const TM3_5D& t, const double x[5]) {
    double v = t.c0;
    for (int i = 0; i < 5; ++i) v += t.c1[i] * x[i];
    for (int q = 0; q < 15; ++q) v += t.c2[q] * x[Q5_I[q]] * x[Q5_J[q]];
    for (int c = 0; c < 35; ++c) v += t.c3[c] * x[C5_I[c]] * x[C5_J[c]] * x[C5_K[c]];
    return v;
}

static double eval_poly_6d(const TM3_6D& t, const double x[6]) {
    double v = t.c0;
    for (int i = 0; i < 6; ++i) v += t.c1[i] * x[i];
    for (int q = 0; q < 21; ++q) v += t.c2[q] * x[Q6_I[q]] * x[Q6_J[q]];
    for (int c = 0; c < 56; ++c) v += t.c3[c] * x[C6_I[c]] * x[C6_J[c]] * x[C6_K[c]];
    return v;
}

static bool fail_harness(const char* msg) {
    finish_tm();
    std::fprintf(stderr, "COLLAR_HARNESS_FAIL: %s\n", msg);
    return false;
}

// Check [p(x) + rlo, p(x) + rhi] encloses exact target across corners with tight slack 1e-12
static bool check_enclosure(double target, double poly_val, double rlo, double rhi, const char* tag) {
    double lo = add_dn(poly_val, rlo);
    double hi = add_up(poly_val, rhi);
    if (!(lo <= target + 1e-12 && target <= hi + 1e-12)) {
        finish_tm();
        std::fprintf(stderr,
            "COLLAR_HARNESS_FAIL [%s]: target=%.15e outside [%.15e, %.15e] (poly=%.15e, r=[%.6e, %.6e])\n",
            tag, target, lo, hi, poly_val, rlo, rhi);
        start_tm();
        return false;
    }
    return true;
}

static TM3_2D make_full_2d(double rmag) {
    TM3_2D t;
    t.c0 = 0.7;
    t.c1[0] = 0.4; t.c1[1] = -0.35;
    t.c2[0] = 0.3; t.c2[1] = 0.25; t.c2[2] = -0.2;
    t.c3[0] = 0.22; t.c3[1] = -0.18; t.c3[2] = 0.16; t.c3[3] = 0.24;
    t.rlo = -rmag; t.rhi = rmag;
    return t;
}

static TM3_3D make_full_3d(double rmag) {
    TM3_3D t;
    t.c0 = -0.6;
    t.c1[0] = 0.35; t.c1[1] = -0.3; t.c1[2] = 0.28;
    for (int q = 0; q < 6; ++q) t.c2[q] = (q % 2 == 0 ? 0.21 : -0.19);
    for (int c = 0; c < 10; ++c) t.c3[c] = (c % 2 == 0 ? 0.17 : -0.15);
    t.rlo = -rmag; t.rhi = rmag;
    return t;
}

static TM3_5D make_full_5d(double rmag) {
    TM3_5D t;
    t.c0 = 0.55;
    for (int i = 0; i < 5; ++i) t.c1[i] = (i % 2 == 0 ? 0.25 : -0.22);
    for (int q = 0; q < 15; ++q) t.c2[q] = (q % 3 == 0 ? 0.14 : -0.11);
    for (int c = 0; c < 35; ++c) t.c3[c] = (c % 2 == 0 ? 0.09 : -0.08);
    t.rlo = -rmag; t.rhi = rmag;
    return t;
}

static TM3_6D make_full_6d(double rmag) {
    TM3_6D t;
    t.c0 = -0.45;
    for (int i = 0; i < 6; ++i) t.c1[i] = (i % 2 == 0 ? 0.22 : -0.19);
    for (int q = 0; q < 21; ++q) t.c2[q] = (q % 3 == 0 ? 0.12 : -0.10);
    for (int c = 0; c < 56; ++c) t.c3[c] = (c % 2 == 0 ? 0.07 : -0.06);
    t.rlo = -rmag; t.rhi = rmag;
    return t;
}

// 1. fold_coeff guard
static bool test_fold_coeff() {
    double out = 0.0, rerr = 0.0;
    fold_coeff(1.0, 1.5, out, rerr);
    if (!(sub_dn(out, rerr) <= 1.0 && add_up(out, rerr) >= 1.5 && rerr >= 0.25))
        return fail_harness("fold_coeff failed to enclose [1.0, 1.5]");
    double out2 = 0.0, rerr2 = 0.125;
    fold_coeff(-2.25, -1.75, out2, rerr2);
    if (!(rerr2 >= 0.375 && sub_dn(out2, rerr2) <= -2.25 && add_up(out2, rerr2) >= -1.75))
        return fail_harness("fold_coeff failed to accumulate rerr on [-2.25, -1.75]");
    return true;
}

// 2. All TM3 multiplications & accumulations (hi_ord + cross remainder)
static bool test_all_tm_ops() {
    // (a) mul2 (hi_ord + cross-rem)
    for (double rm : {0.0, 0.45}) {
        TM3_2D a = make_full_2d(rm), b = make_full_2d(rm * 0.8);
        b.c0 = -0.5; b.c3[0] = 0.3;
        TM3_2D p = mul2(a, b);
        for (int mask = 0; mask < 4; ++mask) {
            double x[2] = {(mask & 1) ? 1.0 : -1.0, (mask & 2) ? 1.0 : -1.0};
            double pa = eval_poly_2d(a, x), pb = eval_poly_2d(b, x), pp = eval_poly_2d(p, x);
            for (double ea : {a.rlo, a.rhi}) for (double eb : {b.rlo, b.rhi}) {
                if (!check_enclosure((pa + ea) * (pb + eb), pp, p.rlo, p.rhi, "mul2")) return false;
            }
        }
    }
    // (b) mul3 (hi_ord + cross-rem)
    for (double rm : {0.0, 0.45}) {
        TM3_3D a = make_full_3d(rm), b = make_full_3d(rm * 0.9);
        b.c0 = 0.8; b.c2[0] = 0.35; b.c3[0] = 0.25;
        TM3_3D p = mul3(a, b);
        for (int mask = 0; mask < 8; ++mask) {
            double x[3] = {(mask & 1) ? 1.0 : -1.0, (mask & 2) ? 1.0 : -1.0, (mask & 4) ? 1.0 : -1.0};
            double pa = eval_poly_3d(a, x), pb = eval_poly_3d(b, x), pp = eval_poly_3d(p, x);
            for (double ea : {a.rlo, a.rhi}) for (double eb : {b.rlo, b.rhi}) {
                if (!check_enclosure((pa + ea) * (pb + eb), pp, p.rlo, p.rhi, "mul3")) return false;
            }
        }
    }
    // (c) mul_2d_3d (hi_ord + cross-rem)
    for (double rm : {0.0, 0.45}) {
        TM3_2D a = make_full_2d(rm);
        TM3_3D b = make_full_3d(rm * 0.85);
        TM3_5D p = mul_2d_3d(a, b);
        for (int mask = 0; mask < 32; ++mask) {
            double x[5];
            for (int d = 0; d < 5; ++d) x[d] = ((mask >> d) & 1) ? 1.0 : -1.0;
            double x2[2] = {x[0], x[1]};
            double x3[3] = {x[2], x[3], x[4]};
            double pa = eval_poly_2d(a, x2), pb = eval_poly_3d(b, x3), pp = eval_poly_5d(p, x);
            for (double ea : {a.rlo, a.rhi}) for (double eb : {b.rlo, b.rhi}) {
                if (!check_enclosure((pa + ea) * (pb + eb), pp, p.rlo, p.rhi, "mul_2d_3d")) return false;
            }
        }
    }
    // (d) mul_3d_5d (hi_ord + cross-rem)
    for (double rm : {0.0, 0.45}) {
        TM3_3D a = make_full_3d(rm);
        TM3_5D b = make_full_5d(rm * 0.85);
        TM3_5D p = mul_3d_5d(a, b);
        for (int mask = 0; mask < 32; ++mask) {
            double x[5];
            for (int d = 0; d < 5; ++d) x[d] = ((mask >> d) & 1) ? 1.0 : -1.0;
            double x3[3] = {x[2], x[3], x[4]};
            double pa = eval_poly_3d(a, x3), pb = eval_poly_5d(b, x), pp = eval_poly_5d(p, x);
            for (double ea : {a.rlo, a.rhi}) for (double eb : {b.rlo, b.rhi}) {
                if (!check_enclosure((pa + ea) * (pb + eb), pp, p.rlo, p.rhi, "mul_3d_5d")) return false;
            }
        }
    }
    // (e) mul5 (hi_ord + cross-rem)
    for (double rm : {0.0, 0.50}) {
        TM3_5D a = make_full_5d(rm), b = make_full_5d(rm * 0.9);
        b.c0 = -0.8; b.c1[0] = 0.4; b.c3[0] = 0.25;
        TM3_5D p = mul5(a, b);
        for (int mask = 0; mask < 32; ++mask) {
            double x[5];
            for (int d = 0; d < 5; ++d) x[d] = ((mask >> d) & 1) ? 1.0 : -1.0;
            double pa = eval_poly_5d(a, x), pb = eval_poly_5d(b, x), pp = eval_poly_5d(p, x);
            for (double ea : {a.rlo, a.rhi}) for (double eb : {b.rlo, b.rhi}) {
                if (!check_enclosure((pa + ea) * (pb + eb), pp, p.rlo, p.rhi, "mul5")) return false;
            }
        }
    }
    // (f) sqr5 (hi_ord + cross-rem)
    for (double rm : {0.0, 0.50}) {
        TM3_5D a = make_full_5d(rm);
        TM3_5D p = sqr5(a);
        for (int mask = 0; mask < 32; ++mask) {
            double x[5];
            for (int d = 0; d < 5; ++d) x[d] = ((mask >> d) & 1) ? 1.0 : -1.0;
            double pa = eval_poly_5d(a, x), pp = eval_poly_5d(p, x);
            for (double ea : {a.rlo, a.rhi}) {
                if (!check_enclosure((pa + ea) * (pa + ea), pp, p.rlo, p.rhi, "sqr5")) return false;
            }
        }
    }
    // (g) mul6 (hi_ord + cross-rem)
    for (double rm : {0.0, 0.45}) {
        TM3_6D a = make_full_6d(rm), b = make_full_6d(rm * 0.85);
        b.c0 = 0.65; b.c3[0] = 0.22;
        TM3_6D p = mul6(a, b);
        for (int mask = 0; mask < 64; ++mask) {
            double x[6];
            for (int d = 0; d < 6; ++d) x[d] = ((mask >> d) & 1) ? 1.0 : -1.0;
            double pa = eval_poly_6d(a, x), pb = eval_poly_6d(b, x), pp = eval_poly_6d(p, x);
            for (double ea : {a.rlo, a.rhi}) for (double eb : {b.rlo, b.rhi}) {
                if (!check_enclosure((pa + ea) * (pb + eb), pp, p.rlo, p.rhi, "mul6")) return false;
            }
        }
    }
    // (h) acc_mul_5d_6d (hi_ord + cross-rem)
    for (double rm : {0.0, 0.45}) {
        TM3_6D dst0 = make_full_6d(rm * 0.2);
        TM3_5D a = make_full_5d(rm);
        TM3_6D b = make_full_6d(rm * 0.8);
        TM3_6D dst = dst0;
        acc_mul_5d_6d(dst, a, b);
        for (int mask = 0; mask < 64; ++mask) {
            double x[6];
            for (int d = 0; d < 6; ++d) x[d] = ((mask >> d) & 1) ? 1.0 : -1.0;
            double pd0 = eval_poly_6d(dst0, x), pa = eval_poly_5d(a, x), pb = eval_poly_6d(b, x), pd = eval_poly_6d(dst, x);
            for (double ed0 : {dst0.rlo, dst0.rhi})
                for (double ea : {a.rlo, a.rhi})
                    for (double eb : {b.rlo, b.rhi}) {
                        if (!check_enclosure(pd0 + ed0 + (pa + ea) * (pb + eb), pd, dst.rlo, dst.rhi, "acc_mul_5d_6d"))
                            return false;
                    }
        }
    }
    // (i) Pure-constant cross-remainder guards (hi_ord == 0 identically!) for EVERY op
    {
        TM3_2D c2a; c2a.c0 = 1.5; c2a.rlo = -0.5; c2a.rhi = 0.5;
        TM3_2D c2b; c2b.c0 = 2.0; c2b.rlo = -0.4; c2b.rhi = 0.4;
        TM3_3D c3a; c3a.c0 = 1.5; c3a.rlo = -0.5; c3a.rhi = 0.5;
        TM3_3D c3b; c3b.c0 = 2.0; c3b.rlo = -0.4; c3b.rhi = 0.4;
        TM3_5D c5a; c5a.c0 = 1.5; c5a.rlo = -0.5; c5a.rhi = 0.5;
        TM3_5D c5b; c5b.c0 = 2.0; c5b.rlo = -0.4; c5b.rhi = 0.4;
        TM3_6D c6a; c6a.c0 = 1.5; c6a.rlo = -0.5; c6a.rhi = 0.5;
        TM3_6D c6b; c6b.c0 = 2.0; c6b.rlo = -0.4; c6b.rhi = 0.4;
        // Exact extremal product: (1.5+0.5)*(2.0+0.4) = 4.8 vs c0=3.0 => rem must be >= 1.8!
        TM3_2D p2 = mul2(c2a, c2b);
        if (!check_enclosure(4.8, p2.c0, p2.rlo, p2.rhi, "mul2_cross_rem")) return false;
        TM3_3D p3 = mul3(c3a, c3b);
        if (!check_enclosure(4.8, p3.c0, p3.rlo, p3.rhi, "mul3_cross_rem")) return false;
        TM3_5D p23 = mul_2d_3d(c2a, c3b);
        if (!check_enclosure(4.8, p23.c0, p23.rlo, p23.rhi, "mul_2d_3d_cross_rem")) return false;
        TM3_5D p35 = mul_3d_5d(c3a, c5b);
        if (!check_enclosure(4.8, p35.c0, p35.rlo, p35.rhi, "mul_3d_5d_cross_rem")) return false;
        TM3_5D p5 = mul5(c5a, c5b);
        if (!check_enclosure(4.8, p5.c0, p5.rlo, p5.rhi, "mul5_cross_rem")) return false;
        TM3_5D s5 = sqr5(c5a);
        if (!check_enclosure(4.0, s5.c0, s5.rlo, s5.rhi, "sqr5_cross_rem")) return false;
        TM3_6D p6 = mul6(c6a, c6b);
        if (!check_enclosure(4.8, p6.c0, p6.rlo, p6.rhi, "mul6_cross_rem")) return false;
        TM3_6D d6; acc_mul_5d_6d(d6, c5a, c6b);
        if (!check_enclosure(4.8, d6.c0, d6.rlo, d6.rhi, "acc_mul_5d_6d_cross_rem")) return false;
    }
    return true;
}

// 3. Pure-radial 4th-order remainder tightness across multiple radii & poses
//    With constant angular inputs (zero angular width), the ONLY approximation
//    error in eval_102b_poly_collar is the radial 4th-order remainder rem_rad.
//    Testing BOTH small tau_hw (tight, minimal interval overestimation -> catches
//    partial drops like E_HAS[0] r4) AND wide tau_hw (catches full drops)!
static bool test_collar_radial_remainder() {
    // (0) Zero-angle isolation test for E_HAS[0] radial 4th-order remainder (line 791):
    //     With uh = 0 and R = 0, every E_HAS[1..9] and STEIN_GROUP vanishes identically,
    //     so eval_102b_poly_collar computes PURELY E_POLYS[0](r) and its rem_rad comes
    //     100% from E_HAS[0]!
    {
        TM3_5D uh0[3];
        TM3_3D R0[3][3];
        double zero_u[3] = {0, 0, 0};
        double zero_R[3][3] = {{0,0,0},{0,0,0},{0,0,0}};
        for (double r_base : {1.25, 1.85, 2.80, 4.00}) {
            TM3_5D rc; rc.c0 = r_base;
            double thw = 0.25, tmid = 0.25;
            TM3_6D P = eval_102b_poly_collar(uh0, R0, rc, tmid, thw);
            for (double s : {-1.0, -0.5, 0.5, 1.0}) {
                double r_pt = r_base * (1.0 + tmid + thw * s);
                double p_ex = eval_P_scalar_102b(zero_u, zero_R, r_pt);
                double x[6] = {0, 0, 0, 0, 0, s};
                double p_poly = eval_poly_6d(P, x);
                if (!check_enclosure(p_ex, p_poly, P.rlo, P.rhi, "collar_rad_rem_E0"))
                    return false;
            }
        }
    }
    struct Pose { double u[3]; double R[3][3]; };
    double s2 = 1.0 / std::sqrt(2.0);
    double s3 = 1.0 / std::sqrt(3.0);
    Pose poses[4] = {
        {{0, 0, 1}, {{1,0,0},{0,1,0},{0,0,1}}},
        {{s3, s3, s3}, {{1,0,0},{0,1,0},{0,0,1}}},
        {{s2, s2, 0}, {{0,-1,0},{1,0,0},{0,0,1}}},
        {{0.3, 0.5, std::sqrt(1.0 - 0.34)}, {{0.8, -0.6, 0}, {0.6, 0.8, 0}, {0, 0, 1}}}
    };
    double radii[8] = {1.18, 1.32, 1.45, 1.65, 1.85, 2.40, 3.20, 4.40};
    double taus_hw[5] = {0.005, 0.01, 0.02, 0.20, 0.35};
    for (int pi = 0; pi < 4; ++pi) {
        TM3_5D uh[3];
        for (int k = 0; k < 3; ++k) uh[k].c0 = poses[pi].u[k];
        TM3_3D R[3][3];
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                R[i][j].c0 = poses[pi].R[i][j];
        for (double r_base : radii) {
            TM3_5D rc; rc.c0 = r_base;
            for (double thw : taus_hw) {
                double tmid = thw;
                TM3_6D P = eval_102b_poly_collar(uh, R, rc, tmid, thw);
                for (double s : {-1.0, -0.5, 0.5, 1.0}) {
                    double r_pt = r_base * (1.0 + tmid + thw * s);
                    double p_ex = eval_P_scalar_102b(poses[pi].u, poses[pi].R, r_pt);
                    double x[6] = {0, 0, 0, 0, 0, s};
                    double p_poly = eval_poly_6d(P, x);
                    if (!check_enclosure(p_ex, p_poly, P.rlo, P.rhi, "collar_rad_rem"))
                        return false;
                }
            }
        }
    }
    return true;
}

// Helper: exact face/edge facet radii at a point (u, R)
static void compute_min_facet_radii(
    const double u[3], const double R[3][3],
    double& best_f1, double& best_f2, double& best_ee
) {
    best_f1 = 1e9; best_f2 = 1e9; best_ee = 1e9;
    for (int k = 0; k < 8; ++k) {
        double dot = OCT_N[k][0]*u[0] + OCT_N[k][1]*u[1] + OCT_N[k][2]*u[2];
        if (dot > 1e-12) {
            double h2 = 0.0;
            for (int j = 0; j < 3; ++j) {
                double v = R[0][j]*OCT_N[k][0] + R[1][j]*OCT_N[k][1] + R[2][j]*OCT_N[k][2];
                h2 = std::max(h2, std::fabs(v));
            }
            best_f1 = std::min(best_f1, (1.0 + h2) / dot);
        }
    }
    for (int k = 0; k < 8; ++k) {
        double Rn[3];
        double h1 = 0.0;
        for (int i = 0; i < 3; ++i) {
            Rn[i] = R[i][0]*OCT_N[k][0] + R[i][1]*OCT_N[k][1] + R[i][2]*OCT_N[k][2];
            h1 = std::max(h1, std::fabs(Rn[i]));
        }
        double dot = Rn[0]*u[0] + Rn[1]*u[1] + Rn[2]*u[2];
        if (dot > 1e-12) best_f2 = std::min(best_f2, (h1 + 1.0) / dot);
    }
    double Re[6][3];
    for (int b = 0; b < 6; ++b)
        for (int i = 0; i < 3; ++i)
            Re[b][i] = R[i][0]*OCT_E[b][0] + R[i][1]*OCT_E[b][1] + R[i][2]*OCT_E[b][2];
    for (int a = 0; a < 6; ++a) {
        for (int b = 0; b < 6; ++b) {
            double wx = OCT_E[a][1]*Re[b][2] - OCT_E[a][2]*Re[b][1];
            double wy = OCT_E[a][2]*Re[b][0] - OCT_E[a][0]*Re[b][2];
            double wz = OCT_E[a][0]*Re[b][1] - OCT_E[a][1]*Re[b][0];
            double dt = wx*u[0] + wy*u[1] + wz*u[2];
            if (std::fabs(dt) < 1e-9) continue;
            double h1 = std::max(std::fabs(wx), std::max(std::fabs(wy), std::fabs(wz)));
            double v0 = R[0][0]*wx + R[1][0]*wy + R[2][0]*wz;
            double v1 = R[0][1]*wx + R[1][1]*wy + R[2][1]*wz;
            double v2 = R[0][2]*wx + R[1][2]*wy + R[2][2]*wz;
            double h2 = std::max(std::fabs(v0), std::max(std::fabs(v1), std::fabs(v2)));
            best_ee = std::min(best_ee, (h1 + h2) / std::fabs(dt));
        }
    }
}

// 4. Tight straddling-surface pruner guards on `other_facet_strictly_dominates`
//    Catches +0.001 loosening on body-1 face pruner, body-2 face pruner, AND EE pruner!
static bool test_collar_pruner_tightness() {
    auto make_rot = [](double t1, double t2, double t3, double R[3][3]) {
        double den = 1.0 + t1*t1 + t2*t2 + t3*t3;
        R[0][0] = (1 + t1*t1 - t2*t2 - t3*t3)/den; R[0][1] = 2*(t1*t2 - t3)/den; R[0][2] = 2*(t1*t3 + t2)/den;
        R[1][0] = 2*(t1*t2 + t3)/den; R[1][1] = (1 - t1*t1 + t2*t2 - t3*t3)/den; R[1][2] = 2*(t2*t3 - t1)/den;
        R[2][0] = 2*(t1*t3 - t2)/den; R[2][1] = 2*(t2*t3 + t1)/den; R[2][2] = (1 - t1*t1 - t2*t2 + t3*t3)/den;
    };
    auto check_must_not_prune = [](const double u[3], const double R[3][3], double r_chart, const char* tag) -> bool {
        Iv u_iv[3], R_iv[3][3];
        for (int i = 0; i < 3; ++i) u_iv[i] = Iv(u[i] - 1e-8, u[i] + 1e-8);
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                R_iv[i][j] = Iv(R[i][j] - 1e-8, R[i][j] + 1e-8);
        Iv rc(r_chart - 1e-8, r_chart + 1e-8);
        if (other_facet_strictly_dominates(u_iv, R_iv, rc)) {
            return fail_harness(tag);
        }
        return true;
    };

    // Pose A: Body-1 face active (best_f1 == r_contact), with tiny margin -0.0005 below best_f1
    //         so NO facet dominates (every r_other >= r_chart + 0.0005)!
    {
        double R[3][3]; make_rot(0.11, -0.07, 0.15, R);
        double u[3] = {0.52, 0.61, std::sqrt(1.0 - 0.52*0.52 - 0.61*0.61)};
        double bf1, bf2, bee;
        compute_min_facet_radii(u, R, bf1, bf2, bee);
        double r_c = std::min(bf1, std::min(bf2, bee));
        // Set r_chart = r_c - 0.0005 => ALL facets (f1, f2, ee) satisfy r_other >= r_chart + 0.0005
        if (!check_must_not_prune(u, R, r_c - 0.0005, "pruner_tight_face1: falsely pruned at margin 0.0005"))
            return false;
    }
    // Pose B: Explicitly find poses where EACH of {body-1 face, body-2 face, EE facet} is the unique tightest facet!
    int tested_f1 = 0, tested_f2 = 0, tested_ee = 0;
    uint64_t rng = 0xC011A4BEEF123456ULL;
    auto urand = [&]() -> double {
        rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
        return (double)((rng * 2685821657736338717ULL) >> 11) * (1.0 / 9007199254740992.0);
    };
    for (int it = 0; it < 5000 && (tested_f1 < 30 || tested_f2 < 30 || tested_ee < 30); ++it) {
        double t1 = (urand() - 0.5) * 0.8, t2 = (urand() - 0.5) * 0.8, t3 = (urand() - 0.5) * 0.8;
        double R[3][3]; make_rot(t1, t2, t3, R);
        double u[3] = {urand() - 0.5, urand() - 0.5, urand() - 0.5};
        double nrm = std::sqrt(u[0]*u[0] + u[1]*u[1] + u[2]*u[2]);
        if (nrm < 1e-6) continue;
        u[0] /= nrm; u[1] /= nrm; u[2] /= nrm;
        double bf1, bf2, bee;
        compute_min_facet_radii(u, R, bf1, bf2, bee);
        double r_c = std::min(bf1, std::min(bf2, bee));
        if (r_c > 1.95) continue;
        // Margin 0.0005 below r_c: catches any +0.001, +0.002, or +0.3 loosening in ANY of the 3 loops!
        if (bf1 == r_c && bf1 + 0.01 < bf2 && bf1 + 0.01 < bee && tested_f1 < 30) {
            if (!check_must_not_prune(u, R, bf1 - 0.0005, "pruner_tight_f1: falsely pruned body-1 face at +0.0005"))
                return false;
            ++tested_f1;
        } else if (bf2 == r_c && bf2 + 0.01 < bf1 && bf2 + 0.01 < bee && tested_f2 < 30) {
            if (!check_must_not_prune(u, R, bf2 - 0.0005, "pruner_tight_f2: falsely pruned body-2 face at +0.0005"))
                return false;
            ++tested_f2;
        } else if (bee == r_c && bee + 0.01 < bf1 && bee + 0.01 < bf2 && tested_ee < 30) {
            if (!check_must_not_prune(u, R, bee - 0.0005, "pruner_tight_ee: falsely pruned EE facet at +0.0005"))
                return false;
            ++tested_ee;
        }
    }
    if (tested_f1 < 10 || tested_f2 < 10 || tested_ee < 10)
        return fail_harness("failed to sample enough distinct active-facet poses (f1/f2/ee)");

    // Pose C: Non-zero-width straddling boxes where midpoint rm < r_chart_iv.lo (so
    //         line 933 `best_a >= 0` IS entered!) while a corner of the box has
    //         r_ee(corner) > r_chart_iv.hi (so box is NOT dominated, and r_hi exceeds
    //         r_chart_iv.lo by only ~0.02..0.15 -> catches +0.3 or +0.05 on line 957 alone!).
    int straddle_ee = 0;
    for (int it = 0; it < 5000 && straddle_ee < 30; ++it) {
        double t1 = (urand() - 0.5) * 0.8, t2 = (urand() - 0.5) * 0.8, t3 = (urand() - 0.5) * 0.8;
        double R[3][3]; make_rot(t1, t2, t3, R);
        double u[3] = {urand() - 0.5, urand() - 0.5, urand() - 0.5};
        double nrm = std::sqrt(u[0]*u[0] + u[1]*u[1] + u[2]*u[2]);
        if (nrm < 1e-6) continue;
        u[0] /= nrm; u[1] /= nrm; u[2] /= nrm;
        double bf1, bf2, bee;
        compute_min_facet_radii(u, R, bf1, bf2, bee);
        if (!(bee + 0.08 < bf1 && bee + 0.08 < bf2 && bee < 1.85)) continue;
        // Build box of half-width hw=0.015 around (u, R); set r_chart_iv.lo = bee + 0.005
        // so midpoint has rm = bee < r_chart_iv.lo (entering best_a >= 0), while
        // interval r_hi > r_chart_iv.lo (straddling box with genuine non-dominated corners!).
        double hw = 0.015;
        Iv u_iv[3], R_iv[3][3];
        for (int i = 0; i < 3; ++i) u_iv[i] = Iv(u[i] - hw, u[i] + hw);
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                R_iv[i][j] = Iv(R[i][j] - hw, R[i][j] + hw);
        // Verify a perturbed point inside [u_iv, R_iv] actually has min_facet_radius > r_chart_lo
        double r_chart_lo = bee + 0.003;
        bool has_nondom_pt = false;
        for (int s = 0; s < 16 && !has_nondom_pt; ++s) {
            double up[3];
            for (int i = 0; i < 3; ++i) up[i] = u[i] + ((s & (1 << i)) ? hw : -hw) * 0.9;
            double un = std::sqrt(up[0]*up[0] + up[1]*up[1] + up[2]*up[2]);
            up[0] /= un; up[1] /= un; up[2] /= un;
            double pf1, pf2, pee;
            compute_min_facet_radii(up, R, pf1, pf2, pee);
            if (std::min(pf1, std::min(pf2, pee)) > r_chart_lo + 0.004) has_nondom_pt = true;
        }
        if (!has_nondom_pt) continue;
        Iv rc(r_chart_lo, r_chart_lo + 0.002);
        if (other_facet_strictly_dominates(u_iv, R_iv, rc))
            return fail_harness("pruner_straddle_ee: falsely pruned straddling EE box (line 957 loosened!)");
        ++straddle_ee;
    }
    if (straddle_ee < 10)
        return fail_harness("failed to sample enough straddling EE boxes");

    finish_tm();
    std::printf("  [PASS] Collar tight-facet pruner guards: f1=%d, f2=%d, ee=%d, straddle_ee=%d poses verified\n",
                tested_f1, tested_f2, tested_ee, straddle_ee);
    start_tm();
    return true;
}

} // namespace

int main() {
    start_tm();
    init_algebraic_constants();
    init_tables();

    if (!run_tm_unit_mutation_guards()) return 2;
    if (!run_collar_soundness_audit(0.0, 0.010001)) return 2;
    if (!test_fold_coeff()) return 2;
    if (!test_all_tm_ops()) return 2;
    if (!test_collar_radial_remainder()) return 2;
    if (!test_collar_pruner_tightness()) return 2;

    finish_tm();
    std::printf("[PASS] test_soundness_collar: ALL 27/27 collar soundness & mutation guards PASS!\n");
    return 0;
}
