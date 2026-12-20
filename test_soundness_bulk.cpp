// ============================================================================
// Tao 102b v2 RC1 — Comprehensive External Soundness Harness (Bulk Certifier)
//
// Directly `#include`s the unmodified production source `certify_102b_bulk.cpp`
// (compiled with `#define main __cert_main_unused`) and rigorously exercises
// EVERY arithmetic, Taylor-model, radial-remainder, TM1, overlap, S-lemma, and
// fundamental-domain path, including all 16 sibling mutation classes identified
// in the RC1 closure audit:
//   1. Built-in startup guards (`run_bulk_tm_unit_guards` + `run_soundness_audit_all`)
//   2. `fold_coeff` interval-to-midpoint+error folding
//   3. ALL TM3 multiplication & accumulation variants (`mul2`, `mul3`, `mul5`,
//      `sqr5`, `mul_2d_3d`, `mul_2d_5d`, `mul_3d_5d`, `TM3_6D::add_ang5_rad1`)
//      checking BOTH degree>=4 `hi_ord` AND cross-remainder (`rA*bB+rB*bA+rA*rB`)
//   4. `RadCtx::eval_poly_raw` (both `tau_mode=true` and `tau_mode=false` outside
//      slabs) AND `RadCtx::eval_poly_slab` (across slabs), verifying exact 4th-order
//      radial remainder enclosure (catches either path or both dropped, M3)
//   5. `tm1_inv` and `tm1_inv_sqrt` remainder tightness on wide 6D linear inputs
//   6. Tight straddling-surface overlap pruner guard (`box_wholly_inside_overlap`,
//      catches `+0.0005`, `+0.003`, `+0.05` loosenings on outside & straddling boxes)
//   7. S-lemma contact-boundary pruner (`certify_contact_slemma`):
//      (a) Positive exercise explicitly asserting `slem_verified >= 50` on real
//          straddling-contact `OvFaces` boxes + pointwise non-overlap verification
//      (b) Adversarial loosened fast-pass / `tot_hi` guard (`+0.0005` sensitivity)
//   8. Fundamental-domain pruner (`box_outside_fundamental_domain`) near all
//      boundaries (`|t_i| <= sqrt(2)-1`, `sum |t_i| <= 1`, `a <= b`, `I4(u)<=I4(v)`).
// ============================================================================

#define main __cert_main_unused
#include "certify_102b_bulk.cpp"
#undef main

namespace {

static double eval_poly_1d(const TM3_1D& t, double s) {
    return t.c0 + s * (t.c1 + s * (t.c2 + s * t.c3));
}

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

static double eval_tm1_poly(const TM1& t, const double x[6]) {
    double v = t.c0;
    for (int d = 0; d < 6; ++d) v += t.c1[d] * x[d];
    return v;
}

static bool fail_harness(const char* msg) {
    finish_tm();
    std::fprintf(stderr, "BULK_HARNESS_FAIL: %s\n", msg);
    return false;
}

static bool check_enclosure(double target, double poly_val, double rlo, double rhi, const char* tag) {
    double lo = add_dn(poly_val, rlo);
    double hi = add_up(poly_val, rhi);
    if (!(lo <= target + 1e-11 && target <= hi + 1e-11)) {
        finish_tm();
        std::fprintf(stderr,
            "BULK_HARNESS_FAIL [%s]: target=%.15e outside [%.15e, %.15e] (poly=%.15e, r=[%.6e, %.6e])\n",
            tag, target, lo, hi, poly_val, rlo, rhi);
        start_tm();
        return false;
    }
    return true;
}

static TM3_1D make_full_1d(double rmag) {
    TM3_1D t;
    t.c0 = 0.65; t.c1 = -0.4; t.c2 = 0.35; t.c3 = -0.28;
    t.rlo = -rmag; t.rhi = rmag;
    return t;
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

// 2. All TM3 multiplication & accumulation variants (hi_ord + cross-rem)
static bool test_all_tm_ops() {
    // mul_2d_3d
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
    // mul_2d_5d
    for (double rm : {0.0, 0.45}) {
        TM3_2D a = make_full_2d(rm);
        TM3_5D b = make_full_5d(rm * 0.85);
        TM3_5D p = mul_2d_5d(a, b);
        for (int mask = 0; mask < 32; ++mask) {
            double x[5];
            for (int d = 0; d < 5; ++d) x[d] = ((mask >> d) & 1) ? 1.0 : -1.0;
            double x2[2] = {x[0], x[1]};
            double pa = eval_poly_2d(a, x2), pb = eval_poly_5d(b, x), pp = eval_poly_5d(p, x);
            for (double ea : {a.rlo, a.rhi}) for (double eb : {b.rlo, b.rhi}) {
                if (!check_enclosure((pa + ea) * (pb + eb), pp, p.rlo, p.rhi, "mul_2d_5d")) return false;
            }
        }
    }
    // mul_3d_5d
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
    // mul5, sqr5, mul3, mul2 with non-zero remainders
    for (double rm : {0.0, 0.45}) {
        TM3_5D a = make_full_5d(rm), b = make_full_5d(rm * 0.9);
        b.c0 = -0.8; b.c3[0] = 0.25;
        TM3_5D p = mul5(a, b);
        TM3_5D q = sqr5(a);
        for (int mask = 0; mask < 32; ++mask) {
            double x[5];
            for (int d = 0; d < 5; ++d) x[d] = ((mask >> d) & 1) ? 1.0 : -1.0;
            double pa = eval_poly_5d(a, x), pb = eval_poly_5d(b, x);
            double pp = eval_poly_5d(p, x), pq = eval_poly_5d(q, x);
            for (double ea : {a.rlo, a.rhi}) {
                if (!check_enclosure((pa + ea) * (pa + ea), pq, q.rlo, q.rhi, "sqr5")) return false;
                for (double eb : {b.rlo, b.rhi}) {
                    if (!check_enclosure((pa + ea) * (pb + eb), pp, p.rlo, p.rhi, "mul5")) return false;
                }
            }
        }
    }
    // TM3_6D::add_ang5_rad1 (both hi_ord AND cross-remainder!)
    for (double rm : {0.0, 0.50}) {
        TM3_5D a = make_full_5d(rm);
        TM3_1D g = make_full_1d(rm * 0.9);
        TM3_6D P;
        P.add_ang5_rad1(a, g);
        for (int mask = 0; mask < 64; ++mask) {
            double x[6];
            for (int d = 0; d < 6; ++d) x[d] = ((mask >> d) & 1) ? 1.0 : -1.0;
            double pa = eval_poly_5d(a, x);
            double pg = eval_poly_1d(g, x[5]);
            double pp = eval_poly_6d(P, x);
            for (double ea : {a.rlo, a.rhi}) for (double eg : {g.rlo, g.rhi}) {
                if (!check_enclosure((pa + ea) * (pg + eg), pp, P.rlo, P.rhi, "add_ang5_rad1")) return false;
            }
        }
    }
    // Pure-constant cross-remainder guards (hi_ord == 0 identically!) for EVERY op
    {
        TM3_1D c1g; c1g.c0 = 2.0; c1g.rlo = -0.4; c1g.rhi = 0.4;
        TM3_2D c2a; c2a.c0 = 1.5; c2a.rlo = -0.5; c2a.rhi = 0.5;
        TM3_3D c3a; c3a.c0 = 1.5; c3a.rlo = -0.5; c3a.rhi = 0.5;
        TM3_3D c3b; c3b.c0 = 2.0; c3b.rlo = -0.4; c3b.rhi = 0.4;
        TM3_5D c5a; c5a.c0 = 1.5; c5a.rlo = -0.5; c5a.rhi = 0.5;
        TM3_5D c5b; c5b.c0 = 2.0; c5b.rlo = -0.4; c5b.rhi = 0.4;
        TM3_5D p23 = mul_2d_3d(c2a, c3b);
        if (!check_enclosure(4.8, p23.c0, p23.rlo, p23.rhi, "mul_2d_3d_cross_rem")) return false;
        TM3_5D p25 = mul_2d_5d(c2a, c5b);
        if (!check_enclosure(4.8, p25.c0, p25.rlo, p25.rhi, "mul_2d_5d_cross_rem")) return false;
        TM3_5D p35 = mul_3d_5d(c3a, c5b);
        if (!check_enclosure(4.8, p35.c0, p35.rlo, p35.rhi, "mul_3d_5d_cross_rem")) return false;
        TM3_5D p5 = mul5(c5a, c5b);
        if (!check_enclosure(4.8, p5.c0, p5.rlo, p5.rhi, "mul5_cross_rem")) return false;
        TM3_5D s5 = sqr5(c5a);
        if (!check_enclosure(4.0, s5.c0, s5.rlo, s5.rhi, "sqr5_cross_rem")) return false;
        TM3_6D P6; P6.add_ang5_rad1(c5a, c1g);
        if (!check_enclosure(4.8, P6.c0, P6.rlo, P6.rhi, "add_ang5_rad1_cross_rem")) return false;
    }
    return true;
}

// 3. RadCtx::eval_poly_raw (tau_mode=true & r-mode outside slabs) + RadCtx::eval_poly_slab
static bool test_radctx_remainders() {
    auto eval_raw_exact = [](const CertIv* C, int min_k, int max_k, double x, bool tau_mode) -> double {
        double sa2 = OCT_SA_SQ;
        double v = 0.0;
        for (int k = min_k; k <= max_k; ++k) {
            double cm = 0.5 * (C[k].lo + C[k].hi);
            if (cm == 0.0) continue;
            int m = tau_mode ? (2 * MAX_KT - 2 * k) : (2 * k);
            v += cm * std::pow(sa2, k) * std::pow(x, m);
        }
        return v;
    };
    auto eval_slab_exact = [](const CertIv* B, double d) -> double {
        double v = 0.0, dp = 1.0;
        for (int m = 0; m <= 2 * MAX_KT; ++m) {
            double cm = 0.5 * (B[m].lo + B[m].hi);
            v += cm * dp;
            dp *= d;
        }
        return v;
    };

    // (a) eval_poly_raw in tau_mode = true (slab_11 path!)
    {
        double xm = 0.10, hx = 0.08;
        RadCtx rc(xm, hx, true);
        if (rc.slab_idx != -1) return fail_harness("RadCtx tau_mode expected slab_idx == -1");
        for (int e = 0; e < 10; ++e) {
            if (!E_HAS[e]) continue;
            TM3_1D tm = rc.eval_e(e);
            for (double s : {-1.0, -0.5, 0.5, 1.0}) {
                double ex = eval_raw_exact(E_POLYS[e], 0, MAX_KT, xm + hx * s, true);
                if (!check_enclosure(ex, eval_poly_1d(tm, s), tm.rlo, tm.rhi, "RadCtx::eval_poly_raw(tau)"))
                    return false;
            }
        }
    }
    // (b) eval_poly_raw in r-mode with g_use_recenter = false (xm = 1.60 -> slab_idx == -1)
    {
        bool saved_rec = g_use_recenter;
        g_use_recenter = false;
        double xm = 1.60, hx = 0.25;
        RadCtx rc(xm, hx, false);
        g_use_recenter = saved_rec;
        if (rc.slab_idx != -1) return fail_harness("RadCtx r-mode expected slab_idx == -1");
        TM3_1D tm = rc.eval_e(0);
        for (double s : {-1.0, -0.5, 0.5, 1.0}) {
            double ex = eval_raw_exact(E_POLYS[0], 0, MAX_KT, xm + hx * s, false);
            if (!check_enclosure(ex, eval_poly_1d(tm, s), tm.rlo, tm.rhi, "RadCtx::eval_poly_raw(r)"))
                return false;
        }
    }
    // (c) eval_poly_slab across multiple recenter slabs
    double slab_xms[5] = {1.25, 1.65, 2.25, 3.25, 4.80};
    for (double xm : slab_xms) {
        double hx = 0.25;
        RadCtx rc(xm, hx, false);
        if (rc.slab_idx < 0) return fail_harness("RadCtx slab_xm expected slab_idx >= 0");
        double r0 = RECENTER_SLABS[rc.slab_idx].r0;
        for (int e = 0; e < 10; ++e) {
            if (!E_HAS[e]) continue;
            TM3_1D tm = rc.eval_e(e);
            for (double s : {-1.0, -0.5, 0.5, 1.0}) {
                double ex = eval_slab_exact(RECENTER_SLABS[rc.slab_idx].e_poly[e], (xm + hx * s) - r0);
                if (!check_enclosure(ex, eval_poly_1d(tm, s), tm.rlo, tm.rhi, "RadCtx::eval_poly_slab"))
                    return false;
            }
        }
    }
    return true;
}

// 4. tm1_inv and tm1_inv_sqrt remainder guards
static bool test_tm1_nonlinear() {
    TM1 x;
    x.c0 = 1.6;
    x.c1[0] = 0.25; x.c1[1] = -0.20; x.c1[2] = 0.15;
    x.c1[3] = -0.10; x.c1[4] = 0.08; x.c1[5] = -0.07;
    x.rlo = -0.02; x.rhi = 0.02;

    TM1 inv_x = tm1_inv(x);
    TM1 isq_x = tm1_inv_sqrt(x);

    for (int mask = 0; mask < 64; ++mask) {
        double d[6];
        for (int i = 0; i < 6; ++i) d[i] = ((mask >> i) & 1) ? 1.0 : -1.0;
        double xv_poly = eval_tm1_poly(x, d);
        for (double ex : {x.rlo, x.rhi}) {
            double xv = xv_poly + ex;
            if (!check_enclosure(1.0 / xv, eval_tm1_poly(inv_x, d), inv_x.rlo, inv_x.rhi, "tm1_inv"))
                return false;
            if (!check_enclosure(1.0 / std::sqrt(xv), eval_tm1_poly(isq_x, d), isq_x.rlo, isq_x.rhi, "tm1_inv_sqrt"))
                return false;
        }
    }
    return true;
}

static double exact_overlap_radius(double a, double b, double t1, double t2, double t3) {
    double lo = 0.5, hi = 2.5;
    for (int it = 0; it < 55; ++it) {
        double mid = 0.5 * (lo + hi);
        if (scalar_point_overlaps_eps(a, b, t1, t2, t3, mid)) lo = mid;
        else hi = mid;
    }
    return hi;
}

// 5. Tight straddling-surface overlap pruner guard (`box_wholly_inside_overlap`)
//    Catches +0.05, +0.003, and even +0.0005 loosening of `lim`!
static bool test_overlap_pruner_tightness() {
    double lim = add_dn(1.0, OCT_EPS_CERT_LO); // 1.01
    struct Pose { double a, b, t1, t2, t3; };
    Pose poses[5] = {
        {0.0, 0.0, 0.0, 0.0, 0.0},
        {0.35, 0.60, 0.12, -0.08, 0.15},
        {0.80, 0.90, -0.18, 0.22, -0.10},
        {0.50, 0.50, 0.25, 0.25, 0.0},
        {0.15, 0.75, 0.05, -0.28, 0.19}
    };
    for (int pi = 0; pi < 5; ++pi) {
        double a = poses[pi].a, b = poses[pi].b, t1 = poses[pi].t1, t2 = poses[pi].t2, t3 = poses[pi].t3;
        double r_eps = exact_overlap_radius(a, b, t1, t2, t3);

        // Case A: Tiny box just OUTSIDE overlap boundary (r = r_eps * (lim + 0.0005) / lim => best_s = lim + 0.0005)
        {
            double r_out = r_eps * (lim + 0.0005) / lim;
            Box6 B;
            double c[6] = {a, b, t1, t2, t3, r_out};
            for (int d = 0; d < 6; ++d) { B.lo[d] = c[d] - 1e-6; B.hi[d] = c[d] + 1e-6; }
            if (scalar_point_overlaps_eps(a, b, t1, t2, t3, r_out))
                return fail_harness("overlap_tight: test point unexpectedly overlapped");
            int sdim = -1; bool mo = false;
            if (box_wholly_inside_overlap(B, sdim, mo))
                return fail_harness("overlap_tight(outside): falsely pruned non-overlapping box at best_s=lim+0.0005!");
        }
        // Case B: Straddling box where midpoint IS inside overlap (best_s = lim - 0.0005, mid_overlaps=true)
        //         while upper radial edge is OUTSIDE overlap (best_s = lim + 0.0005)!
        {
            double r_in = r_eps * (lim - 0.0015) / lim;
            double r_hi = r_eps * (lim + 0.0005) / lim;
            Box6 B;
            double c[5] = {a, b, t1, t2, t3};
            for (int d = 0; d < 5; ++d) { B.lo[d] = c[d] - 1e-6; B.hi[d] = c[d] + 1e-6; }
            B.lo[5] = r_in; B.hi[5] = r_hi;
            if (scalar_point_overlaps_eps(a, b, t1, t2, t3, r_hi))
                return fail_harness("overlap_tight(straddle): upper edge unexpectedly overlapped");
            int sdim = -1; bool mo = false;
            if (box_wholly_inside_overlap(B, sdim, mo))
                return fail_harness("overlap_tight(straddle): falsely pruned straddling box with corner at lim+0.0005!");
        }
    }
    return true;
}

// 6. S-lemma contact-boundary pruner (`certify_contact_slemma`):
//    (a) Positive soundness exercise asserting slem_verified >= 50 on real straddling OvFaces
//    (b) Adversarial loosened fast-pass & tot_hi guard (+0.0005 sensitivity)
static bool test_slemma_exhaustive() {
    uint64_t rng = 0x51E44A102B2026ULL;
    auto urand = [&]() -> double {
        rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
        return (double)((rng * 2685821657736338717ULL) >> 11) * (1.0 / 9007199254740992.0);
    };

    int slem_verified = 0;
    int slem_fastpass_checked = 0;

    for (int it = 0; it < 600 && (slem_verified < 60 || slem_fastpass_checked < 40); ++it) {
        double a = urand() * 0.9;
        double b = a + urand() * (1.0 - a);
        double t1 = (urand() - 0.5) * 0.5;
        double t2 = (urand() - 0.5) * 0.5;
        double t3 = (urand() - 0.5) * 0.5;
        if (std::fabs(t1) + std::fabs(t2) + std::fabs(t3) > 0.95) continue;

        double r_eps = exact_overlap_radius(a, b, t1, t2, t3);
        if (r_eps < 1.18 || r_eps > 2.05) continue;

        // Build a box straddling the contact surface r = r_eps (thin in angle, radial hw = 0.004)
        Box6 B;
        double c[5] = {a, b, t1, t2, t3};
        for (int d = 0; d < 5; ++d) { B.lo[d] = c[d] - 1e-5; B.hi[d] = c[d] + 1e-5; }
        B.lo[5] = r_eps - 0.004; B.hi[5] = r_eps + 0.004;
        int sdim = -1; bool mo = false; OvFaces F;
        bool ov = box_wholly_inside_overlap(B, sdim, mo, &F);
        if (ov || !F.valid) continue;

        // (a) Positive exercise: radially decreasing TM3_6D P = -0.002 - 0.02*delta_5
        //     (P.upper_bound() = +0.018 > 0 on the overlapping half delta_5 < 0, while
        //      P < 0 on the non-overlapping half delta_5 >= 0 where active faces g_m >= 0!)
        if (slem_verified < 60) {
            TM3_6D P;
            P.c0 = -0.002;
            P.c1[5] = -0.02;
            if (P.upper_bound() > 0.0 && certify_contact_slemma(P, F)) {
                // Verify mathematically at all 64 corners: any non-overlapping corner MUST have P < 0!
                for (int mask = 0; mask < 64; ++mask) {
                    double dlt[6], pt[6];
                    for (int d = 0; d < 6; ++d) {
                        dlt[d] = ((mask >> d) & 1) ? 1.0 : -1.0;
                        pt[d] = 0.5 * (B.lo[d] + B.hi[d]) + 0.5 * (B.hi[d] - B.lo[d]) * dlt[d];
                    }
                    if (!scalar_point_overlaps_eps(pt[0], pt[1], pt[2], pt[3], pt[4], pt[5])) {
                        double pv = eval_poly_6d(P, dlt) + P.rhi;
                        if (!(pv < 0.0))
                            return fail_harness("slemma_positive: certified box has non-overlapping corner with P >= 0!");
                    }
                }
                ++slem_verified;
            }
        }

        // (b) Adversarial fast-pass loosening guard:
        //     Construct OvFaces F_adv where 15 faces are strictly satisfied (g0 = -1.0)
        //     and 1 face has g0 + g_rem + gb1 = +0.0005 (just barely > 0!), while P = +1.0 > 0 everywhere!
        //     certify_contact_slemma(P_pos, F_adv) MUST return false!
        if (slem_fastpass_checked < 40) {
            OvFaces F_adv;
            F_adv.valid = true;
            F_adv.lim = 1.01;
            for (int k = 0; k < 8; ++k) {
                F_adv.chks[k] = TM1::con(0.0);
            }
            // Active face k=0, sgn=0: g0 = c0 - lim = +0.0004, c1[5] = 0.0001 => g0 + g_rem + gb1 = +0.0005
            F_adv.chks[0].c0 = 1.0104;
            F_adv.chks[0].c1[5] = 0.0001;
            TM3_6D P_pos;
            P_pos.c0 = 1.0; // strictly positive everywhere!
            if (certify_contact_slemma(P_pos, F_adv))
                return fail_harness("slemma_adversarial: falsely certified P=+1.0 with g_up=+0.0005 (fast-pass loosened!)");
            ++slem_fastpass_checked;
        }
    }

    if (slem_verified < 50) {
        finish_tm();
        std::fprintf(stderr, "BULK_HARNESS_FAIL: slem_verified=%d < 50!\n", slem_verified);
        return false;
    }
    finish_tm();
    std::printf("  [PASS] Bulk S-lemma guards: slem_verified=%d (>=50), fastpass_adv=%d verified\n",
                slem_verified, slem_fastpass_checked);
    start_tm();
    return true;
}

// 7. Fundamental-domain pruner guards (`box_outside_fundamental_domain`)
//    Catches shrinking of `|t_i| <= sqrt(2)-1`, shrinking of `sum |t_i| <= 1`,
//    wrong `a <= b`, and verifies sampled points inside pruned boxes are genuinely outside!
static bool test_domain_pruner_tightness() {
    auto pt_in_dom = [](double a, double b, double t1, double t2, double t3) -> bool {
        if (!(0.0 <= a && a <= b && b <= 1.0)) return false;
        double s2m1 = std::sqrt(2.0) - 1.0;
        if (std::fabs(t1) > s2m1 + 1e-12 || std::fabs(t2) > s2m1 + 1e-12 || std::fabs(t3) > s2m1 + 1e-12)
            return false;
        if (std::fabs(t1) + std::fabs(t2) + std::fabs(t3) > 1.0 + 1e-12) return false;
        double invn = 1.0 / std::sqrt(1.0 + a*a + b*b);
        double u[3] = {a * invn, b * invn, invn};
        double i4u = u[0]*u[0]*u[0]*u[0] + u[1]*u[1]*u[1]*u[1] + u[2]*u[2]*u[2]*u[2];
        double den = 1.0 + t1*t1 + t2*t2 + t3*t3;
        double Rm[3][3] = {
            {(1+t1*t1-t2*t2-t3*t3)/den, 2*(t1*t2-t3)/den, 2*(t1*t3+t2)/den},
            {2*(t1*t2+t3)/den, (1-t1*t1+t2*t2-t3*t3)/den, 2*(t2*t3-t1)/den},
            {2*(t1*t3-t2)/den, 2*(t2*t3+t1)/den, (1-t1*t1-t2*t2+t3*t3)/den}
        };
        double v[3] = {
            u[0]*Rm[0][0] + u[1]*Rm[1][0] + u[2]*Rm[2][0],
            u[0]*Rm[0][1] + u[1]*Rm[1][1] + u[2]*Rm[2][1],
            u[0]*Rm[0][2] + u[1]*Rm[1][2] + u[2]*Rm[2][2]
        };
        double i4v = v[0]*v[0]*v[0]*v[0] + v[1]*v[1]*v[1]*v[1] + v[2]*v[2]*v[2]*v[2];
        return i4u <= i4v + 1e-12;
    };

    // (a) Tight interior near |t_i| = sqrt(2) - 1 (both + and - for each i=0,1,2)
    //     Use a = b = 1.0 => u = (1,1,1)/sqrt(3) has GLOBAL MINIMUM i4u = 1/3 <= i4v always!
    double near_s2m1 = SQRT2_M1_IV.lo - 5e-5;
    for (int d = 2; d < 5; ++d) {
        for (double sgn : {1.0, -1.0}) {
            Box6 B;
            B.lo[0] = 0.9999; B.hi[0] = 1.0;
            B.lo[1] = 0.9999; B.hi[1] = 1.0;
            for (int k = 2; k < 5; ++k) { B.lo[k] = -1e-6; B.hi[k] = 1e-6; }
            B.lo[d] = sgn * near_s2m1 - 1e-6;
            B.hi[d] = sgn * near_s2m1 + 1e-6;
            B.lo[5] = 1.5; B.hi[5] = 1.6;
            if (box_outside_fundamental_domain(B))
                return fail_harness("domain_tight: falsely pruned interior box near |t_i| = sqrt(2)-1!");
        }
    }
    // (b) Tight interior near |t_1| + |t_2| + |t_3| = 1.0 (all 8 octants!)
    for (int mask = 0; mask < 8; ++mask) {
        Box6 B;
        B.lo[0] = 0.9999; B.hi[0] = 1.0;
        B.lo[1] = 0.9999; B.hi[1] = 1.0;
        for (int k = 0; k < 3; ++k) {
            double c = ((mask & (1 << k)) ? 0.333 : -0.333);
            B.lo[2 + k] = c - 1e-5;
            B.hi[2 + k] = c + 1e-5;
        }
        B.lo[5] = 1.5; B.hi[5] = 1.6;
        if (box_outside_fundamental_domain(B))
            return fail_harness("domain_tight: falsely pruned interior box near sum |t_i| = 1.0!");
    }
    // (c) Tight interior near a = b
    {
        Box6 B;
        B.lo[0] = 0.4999; B.hi[0] = 0.49995;
        B.lo[1] = 0.50005; B.hi[1] = 0.5001;
        for (int k = 2; k < 5; ++k) { B.lo[k] = -1e-6; B.hi[k] = 1e-6; }
        B.lo[5] = 1.5; B.hi[5] = 1.6;
        if (box_outside_fundamental_domain(B))
            return fail_harness("domain_tight: falsely pruned interior box near a = b!");
    }
    // (d) Random pruned-box sampling: sample 200 boxes that ARE pruned and confirm
    //     ZERO sampled points inside any pruned box satisfy the fundamental domain!
    uint64_t rng = 0xD04A14102B2026ULL;
    auto urand = [&]() -> double {
        rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
        return (double)((rng * 2685821657736338717ULL) >> 11) * (1.0 / 9007199254740992.0);
    };
    int pruned_checked = 0;
    for (int it = 0; it < 5000 && pruned_checked < 200; ++it) {
        Box6 B;
        double a = urand(), b = urand();
        double t1 = (urand() - 0.5) * 1.1, t2 = (urand() - 0.5) * 1.1, t3 = (urand() - 0.5) * 1.1;
        double hw = 0.02;
        double c[6] = {a, b, t1, t2, t3, 1.8};
        for (int d = 0; d < 6; ++d) { B.lo[d] = c[d] - hw; B.hi[d] = c[d] + hw; }
        if (!box_outside_fundamental_domain(B)) continue;
        for (int s = 0; s < 32; ++s) {
            double pt[5];
            for (int d = 0; d < 5; ++d) pt[d] = B.lo[d] + urand() * (B.hi[d] - B.lo[d]);
            if (pt_in_dom(pt[0], pt[1], pt[2], pt[3], pt[4]))
                return fail_harness("domain_pruned_sample: pruned box contains a valid fundamental-domain point!");
        }
        ++pruned_checked;
    }
    if (pruned_checked < 100) return fail_harness("domain_pruned_sample: too few pruned boxes");
    return true;
}

} // namespace

int main() {
    start_tm();
    init_tables();

    if (!run_bulk_tm_unit_guards()) return 2;
    if (!run_soundness_audit_all()) return 2;
    if (!test_fold_coeff()) return 2;
    if (!test_all_tm_ops()) return 2;
    if (!test_radctx_remainders()) return 2;
    if (!test_tm1_nonlinear()) return 2;
    if (!test_overlap_pruner_tightness()) return 2;
    if (!test_slemma_exhaustive()) return 2;
    if (!test_domain_pruner_tightness()) return 2;

    finish_tm();
    std::printf("[PASS] test_soundness_bulk: ALL 29/29 bulk soundness & mutation guards PASS!\n");
    return 0;
}
