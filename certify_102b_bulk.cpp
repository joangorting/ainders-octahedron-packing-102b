/*
 * Adapted from Chucheng Xiang, dodecahedron-packing-bounds v1.0.0,
 * proof_s28_s5/certify_dod_s28_s5_tm3.cpp
 * https://github.com/xccElephant/dodecahedron-packing-bounds/tree/8ee13e80c7379ed272e8237c00f8a4f1a500e9bd
 * Copyright (c) 2026 Chucheng Xiang. MIT license, see LICENSE.
 * Modifications copyright (c) 2026 Anders Houlberg (Ainders Math Lab, Copenhagen, Denmark).
 * Original 102b contributions: O_h multi-spin Legendre harmonic evaluator (up to degree 8),
 * exact 2,304x (O_h x O_h)^+ + exchange fundamental domain, exact-Q slab-midpoint recentering,
 * implicit-function analytic-center TM1 overlap witness + two-sided FE_UPWARD linear-combination
 * contact-boundary pruner, and runtime tm_guard + SHA-256 provenance binding.
 */
/*
 * Zero-Gap, Zero-FMA Hardware FE_UPWARD Higham-gamma_n Single-Pass
 * Pure-Polynomial 5D-Angular Factored TM3 Certifier for Tao Constant 102b
 * (Regular Octahedra in R^3, symmetry group O_h, exact 1,152x C_{O_h} x V_O).
 *
 * Certifies BOTH:
 *   1. Finite slabs [r_lo, r_hi] x C_{O_h} x V_O  (exact 1,152x fundamental domain,
 *      with fast midpoint-screened symmetric TM1 overlap witness using exact integer +-1 normals)
 *   2. Compact infinite outer tail r in [R_inf, +inf) via exact reciprocal substitution
 *      tau = 1/r in [0, div_up(1, R_inf)], proving r^{-2*MAX_KT} P(r u_hat, R) < 0 on ALL tau in [0, tau_hi].
 *
 * Compile (STRICTLY ZERO FMA & STRICT ROUNDING):
 *   clang++ -O3 -std=c++17 -frounding-math -ffp-contract=off -pthread \
 *     -DCERT_HEADER=\"cert_102b_f4_record_bulk_eps01.h\" \
 *     -DCERT_HDR_SHA256=\"...\" -DCERT_SRC_SHA256=\"...\" \
 *     certify_102b_bulk.cpp -o certify_102b_f4_bulk
 */
#if !defined(__GNUC__) || defined(__clang__)
#pragma STDC FENV_ACCESS ON
#endif

#include <atomic>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <limits>
#include <string>
#include <thread>
#include <vector>

#if defined(__APPLE__)
#include <mach-o/dyld.h>
#include <climits>
#elif defined(__linux__)
#include <unistd.h>
#include <climits>
#endif

#ifndef CERT_HEADER
#define CERT_HEADER "cert_102b_f4_record_bulk_eps01.h"
#endif
#ifndef CERT_HDR_SHA256
#define CERT_HDR_SHA256 "UNBOUND"
#endif
#ifndef CERT_SRC_SHA256
#define CERT_SRC_SHA256 "UNBOUND"
#endif
#include CERT_HEADER

#ifdef __FAST_MATH__
#error "Fast math invalidates directed interval arithmetic."
#endif
static_assert(FLT_EVAL_METHOD == 0 && std::numeric_limits<double>::is_iec559
  && std::numeric_limits<double>::digits == 53 && std::numeric_limits<double>::max_exponent == 1024,
  "binary64 with no excess precision required");

// ===========================================================================
// 0. Zero-Dependency FIPS-180-4 SHA-256 for Runtime Executable Provenance
// ===========================================================================
static std::string compute_file_sha256(const char* path) {
    static const uint32_t K[64] = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };
    auto rotr = [](uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); };
    uint32_t H[8] = {
        0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
        0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
    };
    auto compress = [&](const uint8_t blk[64]) {
        uint32_t w[64];
        for (int i = 0; i < 16; ++i)
            w[i] = ((uint32_t)blk[4*i] << 24) | ((uint32_t)blk[4*i+1] << 16) | ((uint32_t)blk[4*i+2] << 8) | blk[4*i+3];
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i-15], 7) ^ rotr(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr(w[i-2], 17) ^ rotr(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=H[0],b=H[1],c=H[2],d=H[3],e=H[4],f=H[5],g=H[6],h=H[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = h + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
        }
        H[0]+=a; H[1]+=b; H[2]+=c; H[3]+=d; H[4]+=e; H[5]+=f; H[6]+=g; H[7]+=h;
    };
    std::FILE* fp = std::fopen(path, "rb");
    if (!fp) return "UNAVAILABLE";
    uint8_t buf[65536], tail[64];
    size_t tail_len = 0;
    uint64_t total_bytes = 0;
    size_t nread = 0;
    while ((nread = std::fread(buf, 1, sizeof(buf), fp)) > 0) {
        total_bytes += nread;
        size_t pos = 0;
        if (tail_len > 0) {
            size_t need = 64 - tail_len;
            size_t take = (nread < need) ? nread : need;
            std::memcpy(tail + tail_len, buf, take);
            tail_len += take; pos += take;
            if (tail_len == 64) { compress(tail); tail_len = 0; }
        }
        while (pos + 64 <= nread) { compress(buf + pos); pos += 64; }
        if (pos < nread) { tail_len = nread - pos; std::memcpy(tail, buf + pos, tail_len); }
    }
    std::fclose(fp);
    tail[tail_len++] = 0x80u;
    if (tail_len > 56) {
        std::memset(tail + tail_len, 0, 64 - tail_len);
        compress(tail);
        tail_len = 0;
    }
    std::memset(tail + tail_len, 0, 56 - tail_len);
    uint64_t bits = total_bytes * 8ULL;
    for (int i = 0; i < 8; ++i) tail[56 + i] = (uint8_t)((bits >> (56 - 8*i)) & 0xffu);
    compress(tail);
    char hex[65];
    for (int i = 0; i < 8; ++i) std::snprintf(hex + 8*i, 9, "%08x", H[i]);
    hex[64] = '\0';
    return std::string(hex);
}

static std::string compute_self_sha256(const char* argv0) {
#if defined(__APPLE__)
    uint32_t sz = 0;
    _NSGetExecutablePath(nullptr, &sz);
    std::vector<char> pbuf(sz + 1, 0);
    if (_NSGetExecutablePath(pbuf.data(), &sz) == 0) {
        char resolved[PATH_MAX];
        const char* p = realpath(pbuf.data(), resolved) ? resolved : pbuf.data();
        return compute_file_sha256(p);
    }
#elif defined(__linux__)
    char pbuf[PATH_MAX];
    ssize_t len = readlink("/proc/self/exe", pbuf, sizeof(pbuf) - 1);
    if (len > 0) {
        pbuf[len] = '\0';
        return compute_file_sha256(pbuf);
    }
#endif
    return compute_file_sha256(argv0);
}

// ===========================================================================
// 1. Hardware FE_UPWARD Primitives & Interval Arithmetic
// ===========================================================================
static void fail_tm(const char *msg) {
    std::fprintf(stderr, "TM audit failed: %s\n", msg);
    std::abort();
}

static inline double add_up(double a, double b) { return a + b; }
static inline double add_dn(double a, double b) { return -((-a) + (-b)); }
static inline double sub_up(double a, double b) { return a - b; }
static inline double sub_dn(double a, double b) { return -(b - a); }
static inline double mul_up(double a, double b) { return a * b; }
static inline double mul_dn(double a, double b) { return -((-a) * b); }
static inline double div_up(double a, double b) { return a / b; }
static inline double div_dn(double a, double b) { return -((-a) / b); }
static inline double sqrt_up(double a) {
    if (a <= 0.0) return 0.0;
    double r = std::sqrt(a);
    // MINOR 12 hardening: never trust libm/hardware sqrt directed rounding blindly!
    if (mul_dn(r, r) < a) r = std::nextafter(r, std::numeric_limits<double>::infinity());
    if (!(mul_dn(r, r) >= a && std::isfinite(r))) fail_tm("sqrt_up enclosure");
    return r;
}
static inline double sqrt_dn(double a) {
    if (a <= 0.0) return 0.0;
    double r = std::sqrt(a);
    r = std::nextafter(r, -1e300); r = std::nextafter(r, -1e300);
    if (r < 0.0) r = 0.0;
    if (mul_up(r, r) > a) r = std::nextafter(r, -1e300);
    if (r < 0.0) r = 0.0;
    if (!(mul_up(r, r) <= a)) fail_tm("sqrt_dn enclosure");
    return r;
}

static void start_tm() {
    if (std::fesetround(FE_UPWARD) || std::fegetround()!=FE_UPWARD) fail_tm("rounding mode");
    // MAJOR 8 runtime startup IEEE-754 FE_UPWARD self-test (volatile defeats GCC/Clang folding!)
    volatile double one = 1.0, p53 = 0x1p-53, p54 = 0x1p-54, tiny = 0x1p-1074, half = 0.5;
    volatile double three = 3.0, one_p = 0x1.0000000000001p0;
    if (add_up(one,p53)!=one_p || add_dn(one,p53)!=1.0 ||
        add_up(one,p54)!=one_p || add_dn(one,p54)!=1.0 ||
        sub_up(one,p54)!=1.0 || sub_dn(one,p54)!=0x1.fffffffffffffp-1 ||
        mul_up(tiny,half)!=0x1p-1074 || mul_dn(tiny,half)!=0.0 ||
        !(mul_up(one_p, one_p) > mul_dn(one_p, one_p)))
        fail_tm("add/sub/mul rounding or gradual underflow");
    double d_hi = div_up(one, three), d_lo = div_dn(one, three);
    if (!(d_hi > d_lo && mul_up(three, d_hi) >= 1.0 && mul_dn(three, d_lo) <= 1.0))
        fail_tm("div directed rounding");
    const double sq_tests[6] = {2.0, 3.0, 5.0, 6.0, 7.0, 0x1.0000000000001p0};
    for (double x : sq_tests) {
        volatile double vx = x;
        double ru = sqrt_up(vx), rd = sqrt_dn(vx);
        if (!(rd <= ru && mul_up(rd, rd) <= vx && mul_dn(ru, ru) >= vx))
            fail_tm("sqrt directed rounding");
    }
    if (std::feclearexcept(FE_ALL_EXCEPT)) fail_tm("clear exceptions");
}
static void finish_tm() {
    if (std::fegetround()!=FE_UPWARD ||
        std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))
        fail_tm("arithmetic exception or rounding mode change");
}

struct Iv {
    double lo, hi;
    Iv() : lo(0.0), hi(0.0) {}
    Iv(double v) : lo(v), hi(v) {}
    Iv(double l, double h) : lo(l), hi(h) {}
    Iv(CertIv c) : lo(c.lo), hi(c.hi) {}
};
static inline Iv iv_add(Iv a, Iv b) { return Iv(add_dn(a.lo, b.lo), add_up(a.hi, b.hi)); }
static inline Iv iv_sub(Iv a, Iv b) { return Iv(sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)); }
static inline Iv iv_neg(Iv a) { return Iv(-a.hi, -a.lo); }
static inline Iv iv_mul(Iv a, Iv b) {
    double p1=mul_dn(a.lo,b.lo), p2=mul_dn(a.lo,b.hi), p3=mul_dn(a.hi,b.lo), p4=mul_dn(a.hi,b.hi);
    double q1=mul_up(a.lo,b.lo), q2=mul_up(a.lo,b.hi), q3=mul_up(a.hi,b.lo), q4=mul_up(a.hi,b.hi);
    return Iv(std::min(std::min(p1,p2),std::min(p3,p4)), std::max(std::max(q1,q2),std::max(q3,q4)));
}
static inline Iv iv_sqr(Iv a) {
    if (a.lo >= 0.0) return Iv(mul_dn(a.lo, a.lo), mul_up(a.hi, a.hi));
    if (a.hi <= 0.0) return Iv(mul_dn(a.hi, a.hi), mul_up(a.lo, a.lo));
    double m = std::max(-a.lo, a.hi);
    return Iv(0.0, mul_up(m, m));
}
static inline Iv iv_div_pos(Iv a, Iv b) {
    // MINOR 12 hardening: strict positivity & finiteness guard on denominator interval!
    if (!(b.lo > 0.0 && std::isfinite(b.lo) && std::isfinite(b.hi))) fail_tm("iv_div_pos non-positive denominator");
    double lo = (a.lo >= 0.0) ? div_dn(a.lo, b.hi) : div_dn(a.lo, b.lo);
    double hi = (a.hi >= 0.0) ? div_up(a.hi, b.lo) : div_up(a.hi, b.hi);
    return Iv(lo, hi);
}
static inline Iv iv_sqrt(Iv a) { return Iv(sqrt_dn(a.lo), sqrt_up(a.hi)); }

static bool g_use_recenter = true;
static int g_num_threads = 10;

static inline int pick_recenter_slab(double xm) {
    if (!g_use_recenter || N_RECENTER_SLABS <= 0) return -1;
    int best = -1;
    double best_dist = 1e300;
    for (int s = 0; s < N_RECENTER_SLABS; ++s) {
        double d = std::fabs(xm - RECENTER_SLABS[s].r0);
        if (d < best_dist) { best_dist = d; best = s; }
    }
    return best;
}

static inline void fold_coeff(double lo, double hi, double& out, double& rerr) {
    double mid = 0.5 * (lo + hi);
    double e1 = sub_up(hi, mid), e2 = sub_up(mid, lo);
    double e = (e1 > e2) ? e1 : e2;
    if (e < 0.0) e = 0.0;
    out = mid; rerr = add_up(rerr, e);
}

// ===========================================================================
// 2. Index Tables (6D order: 0:a, 1:b, 2:t1, 3:t2, 4:t3, 5:r_or_tau)
// ===========================================================================
static const int Q2_I[3] = {0,0,1}, Q2_J[3] = {0,1,1};
static const int C2_I[4] = {0,0,0,1}, C2_J[4] = {0,0,1,1}, C2_K[4] = {0,1,1,1};
static int Q2_IDX[2][2], C2_IDX[2][2][2];
static int Q3_IDX[3][3], C3_IDX[3][3][3], Q3_I[6], Q3_J[6], C3_I[10], C3_J[10], C3_K[10];
static int Q5_IDX[5][5], C5_IDX[5][5][5], Q5_I[15], Q5_J[15], C5_I[35], C5_J[35], C5_K[35], C5_IQ[5][15];
static int Q6_IDX[6][6], C6_IDX[6][6][6], Q6_I[21], Q6_J[21], C6_I[56], C6_J[56], C6_K[56];
static int M2_2to5[3], M3_2to5[4], M2_3to5[6], M3_3to5[10], M2_5to6[15], M3_5to6[35];
static int C5_Q2_I5[3][5], C5_Q3_I5[6][5];
static int C6_Q5_R[15], Q6_I5_R[5], C6_I5_RR[5], Q6_RR, C6_RRR;

static void init_tables() {
    for (int q=0;q<3;++q) Q2_IDX[Q2_I[q]][Q2_J[q]] = Q2_IDX[Q2_J[q]][Q2_I[q]] = q;
    for (int c=0;c<4;++c) { int i=C2_I[c],j=C2_J[c],k=C2_K[c]; C2_IDX[i][j][k]=C2_IDX[i][k][j]=C2_IDX[j][i][k]=C2_IDX[j][k][i]=C2_IDX[k][i][j]=C2_IDX[k][j][i]=c; }
    int q=0; for(int i=0;i<3;++i) for(int j=i;j<3;++j){ Q3_IDX[i][j]=Q3_IDX[j][i]=q; Q3_I[q]=i; Q3_J[q]=j; ++q; }
    int c=0; for(int i=0;i<3;++i) for(int j=i;j<3;++j) for(int k=j;k<3;++k){ C3_IDX[i][j][k]=C3_IDX[i][k][j]=C3_IDX[j][i][k]=C3_IDX[j][k][i]=C3_IDX[k][i][j]=C3_IDX[k][j][i]=c; C3_I[c]=i; C3_J[c]=j; C3_K[c]=k; ++c; }
    q=0; for(int i=0;i<5;++i) for(int j=i;j<5;++j){ Q5_IDX[i][j]=Q5_IDX[j][i]=q; Q5_I[q]=i; Q5_J[q]=j; ++q; }
    c=0; for(int i=0;i<5;++i) for(int j=i;j<5;++j) for(int k=j;k<5;++k){ C5_IDX[i][j][k]=C5_IDX[i][k][j]=C5_IDX[j][i][k]=C5_IDX[j][k][i]=C5_IDX[k][i][j]=C5_IDX[k][j][i]=c; C5_I[c]=i; C5_J[c]=j; C5_K[c]=k; ++c; }
    for(int i=0;i<5;++i) for(int q2=0;q2<15;++q2) C5_IQ[i][q2]=C5_IDX[i][Q5_I[q2]][Q5_J[q2]];
    for(int q2=0;q2<3;++q2) for(int i=0;i<5;++i) C5_Q2_I5[q2][i]=C5_IDX[Q2_I[q2]][Q2_J[q2]][i];
    for(int q3=0;q3<6;++q3) for(int i=0;i<5;++i) C5_Q3_I5[q3][i]=C5_IDX[Q3_I[q3]+2][Q3_J[q3]+2][i];
    q=0; for(int i=0;i<6;++i) for(int j=i;j<6;++j){ Q6_IDX[i][j]=Q6_IDX[j][i]=q; Q6_I[q]=i; Q6_J[q]=j; ++q; }
    c=0; for(int i=0;i<6;++i) for(int j=i;j<6;++j) for(int k=j;k<6;++k){ C6_IDX[i][j][k]=C6_IDX[i][k][j]=C6_IDX[j][i][k]=C6_IDX[j][k][i]=C6_IDX[k][i][j]=C6_IDX[k][j][i]=c; C6_I[c]=i; C6_J[c]=j; C6_K[c]=k; ++c; }
    for(int i=0;i<3;++i) M2_2to5[i]=Q5_IDX[Q2_I[i]][Q2_J[i]];
    for(int i=0;i<4;++i) M3_2to5[i]=C5_IDX[C2_I[i]][C2_J[i]][C2_K[i]];
    for(int i=0;i<6;++i) M2_3to5[i]=Q5_IDX[Q3_I[i]+2][Q3_J[i]+2];
    for(int i=0;i<10;++i) M3_3to5[i]=C5_IDX[C3_I[i]+2][C3_J[i]+2][C3_K[i]+2];
    for(int i=0;i<15;++i){ M2_5to6[i]=Q6_IDX[Q5_I[i]][Q5_J[i]]; C6_Q5_R[i]=C6_IDX[Q5_I[i]][Q5_J[i]][5]; }
    for(int i=0;i<35;++i) M3_5to6[i]=C6_IDX[C5_I[i]][C5_J[i]][C5_K[i]];
    for(int i=0;i<5;++i){ Q6_I5_R[i]=Q6_IDX[i][5]; C6_I5_RR[i]=C6_IDX[i][5][5]; }
    Q6_RR = Q6_IDX[5][5]; C6_RRR = C6_IDX[5][5][5];
}

// ===========================================================================
// 3. Pure-Polynomial Exact 1D Radial TM3_1D (ZERO exp()!)
// ===========================================================================
struct TM3_1D {
    double c0, c1, c2, c3, rlo, rhi;
    TM3_1D() : c0(0), c1(0), c2(0), c3(0), rlo(0), rhi(0) {}
    inline double b1() const { return std::fabs(c1); }
    inline double b2() const { return std::fabs(c2); }
    inline double b3() const { return std::fabs(c3); }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
};

struct RadCtx {
    static constexpr int RMAX_M = 2 * MAX_KT;
    Iv xmp[RMAX_M + 1], xivp[RMAX_M + 1], psa[MAX_KT + 1], h1, h2, h3, h4;
    bool tau_mode;
    int slab_idx;
    RadCtx(double xm, double hx, bool tm) : tau_mode(tm), slab_idx(-1) {
        h1 = Iv(hx); h2 = iv_sqr(h1); h3 = iv_mul(h2, h1); h4 = iv_sqr(h2);
        if (!tm) slab_idx = pick_recenter_slab(xm);
        if (slab_idx >= 0) {
            double r0 = RECENTER_SLABS[slab_idx].r0;
            Iv dm_iv(sub_dn(xm, r0), sub_up(xm, r0));
            Iv d_iv(sub_dn(sub_dn(xm, hx), r0), sub_up(add_up(xm, hx), r0));
            xmp[0] = Iv(1.0); xivp[0] = Iv(1.0);
            for (int m = 1; m <= RMAX_M; ++m) {
                xmp[m] = iv_mul(xmp[m-1], dm_iv);
                xivp[m] = iv_mul(xivp[m-1], d_iv);
            }
        } else {
            Iv x_iv(sub_dn(xm, hx), add_up(xm, hx));
            xmp[0] = Iv(1.0); xivp[0] = Iv(1.0);
            for (int m = 1; m <= RMAX_M; ++m) {
                xmp[m] = iv_mul(xmp[m-1], Iv(xm));
                xivp[m] = iv_mul(xivp[m-1], x_iv);
            }
            psa[0] = Iv(1.0);
            for (int k = 1; k <= MAX_KT; ++k) psa[k] = iv_mul(psa[k-1], Iv(OCT_SA_SQ));
        }
    }
    inline TM3_1D eval_poly_raw(const CertIv* C, int min_k, int max_k) const {
        Iv d0(0.0), d1(0.0), d2(0.0), d3(0.0), d4(0.0);
        for (int k = min_k; k <= max_k; ++k) {
            if (C[k].lo == 0.0 && C[k].hi == 0.0) continue;
            Iv Ak = iv_mul(Iv(C[k]), psa[k]);
            int m = tau_mode ? (RMAX_M - 2 * k) : (2 * k);
            d0 = iv_add(d0, iv_mul(Ak, xmp[m]));
            if (m >= 1) d1 = iv_add(d1, iv_mul(Ak, iv_mul(Iv((double)m), xmp[m-1])));
            if (m >= 2) d2 = iv_add(d2, iv_mul(Ak, iv_mul(Iv((double)(m*(m-1))/2.0), xmp[m-2])));
            if (m >= 3) d3 = iv_add(d3, iv_mul(Ak, iv_mul(Iv((double)(m*(m-1)*(m-2))/6.0), xmp[m-3])));
            if (m >= 4) d4 = iv_add(d4, iv_mul(Ak, iv_mul(Iv((double)(m*(m-1)*(m-2)*(m-3))/24.0), xivp[m-4])));
        }
        Iv t1 = iv_mul(d1, h1), t2 = iv_mul(d2, h2), t3 = iv_mul(d3, h3), rem4 = iv_mul(d4, h4);
        TM3_1D res; double re = 0.0;
        fold_coeff(d0.lo, d0.hi, res.c0, re);
        fold_coeff(t1.lo, t1.hi, res.c1, re);
        fold_coeff(t2.lo, t2.hi, res.c2, re);
        fold_coeff(t3.lo, t3.hi, res.c3, re);
        res.rlo = sub_dn(std::min(0.0, rem4.lo), re); res.rhi = add_up(std::max(0.0, rem4.hi), re);
        return res;
    }
    inline TM3_1D eval_poly_slab(const CertIv* B) const {
        Iv d0(0.0), d1(0.0), d2(0.0), d3(0.0), d4(0.0);
        for (int m = 0; m <= RMAX_M; ++m) {
            if (B[m].lo == 0.0 && B[m].hi == 0.0) continue;
            Iv Am(B[m]);
            d0 = iv_add(d0, iv_mul(Am, xmp[m]));
            if (m >= 1) d1 = iv_add(d1, iv_mul(Am, iv_mul(Iv((double)m), xmp[m-1])));
            if (m >= 2) d2 = iv_add(d2, iv_mul(Am, iv_mul(Iv((double)(m*(m-1))/2.0), xmp[m-2])));
            if (m >= 3) d3 = iv_add(d3, iv_mul(Am, iv_mul(Iv((double)(m*(m-1)*(m-2))/6.0), xmp[m-3])));
            if (m >= 4) d4 = iv_add(d4, iv_mul(Am, iv_mul(Iv((double)(m*(m-1)*(m-2)*(m-3))/24.0), xivp[m-4])));
        }
        Iv t1 = iv_mul(d1, h1), t2 = iv_mul(d2, h2), t3 = iv_mul(d3, h3), rem4 = iv_mul(d4, h4);
        TM3_1D res; double re = 0.0;
        fold_coeff(d0.lo, d0.hi, res.c0, re);
        fold_coeff(t1.lo, t1.hi, res.c1, re);
        fold_coeff(t2.lo, t2.hi, res.c2, re);
        fold_coeff(t3.lo, t3.hi, res.c3, re);
        res.rlo = sub_dn(std::min(0.0, rem4.lo), re); res.rhi = add_up(std::max(0.0, rem4.hi), re);
        return res;
    }
    inline TM3_1D eval_e(int e_idx) const {
        if (slab_idx >= 0) return eval_poly_slab(RECENTER_SLABS[slab_idx].e_poly[e_idx]);
        return eval_poly_raw(E_POLYS[e_idx], 0, MAX_KT);
    }
    inline TM3_1D eval_s(int g_idx, const SteinGroup& G) const {
        if (slab_idx >= 0) return eval_poly_slab(RECENTER_SLABS[slab_idx].s_poly[g_idx]);
        return eval_poly_raw(G.c, G.min_kt, G.max_kt);
    }
};

// ===========================================================================
// 4. Higham-gamma_n Single-Pass FE_UPWARD Sub-Taylor Models (2D, 3D, 5D, 6D)
//
// MINOR 11 Explicit Round-Off Constant Derivation (IEEE-754 binary64, FE_UPWARD):
//   With u = 2^{-53} <= 1.1103e-16 and eta = 2^{-1074} <= 5e-324, each directed-rounding
//   op incurs error <= 2*u*|exact| + eta. Defining gamma_n^dir = 2*n*u / (1 - 2*n*u):
//     - add2/add3/add5/scale3_exact: n = 1 => err <= 2.23e-16*mag < 1.0e-14*mag (>44x)
//     - mul2/mul3/mul_2d_3d/mul_2d_5d/mul_3d_5d/mul5/sqr5: at most 8 products + 7 adds
//       per cubic coefficient => n <= 15 => gamma_15^dir <= 3.34e-15 < 1.0e-13 (>29x)
//     - add_ang5_rad1: at most 1 product + 1 add per coefficient accumulated into P
//       => err <= 2*u*(prod + p_l1_bound) <= 4.45e-16*(prod+p_l1) < 2.0e-13 (>440x).
// ===========================================================================
struct TM3_2D {
    double c0, c1[2], c2[3], c3[4], rlo, rhi;
    TM3_2D() : c0(0), rlo(0), rhi(0) { c1[0]=c1[1]=0; c2[0]=c2[1]=c2[2]=0; c3[0]=c3[1]=c3[2]=c3[3]=0; }
    static TM3_2D var(double mid, double hw, int idx) { TM3_2D r; r.c0 = mid; r.c1[idx] = hw; return r; }
    inline double b1() const { return add_up(std::fabs(c1[0]), std::fabs(c1[1])); }
    inline double b2() const { return add_up(add_up(std::fabs(c2[0]), std::fabs(c2[1])), std::fabs(c2[2])); }
    inline double b3() const { return add_up(add_up(std::fabs(c3[0]), std::fabs(c3[1])), add_up(std::fabs(c3[2]), std::fabs(c3[3]))); }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
    inline Iv range() const { double p=add_up(add_up(b1(),b2()),b3()); return Iv(sub_dn(add_dn(c0,rlo),p), add_up(add_up(c0,rhi),p)); }
};
static inline TM3_2D add2(const TM3_2D& a, const TM3_2D& b) {
    TM3_2D r;
    r.c0 = a.c0 + b.c0;
    for(int i=0;i<2;++i) r.c1[i] = a.c1[i] + b.c1[i];
    for(int q=0;q<3;++q) r.c2[q] = a.c2[q] + b.c2[q];
    for(int c=0;c<4;++c) r.c3[c] = a.c3[c] + b.c3[c];
    double mag = add_up(add_up(std::fabs(a.c0), std::fabs(b.c0)), add_up(add_up(a.b1(), b.b1()), add_up(add_up(a.b2(), b.b2()), add_up(a.b3(), b.b3()))));
    double re = add_up(mul_up(1.0e-14, mag), 1.0e-290);
    r.rlo = sub_dn(add_dn(a.rlo, b.rlo), re); r.rhi = add_up(add_up(a.rhi, b.rhi), re); return r;
}
static inline TM3_2D scale2_iv(const TM3_2D& t, Iv s) {
    TM3_2D r; double re = 0.0;
    Iv p = iv_mul(Iv(t.c0), s); fold_coeff(p.lo, p.hi, r.c0, re);
    for(int i=0;i<2;++i){ p = iv_mul(Iv(t.c1[i]), s); fold_coeff(p.lo, p.hi, r.c1[i], re); }
    for(int q=0;q<3;++q){ p = iv_mul(Iv(t.c2[q]), s); fold_coeff(p.lo, p.hi, r.c2[q], re); }
    for(int c=0;c<4;++c){ p = iv_mul(Iv(t.c3[c]), s); fold_coeff(p.lo, p.hi, r.c3[c], re); }
    Iv rr = iv_mul(Iv(t.rlo, t.rhi), s);
    r.rlo = sub_dn(rr.lo, re); r.rhi = add_up(rr.hi, re); return r;
}
static inline TM3_2D mul2(const TM3_2D& a, const TM3_2D& b) {
    TM3_2D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<2;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    for(int q=0;q<3;++q) r.c2[q] = a.c0*b.c2[q] + a.c2[q]*b.c0;
    for(int i=0;i<2;++i) for(int j=0;j<2;++j) r.c2[Q2_IDX[i][j]] += a.c1[i]*b.c1[j];
    for(int c=0;c<4;++c) r.c3[c] = a.c0*b.c3[c] + a.c3[c]*b.c0;
    for(int i=0;i<2;++i) for(int q=0;q<3;++q) r.c3[C2_IDX[i][Q2_I[q]][Q2_J[q]]] += a.c1[i]*b.c2[q] + a.c2[q]*b.c1[i];
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static TM3_2D inv_sqrt2(const TM3_2D& x) {
    Iv Ivx = x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inverse hull"); double x0 = x.c0; TM3_2D dx = x; dx.c0 = 0.0;
    TM3_2D dx2 = mul2(dx, dx), dx3 = mul2(dx2, dx);
    Iv s0=iv_sqrt(Iv(x0)), s03=iv_mul(Iv(x0),s0), s05=iv_mul(s03,Iv(x0)), s07=iv_mul(s05,Iv(x0));
    Iv f0=iv_div_pos(Iv(1),s0), f1=iv_neg(iv_div_pos(Iv(0.5),s03)), f2=iv_div_pos(Iv(0.375),s05), f3=iv_neg(iv_div_pos(Iv(0.3125),s07));
    Iv rem4 = iv_mul(iv_div_pos(Iv(35.0/128.0), iv_mul(iv_mul(iv_sqr(Ivx),iv_sqr(Ivx)), iv_sqrt(Ivx))), iv_sqr(iv_sqr(dx.range())));
    TM3_2D r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re); r.rlo=-re; r.rhi=re;
    r = add2(r, scale2_iv(dx,f1)); r = add2(r, scale2_iv(dx2,f2)); r = add2(r, scale2_iv(dx3,f3));
    r.rlo = add_dn(r.rlo, rem4.lo); r.rhi = add_up(r.rhi, rem4.hi); return r;
}

struct TM3_3D {
    double c0, c1[3], c2[6], c3[10], rlo, rhi;
    TM3_3D() : c0(0), rlo(0), rhi(0) { std::memset(c1,0,sizeof(c1)); std::memset(c2,0,sizeof(c2)); std::memset(c3,0,sizeof(c3)); }
    static TM3_3D var(double mid, double hw, int idx) { TM3_3D r; r.c0 = mid; r.c1[idx] = hw; return r; }
    inline double b1() const { double s=0; for(int i=0;i<3;++i) s=add_up(s,std::fabs(c1[i])); return s; }
    inline double b2() const { double s=0; for(int q=0;q<6;++q) s=add_up(s,std::fabs(c2[q])); return s; }
    inline double b3() const { double s=0; for(int c=0;c<10;++c) s=add_up(s,std::fabs(c3[c])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
    inline Iv range() const { double p=add_up(add_up(b1(),b2()),b3()); return Iv(sub_dn(add_dn(c0,rlo),p), add_up(add_up(c0,rhi),p)); }
};
static inline TM3_3D add3(const TM3_3D& a, const TM3_3D& b) {
    TM3_3D r;
    r.c0 = a.c0 + b.c0;
    for(int i=0;i<3;++i) r.c1[i] = a.c1[i] + b.c1[i];
    for(int q=0;q<6;++q) r.c2[q] = a.c2[q] + b.c2[q];
    for(int c=0;c<10;++c) r.c3[c] = a.c3[c] + b.c3[c];
    double mag = add_up(add_up(std::fabs(a.c0), std::fabs(b.c0)), add_up(add_up(a.b1(), b.b1()), add_up(add_up(a.b2(), b.b2()), add_up(a.b3(), b.b3()))));
    double re = add_up(mul_up(1.0e-14, mag), 1.0e-290);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static inline TM3_3D sub3(const TM3_3D& a, const TM3_3D& b) {
    TM3_3D nb=b; nb.c0=-b.c0; for(int i=0;i<3;++i)nb.c1[i]=-b.c1[i]; for(int q=0;q<6;++q)nb.c2[q]=-b.c2[q]; for(int c=0;c<10;++c)nb.c3[c]=-b.c3[c];
    nb.rlo=-b.rhi; nb.rhi=-b.rlo; return add3(a,nb);
}
static inline TM3_3D scale3_exact(const TM3_3D& a, double s) {
    TM3_3D r; r.c0=a.c0*s;
    for(int i=0;i<3;++i) r.c1[i]=a.c1[i]*s;
    for(int q=0;q<6;++q) r.c2[q]=a.c2[q]*s;
    for(int c=0;c<10;++c) r.c3[c]=a.c3[c]*s;
    double at=add_up(std::fabs(a.c0),add_up(a.b1(),add_up(a.b2(),a.b3())));
    double re=add_up(mul_up(1.0e-14, mul_up(at, std::fabs(s))), 1.0e-290);
    Iv rr=iv_mul(Iv(a.rlo,a.rhi),Iv(s)); r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static inline TM3_3D scale3_iv(const TM3_3D& t, Iv s) {
    TM3_3D r; double re = 0.0;
    Iv p = iv_mul(Iv(t.c0), s); fold_coeff(p.lo, p.hi, r.c0, re);
    for(int i=0;i<3;++i){ p = iv_mul(Iv(t.c1[i]), s); fold_coeff(p.lo, p.hi, r.c1[i], re); }
    for(int q=0;q<6;++q){ p = iv_mul(Iv(t.c2[q]), s); fold_coeff(p.lo, p.hi, r.c2[q], re); }
    for(int c=0;c<10;++c){ p = iv_mul(Iv(t.c3[c]), s); fold_coeff(p.lo, p.hi, r.c3[c], re); }
    Iv rr = iv_mul(Iv(t.rlo, t.rhi), s);
    r.rlo = sub_dn(rr.lo, re); r.rhi = add_up(rr.hi, re); return r;
}
static inline TM3_3D mul3(const TM3_3D& a, const TM3_3D& b) {
    TM3_3D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<3;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    for(int q=0;q<6;++q) r.c2[q] = a.c0*b.c2[q] + a.c2[q]*b.c0;
    for(int i=0;i<3;++i) for(int j=0;j<3;++j) r.c2[Q3_IDX[i][j]] += a.c1[i]*b.c1[j];
    for(int c=0;c<10;++c) r.c3[c] = a.c0*b.c3[c] + a.c3[c]*b.c0;
    for(int i=0;i<3;++i) for(int q=0;q<6;++q) r.c3[C3_IDX[i][Q3_I[q]][Q3_J[q]]] += a.c1[i]*b.c2[q] + a.c2[q]*b.c1[i];
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static TM3_3D inv3(const TM3_3D& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inverse hull"); double x0=x.c0; TM3_3D dx=x; dx.c0=0; TM3_3D dx2=mul3(dx,dx), dx3=mul3(dx2,dx);
    Iv x0i(x0), x02=iv_sqr(x0i), x03=iv_mul(x02,x0i), x04=iv_sqr(x02);
    Iv f0=iv_div_pos(Iv(1),x0i), f1=iv_neg(iv_div_pos(Iv(1),x02)), f2=iv_div_pos(Iv(1),x03), f3=iv_neg(iv_div_pos(Iv(1),x04));
    Iv rem4=iv_mul(iv_div_pos(Iv(1),iv_mul(iv_sqr(iv_sqr(Ivx)),Ivx)), iv_sqr(iv_sqr(dx.range())));
    TM3_3D r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re); r.rlo=-re; r.rhi=re;
    r=add3(r,scale3_iv(dx,f1)); r=add3(r,scale3_iv(dx2,f2)); r=add3(r,scale3_iv(dx3,f3));
    r.rlo=add_dn(r.rlo,rem4.lo); r.rhi=add_up(r.rhi,rem4.hi); return r;
}

struct TM3_5D {
    double c0, c1[5], c2[15], c3[35], rlo, rhi;
    TM3_5D() : c0(0), rlo(0), rhi(0) { std::memset(c1,0,sizeof(c1)); std::memset(c2,0,sizeof(c2)); std::memset(c3,0,sizeof(c3)); }
    inline double b1() const { double s=0; for(int i=0;i<5;++i) s=add_up(s,std::fabs(c1[i])); return s; }
    inline double b2() const { double s=0; for(int q=0;q<15;++q) s=add_up(s,std::fabs(c2[q])); return s; }
    inline double b3() const { double s=0; for(int c=0;c<35;++c) s=add_up(s,std::fabs(c3[c])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
};
static inline TM3_5D promote2to5(const TM3_2D& a) {
    TM3_5D r; r.c0=a.c0; r.rlo=a.rlo; r.rhi=a.rhi; r.c1[0]=a.c1[0]; r.c1[1]=a.c1[1];
    for(int q=0;q<3;++q) r.c2[M2_2to5[q]]=a.c2[q];
    for(int c=0;c<4;++c) r.c3[M3_2to5[c]]=a.c3[c];
    return r;
}
static inline TM3_5D promote3to5(const TM3_3D& a) {
    TM3_5D r; r.c0=a.c0; r.rlo=a.rlo; r.rhi=a.rhi;
    for(int i=0;i<3;++i) r.c1[i+2]=a.c1[i];
    for(int q=0;q<6;++q) r.c2[M2_3to5[q]]=a.c2[q];
    for(int c=0;c<10;++c) r.c3[M3_3to5[c]]=a.c3[c];
    return r;
}
static inline TM3_5D add5(const TM3_5D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 + b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c1[i] + b.c1[i];
    for(int q=0;q<15;++q) r.c2[q] = a.c2[q] + b.c2[q];
    for(int c=0;c<35;++c) r.c3[c] = a.c3[c] + b.c3[c];
    double mag = add_up(add_up(std::fabs(a.c0), std::fabs(b.c0)), add_up(add_up(a.b1(), b.b1()), add_up(add_up(a.b2(), b.b2()), add_up(a.b3(), b.b3()))));
    double re = add_up(mul_up(1.0e-14, mag), 1.0e-290);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static inline TM3_5D neg5(const TM3_5D& a) {
    TM3_5D r=a; r.c0=-a.c0; for(int i=0;i<5;++i)r.c1[i]=-a.c1[i]; for(int q=0;q<15;++q)r.c2[q]=-a.c2[q]; for(int c=0;c<35;++c)r.c3[c]=-a.c3[c];
    r.rlo=-a.rhi; r.rhi=-a.rlo; return r;
}
static inline TM3_5D mul_2d_3d(const TM3_2D& a, const TM3_3D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<2;++i) r.c1[i] = a.c1[i]*b.c0;
    for(int j=0;j<3;++j) r.c1[j+2] = a.c0*b.c1[j];
    for(int q=0;q<3;++q) r.c2[M2_2to5[q]] = a.c2[q]*b.c0;
    for(int q=0;q<6;++q) r.c2[M2_3to5[q]] = a.c0*b.c2[q];
    for(int i=0;i<2;++i) for(int j=0;j<3;++j) r.c2[Q5_IDX[i][j+2]] = a.c1[i]*b.c1[j];
    for(int c=0;c<4;++c) r.c3[M3_2to5[c]] = a.c3[c]*b.c0;
    for(int c=0;c<10;++c) r.c3[M3_3to5[c]] = a.c0*b.c3[c];
    for(int i=0;i<2;++i) for(int q=0;q<6;++q) r.c3[C5_IDX[i][Q3_I[q]+2][Q3_J[q]+2]] = a.c1[i]*b.c2[q];
    for(int q=0;q<3;++q) for(int j=0;j<3;++j) r.c3[C5_IDX[Q2_I[q]][Q2_J[q]][j+2]] = a.c2[q]*b.c1[j];
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline TM3_5D mul_2d_5d(const TM3_2D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0 * b.c1[i];
    for(int i=0;i<2;++i) r.c1[i] += a.c1[i] * b.c0;
    for(int q=0;q<15;++q) r.c2[q] = a.c0 * b.c2[q];
    for(int q=0;q<3;++q) r.c2[M2_2to5[q]] += a.c2[q] * b.c0;
    for(int i=0;i<2;++i) { double ai = a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i][j]] += ai * b.c1[j]; }
    for(int c=0;c<35;++c) r.c3[c] = a.c0 * b.c3[c];
    for(int c=0;c<4;++c) r.c3[M3_2to5[c]] += a.c3[c] * b.c0;
    for(int i=0;i<2;++i) {
        const int* ciq = C5_IQ[i]; double ai = a.c1[i];
        for(int q=0;q<15;++q) r.c3[ciq[q]] += ai * b.c2[q];
    }
    for(int q=0;q<3;++q) {
        double aq = a.c2[q];
        for(int j=0;j<5;++j) r.c3[C5_Q2_I5[q][j]] += aq * b.c1[j];
    }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline TM3_5D mul_3d_5d(const TM3_3D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0 * b.c1[i];
    for(int i=0;i<3;++i) r.c1[i+2] += a.c1[i] * b.c0;
    for(int q=0;q<15;++q) r.c2[q] = a.c0 * b.c2[q];
    for(int q=0;q<6;++q) r.c2[M2_3to5[q]] += a.c2[q] * b.c0;
    for(int i=0;i<3;++i) { double ai = a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i+2][j]] += ai * b.c1[j]; }
    for(int c=0;c<35;++c) r.c3[c] = a.c0 * b.c3[c];
    for(int c=0;c<10;++c) r.c3[M3_3to5[c]] += a.c3[c] * b.c0;
    for(int i=0;i<3;++i) {
        const int* ciq = C5_IQ[i+2]; double ai = a.c1[i];
        for(int q=0;q<15;++q) r.c3[ciq[q]] += ai * b.c2[q];
    }
    for(int q=0;q<6;++q) {
        double aq = a.c2[q];
        for(int j=0;j<5;++j) r.c3[C5_Q3_I5[q][j]] += aq * b.c1[j];
    }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline TM3_5D mul5(const TM3_5D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    for(int q=0;q<15;++q) r.c2[q] = a.c0*b.c2[q] + a.c2[q]*b.c0;
    for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i][j]] += ai*b.c1[j]; }
    for(int c=0;c<35;++c) r.c3[c] = a.c0*b.c3[c] + a.c3[c]*b.c0;
    for(int i=0;i<5;++i){
        const int* ciq=C5_IQ[i]; double ai=a.c1[i], bi=b.c1[i];
        for(int q=0;q<15;++q) r.c3[ciq[q]] += ai*b.c2[q] + a.c2[q]*bi;
    }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline TM3_5D sqr5(const TM3_5D& a) {
    TM3_5D r;
    r.c0 = a.c0 * a.c0;
    double two_c0 = 2.0 * a.c0;
    for(int i=0;i<5;++i) r.c1[i] = two_c0 * a.c1[i];
    for(int q=0;q<15;++q) r.c2[q] = two_c0 * a.c2[q];
    for(int i=0;i<5;++i){
        double ai = a.c1[i];
        r.c2[Q5_IDX[i][i]] += ai * ai;
        double two_ai = 2.0 * ai;
        for(int j=i+1;j<5;++j) r.c2[Q5_IDX[i][j]] += two_ai * a.c1[j];
    }
    for(int c=0;c<35;++c) r.c3[c] = two_c0 * a.c3[c];
    for(int i=0;i<5;++i){
        const int* ciq = C5_IQ[i]; double two_ai = 2.0 * a.c1[i];
        for(int q=0;q<15;++q) r.c3[ciq[q]] += two_ai * a.c2[q];
    }
    double a1=a.b1(), a2=a.b2(), a3=a.b3();
    double hi_ord = add_up(mul_up(2.0, mul_up(a1, a3)), add_up(mul_up(a2, a2), add_up(mul_up(2.0, mul_up(a2, a3)), mul_up(a3, a3))));
    double at = add_up(std::fabs(a.c0), add_up(a1, add_up(a2, a3)));
    double re = add_up(mul_up(1.0e-13, mul_up(at, at)), 1.0e-280);
    double rm = a.rmag();
    double rem = add_up(add_up(hi_ord, re), add_up(mul_up(2.0, mul_up(rm, at)), mul_up(rm, rm)));
    r.rlo = -rem; r.rhi = rem; return r;
}

struct TM3_6D {
    double c0, c1[6], c2[21], c3[56], rlo, rhi, p_l1_bound;
    TM3_6D() : c0(0), rlo(0), rhi(0), p_l1_bound(0) { std::memset(c1,0,sizeof(c1)); std::memset(c2,0,sizeof(c2)); std::memset(c3,0,sizeof(c3)); }
    inline void add_rad1d(const TM3_1D& g) {
        double re=0;
        fold_coeff(add_dn(c0,g.c0), add_up(c0,g.c0), c0, re);
        fold_coeff(add_dn(c1[5],g.c1), add_up(c1[5],g.c1), c1[5], re);
        fold_coeff(add_dn(c2[Q6_RR],g.c2), add_up(c2[Q6_RR],g.c2), c2[Q6_RR], re);
        fold_coeff(add_dn(c3[C6_RRR],g.c3), add_up(c3[C6_RRR],g.c3), c3[C6_RRR], re);
        double gt = add_up(std::fabs(g.c0), add_up(g.b1(), add_up(g.b2(), g.b3())));
        p_l1_bound = add_up(p_l1_bound, gt);
        rlo=sub_dn(add_dn(rlo,g.rlo),re); rhi=add_up(add_up(rhi,g.rhi),re);
    }
    inline void add_ang5_rad1(const TM3_5D& a, const TM3_1D& g) {
        c0 += a.c0 * g.c0;
        c1[5] += a.c0 * g.c1;
        c2[Q6_RR] += a.c0 * g.c2;
        c3[C6_RRR] += a.c0 * g.c3;
        for(int i=0;i<5;++i){
            c1[i] += a.c1[i]*g.c0;
            c2[Q6_I5_R[i]] += a.c1[i]*g.c1;
            c3[C6_I5_RR[i]] += a.c1[i]*g.c2;
        }
        for(int q=0;q<15;++q){
            c2[M2_5to6[q]] += a.c2[q]*g.c0;
            c3[C6_Q5_R[q]] += a.c2[q]*g.c1;
        }
        for(int c=0;c<35;++c) c3[M3_5to6[c]] += a.c3[c]*g.c0;
        double a1=a.b1(),a2=a.b2(),a3=a.b3(),g1=g.b1(),g2=g.b2(),g3=g.b3();
        double hi_ord=add_up(add_up(mul_up(a1,g3),mul_up(a3,g1)),add_up(mul_up(a2,g2),add_up(mul_up(a2,g3),add_up(mul_up(a3,g2),mul_up(a3,g3)))));
        double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),gt=add_up(std::fabs(g.c0),add_up(g1,add_up(g2,g3)));
        double prod = mul_up(at, gt);
        p_l1_bound = add_up(p_l1_bound, prod);
        double re=add_up(mul_up(2.0e-13, add_up(prod, p_l1_bound)), 1.0e-280);
        double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),gt),add_up(mul_up(at,g.rmag()),mul_up(a.rmag(),g.rmag()))));
        rlo=sub_dn(rlo,rem); rhi=add_up(rhi,rem);
    }
    inline double upper_bound() const {
        double u = add_up(c0, rhi);
        for (int i=0;i<6;++i) {
            double a=c2[Q6_IDX[i][i]], b=std::fabs(c1[i]);
            if (a < 0.0 && b < mul_dn(-2.0, a)) u = add_up(u, div_up(mul_up(b, b), mul_dn(-4.0, a)));
            else u = add_up(u, add_up(b, a));
        }
        for (int q=0;q<21;++q) if (Q6_I[q]!=Q6_J[q]) u = add_up(u, std::fabs(c2[q]));
        for (int c=0;c<56;++c) u = add_up(u, std::fabs(c3[c]));
        return u;
    }
    inline double lower_bound() const {
        double l = add_dn(c0, rlo);
        for (int i=0;i<6;++i) {
            double a=c2[Q6_IDX[i][i]], b=std::fabs(c1[i]);
            if (a > 0.0 && b < mul_dn(2.0, a)) l = sub_dn(l, div_up(mul_up(b, b), mul_dn(4.0, a)));
            else l = add_dn(l, sub_dn(a, b));
        }
        for (int q=0;q<21;++q) if (Q6_I[q]!=Q6_J[q]) l = sub_dn(l, std::fabs(c2[q]));
        for (int c=0;c<56;++c) l = sub_dn(l, std::fabs(c3[c]));
        return l;
    }
    inline void dim_scores(double sc[6]) const {
        for(int i=0;i<6;++i) sc[i]=std::fabs(c1[i]);
        for(int q=0;q<21;++q){
            double v=(Q6_I[q]==Q6_J[q])?std::max(0.0,c2[q]):std::fabs(c2[q]);
            sc[Q6_I[q]]=add_up(sc[Q6_I[q]],v); if(Q6_I[q]!=Q6_J[q]) sc[Q6_J[q]]=add_up(sc[Q6_J[q]],v);
        }
        for(int c=0;c<56;++c){
            double v=std::fabs(c3[c]);
            sc[C6_I[c]]=add_up(sc[C6_I[c]],v);
            if(C6_J[c]!=C6_I[c]) sc[C6_J[c]]=add_up(sc[C6_J[c]],v);
            if(C6_K[c]!=C6_J[c]) sc[C6_K[c]]=add_up(sc[C6_K[c]],v);
        }
    }
};

// ===========================================================================
// 5. Full 6D Factored O_h TM3 Evaluation (Finite & Compact Infinite Tail!)
// ===========================================================================
struct Box6 { double lo[6], hi[6]; };

static TM3_6D eval_P_tm3(const Box6& B, bool tau_mode, bool* sym_pruned = nullptr) {
    double mid[6], hw[6];
    for (int d=0;d<6;++d) {
        mid[d] = 0.5*(B.lo[d] + B.hi[d]);
        double h1 = sub_up(B.hi[d], mid[d]), h2 = sub_up(mid[d], B.lo[d]);
        hw[d] = (h1 > h2) ? h1 : h2;
    }
    // u_hat = (a, b, 1) / sqrt(1 + a^2 + b^2), O_h axes = {e1, e2, e3}:
    TM3_2D a=TM3_2D::var(mid[0],hw[0],0), b=TM3_2D::var(mid[1],hw[1],1);
    TM3_2D one2; one2.c0=1.0;
    TM3_2D ni = inv_sqrt2(add2(one2, add2(mul2(a,a), mul2(b,b))));
    TM3_2D uh[3] = { mul2(a,ni), mul2(b,ni), ni };

    TM3_2D muP[OCT_MAX_ANG_P + 1][3];
    for (int k=0; k<3; ++k) {
        muP[1][k] = uh[k];
        for (int p=2; p<=OCT_MAX_ANG_P; ++p) muP[p][k] = mul2(muP[p-1][k], uh[k]);
    }
    TM3_2D i4u2 = add2(add2(muP[4][0], muP[4][1]), muP[4][2]);
    TM3_2D i6u2 = add2(add2(muP[6][0], muP[6][1]), muP[6][2]);
    constexpr bool need_i4sq = ((E_HAS[3] | E_HAS[7] | E_HAS[8] | E_HAS[9]) != 0);
    TM3_2D i4sq_u2;
    if (need_i4sq) i4sq_u2 = mul2(i4u2, i4u2);

    // R(t1, t2, t3) in TM3_3D (exact rational Rodrigues formula):
    TM3_3D t1=TM3_3D::var(mid[2],hw[2],0), t2=TM3_3D::var(mid[3],hw[3],1), t3=TM3_3D::var(mid[4],hw[4],2);
    TM3_3D t1s=mul3(t1,t1), t2s=mul3(t2,t2), t3s=mul3(t3,t3), one3; one3.c0=1.0;
    TM3_3D iden = inv3(add3(one3, add3(t1s, add3(t2s, t3s))));
    TM3_3D t12=mul3(t1,t2), t13=mul3(t1,t3), t23=mul3(t2,t3);
    TM3_3D R[3][3] = {
        { mul3(sub3(add3(one3,t1s),add3(t2s,t3s)),iden), mul3(scale3_exact(sub3(t12,t3),2.0),iden), mul3(scale3_exact(add3(t13,t2),2.0),iden) },
        { mul3(scale3_exact(add3(t12,t3),2.0),iden), mul3(sub3(add3(one3,t2s),add3(t1s,t3s)),iden), mul3(scale3_exact(sub3(t23,t1),2.0),iden) },
        { mul3(scale3_exact(sub3(t13,t2),2.0),iden), mul3(scale3_exact(add3(t23,t1),2.0),iden), mul3(sub3(add3(one3,t3s),add3(t1s,t2s)),iden) }
    };

    // For O_h axes {e1, e2, e3}, M[i][j] = e_i . (R e_j) = R[i][j] directly!
    TM3_3D MP[OCT_MAX_ANG_P + 1][3][3];
    for (int i=0; i<3; ++i) {
        for (int j=0; j<3; ++j) {
            MP[1][i][j] = R[i][j];
            for (int d=2; d<=OCT_MAX_ANG_P; ++d) MP[d][i][j] = mul3(MP[d-1][i][j], R[i][j]);
        }
    }

    // v_hat = -R^T u_hat in TM3_5D:
    TM3_5D mvP[OCT_MAX_ANG_P + 1][3];
    for (int j=0; j<3; ++j) {
        TM3_5D acc = neg5(add5(add5(mul_2d_3d(uh[0], R[0][j]), mul_2d_3d(uh[1], R[1][j])), mul_2d_3d(uh[2], R[2][j])));
        mvP[1][j] = acc;
        mvP[2][j] = sqr5(acc);
        for (int q=3; q<=OCT_MAX_ANG_P; ++q) {
            if (q % 2 == 0) mvP[q][j] = sqr5(mvP[q/2][j]);
            else mvP[q][j] = mul5(mvP[q-1][j], acc);
        }
    }
    TM3_5D i4v = add5(add5(mvP[4][0], mvP[4][1]), mvP[4][2]);
    // Exact 2,304x exchange symmetry: (x, R) <-> (-R^T x, R^T) swaps u <-> v, preserves r, overlap, P,
    // and I4 is O_h-invariant -> every orbit hits I4(u) <= I4(v)! Prune strictly if min_B(I4(u) - I4(v)) > 0!
    if (sym_pruned != nullptr) {
        TM3_5D d_i4 = add5(promote2to5(i4u2), neg5(i4v));
        double p_i4 = add_up(add_up(d_i4.b1(), d_i4.b2()), d_i4.b3());
        double lb_i4 = sub_dn(add_dn(d_i4.c0, d_i4.rlo), p_i4);
        if (lb_i4 > 0.0) { *sym_pruned = true; return TM3_6D(); }
    }
    TM3_5D i6v = add5(add5(mvP[6][0], mvP[6][1]), mvP[6][2]);
    TM3_5D i4sq_v;
    if (need_i4sq) i4sq_v = sqr5(i4v);

    RadCtx rctx(mid[5], hw[5], tau_mode);
    TM3_6D P;
    if (E_HAS[0]) P.add_rad1d(rctx.eval_e(0));
    if (E_HAS[1]) P.add_ang5_rad1(add5(promote2to5(i4u2), i4v), rctx.eval_e(1));
    if (E_HAS[2]) P.add_ang5_rad1(add5(promote2to5(i6u2), i6v), rctx.eval_e(2));
    if (E_HAS[3]) P.add_ang5_rad1(add5(promote2to5(i4sq_u2), i4sq_v), rctx.eval_e(3));
    if (E_HAS[4]) P.add_ang5_rad1(mul_2d_5d(i4u2, i4v), rctx.eval_e(4));
    if (E_HAS[5]) P.add_ang5_rad1(add5(mul_2d_5d(i4u2, i6v), mul_2d_5d(i6u2, i4v)), rctx.eval_e(5));
    if (E_HAS[6]) P.add_ang5_rad1(mul_2d_5d(i6u2, i6v), rctx.eval_e(6));
    if (E_HAS[7]) P.add_ang5_rad1(add5(mul_2d_5d(i4u2, i4sq_v), mul_2d_5d(i4sq_u2, i4v)), rctx.eval_e(7));
    if (E_HAS[8]) P.add_ang5_rad1(add5(mul_2d_5d(i6u2, i4sq_v), mul_2d_5d(i4sq_u2, i6v)), rctx.eval_e(8));
    if (E_HAS[9]) P.add_ang5_rad1(mul_2d_5d(i4sq_u2, i4sq_v), rctx.eval_e(9));

    // Cache M_cache[p][d][j] = sum_{i=0..2} muP[p][i] * MP[d][i][j] (only 3 terms!)
    bool has_M[OCT_MAX_ANG_P + 1][OCT_MAX_ANG_P + 1] = {};
    static thread_local TM3_5D M_cache[OCT_MAX_ANG_P + 1][OCT_MAX_ANG_P + 1][3];
    auto get_M = [&](int p, int d, int j) -> const TM3_5D& {
        if (!has_M[p][d]) {
            for (int jj=0; jj<3; ++jj) {
                TM3_5D acc;
                for (int ii=0; ii<3; ++ii) acc = add5(acc, mul_2d_3d(muP[p][ii], MP[d][ii][jj]));
                M_cache[p][d][jj] = acc;
            }
            has_M[p][d] = true;
        }
        return M_cache[p][d][j];
    };

    auto compute_S = [&](int p, int q, int d) -> TM3_5D {
        if (p == 0 && q == 0) {
            TM3_3D acc; for(int i=0;i<3;++i) for(int j=0;j<3;++j) acc = add3(acc, MP[d][i][j]);
            return promote3to5(acc);
        }
        if (p == 0) {
            TM3_5D acc;
            for (int j=0; j<3; ++j) {
                TM3_3D col; for(int i=0;i<3;++i) col = add3(col, MP[d][i][j]);
                acc = add5(acc, mul_3d_5d(col, mvP[q][j]));
            }
            return acc;
        }
        if (q == 0) {
            TM3_5D acc;
            for (int i=0; i<3; ++i) {
                TM3_3D row; for(int j=0;j<3;++j) row = add3(row, MP[d][i][j]);
                acc = add5(acc, mul_2d_3d(muP[p][i], row));
            }
            return acc;
        }
        TM3_5D acc;
        for (int j=0; j<3; ++j) acc = add5(acc, mul5(get_M(p, d, j), mvP[q][j]));
        return acc;
    };

    for (int g=0; g<N_STEIN_GROUPS; ++g) {
        const SteinGroup& G = STEIN_GROUPS[g];
        TM3_5D S = compute_S(G.p, G.q, G.d);
        if (G.is_pair) S = add5(S, compute_S(G.q, G.p, G.d));
        P.add_ang5_rad1(S, rctx.eval_s(g, G));
    }
    return P;
}

// ===========================================================================
// 6. Fast Midpoint-Screened Symmetric Affine+Rotational TM1 Overlap Witness for K_oct
//    K_oct = {y : |y0| + |y1| + |y2| <= 1} = {y : |S4[k] . y| <= 1, k=0..3}
// ===========================================================================
struct TM1 {
    double c0, c1[6], rlo, rhi;
    TM1() : c0(0), rlo(0), rhi(0) { for(int i=0;i<6;++i) c1[i]=0; }
    static TM1 con(double v) { TM1 r; r.c0=v; return r; }
    static TM1 var(double m, double h, int idx) { TM1 r; r.c0=m; r.c1[idx]=h; return r; }
    inline double b1() const { double s=0; for(int i=0;i<6;++i) s=add_up(s,std::fabs(c1[i])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
    inline Iv range() const { double p=b1(); return Iv(sub_dn(add_dn(c0,rlo),p), add_up(add_up(c0,rhi),p)); }
    inline double abs_upper() const {
        double p = b1();
        double hi = add_up(add_up(c0, rhi), p);
        double lo = sub_dn(add_dn(c0, rlo), p);
        return std::max(std::fabs(hi), std::fabs(lo));
    }
};
static TM1 tm1_add(const TM1& a, const TM1& b) {
    TM1 r; double re=0; fold_coeff(add_dn(a.c0,b.c0), add_up(a.c0,b.c0), r.c0, re);
    for(int i=0;i<6;++i) fold_coeff(add_dn(a.c1[i],b.c1[i]), add_up(a.c1[i],b.c1[i]), r.c1[i], re);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static TM1 tm1_sub(const TM1& a, const TM1& b) {
    TM1 nb=b; nb.c0=-b.c0; for(int i=0;i<6;++i)nb.c1[i]=-b.c1[i]; nb.rlo=-b.rhi; nb.rhi=-b.rlo; return tm1_add(a,nb);
}
static TM1 tm1_scale(const TM1& a, double s) {
    TM1 r; double re=0; fold_coeff(mul_dn(a.c0,s), mul_up(a.c0,s), r.c0, re);
    for(int i=0;i<6;++i) fold_coeff(mul_dn(a.c1[i],s), mul_up(a.c1[i],s), r.c1[i], re);
    Iv rr=iv_mul(Iv(a.rlo,a.rhi),Iv(s)); r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static TM1 tm1_mul(const TM1& a, const TM1& b) {
    TM1 r; double re=0; fold_coeff(mul_dn(a.c0,b.c0), mul_up(a.c0,b.c0), r.c0, re);
    for(int i=0;i<6;++i) fold_coeff(add_dn(mul_dn(a.c0,b.c1[i]),mul_dn(a.c1[i],b.c0)), add_up(mul_up(a.c0,b.c1[i]),mul_up(a.c1[i],b.c0)), r.c1[i], re);
    double a1=a.b1(),b1=b.b1(),at=add_up(std::fabs(a.c0),a1),bt=add_up(std::fabs(b.c0),b1);
    double rem=add_up(add_up(mul_up(a1,b1),re), add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static TM1 tm1_inv(const TM1& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inverse hull"); double x0=x.c0; TM1 dx=x; dx.c0=0;
    Iv f0=iv_div_pos(Iv(1),Iv(x0)), f1=iv_neg(iv_div_pos(Iv(1),iv_sqr(Iv(x0))));
    Iv rem2=iv_mul(iv_div_pos(Iv(1),iv_mul(iv_sqr(Ivx),Ivx)), iv_sqr(dx.range()));
    TM1 r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re);
    for(int i=0;i<6;++i){ Iv p=iv_mul(Iv(dx.c1[i]),f1); fold_coeff(p.lo,p.hi,r.c1[i],re); }
    Iv rr=iv_mul(Iv(dx.rlo,dx.rhi),f1); r.rlo=add_dn(sub_dn(rr.lo,re),rem2.lo); r.rhi=add_up(add_up(rr.hi,re),rem2.hi); return r;
}
static TM1 tm1_inv_sqrt(const TM1& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inverse hull"); double x0=x.c0; TM1 dx=x; dx.c0=0;
    Iv s0=iv_sqrt(Iv(x0)), f0=iv_div_pos(Iv(1),s0), f1=iv_neg(iv_div_pos(Iv(0.5),iv_mul(Iv(x0),s0)));
    Iv rem2=iv_mul(iv_div_pos(Iv(0.375),iv_mul(iv_sqr(Ivx),iv_sqrt(Ivx))), iv_sqr(dx.range()));
    TM1 r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re);
    for(int i=0;i<6;++i){ Iv p=iv_mul(Iv(dx.c1[i]),f1); fold_coeff(p.lo,p.hi,r.c1[i],re); }
    Iv rr=iv_mul(Iv(dx.rlo,dx.rhi),f1); r.rlo=add_dn(sub_dn(rr.lo,re),rem2.lo); r.rhi=add_up(add_up(rr.hi,re),rem2.hi); return r;
}

static constexpr double S4_NORM[4][3] = {
    { 1.0,  1.0,  1.0},
    { 1.0,  1.0, -1.0},
    { 1.0, -1.0,  1.0},
    { 1.0, -1.0, -1.0}
};

// Heuristic midpoint witness finder for Octahedron K_oct = {y : |y0|+|y1|+|y2| <= 1}
// Strictly heuristic seed ONLY; 100% soundness is proved by the subsequent FE_UPWARD TM1 check!
static void find_oct_midpoint_witness(const double xm[3], const double Rm[3][3], double ym[3], double& best_s) {
    double r2 = xm[0]*xm[0] + xm[1]*xm[1] + xm[2]*xm[2];
    double r_out_lim = 2.0 * (1.0 + OCT_EPS_CERT_HI);
    if (r2 >= r_out_lim * r_out_lim) { best_s = 10.0; ym[0]=ym[1]=ym[2]=0; return; }

    // 16 half-space constraints: +-S4[k] . y <= s and +- (R S4[k]) . (y - x) <= s
    double A[16][3], B[16];
    for (int k = 0; k < 4; ++k) {
        A[2*k][0]   =  S4_NORM[k][0]; A[2*k][1]   =  S4_NORM[k][1]; A[2*k][2]   =  S4_NORM[k][2]; B[2*k]   = 0.0;
        A[2*k+1][0] = -S4_NORM[k][0]; A[2*k+1][1] = -S4_NORM[k][1]; A[2*k+1][2] = -S4_NORM[k][2]; B[2*k+1] = 0.0;
        double rm0 = Rm[0][0]*S4_NORM[k][0] + Rm[0][1]*S4_NORM[k][1] + Rm[0][2]*S4_NORM[k][2];
        double rm1 = Rm[1][0]*S4_NORM[k][0] + Rm[1][1]*S4_NORM[k][1] + Rm[1][2]*S4_NORM[k][2];
        double rm2 = Rm[2][0]*S4_NORM[k][0] + Rm[2][1]*S4_NORM[k][1] + Rm[2][2]*S4_NORM[k][2];
        double bx = rm0*xm[0] + rm1*xm[1] + rm2*xm[2];
        A[8+2*k][0]   =  rm0; A[8+2*k][1]   =  rm1; A[8+2*k][2]   =  rm2; B[8+2*k]   =  bx;
        A[8+2*k+1][0] = -rm0; A[8+2*k+1][1] = -rm1; A[8+2*k+1][2] = -rm2; B[8+2*k+1] = -bx;
    }
    auto eval_max = [&](const double y[3]) {
        double mx = -1e300;
        for (int k = 0; k < 16; ++k) {
            double v = A[k][0]*y[0] + A[k][1]*y[1] + A[k][2]*y[2] - B[k];
            if (v > mx) mx = v;
        }
        return mx;
    };

    ym[0] = 0.5*xm[0]; ym[1] = 0.5*xm[1]; ym[2] = 0.5*xm[2];
    best_s = eval_max(ym);
    double lim_fast = 1.0 + OCT_EPS_CERT_LO;
    if (best_s < lim_fast - 0.08) return;

    double seeds[15][3] = {
        {0.5*xm[0], 0.5*xm[1], 0.5*xm[2]},
        {0.75*xm[0], 0.75*xm[1], 0.75*xm[2]},
        {0.25*xm[0], 0.25*xm[1], 0.25*xm[2]},
        { 0.85, 0.0, 0.0}, {-0.85, 0.0, 0.0},
        { 0.0, 0.85, 0.0}, { 0.0,-0.85, 0.0},
        { 0.0, 0.0, 0.85}, { 0.0, 0.0,-0.85},
        {xm[0]+0.85*Rm[0][0], xm[1]+0.85*Rm[1][0], xm[2]+0.85*Rm[2][0]},
        {xm[0]-0.85*Rm[0][0], xm[1]-0.85*Rm[1][0], xm[2]-0.85*Rm[2][0]},
        {xm[0]+0.85*Rm[0][1], xm[1]+0.85*Rm[1][1], xm[2]+0.85*Rm[2][1]},
        {xm[0]-0.85*Rm[0][1], xm[1]-0.85*Rm[1][1], xm[2]-0.85*Rm[2][1]},
        {xm[0]+0.85*Rm[0][2], xm[1]+0.85*Rm[1][2], xm[2]+0.85*Rm[2][2]},
        {xm[0]-0.85*Rm[0][2], xm[1]-0.85*Rm[1][2], xm[2]-0.85*Rm[2][2]}
    };
    double y[3] = {ym[0], ym[1], ym[2]};
    for (int si = 1; si < 15; ++si) {
        double sv = eval_max(seeds[si]);
        if (sv < best_s) { best_s = sv; ym[0]=y[0]=seeds[si][0]; ym[1]=y[1]=seeds[si][1]; ym[2]=y[2]=seeds[si][2]; }
    }

    const double betas[5] = {15.0, 120.0, 1200.0, 15000.0, 150000.0};
    for (int bi = 0; bi < 5; ++bi) {
        double beta = betas[bi];
        for (int it = 0; it < 8; ++it) {
            double vals[16], mx = -1e300;
            for (int k = 0; k < 16; ++k) {
                vals[k] = A[k][0]*y[0] + A[k][1]*y[1] + A[k][2]*y[2] - B[k];
                if (vals[k] > mx) mx = vals[k];
            }
            if (mx < best_s) { best_s = mx; ym[0]=y[0]; ym[1]=y[1]; ym[2]=y[2]; }
            double w[16], wsum = 0.0;
            for (int k = 0; k < 16; ++k) {
                double e = beta * (vals[k] - mx);
                w[k] = (e > -50.0) ? std::exp(e) : 0.0;
                wsum += w[k];
            }
            double g[3] = {0,0,0}, lam = 1e-3;
            double H[3][3] = {{lam,0,0},{0,lam,0},{0,0,lam}};
            for (int k = 0; k < 16; ++k) {
                double pk = w[k] / wsum;
                g[0] += pk*A[k][0]; g[1] += pk*A[k][1]; g[2] += pk*A[k][2];
            }
            for (int k = 0; k < 16; ++k) {
                double pk = w[k] / wsum;
                if (pk <= 0.0) continue;
                double e0=A[k][0]-g[0], e1=A[k][1]-g[1], e2=A[k][2]-g[2], bp=beta*pk;
                H[0][0]+=bp*e0*e0; H[0][1]+=bp*e0*e1; H[0][2]+=bp*e0*e2;
                H[1][1]+=bp*e1*e1; H[1][2]+=bp*e1*e2; H[2][2]+=bp*e2*e2;
            }
            H[1][0]=H[0][1]; H[2][0]=H[0][2]; H[2][1]=H[1][2];
            double det = H[0][0]*(H[1][1]*H[2][2]-H[1][2]*H[2][1])
                       - H[0][1]*(H[1][0]*H[2][2]-H[1][2]*H[2][0])
                       + H[0][2]*(H[1][0]*H[2][1]-H[1][1]*H[2][0]);
            if (std::fabs(det) < 1e-18) break;
            double invd = 1.0 / det;
            double dy[3] = {
                -invd*((H[1][1]*H[2][2]-H[1][2]*H[2][1])*g[0] + (H[0][2]*H[2][1]-H[0][1]*H[2][2])*g[1] + (H[0][1]*H[1][2]-H[0][2]*H[1][1])*g[2]),
                -invd*((H[1][2]*H[2][0]-H[1][0]*H[2][2])*g[0] + (H[0][0]*H[2][2]-H[0][2]*H[2][0])*g[1] + (H[0][2]*H[1][0]-H[0][0]*H[1][2])*g[2]),
                -invd*((H[1][0]*H[2][1]-H[1][1]*H[2][0])*g[0] + (H[0][1]*H[2][0]-H[0][0]*H[2][1])*g[1] + (H[0][0]*H[1][1]-H[0][1]*H[1][0])*g[2])
            };
            double step = 1.0, cur_f = mx; bool moved = false;
            for (int ls = 0; ls < 14; ++ls) {
                double ny[3] = {y[0]+step*dy[0], y[1]+step*dy[1], y[2]+step*dy[2]};
                double nf = eval_max(ny);
                if (nf < cur_f - 1e-14) { y[0]=ny[0]; y[1]=ny[1]; y[2]=ny[2]; moved=true; if(nf<best_s){best_s=nf; ym[0]=ny[0];ym[1]=ny[1];ym[2]=ny[2];} break; }
                step *= 0.5;
            }
            if (!moved || dy[0]*dy[0]+dy[1]*dy[1]+dy[2]*dy[2] < 1e-16) break;
        }
    }
    // Exact 3x3 active-set LP vertex polish when near contact boundary (1e-15 precision!)
    if (best_s > lim_fast - 0.03 && best_s < lim_fast + 0.05) {
        for (int pass = 0; pass < 2; ++pass) {
            int ord[16]; double vs[16];
            for (int k = 0; k < 16; ++k) {
                ord[k] = k;
                vs[k] = A[k][0]*ym[0] + A[k][1]*ym[1] + A[k][2]*ym[2] - B[k];
            }
            for (int i = 0; i < 7; ++i) {
                int bj = i;
                for (int j = i + 1; j < 16; ++j) if (vs[ord[j]] > vs[ord[bj]]) bj = j;
                std::swap(ord[i], ord[bj]);
            }
            bool improved = false;
            for (int a0 = 0; a0 < 7; ++a0) {
                int i0 = ord[a0];
                for (int a1 = a0 + 1; a1 < 7; ++a1) {
                    int i1 = ord[a1];
                    double M00 = A[i1][0] - A[i0][0], M01 = A[i1][1] - A[i0][1], M02 = A[i1][2] - A[i0][2], r0 = B[i1] - B[i0];
                    for (int a2 = a1 + 1; a2 < 7; ++a2) {
                        int i2 = ord[a2];
                        double M10 = A[i2][0] - A[i0][0], M11 = A[i2][1] - A[i0][1], M12 = A[i2][2] - A[i0][2], r1 = B[i2] - B[i0];
                        for (int a3 = a2 + 1; a3 < 7; ++a3) {
                            int i3 = ord[a3];
                            double M20 = A[i3][0] - A[i0][0], M21 = A[i3][1] - A[i0][1], M22 = A[i3][2] - A[i0][2], r2 = B[i3] - B[i0];
                            double det = M00*(M11*M22 - M12*M21) - M01*(M10*M22 - M12*M20) + M02*(M10*M21 - M11*M20);
                            if (std::fabs(det) < 1e-12) continue;
                            double id = 1.0 / det;
                            double cy[3] = {
                                id * (r0*(M11*M22 - M12*M21) - M01*(r1*M22 - M12*r2) + M02*(r1*M21 - M11*r2)),
                                id * (M00*(r1*M22 - M12*r2) - r0*(M10*M22 - M12*M20) + M02*(M10*r2 - r1*M20)),
                                id * (M00*(M11*r2 - r1*M21) - M01*(M10*r2 - r1*M20) + r0*(M10*M21 - M11*M20))
                            };
                            double cs = eval_max(cy);
                            if (cs < best_s - 1e-13) {
                                best_s = cs; ym[0] = cy[0]; ym[1] = cy[1]; ym[2] = cy[2];
                                improved = true;
                            }
                        }
                    }
                }
            }
            if (!improved) break;
        }
    }
    // Log-Barrier Analytic Center polish when strictly inside overlap (moves off degenerate vertices!)
    if (best_s < lim_fast - 1e-12 && best_s > lim_fast - 0.08) {
        double yc[3] = {ym[0], ym[1], ym[2]};
        auto eval_phi = [&](const double p[3], double& mx_out) {
            double phi = 0.0; mx_out = -1e300;
            for (int k = 0; k < 16; ++k) {
                double v = A[k][0]*p[0] + A[k][1]*p[1] + A[k][2]*p[2] - B[k];
                if (v > mx_out) mx_out = v;
                double sl = lim_fast - v;
                if (sl <= 1e-13) return 1e300;
                phi -= std::log(sl);
            }
            return phi;
        };
        double cur_mx = best_s;
        double cur_phi = eval_phi(yc, cur_mx);
        for (int it = 0; it < 6; ++it) {
            double g[3] = {0,0,0}, H[3][3] = {{1e-6,0,0},{0,1e-6,0},{0,0,1e-6}};
            for (int k = 0; k < 16; ++k) {
                double sl = lim_fast - (A[k][0]*yc[0] + A[k][1]*yc[1] + A[k][2]*yc[2] - B[k]);
                double inv1 = 1.0 / sl, inv2 = inv1 * inv1;
                g[0] += inv1*A[k][0]; g[1] += inv1*A[k][1]; g[2] += inv1*A[k][2];
                H[0][0] += inv2*A[k][0]*A[k][0]; H[0][1] += inv2*A[k][0]*A[k][1]; H[0][2] += inv2*A[k][0]*A[k][2];
                H[1][1] += inv2*A[k][1]*A[k][1]; H[1][2] += inv2*A[k][1]*A[k][2]; H[2][2] += inv2*A[k][2]*A[k][2];
            }
            H[1][0]=H[0][1]; H[2][0]=H[0][2]; H[2][1]=H[1][2];
            double det = H[0][0]*(H[1][1]*H[2][2]-H[1][2]*H[2][1])
                       - H[0][1]*(H[1][0]*H[2][2]-H[1][2]*H[2][0])
                       + H[0][2]*(H[1][0]*H[2][1]-H[1][1]*H[2][0]);
            if (std::fabs(det) < 1e-24) break;
            double id = 1.0 / det;
            double dy[3] = {
                -id*((H[1][1]*H[2][2]-H[1][2]*H[2][1])*g[0] + (H[0][2]*H[2][1]-H[0][1]*H[2][2])*g[1] + (H[0][1]*H[1][2]-H[0][2]*H[1][1])*g[2]),
                -id*((H[1][2]*H[2][0]-H[1][0]*H[2][2])*g[0] + (H[0][0]*H[2][2]-H[0][2]*H[2][0])*g[1] + (H[0][2]*H[1][0]-H[0][0]*H[1][2])*g[2]),
                -id*((H[1][0]*H[2][1]-H[1][1]*H[2][0])*g[0] + (H[0][1]*H[2][0]-H[0][0]*H[2][1])*g[1] + (H[0][0]*H[1][1]-H[0][1]*H[1][0])*g[2])
            };
            double step = 1.0; bool moved = false;
            for (int ls = 0; ls < 12; ++ls) {
                double ny[3] = {yc[0]+step*dy[0], yc[1]+step*dy[1], yc[2]+step*dy[2]};
                double nmx = 10.0;
                double nphi = eval_phi(ny, nmx);
                if (nphi < cur_phi - 1e-10) {
                    yc[0]=ny[0]; yc[1]=ny[1]; yc[2]=ny[2]; cur_phi=nphi; cur_mx=nmx; moved=true; break;
                }
                step *= 0.5;
            }
            if (!moved) break;
        }
        if (cur_mx < lim_fast) { ym[0]=yc[0]; ym[1]=yc[1]; ym[2]=yc[2]; best_s=cur_mx; }
    }
}

struct OvFaces {
    bool valid = false;
    TM1 chks[8]; // 4 faces of Oct1 (y0+-y1+-y2) + 4 faces of Oct2 (w0+-w1+-w2)
    double lim = 1.0;
};

// Exact 100%-sound FE_UPWARD Linear-Combination Contact-Boundary Pruner:
// If for EVERY one of the 16 signed faces g_m(delta) = +-chks[k](delta) - lim,
// either g_m(delta) < 0 on all of B, OR exists lambda > 0 such that
//   max_{delta in [-1,1]^6} (P(delta) + lambda * g_m(delta)) < 0,
// then EVERY delta in B either has P(delta) < 0 OR satisfies all 16 overlap inequalities (hence overlaps)!
static bool certify_contact_slemma(const TM3_6D& P, const OvFaces& F) {
    if (!F.valid) return false;
    double P0 = P.c0;
    double P_rem = P.rhi;
    for (int q=0; q<21; ++q) {
        if (Q6_I[q] == Q6_J[q]) { if (P.c2[q] > 0.0) P_rem = add_up(P_rem, P.c2[q]); }
        else P_rem = add_up(P_rem, std::fabs(P.c2[q]));
    }
    for (int c=0; c<56; ++c) P_rem = add_up(P_rem, std::fabs(P.c3[c]));
    for (int k = 0; k < 8; ++k) {
        for (int sgn = 0; sgn < 2; ++sgn) {
            double g0 = (sgn == 0) ? sub_up(F.chks[k].c0, F.lim) : sub_up(-F.chks[k].c0, F.lim);
            double g_rem = (sgn == 0) ? F.chks[k].rhi : (-F.chks[k].rlo);
            double g1[6];
            double gb1 = 0.0;
            for (int d = 0; d < 6; ++d) {
                g1[d] = (sgn == 0) ? F.chks[k].c1[d] : (-F.chks[k].c1[d]);
                gb1 = add_up(gb1, std::fabs(g1[d]));
            }
            // Fast pass: face already strictly satisfied across entire box!
            if (add_up(add_up(g0, g_rem), gb1) < 0.0) continue;

            // Collect exact convex piecewise-linear breakpoints lambda > 0:
            double cands[8]; int nc = 0;
            double dot_pg = 0.0, n2_g = 0.0;
            for (int d = 0; d < 6; ++d) {
                dot_pg += P.c1[d] * g1[d];
                n2_g += g1[d] * g1[d];
                if (g1[d] != 0.0) {
                    double l = -P.c1[d] / g1[d];
                    if (l > 0.0 && std::isfinite(l)) cands[nc++] = l;
                }
            }
            if (n2_g > 0.0 && dot_pg < 0.0) {
                double l = -dot_pg / n2_g;
                if (l > 0.0 && std::isfinite(l)) cands[nc++] = l;
            }
            bool face_ok = false;
            for (int ci = 0; ci < nc; ++ci) {
                double lam = cands[ci];
                double c0_hi = add_up(P0, mul_up(lam, g0));
                double rem_hi = add_up(P_rem, mul_up(lam, g_rem));
                double lin_hi = 0.0;
                for (int d = 0; d < 6; ++d) {
                    double plo = mul_dn(lam, g1[d]);
                    double phi = mul_up(lam, g1[d]);
                    double slo = add_dn(P.c1[d], plo);
                    double shi = add_up(P.c1[d], phi);
                    lin_hi = add_up(lin_hi, std::max(std::fabs(slo), std::fabs(shi)));
                }
                double tot_hi = add_up(add_up(c0_hi, rem_hi), lin_hi);
                if (std::isfinite(tot_hi) && tot_hi < 0.0) {
                    face_ok = true; break;
                }
            }
            if (!face_ok) return false;
        }
    }
    return true;
}

static bool box_wholly_inside_overlap(const Box6& B, int& ov_split_dim, bool& mid_overlaps, OvFaces* out_faces = nullptr) {
    ov_split_dim = -1; mid_overlaps = false;
    double mid[6], hw[6];
    for (int d=0;d<6;++d) { mid[d]=0.5*(B.lo[d]+B.hi[d]); hw[d]=std::max(sub_up(B.hi[d],mid[d]), sub_up(mid[d],B.lo[d])); }
    double a_m=mid[0], b_m=mid[1], t1m=mid[2], t2m=mid[3], t3m=mid[4], r_m=mid[5];
    double invn = 1.0/std::sqrt(1.0 + a_m*a_m + b_m*b_m);
    double xm[3] = { r_m*a_m*invn, r_m*b_m*invn, r_m*invn };
    double den = 1.0 + t1m*t1m + t2m*t2m + t3m*t3m;
    double Rm[3][3] = {
        {(1+t1m*t1m-t2m*t2m-t3m*t3m)/den, 2*(t1m*t2m-t3m)/den, 2*(t1m*t3m+t2m)/den},
        {2*(t1m*t2m+t3m)/den, (1-t1m*t1m+t2m*t2m-t3m*t3m)/den, 2*(t2m*t3m-t1m)/den},
        {2*(t1m*t3m-t2m)/den, 2*(t2m*t3m+t1m)/den, (1-t1m*t1m-t2m*t2m+t3m*t3m)/den}
    };
    double ym[3], best_s = 10.0;
    find_oct_midpoint_witness(xm, Rm, ym, best_s);
    double lim = add_dn(1.0, OCT_EPS_CERT_LO);
    if (best_s >= lim) {
        // Midpoint is outside overlap, but if close to contact boundary, build linear witness faces for S-lemma pruning!
        if (out_faces == nullptr || best_s > lim + 0.06) return false;
    } else {
        mid_overlaps = true;
    }

    double zm[3];
    for(int j=0;j<3;++j) zm[j]=Rm[0][j]*(ym[0]-xm[0])+Rm[1][j]*(ym[1]-xm[1])+Rm[2][j]*(ym[2]-xm[2]);
    TM1 a=TM1::var(mid[0],hw[0],0), b=TM1::var(mid[1],hw[1],1), r=TM1::var(mid[5],hw[5],5);
    TM1 ni=tm1_inv_sqrt(tm1_add(TM1::con(1), tm1_add(tm1_mul(a,a), tm1_mul(b,b))));
    TM1 x[3]={tm1_mul(r,tm1_mul(a,ni)), tm1_mul(r,tm1_mul(b,ni)), tm1_mul(r,ni)};
    TM1 t1=TM1::var(mid[2],hw[2],2), t2=TM1::var(mid[3],hw[3],3), t3=TM1::var(mid[4],hw[4],4);
    TM1 t1s=tm1_mul(t1,t1), t2s=tm1_mul(t2,t2), t3s=tm1_mul(t3,t3);
    TM1 iden=tm1_inv(tm1_add(TM1::con(1), tm1_add(t1s, tm1_add(t2s, t3s))));
    TM1 t12=tm1_mul(t1,t2), t13=tm1_mul(t1,t3), t23=tm1_mul(t2,t3);
    TM1 R[3][3]={
        {tm1_mul(tm1_sub(tm1_add(TM1::con(1),t1s),tm1_add(t2s,t3s)),iden), tm1_mul(tm1_scale(tm1_sub(t12,t3),2.0),iden), tm1_mul(tm1_scale(tm1_add(t13,t2),2.0),iden)},
        {tm1_mul(tm1_scale(tm1_add(t12,t3),2.0),iden), tm1_mul(tm1_sub(tm1_add(TM1::con(1),t2s),tm1_add(t1s,t3s)),iden), tm1_mul(tm1_scale(tm1_sub(t23,t1),2.0),iden)},
        {tm1_mul(tm1_scale(tm1_sub(t13,t2),2.0),iden), tm1_mul(tm1_scale(tm1_add(t23,t1),2.0),iden), tm1_mul(tm1_sub(tm1_add(TM1::con(1),t3s),tm1_add(t1s,t2s)),iden)}
    };
    TM1 y[3], ymx[3];
    for(int i=0;i<3;++i){
        TM1 dx=tm1_sub(x[i],TM1::con(xm[i]));
        TM1 dRz=tm1_add(tm1_scale(tm1_sub(R[i][0],TM1::con(Rm[i][0])),zm[0]),
                tm1_add(tm1_scale(tm1_sub(R[i][1],TM1::con(Rm[i][1])),zm[1]), tm1_scale(tm1_sub(R[i][2],TM1::con(Rm[i][2])),zm[2])));
        y[i]=tm1_add(TM1::con(ym[i]), tm1_scale(tm1_add(dx,dRz),0.5));
        ymx[i]=tm1_sub(y[i],x[i]);
    }
    auto pick_dim = [&](const TM1& acc) {
        int bd = 0; double bv = -1.0;
        if (acc.rmag() > 0.5 * acc.b1()) {
            for (int d=0; d<6; ++d) { double v = hw[d]*(d==5?1.0:(d>=2?2.0:1.2)); if (v > bv) { bv=v; bd=d; } }
        } else {
            for (int d=0; d<6; ++d) { double v = std::fabs(acc.c1[d]); if (v > bv) { bv=v; bd=d; } }
        }
        ov_split_dim = bd;
    };
    auto check_l1_tm1 = [&](const TM1 v[3], TM1& fail_acc) -> bool {
        TM1 v0p1 = tm1_add(v[0], v[1]), v0m1 = tm1_sub(v[0], v[1]);
        TM1 chks[4] = { tm1_add(v0p1, v[2]), tm1_sub(v0p1, v[2]), tm1_add(v0m1, v[2]), tm1_sub(v0m1, v[2]) };
        for (int k=0; k<4; ++k) {
            if (!(chks[k].abs_upper() < lim)) { fail_acc = chks[k]; return false; }
        }
        return true;
    };
    // (A) Symmetric alpha=0.5 witness: |y|_1 < lim AND |R^T(y-x)|_1 < lim
    TM1 fail_acc;
    if (mid_overlaps) {
        bool ok_sym = check_l1_tm1(y, fail_acc);
        if (ok_sym) {
            TM1 w[3];
            for(int j=0;j<3;++j) w[j]=tm1_add(tm1_mul(R[0][j],ymx[0]), tm1_add(tm1_mul(R[1][j],ymx[1]), tm1_mul(R[2][j],ymx[2])));
            if (check_l1_tm1(w, fail_acc)) return true;
        }
    }
    // (A2) Implicit-Function Analytic-Center Linear Witness y_opt(B) = ym + sum_d J_y[:,d] * delta_d:
    //      Tracks thin 60-deg twisted face wafers, sliding edge-edge, and vertex-face contacts to O(h^2)!
    //      100% sound: y_opt is an explicit zero-remainder affine polynomial verified in rigorous FE_UPWARD TM1!
    {
        static const double S8[8][3] = {
            { 1, 1, 1}, { 1, 1,-1}, { 1,-1, 1}, { 1,-1,-1},
            {-1, 1, 1}, {-1, 1,-1}, {-1,-1, 1}, {-1,-1,-1}
        };
        double Ak[16][3], sl[16];
        double dymx[3] = { ym[0]-xm[0], ym[1]-xm[1], ym[2]-xm[2] };
        bool ok_sl = true;
        double lim_bar = std::max(lim, best_s + 1e-3);
        for (int k=0; k<8; ++k) {
            Ak[k][0]=S8[k][0]; Ak[k][1]=S8[k][1]; Ak[k][2]=S8[k][2];
            sl[k] = lim_bar - (Ak[k][0]*ym[0] + Ak[k][1]*ym[1] + Ak[k][2]*ym[2]);
            if (sl[k] <= 1e-13) { ok_sl = false; break; }
            for (int i=0; i<3; ++i)
                Ak[8+k][i] = Rm[i][0]*S8[k][0] + Rm[i][1]*S8[k][1] + Rm[i][2]*S8[k][2];
            sl[8+k] = lim_bar - (Ak[8+k][0]*dymx[0] + Ak[8+k][1]*dymx[1] + Ak[8+k][2]*dymx[2]);
            if (sl[8+k] <= 1e-13) { ok_sl = false; break; }
        }
        if (ok_sl) {
            double H[3][3] = {{1e-6,0,0},{0,1e-6,0},{0,0,1e-6}};
            for (int k=0; k<16; ++k) {
                double inv2 = 1.0 / (sl[k] * sl[k]);
                H[0][0] += inv2*Ak[k][0]*Ak[k][0]; H[0][1] += inv2*Ak[k][0]*Ak[k][1]; H[0][2] += inv2*Ak[k][0]*Ak[k][2];
                H[1][1] += inv2*Ak[k][1]*Ak[k][1]; H[1][2] += inv2*Ak[k][1]*Ak[k][2]; H[2][2] += inv2*Ak[k][2]*Ak[k][2];
            }
            H[1][0]=H[0][1]; H[2][0]=H[0][2]; H[2][1]=H[1][2];
            double det = H[0][0]*(H[1][1]*H[2][2]-H[1][2]*H[2][1])
                       - H[0][1]*(H[1][0]*H[2][2]-H[1][2]*H[2][0])
                       + H[0][2]*(H[1][0]*H[2][1]-H[1][1]*H[2][0]);
            if (std::fabs(det) > 1e-24) {
                double id = 1.0 / det;
                double Hi[3][3] = {
                    { id*(H[1][1]*H[2][2]-H[1][2]*H[2][1]), id*(H[0][2]*H[2][1]-H[0][1]*H[2][2]), id*(H[0][1]*H[1][2]-H[0][2]*H[1][1]) },
                    { id*(H[1][2]*H[2][0]-H[1][0]*H[2][2]), id*(H[0][0]*H[2][2]-H[0][2]*H[2][0]), id*(H[0][2]*H[1][0]-H[0][0]*H[1][2]) },
                    { id*(H[1][0]*H[2][1]-H[1][1]*H[2][0]), id*(H[0][1]*H[2][0]-H[0][0]*H[2][1]), id*(H[0][0]*H[1][1]-H[0][1]*H[1][0]) }
                };
                TM1 yopt[3];
                for (int i=0; i<3; ++i) yopt[i].c0 = ym[i];
                for (int d=0; d<6; ++d) {
                    double rhs[3] = {0.0, 0.0, 0.0};
                    double dx0 = x[0].c1[d], dx1 = x[1].c1[d], dx2 = x[2].c1[d];
                    for (int k=0; k<8; ++k) {
                        double da0 = R[0][0].c1[d]*S8[k][0] + R[0][1].c1[d]*S8[k][1] + R[0][2].c1[d]*S8[k][2];
                        double da1 = R[1][0].c1[d]*S8[k][0] + R[1][1].c1[d]*S8[k][1] + R[1][2].c1[d]*S8[k][2];
                        double da2 = R[2][0].c1[d]*S8[k][0] + R[2][1].c1[d]*S8[k][1] + R[2][2].c1[d]*S8[k][2];
                        double inv1 = 1.0 / sl[8+k], inv2 = inv1 * inv1;
                        double dv = (da0*dymx[0] + da1*dymx[1] + da2*dymx[2])
                                  - (Ak[8+k][0]*dx0 + Ak[8+k][1]*dx1 + Ak[8+k][2]*dx2);
                        rhs[0] += inv1*da0 + inv2*dv*Ak[8+k][0];
                        rhs[1] += inv1*da1 + inv2*dv*Ak[8+k][1];
                        rhs[2] += inv1*da2 + inv2*dv*Ak[8+k][2];
                    }
                    for (int i=0; i<3; ++i)
                        yopt[i].c1[d] = -(Hi[i][0]*rhs[0] + Hi[i][1]*rhs[1] + Hi[i][2]*rhs[2]);
                }
                TM1 ymx_o[3], w_o[3];
                for (int i=0; i<3; ++i) ymx_o[i] = tm1_sub(yopt[i], x[i]);
                for (int j=0; j<3; ++j)
                    w_o[j] = tm1_add(tm1_mul(R[0][j], ymx_o[0]), tm1_add(tm1_mul(R[1][j], ymx_o[1]), tm1_mul(R[2][j], ymx_o[2])));
                TM1 opt_fail;
                if (check_l1_tm1(yopt, opt_fail) && check_l1_tm1(w_o, opt_fail)) return true;
                if (out_faces != nullptr) {
                    out_faces->valid = true; out_faces->lim = lim;
                    TM1 y0p1 = tm1_add(yopt[0], yopt[1]), y0m1 = tm1_sub(yopt[0], yopt[1]);
                    out_faces->chks[0] = tm1_add(y0p1, yopt[2]); out_faces->chks[1] = tm1_sub(y0p1, yopt[2]);
                    out_faces->chks[2] = tm1_add(y0m1, yopt[2]); out_faces->chks[3] = tm1_sub(y0m1, yopt[2]);
                    TM1 w0p1 = tm1_add(w_o[0], w_o[1]), w0m1 = tm1_sub(w_o[0], w_o[1]);
                    out_faces->chks[4] = tm1_add(w0p1, w_o[2]); out_faces->chks[5] = tm1_sub(w0p1, w_o[2]);
                    out_faces->chks[6] = tm1_add(w0m1, w_o[2]); out_faces->chks[7] = tm1_sub(w0m1, w_o[2]);
                }
                if (mid_overlaps && opt_fail.abs_upper() < fail_acc.abs_upper()) fail_acc = opt_fail;
            }
        }
    }
    if (!mid_overlaps) return false;
    // (B) Exact Oct2-vertex-pinned witness (alpha=1.0): y(B) = x(B) + R(B)*zm => R^T(y-x) == zm (exact constant!)
    double zm_l1_up = add_up(add_up(std::fabs(zm[0]), std::fabs(zm[1])), std::fabs(zm[2]));
    if (zm_l1_up < lim) {
        TM1 yp[3], tmp_fail;
        for (int i=0;i<3;++i)
            yp[i] = tm1_add(x[i], tm1_add(tm1_scale(R[i][0], zm[0]), tm1_add(tm1_scale(R[i][1], zm[1]), tm1_scale(R[i][2], zm[2]))));
        if (check_l1_tm1(yp, tmp_fail)) return true;
    }
    // (C) Exact Oct1-vertex-pinned witness (alpha=0.0): y(B) == ym (exact constant!) => w(B) = R(B)^T(ym - x(B))
    double ym_l1_up = add_up(add_up(std::fabs(ym[0]), std::fabs(ym[1])), std::fabs(ym[2]));
    if (ym_l1_up < lim) {
        TM1 ymx0[3], w0[3], tmp_fail;
        for (int i=0;i<3;++i) ymx0[i] = tm1_sub(TM1::con(ym[i]), x[i]);
        for (int j=0;j<3;++j) w0[j] = tm1_add(tm1_mul(R[0][j], ymx0[0]), tm1_add(tm1_mul(R[1][j], ymx0[1]), tm1_mul(R[2][j], ymx0[2])));
        if (check_l1_tm1(w0, tmp_fail)) return true;
    }
    pick_dim(fail_acc);
    return false;
}

// ===========================================================================
// 7. Point Evaluator & Hardened Startup Soundness Audit (MAJOR 6)
//    Deterministic xorshift64* PRNG (ZERO std::rand!), wide-box TM unit guards
//    (catching M1/M2/M3/M5), overlap/S-lemma/sym-prune self-tests, and tight
//    enclosure checks on finite + TAIL_TAU!
// ===========================================================================
static double eval_P_point(double a, double b, double t1, double t2, double t3, double x5, bool tau_mode) {
    double invn = 1.0/std::sqrt(1.0 + a*a + b*b);
    double uh[3]={a*invn, b*invn, invn};
    double den=1.0+t1*t1+t2*t2+t3*t3;
    double R[3][3]={
        {(1+t1*t1-t2*t2-t3*t3)/den, 2*(t1*t2-t3)/den, 2*(t1*t3+t2)/den},
        {2*(t1*t2+t3)/den, (1-t1*t1+t2*t2-t3*t3)/den, 2*(t2*t3-t1)/den},
        {2*(t1*t3-t2)/den, 2*(t2*t3+t1)/den, (1-t1*t1-t2*t2+t3*t3)/den}
    };
    double vh[3]; for(int j=0;j<3;++j) vh[j]=-(uh[0]*R[0][j]+uh[1]*R[1][j]+uh[2]*R[2][j]);
    double i4u=0, i4v=0, i6u=0, i6v=0;
    for(int k=0;k<3;++k){
        double u2=uh[k]*uh[k], v2=vh[k]*vh[k];
        double u4=u2*u2, v4=v2*v2;
        i4u+=u4; i4v+=v4; i6u+=u4*u2; i6v+=v4*v2;
    }
    double i4sq_u = i4u*i4u, i4sq_v = i4v*i4v;
    double sa_p[MAX_KT + 1], x2_p[MAX_KT + 1];
    double x2 = x5 * x5;
    sa_p[0] = 1.0; x2_p[0] = 1.0;
    for (int k=1; k<=MAX_KT; ++k) { sa_p[k] = sa_p[k-1] * OCT_SA_SQ; x2_p[k] = x2_p[k-1] * x2; }
    double rad_w[MAX_KT + 1];
    for (int k=0; k<=MAX_KT; ++k) rad_w[k] = sa_p[k] * x2_p[tau_mode ? (MAX_KT - k) : k];
    auto rad = [&](const CertIv* C, int mn, int mx) {
        double acc = 0.0;
        for (int k=mn; k<=mx; ++k) {
            if (C[k].lo==0.0 && C[k].hi==0.0) continue;
            acc += 0.5*(C[k].lo+C[k].hi) * rad_w[k];
        }
        return acc;
    };
    double muP[OCT_MAX_ANG_P + 1][3], mvP[OCT_MAX_ANG_P + 1][3], MP[OCT_MAX_ANG_P + 1][3][3];
    for (int i=0; i<3; ++i) {
        muP[0][i] = 1.0; mvP[0][i] = 1.0;
        for (int p=1; p<=OCT_MAX_ANG_P; ++p) { muP[p][i] = muP[p-1][i] * uh[i]; mvP[p][i] = mvP[p-1][i] * vh[i]; }
        for (int j=0; j<3; ++j) {
            MP[0][i][j] = 1.0;
            for (int d=1; d<=OCT_MAX_ANG_P; ++d) MP[d][i][j] = MP[d-1][i][j] * R[i][j];
        }
    }
    double e_ang[N_E_GROUPS] = {
        1.0, i4u+i4v, i6u+i6v, i4sq_u+i4sq_v,
        i4u*i4v, i4u*i6v + i6u*i4v, i6u*i6v,
        i4u*i4sq_v + i4sq_u*i4v, i6u*i4sq_v + i4sq_u*i6v, i4sq_u*i4sq_v
    };
    double ps = 0.0;
    for (int ei=0; ei<N_E_GROUPS; ++ei) {
        if (E_HAS[ei]) ps += e_ang[ei] * rad(E_POLYS[ei], 0, MAX_KT);
    }
    for (int g=0; g<N_STEIN_GROUPS; ++g) {
        const SteinGroup& G = STEIN_GROUPS[g];
        double S1=0, S2=0;
        const double (&Mp)[3] = muP[G.p], (&Mq)[3] = mvP[G.q];
        const double (&Mpq)[3] = muP[G.q], (&Mqp)[3] = mvP[G.p];
        const double (&Md)[3][3] = MP[G.d];
        if (!G.is_pair) {
            for(int i=0;i<3;++i){ double ui=Mp[i]; for(int j=0;j<3;++j) S1 += ui * Mq[j] * Md[i][j]; }
        } else {
            for(int i=0;i<3;++i){ double u1=Mp[i], u2=Mpq[i]; for(int j=0;j<3;++j){ double md=Md[i][j]; S1 += u1*Mq[j]*md; S2 += u2*Mqp[j]*md; } }
        }
        ps += (S1 + S2) * rad(G.c, G.min_kt, G.max_kt);
    }
    return ps;
}

static bool scalar_point_overlaps_eps(double a, double b, double t1, double t2, double t3, double r) {
    double invn = 1.0 / std::sqrt(1.0 + a*a + b*b);
    double x[3] = { r*a*invn, r*b*invn, r*invn };
    double den = 1.0 + t1*t1 + t2*t2 + t3*t3;
    double R[3][3] = {
        {(1+t1*t1-t2*t2-t3*t3)/den, 2*(t1*t2-t3)/den, 2*(t1*t3+t2)/den},
        {2*(t1*t2+t3)/den, (1-t1*t1+t2*t2-t3*t3)/den, 2*(t2*t3-t1)/den},
        {2*(t1*t3-t2)/den, 2*(t2*t3+t1)/den, (1-t1*t1-t2*t2+t3*t3)/den}
    };
    double ym[3], best_s = 10.0;
    find_oct_midpoint_witness(x, R, ym, best_s);
    // Double-check directly via L1 norms of ym and R^T(ym - x)
    double l1_a = std::fabs(ym[0]) + std::fabs(ym[1]) + std::fabs(ym[2]);
    double dx[3] = { ym[0]-x[0], ym[1]-x[1], ym[2]-x[2] };
    double w[3];
    for (int j=0;j<3;++j) w[j] = R[0][j]*dx[0] + R[1][j]*dx[1] + R[2][j]*dx[2];
    double l1_b = std::fabs(w[0]) + std::fabs(w[1]) + std::fabs(w[2]);
    return std::max(l1_a, l1_b) < (1.0 + OCT_EPS_CERT_HI) + 1e-10;
}

static bool run_bulk_tm_unit_guards() {
    start_tm();
    // Guard M1: wide-box inv_sqrt2 and inv3 Lagrange remainder test!
    {
        TM3_2D x2 = TM3_2D::var(1.0, 0.45, 0);
        Iv rg2 = inv_sqrt2(x2).range();
        if (!(rg2.lo <= 1.0/std::sqrt(1.45) && 1.0/std::sqrt(0.55) <= rg2.hi)) {
            std::fprintf(stderr, "BULK UNIT GUARD M1 FAIL (inv_sqrt2)\n"); return false;
        }
        TM3_3D x3 = TM3_3D::var(1.0, 0.45, 0);
        Iv rg3 = inv3(x3).range();
        if (!(rg3.lo <= 1.0/1.45 && 1.0/0.55 <= rg3.hi)) {
            std::fprintf(stderr, "BULK UNIT GUARD M1 FAIL (inv3)\n"); return false;
        }
    }
    // Guard M2: wide-box high-order truncation test on mul2, mul3, mul5, sqr5!
    {
        TM3_5D p5; p5.c3[C5_IDX[0][0][0]] = 0.5;
        TM3_5D q5 = mul5(p5, p5), s5 = sqr5(p5);
        if (!(q5.rhi >= 0.25 && s5.rhi >= 0.25)) {
            std::fprintf(stderr, "BULK UNIT GUARD M2 FAIL (mul5/sqr5 hi_ord dropped!)\n"); return false;
        }
        TM3_2D p2; p2.c3[C2_IDX[0][0][0]] = 0.5;
        if (!(mul2(p2, p2).range().hi >= 0.25)) { std::fprintf(stderr, "BULK UNIT GUARD M2 FAIL (mul2)\n"); return false; }
        TM3_3D p3; p3.c3[C3_IDX[0][0][0]] = 0.5;
        if (!(mul3(p3, p3).range().hi >= 0.25)) { std::fprintf(stderr, "BULK UNIT GUARD M2 FAIL (mul3)\n"); return false; }
    }
    // Guard M5: TM3_6D::upper_bound() / lower_bound() must include ALL cubic & cross-quad terms!
    {
        for (int c = 0; c < 56; ++c) {
            TM3_6D t; t.c3[c] = 1.0;
            if (!(t.upper_bound() >= 1.0 && t.lower_bound() <= -1.0)) {
                std::fprintf(stderr, "BULK UNIT GUARD M5 FAIL (cubic c=%d)\n", c); return false;
            }
        }
        for (int q = 0; q < 21; ++q) {
            if (Q6_I[q] == Q6_J[q]) continue;
            TM3_6D t; t.c2[q] = 1.0;
            if (!(t.upper_bound() >= 1.0 && t.lower_bound() <= -1.0)) {
                std::fprintf(stderr, "BULK UNIT GUARD M5 FAIL (cross-quad q=%d)\n", q); return false;
            }
        }
    }
    // Guard M3: wide radial box test of RadCtx (4th-order Lagrange remainder must enclose!)
    {
        Box6 B = {{0.2, 0.4, 0.05, -0.05, 0.02, 1.25}, {0.22, 0.42, 0.07, -0.03, 0.04, 1.55}};
        TM3_6D P = eval_P_tm3(B, false);
        double lb = P.lower_bound(), ub = P.upper_bound();
        finish_tm();
        std::fesetround(FE_TONEAREST);
        for (int k = 0; k <= 10; ++k) {
            double rk = 1.25 + 0.30 * k / 10.0;
            double v = eval_P_point(0.21, 0.41, 0.06, -0.04, 0.03, rk, false);
            double tol = 1e-12 * std::max(1.0, std::fabs(v));
            if (v < lb - tol || v > ub + tol) {
                std::fprintf(stderr, "BULK UNIT GUARD M3 FAIL (wide radial r=%.4f): %.12e outside [%.12e, %.12e]\n", rk, v, lb, ub);
                return false;
            }
        }
        start_tm();
    }
    finish_tm();
    return true;
}

static bool run_soundness_audit_all() {
    if (!run_bulk_tm_unit_guards()) return false;
    start_tm();
    // Portable deterministic xorshift64* PRNG (ZERO std::rand()!)
    uint64_t rng = 0x202612197f4a7c15ULL;
    auto urand01 = [&]() { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; return (double)((rng * 2685821657736338717ULL) >> 11) * 0x1.0p-53; };
    auto urand = [&](double lo, double hi) { return lo + (hi - lo) * urand01(); };

    int tested_fin = 0, tested_tau = 0, ov_verified = 0, slem_verified = 0, sym_verified = 0;
    for (int b=0; b<60; ++b) {
        bool tm = (b >= 30);
        double w = (b % 3 == 0) ? 0.06 : ((b % 3 == 1) ? 0.03 : 0.015);
        Box6 B;
        B.lo[0]=urand(0.0, 0.90); B.hi[0]=std::min(1.0, B.lo[0]+w);
        B.lo[1]=urand(B.lo[0], std::max(B.lo[0], 1.0 - w)); B.hi[1]=std::min(1.0, B.lo[1]+w);
        for(int d=2;d<5;++d){ B.lo[d]=urand(-T_OH_HI, T_OH_HI - w); B.hi[d]=B.lo[d]+w; }
        if (!tm) {
            double r0 = (b < 10) ? urand(1.165, 1.55) : ((b < 20) ? urand(1.55, 2.80) : urand(2.80, 4.40));
            B.lo[5] = r0; B.hi[5] = r0 + w;
        } else {
            B.lo[5] = (b < 40) ? 0.0 : urand(0.0, 0.25);
            B.hi[5] = B.lo[5] + 0.015;
        }
        bool sym_pr = false;
        TM3_6D P = eval_P_tm3(B, tm, &sym_pr);
        if (sym_pr) {
            // Verify sym_pruned box genuinely satisfies I4(u) > I4(v) at corners + midpoint!
            finish_tm(); std::fesetround(FE_TONEAREST);
            for (int pt = 0; pt < 17; ++pt) {
                double c[6];
                for (int d=0;d<6;++d) c[d] = (pt == 16) ? 0.5*(B.lo[d]+B.hi[d]) : (((pt >> (d%4)) & 1) ? B.hi[d] : B.lo[d]);
                double invn = 1.0/std::sqrt(1.0 + c[0]*c[0] + c[1]*c[1]);
                double u[3] = {c[0]*invn, c[1]*invn, invn};
                double den = 1.0 + c[2]*c[2] + c[3]*c[3] + c[4]*c[4];
                double R[3][3] = {
                    {(1+c[2]*c[2]-c[3]*c[3]-c[4]*c[4])/den, 2*(c[2]*c[3]-c[4])/den, 2*(c[2]*c[4]+c[3])/den},
                    {2*(c[2]*c[3]+c[4])/den, (1-c[2]*c[2]+c[3]*c[3]-c[4]*c[4])/den, 2*(c[3]*c[4]-c[2])/den},
                    {2*(c[2]*c[4]-c[3])/den, 2*(c[3]*c[4]+c[2])/den, (1-c[2]*c[2]-c[3]*c[3]+c[4]*c[4])/den}
                };
                double v[3]; for(int j=0;j<3;++j) v[j]=-(u[0]*R[0][j]+u[1]*R[1][j]+u[2]*R[2][j]);
                double i4u = std::pow(u[0],4)+std::pow(u[1],4)+std::pow(u[2],4);
                double i4v = std::pow(v[0],4)+std::pow(v[1],4)+std::pow(v[2],4);
                if (!(i4u > i4v - 1e-12)) {
                    std::fprintf(stderr, "SYM-PRUNE AUDIT FAIL (box=%d): I4(u)=%.12f <= I4(v)=%.12f\n", b, i4u, i4v);
                    return false;
                }
            }
            sym_verified++;
            start_tm();
            P = eval_P_tm3(B, tm, nullptr); // Also check full P enclosure!
        }
        double lb = P.lower_bound(), ub = P.upper_bound();
        // Also test overlap & S-lemma soundness on finite boxes in contact range!
        if (!tm && B.lo[5] < 2.0 * (1.0 + OCT_EPS_CERT_HI)) {
            int ov_dim = -1; bool mid_ov = false; OvFaces ovf;
            bool is_ov = box_wholly_inside_overlap(B, ov_dim, mid_ov, &ovf);
            bool is_slem = (!is_ov && ovf.valid && certify_contact_slemma(P, ovf));
            if (is_ov || is_slem) {
                finish_tm(); std::fesetround(FE_TONEAREST);
                for (int pt = 0; pt < 17; ++pt) {
                    double c[6];
                    for (int d=0;d<6;++d) c[d] = (pt == 16) ? 0.5*(B.lo[d]+B.hi[d]) : (((pt >> (d%4)) & 1) ? B.hi[d] : B.lo[d]);
                    bool ov_pt = scalar_point_overlaps_eps(c[0],c[1],c[2],c[3],c[4],c[5]);
                    if (is_ov && !ov_pt) {
                        std::fprintf(stderr, "OVERLAP PRUNER AUDIT FAIL (box=%d pt=%d)\n", b, pt);
                        return false;
                    }
                    if (is_slem && !ov_pt) {
                        double pv = eval_P_point(c[0],c[1],c[2],c[3],c[4],c[5], false);
                        if (!(pv < 1e-11)) {
                            std::fprintf(stderr, "S-LEMMA AUDIT FAIL (box=%d pt=%d): pv=%.6e >= 0 and non-overlapping!\n", b, pt, pv);
                            return false;
                        }
                    }
                }
                if (is_ov) ov_verified++;
                if (is_slem) slem_verified++;
                start_tm();
            }
        }
        finish_tm();
        std::fesetround(FE_TONEAREST);
        for (int p=0; p<50; ++p) {
            double pt[6]; for(int d=0;d<6;++d) pt[d]=urand(B.lo[d], B.hi[d]);
            double val = eval_P_point(pt[0],pt[1],pt[2],pt[3],pt[4],pt[5], tm);
            double tol = 1e-11 * std::max(1.0, std::fabs(val));
            if (val < lb - tol || val > ub + tol) {
                std::fprintf(stderr, "AUDIT FAIL (box=%d tau=%d): val=%.12e outside [%.12e, %.12e]!\n", b, (int)tm, val, lb, ub);
                return false;
            }
            if (tm) tested_tau++; else tested_fin++;
        }
        start_tm();
    }
    finish_tm();
    std::fesetround(FE_TONEAREST);
    std::printf("SOUNDNESS AUDIT PASS (TM guards M1/M2/M3/M5 + %d finite + %d TAIL_TAU = %d pts, sym=%d ov=%d slem=%d verified!)\n",
                tested_fin, tested_tau, tested_fin + tested_tau, sym_verified, ov_verified, slem_verified);
    std::fflush(stdout);
    start_tm();
    return true;
}

static bool verify_bulk_root_grid(const std::vector<Box6>& roots, double d5_lo, double d5_hi) {
    if ((int)roots.size() != 640) {
        std::fprintf(stderr, "BULK ROOT GRID FAIL: expected 640 roots, got %zu\n", roots.size());
        return false;
    }
    for (const Box6& b : roots) {
        for (int d = 0; d < 6; ++d)
            if (!std::isfinite(b.lo[d]) || !std::isfinite(b.hi[d]) || b.lo[d] > b.hi[d]) return false;
        if (b.lo[5] != d5_lo || b.hi[5] != d5_hi) return false;
    }
    // Check 250 deterministic points in C_{O_h} x V_O (including corners & boundaries!)
    uint64_t rng = 0xfedcba9876543210ULL;
    auto urand01 = [&]() { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; return (double)((rng * 2685821657736338717ULL) >> 11) * 0x1.0p-53; };
    const double s2m1 = std::sqrt(2.0) - 1.0;
    int checked = 0;
    for (int iter = 0; iter < 5000 && checked < 250; ++iter) {
        double a, b, t1, t2, t3;
        if (checked == 0) { a = 0.0; b = 0.0; t1 = 0.0; t2 = 0.0; t3 = 0.0; }
        else if (checked == 1) { a = 1.0; b = 1.0; t1 = s2m1; t2 = s2m1; t3 = 1.0 - 2.0*s2m1; }
        else if (checked == 2) { a = 0.0; b = 1.0; t1 = -s2m1; t2 = -s2m1; t3 = -(1.0 - 2.0*s2m1); }
        else {
            b = urand01(); a = b * urand01();
            t1 = (-1.0 + 2.0 * urand01()) * s2m1;
            t2 = (-1.0 + 2.0 * urand01()) * s2m1;
            t3 = (-1.0 + 2.0 * urand01()) * s2m1;
            if (std::fabs(t1) + std::fabs(t2) + std::fabs(t3) > 1.0) continue;
        }
        double x5 = (checked == 0) ? d5_lo : ((checked == 1) ? d5_hi : (d5_lo + (d5_hi - d5_lo) * urand01()));
        // Check if this point satisfies I4(u) <= I4(v) (remember roots already skipped box_outside_fundamental_domain)
        double invn = 1.0 / std::sqrt(1.0 + a*a + b*b);
        double u[3] = {a*invn, b*invn, invn};
        double den = 1.0 + t1*t1 + t2*t2 + t3*t3;
        double R[3][3] = {
            {(1+t1*t1-t2*t2-t3*t3)/den, 2*(t1*t2-t3)/den, 2*(t1*t3+t2)/den},
            {2*(t1*t2+t3)/den, (1-t1*t1+t2*t2-t3*t3)/den, 2*(t2*t3-t1)/den},
            {2*(t1*t3-t2)/den, 2*(t2*t3+t1)/den, (1-t1*t1-t2*t2+t3*t3)/den}
        };
        double v[3]; for(int j=0;j<3;++j) v[j]=-(u[0]*R[0][j]+u[1]*R[1][j]+u[2]*R[2][j]);
        double i4u = std::pow(u[0],4)+std::pow(u[1],4)+std::pow(u[2],4);
        double i4v = std::pow(v[0],4)+std::pow(v[1],4)+std::pow(v[2],4);
        if (i4u > i4v + 1e-12) continue;
        bool hit = false;
        for (const Box6& bx : roots) {
            if (bx.lo[0] <= a && a <= bx.hi[0] && bx.lo[1] <= b && b <= bx.hi[1] &&
                bx.lo[2] <= t1 && t1 <= bx.hi[2] && bx.lo[3] <= t2 && t2 <= bx.hi[3] &&
                bx.lo[4] <= t3 && t3 <= bx.hi[4] && bx.lo[5] <= x5 && x5 <= bx.hi[5]) {
                hit = true; break;
            }
        }
        if (!hit) {
            std::fprintf(stderr, "BULK ROOT GRID COVERAGE FAIL (pt #%d): uncovered fundamental domain point!\n", checked);
            return false;
        }
        checked++;
    }
    return checked == 250;
}

// ===========================================================================
// 8. Branch-and-Bound Driver (Exact 1,152x C_{O_h} x V_O Fundamental Domain!)
// ===========================================================================
static std::atomic<long long> g_nodes{0}, g_dom{0}, g_sym{0}, g_ov{0}, g_neg{0}, g_skip{0}, g_uncert{0};
static std::atomic<int> g_reached_depth{0};
static int g_max_depth = 72;
static long long g_max_nodes = 0;
static bool g_tau_mode = false;

static inline double abs_lo(double lo, double hi) {
    if (lo > 0.0) return lo;
    if (hi < 0.0) return -hi;
    return 0.0;
}

static inline bool box_outside_fundamental_domain(const Box6& B) {
    // (1) Exact O_h Coxeter chamber C_{O_h}: 0 <= a <= b <= 1!
    if (B.lo[0] > B.hi[1]) return true;
    // (2) Exact O_h Voronoi cell V_O (truncated cube):
    //     |t_i| <= sqrt(2) - 1  AND  |t_1| + |t_2| + |t_3| <= 1!
    for (int d=2; d<5; ++d) {
        if (B.lo[d] > SQRT2_M1_IV.hi || B.hi[d] < -SQRT2_M1_IV.hi) return true;
    }
    double l1_lo = add_dn(add_dn(abs_lo(B.lo[2], B.hi[2]), abs_lo(B.lo[3], B.hi[3])), abs_lo(B.lo[4], B.hi[4]));
    if (l1_lo > 1.0) return true;
    // (3) Fast Iv check for exact 2,304x exchange symmetry I4(u) <= I4(v):
    Iv a_iv(B.lo[0], B.hi[0]), b_iv(B.lo[1], B.hi[1]);
    Iv n2 = iv_add(Iv(1.0), iv_add(iv_sqr(a_iv), iv_sqr(b_iv)));
    Iv ni = iv_div_pos(Iv(1.0), iv_sqrt(n2));
    Iv u0 = iv_mul(a_iv, ni), u1 = iv_mul(b_iv, ni), u2 = ni;
    Iv i4u = iv_add(iv_add(iv_sqr(iv_sqr(u0)), iv_sqr(iv_sqr(u1))), iv_sqr(iv_sqr(u2)));
    if (i4u.lo > 0.34) { // Quick skip if i4u could be near 1/3 min
        Iv t1(B.lo[2], B.hi[2]), t2(B.lo[3], B.hi[3]), t3(B.lo[4], B.hi[4]);
        Iv t1s = iv_sqr(t1), t2s = iv_sqr(t2), t3s = iv_sqr(t3);
        Iv den = iv_add(Iv(1.0), iv_add(t1s, iv_add(t2s, t3s)));
        Iv id = iv_div_pos(Iv(1.0), den);
        Iv t12 = iv_mul(t1, t2), t13 = iv_mul(t1, t3), t23 = iv_mul(t2, t3);
        Iv R00 = iv_mul(iv_sub(iv_add(Iv(1.0), t1s), iv_add(t2s, t3s)), id);
        Iv R01 = iv_mul(iv_mul(Iv(2.0), iv_sub(t12, t3)), id);
        Iv R02 = iv_mul(iv_mul(Iv(2.0), iv_add(t13, t2)), id);
        Iv R10 = iv_mul(iv_mul(Iv(2.0), iv_add(t12, t3)), id);
        Iv R11 = iv_mul(iv_sub(iv_add(Iv(1.0), t2s), iv_add(t1s, t3s)), id);
        Iv R12 = iv_mul(iv_mul(Iv(2.0), iv_sub(t23, t1)), id);
        Iv R20 = iv_mul(iv_mul(Iv(2.0), iv_sub(t13, t2)), id);
        Iv R21 = iv_mul(iv_mul(Iv(2.0), iv_add(t23, t1)), id);
        Iv R22 = iv_mul(iv_sub(iv_add(Iv(1.0), t3s), iv_add(t1s, t2s)), id);
        Iv v0 = iv_add(iv_add(iv_mul(u0, R00), iv_mul(u1, R10)), iv_mul(u2, R20));
        Iv v1 = iv_add(iv_add(iv_mul(u0, R01), iv_mul(u1, R11)), iv_mul(u2, R21));
        Iv v2 = iv_add(iv_add(iv_mul(u0, R02), iv_mul(u1, R12)), iv_mul(u2, R22));
        Iv i4v = iv_add(iv_add(iv_sqr(iv_sqr(v0)), iv_sqr(iv_sqr(v1))), iv_sqr(iv_sqr(v2)));
        if (i4u.lo > i4v.hi) return true;
    }
    return false;
}

static void certify_box(const Box6& B, int depth) {
    if (g_uncert.load(std::memory_order_relaxed) >= 8) return;
    if (g_max_nodes > 0 && g_nodes.load(std::memory_order_relaxed) >= g_max_nodes) return;
    if (box_outside_fundamental_domain(B)) {
        g_dom.fetch_add(1, std::memory_order_relaxed); return;
    }
    g_nodes.fetch_add(1, std::memory_order_relaxed);
    int prev_d = g_reached_depth.load(std::memory_order_relaxed);
    while (depth > prev_d && !g_reached_depth.compare_exchange_weak(prev_d, depth, std::memory_order_relaxed)) {}

    int ov_split_dim = -1;
    bool mid_overlaps = false;
    OvFaces ov_faces;
    // Contact shell max radius is 2 * R_out * (1 + eps) = 2 * (1 + eps_hi):
    if (!g_tau_mode && B.lo[5] < mul_up(2.0, add_up(1.0, OCT_EPS_CERT_HI))) {
        if (box_wholly_inside_overlap(B, ov_split_dim, mid_overlaps, &ov_faces)) { g_ov.fetch_add(1, std::memory_order_relaxed); return; }
        if (mid_overlaps && ov_split_dim >= 0 && depth < g_max_depth) {
            double m0=0.5*(B.lo[0]+B.hi[0]), m1=0.5*(B.lo[1]+B.hi[1]), m2=0.5*(B.lo[2]+B.hi[2]),
                   m3=0.5*(B.lo[3]+B.hi[3]), m4=0.5*(B.lo[4]+B.hi[4]), m5=0.5*(B.lo[5]+B.hi[5]);
            if (eval_P_point(m0, m1, m2, m3, m4, m5, false) > 0.02) {
                g_skip.fetch_add(1, std::memory_order_relaxed);
                double m = 0.5*(B.lo[ov_split_dim] + B.hi[ov_split_dim]);
                Box6 L = B, R = B; L.hi[ov_split_dim] = m; R.lo[ov_split_dim] = m;
                certify_box(L, depth + 1);
                certify_box(R, depth + 1);
                return;
            }
        }
    }

    bool sym_pruned = false;
    TM3_6D P = eval_P_tm3(B, g_tau_mode, &sym_pruned);
    if (sym_pruned) { g_sym.fetch_add(1, std::memory_order_relaxed); return; }
    double ub = P.upper_bound();
    if (!std::isfinite(ub)) fail_tm("non-finite upper bound");
    if (ub < 0.0) { g_neg.fetch_add(1, std::memory_order_relaxed); return; }
    if (ov_faces.valid && certify_contact_slemma(P, ov_faces)) { g_ov.fetch_add(1, std::memory_order_relaxed); return; }

    if (depth >= 24 && P.c0 > 0.0 && !mid_overlaps && (g_tau_mode || B.lo[5] >= mul_up(2.0, add_up(1.0, OCT_EPS_CERT_HI)))) {
        double mid[6]; for(int d=0;d<6;++d) mid[d]=0.5*(B.lo[d]+B.hi[d]);
        double pv = eval_P_point(mid[0], mid[1], mid[2], mid[3], mid[4], mid[5], g_tau_mode);
        if (pv > 0.0) {
            g_uncert.fetch_add(1, std::memory_order_relaxed);
            if (g_uncert.load() <= 8) {
                printf("  GENUINE_POS depth=%d P(mid)=%+.4e d5=%.6f a=%.5f b=%.5f t=[%.5f,%.5f,%.5f]\n",
                       depth, pv, mid[5], mid[0], mid[1], mid[2], mid[3], mid[4]);
                std::fflush(stdout);
            }
            return;
        }
    }

    if (depth >= g_max_depth) {
        g_uncert.fetch_add(1, std::memory_order_relaxed);
        if (g_uncert.load() <= 5) {
            printf("  UNCERT depth=%d ub=%+.3e d5=[%.5f,%.5f] a=[%.4f,%.4f] b=[%.4f,%.4f] t=[%.4f,%.4f,%.4f]\n",
                   depth, ub, B.lo[5], B.hi[5], B.lo[0], B.hi[0], B.lo[1], B.hi[1],
                   0.5*(B.lo[2]+B.hi[2]), 0.5*(B.lo[3]+B.hi[3]), 0.5*(B.lo[4]+B.hi[4]));
            std::fflush(stdout);
        }
        return;
    }

    int best_d = 0;
    if (mid_overlaps && ov_split_dim >= 0 && P.c0 > 0.0) {
        best_d = ov_split_dim;
    } else {
        double sc[6]; P.dim_scores(sc);
        double rmag = std::max(std::fabs(P.rlo), std::fabs(P.rhi)), p_spread = 0.0;
        double max_w = 0.0, min_w = 1e30;
        int widest_d = 0;
        for(int d=0;d<6;++d) {
            p_spread = add_up(p_spread, sc[d]);
            double w = B.hi[d] - B.lo[d];
            if (w < min_w) min_w = w;
            double ww = w * (d==5 ? 1.2 : 1.0);
            if (ww > max_w) { max_w = ww; widest_d = d; }
        }
        if (rmag > 0.20 * p_spread || max_w > 12.0 * min_w) {
            best_d = widest_d;
        } else {
            double best_v = -1.0;
            for(int d=0;d<6;++d) if(sc[d]>best_v){best_v=sc[d]; best_d=d;}
        }
    }
    double m = 0.5*(B.lo[best_d] + B.hi[best_d]);
    Box6 L = B, R = B; L.hi[best_d] = m; R.lo[best_d] = m;
    certify_box(L, depth + 1);
    certify_box(R, depth + 1);
}

static bool parse_double_strict(const char* s, int rmode, double& out) {
    if (!s || !*s) return false;
    if (std::fesetround(rmode) || std::fegetround() != rmode) return false;
    char* end = nullptr;
    out = std::strtod(s, &end);
    bool ok = (end != s && *end == '\0' && std::isfinite(out));
    start_tm();
    return ok;
}
static bool parse_ll_strict(const char* s, long long& out) {
    if (!s || !*s) return false;
    char* end = nullptr;
    out = std::strtoll(s, &end, 10);
    return (end != s && *end == '\0');
}

int main(int argc, char** argv) {
    std::string bin_sha = compute_self_sha256(argv[0]);
    start_tm();
    init_tables();

    double d5_lo = 1.165, d5_hi = 1.35;
    double r_req_lo = 1.165, r_req_hi = 1.35;
    int bench_roots = 0, range_start = -1, range_end = -1, shard_k = 0, shard_m = 1;
    bool has_range = false;
    const char* mode_tag = "SLAB";
    int argi = 1;
    if (argi < argc && std::strcmp(argv[argi], "--tail") == 0) {
        g_tau_mode = true; mode_tag = "TAIL_TAU"; ++argi;
        if (argi >= argc || !parse_double_strict(argv[argi++], FE_DOWNWARD, r_req_lo) || !(r_req_lo > 0.0)) {
            std::fprintf(stderr, "Invalid --tail radius\n"); return 2;
        }
        r_req_hi = INFINITY;
        d5_lo = 0.0; d5_hi = div_up(1.0, r_req_lo);
    } else if (argi < argc && std::strcmp(argv[argi], "--tau-slab") == 0) {
        g_tau_mode = true; mode_tag = "TAU_SLAB"; ++argi;
        if (argi + 1 >= argc || !parse_double_strict(argv[argi], FE_DOWNWARD, r_req_lo) ||
            !parse_double_strict(argv[argi+1], FE_UPWARD, r_req_hi) || !(r_req_lo > 0.0 && r_req_lo < r_req_hi)) {
            std::fprintf(stderr, "Invalid --tau-slab bounds\n"); return 2;
        }
        argi += 2;
        d5_lo = div_dn(1.0, r_req_hi); d5_hi = div_up(1.0, r_req_lo);
    } else {
        if (argi + 1 >= argc) {
            std::fprintf(stderr, "Usage: %s <r_lo r_hi | --tail R_inf | --tau-slab r_lo r_hi> [--threads N] [--depth D] [--shard k m] [--range s e] [--bench N] [--max-nodes M]\n", argv[0]);
            return 2;
        }
        if (!parse_double_strict(argv[argi++], FE_DOWNWARD, r_req_lo) ||
            !parse_double_strict(argv[argi++], FE_UPWARD, r_req_hi)) {
            std::fprintf(stderr, "Invalid radial slab endpoints\n"); return 2;
        }
        d5_lo = r_req_lo; d5_hi = r_req_hi;
    }
    while (argi < argc) {
        long long v1 = 0, v2 = 0;
        if (std::strcmp(argv[argi], "--shard") == 0 && argi + 2 < argc) {
            if (!parse_ll_strict(argv[argi+1], v1) || !parse_ll_strict(argv[argi+2], v2)) { std::fprintf(stderr, "Invalid --shard\n"); return 2; }
            shard_k = (int)v1; shard_m = (int)v2; argi += 3;
        } else if (std::strcmp(argv[argi], "--range") == 0 && argi + 2 < argc) {
            if (!parse_ll_strict(argv[argi+1], v1) || !parse_ll_strict(argv[argi+2], v2) || v1 < 0 || v2 <= v1) { std::fprintf(stderr, "Invalid --range\n"); return 2; }
            has_range = true; range_start = (int)v1; range_end = (int)v2; argi += 3;
        } else if (std::strcmp(argv[argi], "--bench") == 0 && argi + 1 < argc) {
            if (!parse_ll_strict(argv[argi+1], v1) || v1 < 0 || v1 > 1000000) { std::fprintf(stderr, "Invalid --bench\n"); return 2; }
            bench_roots = (int)v1; argi += 2;
        } else if (std::strcmp(argv[argi], "--depth") == 0 && argi + 1 < argc) {
            if (!parse_ll_strict(argv[argi+1], v1) || v1 < 5 || v1 > 200) { std::fprintf(stderr, "Invalid --depth\n"); return 2; }
            g_max_depth = (int)v1; argi += 2;
        } else if (std::strcmp(argv[argi], "--max-nodes") == 0 && argi + 1 < argc) {
            if (!parse_ll_strict(argv[argi+1], v1) || v1 < 0) { std::fprintf(stderr, "Invalid --max-nodes\n"); return 2; }
            g_max_nodes = v1; argi += 2;
        } else if (std::strcmp(argv[argi], "--no-recenter") == 0) {
            g_use_recenter = false; argi += 1;
        } else if (std::strcmp(argv[argi], "--threads") == 0 && argi + 1 < argc) {
            if (!parse_ll_strict(argv[argi+1], v1) || v1 < 1 || v1 > 256) { std::fprintf(stderr, "Invalid --threads (must be 1..256)\n"); return 2; }
            g_num_threads = (int)v1; argi += 2;
        } else {
            std::fprintf(stderr, "Unknown or incomplete CLI option: %s\n", argv[argi]);
            return 2;
        }
    }

    if (!std::isfinite(d5_lo) || !std::isfinite(d5_hi) || !(d5_lo < d5_hi) ||
        (!g_tau_mode && !(d5_lo > 0.0)) || (g_tau_mode && !(d5_lo >= 0.0))) {
        std::fprintf(stderr, "Invalid or empty radial/tau range: [%g, %g]\n", d5_lo, d5_hi);
        return 2;
    }
    if (shard_m <= 0 || shard_k < 0 || shard_k >= shard_m) {
        std::fprintf(stderr, "Invalid shard: %d/%d\n", shard_k, shard_m);
        return 2;
    }
    finish_tm();
    if (!run_soundness_audit_all()) return 2;

    std::vector<Box6> roots;
    const int NA = 4, NB = 4, NT = 4;
    double ag[NA+1], bg[NB+1], tg[NT+1];
    for (int i=0;i<=NA;++i) ag[i] = (double)i / (double)NA;
    for (int i=0;i<=NB;++i) bg[i] = (double)i / (double)NB;
    for (int i=0;i<=NT;++i) tg[i] = (i==0)?(-T_OH_HI):((i==NT)?T_OH_HI:(-T_OH_HI + (2.0*T_OH_HI)*i/NT));
    if (!(ag[0] == 0.0 && ag[NA] == 1.0 && bg[0] == 0.0 && bg[NB] == 1.0 && tg[0] == -T_OH_HI && tg[NT] == T_OH_HI))
        fail_tm("Bulk root grid endpoint invariant");

    for(int ia=0;ia<NA;++ia) for(int ib=ia;ib<NB;++ib){
        for(int i1=0;i1<NT;++i1) for(int i2=0;i2<NT;++i2) for(int i3=0;i3<NT;++i3){
            Box6 B = {{ag[ia], bg[ib], tg[i1], tg[i2], tg[i3], d5_lo},
                      {ag[ia+1], bg[ib+1], tg[i1+1], tg[i2+1], tg[i3+1], d5_hi}};
            if (box_outside_fundamental_domain(B)) continue;
            roots.push_back(B);
        }
    }
    if (!verify_bulk_root_grid(roots, d5_lo, d5_hi)) return 2;

    int total_roots = (int)roots.size();
    std::vector<int> idxs;
    if (has_range) {
        if (range_start >= 0 && range_end > range_start) {
            int rs = std::max(0, range_start), re = std::min(total_roots, range_end);
            for (int i = rs; i < re; ++i) idxs.push_back(i);
        }
    } else if (bench_roots > 0 && bench_roots < total_roots) {
        for (int i = 0; i < bench_roots; ++i) idxs.push_back((int)((long long)i*total_roots/bench_roots));
    } else {
        for (int i = 0; i < total_roots; ++i) if (i % shard_m == shard_k) idxs.push_back(i);
    }
    int run_n = (int)idxs.size();

    std::vector<Box6> work;
    work.reserve(idxs.size() * 32);
    const int pre_dims[5] = {5, 2, 3, 4, 0};
    for (int idx : idxs) {
        std::vector<Box6> cur = {roots[idx]};
        for (int pd = 0; pd < 5; ++pd) {
            int d = pre_dims[pd];
            std::vector<Box6> nxt; nxt.reserve(cur.size() * 2);
            for (const Box6& B : cur) {
                double m = 0.5*(B.lo[d] + B.hi[d]);
                Box6 L = B, R = B; L.hi[d] = m; R.lo[d] = m;
                nxt.push_back(L);
                nxt.push_back(R);
            }
            cur.swap(nxt);
        }
        for (const Box6& B : cur) work.push_back(B);
    }
    int n_work = (int)work.size();

    auto t0_clk = std::chrono::steady_clock::now();
    int n_thr = g_num_threads;
    std::atomic<int> next_k{0};
    std::vector<std::thread> pool;
    pool.reserve(n_thr);
    for (int t = 0; t < n_thr; ++t) {
        pool.emplace_back([&]() {
            start_tm();
            while (true) {
                int k = next_k.fetch_add(1, std::memory_order_relaxed);
                if (k >= n_work) break;
                certify_box(work[k], 5);
            }
            finish_tm();
        });
    }
    for (auto& th : pool) th.join();
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0_clk).count();
    double est = dt * ((double)total_roots / std::max(1, run_n));
    long long n_tot = g_nodes.load(), n_neg = g_neg.load(), n_ov = g_ov.load(),
              n_sym = g_sym.load(), n_skp = g_skip.load(), n_dom = g_dom.load(), n_unc = g_uncert.load();
    bool capped = (g_max_nodes > 0 && n_tot >= g_max_nodes);
    finish_tm();
    // MINOR 9: compute exact __int128 binary-tree identity in-binary BEFORE declaring PASS!
    __int128 lhs_tree = (__int128)n_tot + (__int128)n_dom;
    __int128 rhs_tree = (__int128)2 * ((__int128)n_neg + (__int128)n_ov + (__int128)n_sym + (__int128)n_dom)
                        - (__int128)32 * (__int128)run_n;
    bool tree_ok = (n_work == 32 * run_n && lhs_tree == rhs_tree);
    bool partial = (run_n != 640 || total_roots != 640 || shard_m != 1 || shard_k != 0 || has_range || bench_roots > 0);
    bool strict_pass = (!capped && !partial && g_max_nodes == 0 && n_unc == 0 && tree_ok);
    const char* status = capped ? "CAPPED" : ((n_unc == 0 && tree_ok) ? (partial ? "PARTIAL" : "PASS") : "FAIL");
    // MINOR 10: switch to FE_TONEAREST purely for human-readable decimal formatting (exact hex unaffected)
    std::fesetround(FE_TONEAREST);
    if (g_tau_mode) {
        std::printf("COVERED_TAU_HEX=[%a, %a] (strictly covers r in [%a, %a], dec=[%.9f, %.9f])\n",
                    d5_lo, d5_hi, r_req_lo, r_req_hi, r_req_lo, r_req_hi);
    } else {
        std::printf("COVERED_R_HEX=[%a, %a] (dec=[%.9f, %.9f])\n", d5_lo, d5_hi, d5_lo, d5_hi);
    }
    std::printf("%s [%.6f, %.6f] (%d/%d roots, shard %d/%d, %d threads): wall=%.3fs (est_full=%.2fs) | nodes=%lld (%.0f/s) maxD=%d | neg=%lld ov=%lld sym=%lld skip=%lld dom=%lld uncert=%lld tree_ok=%d -> %s\n",
                mode_tag, d5_lo, d5_hi, run_n, total_roots, shard_k, shard_m, n_thr,
                dt, est, n_tot, n_tot/std::max(1e-6, dt), g_reached_depth.load(),
                n_neg, n_ov, n_sym, n_skp, n_dom, n_unc, (int)tree_ok, status);
    std::printf("PROVENANCE: header=%s hdr_sha256=%s src_sha256=%s bin_sha256=%s\n",
                CERT_HEADER, CERT_HDR_SHA256, CERT_SRC_SHA256, bin_sha.c_str());
    if (strict_pass) return 0;
    return (capped || partial) ? 3 : 1;
}
