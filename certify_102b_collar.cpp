/*
 * Zero-Gap, Zero-FMA Hardware FE_UPWARD 6D 2-Chart Zero-Inflation Facet Collar Certifier
 * for Tao Constant 102b v2 (Regular Octahedra K = {|y1|+|y2|+|y3| <= 1}, O_h, Delta = 0).
 *
 * Certifies P((1 + tau) * r_chart(x) * u(x), R(x)) < 0 for ALL tau in [tau_lo, tau_hi]
 * (default [0, 0.010001]) on BOTH exact smooth boundary-fitted charts:
 *   1. Chart_FV: (ua, ub, p, q, t_psi, tau)
 *        ua^2 + ub^2 <= 2, 0 <= q <= p <= 1, t_psi in [-1/sqrt(3), +1/sqrt(3)], tau in [tau_lo, tau_hi]
 *        r_FV = (1/sqrt(3) + 1/sqrt(1 + p^2 + q^2)) * sqrt(1 + ua^2 + ub^2)
 *   2. Chart_EE (two halves: cos_sign = +1 and -1 covering theta in [0, pi]):
 *        (ua, ub, s_a, t_th, s_p, tau)
 *        ua^2 + ub^2 <= 2, 0 <= s_a <= s_p <= 1/sqrt(2), t_th in [0, 1], tau in [tau_lo, tau_hi]
 *        r_EE = (1/sqrt(2)) * (1/sqrt(1 + s_a^2) + 1/sqrt(1 + s_p^2)) * sqrt(1 + ua^2 + ub^2)
 *
 * 100% Pure Algebraic (ZERO libm sin/cos!), 100% Zero-Overlap-Leakage (r_chart >= r_c everywhere),
 * with exact FE_UPWARD non-active-facet pruning (r_other.hi < r_chart.lo => sound prune),
 * hardened startup IEEE-754 FE_UPWARD primitive self-test, wide-box & pruner soundness audit,
 * root-grid endpoint & coverage assertions, runtime self-SHA256 provenance, and exact __int128
 * binary-tree accounting.
 *
 * Compile (STRICTLY ZERO FMA & STRICT ROUNDING):
 *   clang++ -O3 -std=c++17 -frounding-math -ffp-contract=off -pthread \
 *     -DCERT_HEADER=\"cert_102b_f4_record_d0.h\" \
 *     -DCERT_HDR_SHA256=\"...\" -DCERT_SRC_SHA256=\"...\" \
 *     certify_102b_collar.cpp -o certify_102b_f4_collar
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
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <limits>
#include <mutex>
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
#define CERT_HEADER "cert_102b_f4_record_d0.h"
#endif
#include CERT_HEADER
#ifndef CERT_HDR_SHA256
#define CERT_HDR_SHA256 "UNBOUND"
#endif
#ifndef CERT_SRC_SHA256
#define CERT_SRC_SHA256 "UNBOUND"
#endif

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
static void fail_tm(const char* msg) {
    std::fprintf(stderr, "COLLAR TM audit failed: %s\n", msg);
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
    if (std::fesetround(FE_UPWARD) || std::fegetround() != FE_UPWARD) fail_tm("rounding mode");
    // MAJOR 8 runtime startup IEEE-754 FE_UPWARD self-test (volatile defeats GCC/Clang folding!)
    volatile double one = 1.0, p53 = 0x1p-53, p54 = 0x1p-54, tiny = 0x1p-1074, half = 0.5;
    volatile double three = 3.0, one_p = 0x1.0000000000001p0;
    if (add_up(one, p53) != one_p || add_dn(one, p53) != 1.0 ||
        add_up(one, p54) != one_p || add_dn(one, p54) != 1.0 ||
        sub_up(one, p54) != 1.0 || sub_dn(one, p54) != 0x1.fffffffffffffp-1 ||
        mul_up(tiny, half) != 0x1p-1074 || mul_dn(tiny, half) != 0.0 ||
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
    if (std::fegetround() != FE_UPWARD ||
        std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW))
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
    if (!(b.lo > 0.0 && std::isfinite(b.lo) && std::isfinite(b.hi))) fail_tm("iv_div_pos non-positive denominator");
    double lo = (a.lo >= 0.0) ? div_dn(a.lo, b.hi) : div_dn(a.lo, b.lo);
    double hi = (a.hi >= 0.0) ? div_up(a.hi, b.lo) : div_up(a.hi, b.hi);
    return Iv(lo, hi);
}
static inline Iv iv_sqrt(Iv a) { return Iv(sqrt_dn(a.lo), sqrt_up(a.hi)); }
static inline double iv_abs_up(Iv a) { return std::max(std::fabs(a.lo), std::fabs(a.hi)); }

static inline void fold_coeff(double lo, double hi, double& out, double& rerr) {
    double mid = 0.5 * (lo + hi);
    double e1 = sub_up(hi, mid), e2 = sub_up(mid, lo);
    double e = (e1 > e2) ? e1 : e2;
    if (e < 0.0) e = 0.0;
    out = mid; rerr = add_up(rerr, e);
}

// Algebraic constants (computed strictly outward-rounded in FE_UPWARD at startup!)
static Iv INV_S2, INV_S3, INV_S6, TWO_INV_S6;
static Iv Q0_FV_IV[3][3], B0_EE_IV[3][3];

static void init_algebraic_constants() {
    INV_S2 = iv_div_pos(Iv(1.0), iv_sqrt(Iv(2.0)));
    INV_S3 = iv_div_pos(Iv(1.0), iv_sqrt(Iv(3.0)));
    INV_S6 = iv_div_pos(Iv(1.0), iv_sqrt(Iv(6.0)));
    TWO_INV_S6 = iv_mul(Iv(2.0), INV_S6);
    Q0_FV_IV[0][0] = INV_S3; Q0_FV_IV[0][1] = INV_S2;         Q0_FV_IV[0][2] = INV_S6;
    Q0_FV_IV[1][0] = INV_S3; Q0_FV_IV[1][1] = iv_neg(INV_S2); Q0_FV_IV[1][2] = INV_S6;
    Q0_FV_IV[2][0] = INV_S3; Q0_FV_IV[2][1] = Iv(0.0);        Q0_FV_IV[2][2] = iv_neg(TWO_INV_S6);
    B0_EE_IV[0][0] = INV_S2; B0_EE_IV[0][1] = Iv(0.0); B0_EE_IV[0][2] = INV_S2;
    B0_EE_IV[1][0] = INV_S2; B0_EE_IV[1][1] = Iv(0.0); B0_EE_IV[1][2] = iv_neg(INV_S2);
    B0_EE_IV[2][0] = Iv(0.0); B0_EE_IV[2][1] = Iv(1.0); B0_EE_IV[2][2] = Iv(0.0);
}

// ===========================================================================
// 2. Index Tables (2D, 3D, 5D, 6D)
// ===========================================================================
static const int Q2_I[3] = {0,0,1}, Q2_J[3] = {0,1,1};
static const int C2_I[4] = {0,0,0,1}, C2_J[4] = {0,0,1,1}, C2_K[4] = {0,1,1,1};
static int Q2_IDX[2][2], C2_IDX[2][2][2];
static int Q3_IDX[3][3], C3_IDX[3][3][3], Q3_I[6], Q3_J[6], C3_I[10], C3_J[10], C3_K[10];
static int Q5_IDX[5][5], C5_IDX[5][5][5], Q5_I[15], Q5_J[15], C5_I[35], C5_J[35], C5_K[35], C5_IQ[5][15];
static int Q6_IDX[6][6], C6_IDX[6][6][6], Q6_I[21], Q6_J[21], C6_I[56], C6_J[56], C6_K[56], C6_IQ[6][21];
static int M2_2to5[3], M3_2to5[4], M2_3to5[6], M3_3to5[10], M2_5to6[15], M3_5to6[35];
static int C5_Q2_I5[3][5], C5_Q3_I5[6][5];
static int C6_Q5_I6[15][6];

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
    for(int i=0;i<6;++i) for(int q2=0;q2<21;++q2) C6_IQ[i][q2]=C6_IDX[i][Q6_I[q2]][Q6_J[q2]];
    for(int i=0;i<3;++i) M2_2to5[i]=Q5_IDX[Q2_I[i]][Q2_J[i]];
    for(int i=0;i<4;++i) M3_2to5[i]=C5_IDX[C2_I[i]][C2_J[i]][C2_K[i]];
    for(int i=0;i<6;++i) M2_3to5[i]=Q5_IDX[Q3_I[i]+2][Q3_J[i]+2];
    for(int i=0;i<10;++i) M3_3to5[i]=C5_IDX[C3_I[i]+2][C3_J[i]+2][C3_K[i]+2];
    for(int i=0;i<15;++i){ M2_5to6[i]=Q6_IDX[Q5_I[i]][Q5_J[i]]; for(int j=0;j<6;++j) C6_Q5_I6[i][j]=C6_IDX[Q5_I[i]][Q5_J[i]][j]; }
    for(int i=0;i<35;++i) M3_5to6[i]=C6_IDX[C5_I[i]][C5_J[i]][C5_K[i]];
}

// ===========================================================================
// 3. Taylor Models (2D, 3D, 5D, 6D) — Explicit Higham gamma_n Error Constants
//
// MINOR 11 Explicit Round-Off Constant Derivation (IEEE-754 binary64, FE_UPWARD):
//   Under directed rounding (FE_UPWARD), each elementary FP operation satisfies
//   fl_up(x op y) = (x op y) + delta with 0 <= delta <= 2*u*|x op y| + eta,
//   where u = 2^{-53} <= 1.1103e-16 and underflow threshold eta = 2^{-1074} <= 5e-324.
//   Let gamma_n^dir := (2*n*u) / (1 - 2*n*u). Counting the maximum accumulation depth n
//   into ANY single monomial coefficient across every operator:
//     - add2 / add3 / add5 / scale3_exact: 1 op per coeff => n = 1 =>
//         err <= 2*u * sum(|a|+|b|) <= 2.23e-16 * mag < 1.0e-14 * mag  (>44x safety)
//         underflow: <= 56 coeffs * 5e-324 < 1.0e-290.
//     - mul2 / mul3 / mul_2d_3d / mul_3d_5d / mul5 / sqr5:
//         A cubic monomial x_i x_j x_k (i<j<k) receives at most:
//         2 products from c0*c3 + c3*c0 plus 6 products from c1*c2 + c2*c1 => 8 products
//         and 7 additions => depth n <= 15 => gamma_15^dir <= 3.34e-15 < 1.0e-13 (>29x safety);
//         underflow: <= 56 coeffs * 15 * 5e-324 < 1.0e-280.
//     - mul6: same cubic structure (6 vars still has <= 8 products per triple (i,j,k),
//         depth n <= 15) => gamma_15^dir <= 3.34e-15 < 2.0e-13 (>59x safety).
//     - acc_scaled5_iv: 1 mul + 1 add per coeff => n = 2 => err <= 4*u*(|prod|+|dst|)
//         <= 4.45e-16*(prod+dt) < 2.0e-13*(prod+dt) (>440x safety).
//     - acc_mul_5d_6d: accumulates <= 8 products into existing dst => depth n <= 16 =>
//         gamma_16^dir <= 3.56e-15 < 3.0e-13 (>84x safety).
// ===========================================================================
struct TM3_2D {
    double c0, c1[2], c2[3], c3[4], rlo, rhi;
    TM3_2D() : c0(0), rlo(0), rhi(0) { c1[0]=c1[1]=0; c2[0]=c2[1]=c2[2]=0; c3[0]=c3[1]=c3[2]=c3[3]=0; }
    static TM3_2D var(double mid, double hw, int idx) { TM3_2D r; r.c0=mid; r.c1[idx]=hw; return r; }
    inline double b1() const { return add_up(std::fabs(c1[0]), std::fabs(c1[1])); }
    inline double b2() const { return add_up(add_up(std::fabs(c2[0]), std::fabs(c2[1])), std::fabs(c2[2])); }
    inline double b3() const { return add_up(add_up(std::fabs(c3[0]), std::fabs(c3[1])), add_up(std::fabs(c3[2]), std::fabs(c3[3]))); }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
    inline Iv range() const { double p=add_up(add_up(b1(),b2()),b3()); return Iv(sub_dn(add_dn(c0,rlo),p), add_up(add_up(c0,rhi),p)); }
};
static inline TM3_2D add2(const TM3_2D& a, const TM3_2D& b) {
    TM3_2D r; r.c0=a.c0+b.c0;
    for(int i=0;i<2;++i) r.c1[i]=a.c1[i]+b.c1[i];
    for(int q=0;q<3;++q) r.c2[q]=a.c2[q]+b.c2[q];
    for(int c=0;c<4;++c) r.c3[c]=a.c3[c]+b.c3[c];
    double mag=add_up(add_up(std::fabs(a.c0),std::fabs(b.c0)),add_up(add_up(a.b1(),b.b1()),add_up(add_up(a.b2(),b.b2()),add_up(a.b3(),b.b3()))));
    double re=add_up(mul_up(1.0e-14,mag),1.0e-290);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static inline TM3_2D scale2_iv(const TM3_2D& t, Iv s) {
    TM3_2D r; double re=0.0;
    Iv p=iv_mul(Iv(t.c0),s); fold_coeff(p.lo,p.hi,r.c0,re);
    for(int i=0;i<2;++i){ p=iv_mul(Iv(t.c1[i]),s); fold_coeff(p.lo,p.hi,r.c1[i],re); }
    for(int q=0;q<3;++q){ p=iv_mul(Iv(t.c2[q]),s); fold_coeff(p.lo,p.hi,r.c2[q],re); }
    for(int c=0;c<4;++c){ p=iv_mul(Iv(t.c3[c]),s); fold_coeff(p.lo,p.hi,r.c3[c],re); }
    Iv rr=iv_mul(Iv(t.rlo,t.rhi),s); r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static inline TM3_2D mul2(const TM3_2D& a, const TM3_2D& b) {
    TM3_2D r; r.c0=a.c0*b.c0;
    for(int i=0;i<2;++i) r.c1[i]=a.c0*b.c1[i]+a.c1[i]*b.c0;
    for(int q=0;q<3;++q) r.c2[q]=a.c0*b.c2[q]+a.c2[q]*b.c0;
    for(int i=0;i<2;++i) for(int j=0;j<2;++j) r.c2[Q2_IDX[i][j]]+=a.c1[i]*b.c1[j];
    for(int c=0;c<4;++c) r.c3[c]=a.c0*b.c3[c]+a.c3[c]*b.c0;
    for(int i=0;i<2;++i) for(int q=0;q<3;++q) r.c3[C2_IDX[i][Q2_I[q]][Q2_J[q]]]+=a.c1[i]*b.c2[q]+a.c2[q]*b.c1[i];
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static TM3_2D inv_sqrt2(const TM3_2D& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inv_sqrt2");
    double x0=x.c0; TM3_2D dx=x; dx.c0=0.0;
    TM3_2D dx2=mul2(dx,dx), dx3=mul2(dx2,dx);
    Iv s0=iv_sqrt(Iv(x0)), s03=iv_mul(Iv(x0),s0), s05=iv_mul(s03,Iv(x0)), s07=iv_mul(s05,Iv(x0));
    Iv f0=iv_div_pos(Iv(1),s0), f1=iv_neg(iv_div_pos(Iv(0.5),s03)), f2=iv_div_pos(Iv(0.375),s05), f3=iv_neg(iv_div_pos(Iv(0.3125),s07));
    Iv rem4=iv_mul(iv_div_pos(Iv(35.0/128.0), iv_mul(iv_mul(iv_sqr(Ivx),iv_sqr(Ivx)), iv_sqrt(Ivx))), iv_sqr(iv_sqr(dx.range())));
    TM3_2D r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re); r.rlo=-re; r.rhi=re;
    r=add2(r,scale2_iv(dx,f1)); r=add2(r,scale2_iv(dx2,f2)); r=add2(r,scale2_iv(dx3,f3));
    r.rlo=add_dn(r.rlo,rem4.lo); r.rhi=add_up(r.rhi,rem4.hi); return r;
}

struct TM3_3D {
    double c0, c1[3], c2[6], c3[10], rlo, rhi;
    TM3_3D() : c0(0), rlo(0), rhi(0) { std::memset(c1,0,sizeof(c1)); std::memset(c2,0,sizeof(c2)); std::memset(c3,0,sizeof(c3)); }
    static TM3_3D con(double v) { TM3_3D r; r.c0=v; return r; }
    static TM3_3D con_iv(Iv v) { TM3_3D r; double re=0; fold_coeff(v.lo,v.hi,r.c0,re); r.rlo=-re; r.rhi=re; return r; }
    static TM3_3D var(double mid, double hw, int idx) { TM3_3D r; r.c0=mid; r.c1[idx]=hw; return r; }
    inline double b1() const { double s=0; for(int i=0;i<3;++i) s=add_up(s,std::fabs(c1[i])); return s; }
    inline double b2() const { double s=0; for(int q=0;q<6;++q) s=add_up(s,std::fabs(c2[q])); return s; }
    inline double b3() const { double s=0; for(int c=0;c<10;++c) s=add_up(s,std::fabs(c3[c])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
    inline Iv range() const { double p=add_up(add_up(b1(),b2()),b3()); return Iv(sub_dn(add_dn(c0,rlo),p), add_up(add_up(c0,rhi),p)); }
};
static inline TM3_3D add3(const TM3_3D& a, const TM3_3D& b) {
    TM3_3D r; r.c0=a.c0+b.c0;
    for(int i=0;i<3;++i) r.c1[i]=a.c1[i]+b.c1[i];
    for(int q=0;q<6;++q) r.c2[q]=a.c2[q]+b.c2[q];
    for(int c=0;c<10;++c) r.c3[c]=a.c3[c]+b.c3[c];
    double mag=add_up(add_up(std::fabs(a.c0),std::fabs(b.c0)),add_up(add_up(a.b1(),b.b1()),add_up(add_up(a.b2(),b.b2()),add_up(a.b3(),b.b3()))));
    double re=add_up(mul_up(1.0e-14,mag),1.0e-290);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static inline TM3_3D neg3(const TM3_3D& a) {
    TM3_3D r=a; r.c0=-a.c0; for(int i=0;i<3;++i)r.c1[i]=-a.c1[i]; for(int q=0;q<6;++q)r.c2[q]=-a.c2[q]; for(int c=0;c<10;++c)r.c3[c]=-a.c3[c];
    r.rlo=-a.rhi; r.rhi=-a.rlo; return r;
}
static inline TM3_3D sub3(const TM3_3D& a, const TM3_3D& b) { return add3(a, neg3(b)); }
static inline TM3_3D scale3_exact(const TM3_3D& a, double s) {
    TM3_3D r; r.c0=a.c0*s;
    for(int i=0;i<3;++i) r.c1[i]=a.c1[i]*s;
    for(int q=0;q<6;++q) r.c2[q]=a.c2[q]*s;
    for(int c=0;c<10;++c) r.c3[c]=a.c3[c]*s;
    double at=add_up(std::fabs(a.c0),add_up(a.b1(),add_up(a.b2(),a.b3())));
    double re=add_up(mul_up(1.0e-14,mul_up(at,std::fabs(s))),1.0e-290);
    Iv rr=iv_mul(Iv(a.rlo,a.rhi),Iv(s)); r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static inline TM3_3D scale3_iv(const TM3_3D& t, Iv s) {
    TM3_3D r; double re=0.0;
    Iv p=iv_mul(Iv(t.c0),s); fold_coeff(p.lo,p.hi,r.c0,re);
    for(int i=0;i<3;++i){ p=iv_mul(Iv(t.c1[i]),s); fold_coeff(p.lo,p.hi,r.c1[i],re); }
    for(int q=0;q<6;++q){ p=iv_mul(Iv(t.c2[q]),s); fold_coeff(p.lo,p.hi,r.c2[q],re); }
    for(int c=0;c<10;++c){ p=iv_mul(Iv(t.c3[c]),s); fold_coeff(p.lo,p.hi,r.c3[c],re); }
    Iv rr=iv_mul(Iv(t.rlo,t.rhi),s); r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static inline TM3_3D mul3(const TM3_3D& a, const TM3_3D& b) {
    TM3_3D r; r.c0=a.c0*b.c0;
    for(int i=0;i<3;++i) r.c1[i]=a.c0*b.c1[i]+a.c1[i]*b.c0;
    for(int q=0;q<6;++q) r.c2[q]=a.c0*b.c2[q]+a.c2[q]*b.c0;
    for(int i=0;i<3;++i) for(int j=0;j<3;++j) r.c2[Q3_IDX[i][j]]+=a.c1[i]*b.c1[j];
    for(int c=0;c<10;++c) r.c3[c]=a.c0*b.c3[c]+a.c3[c]*b.c0;
    for(int i=0;i<3;++i) for(int q=0;q<6;++q) r.c3[C3_IDX[i][Q3_I[q]][Q3_J[q]]]+=a.c1[i]*b.c2[q]+a.c2[q]*b.c1[i];
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static TM3_3D inv3(const TM3_3D& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inv3");
    double x0=x.c0; TM3_3D dx=x; dx.c0=0; TM3_3D dx2=mul3(dx,dx), dx3=mul3(dx2,dx);
    Iv x0i(x0), x02=iv_sqr(x0i), x03=iv_mul(x02,x0i), x04=iv_sqr(x02);
    Iv f0=iv_div_pos(Iv(1),x0i), f1=iv_neg(iv_div_pos(Iv(1),x02)), f2=iv_div_pos(Iv(1),x03), f3=iv_neg(iv_div_pos(Iv(1),x04));
    Iv rem4=iv_mul(iv_div_pos(Iv(1),iv_mul(iv_sqr(iv_sqr(Ivx)),Ivx)), iv_sqr(iv_sqr(dx.range())));
    TM3_3D r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re); r.rlo=-re; r.rhi=re;
    r=add3(r,scale3_iv(dx,f1)); r=add3(r,scale3_iv(dx2,f2)); r=add3(r,scale3_iv(dx3,f3));
    r.rlo=add_dn(r.rlo,rem4.lo); r.rhi=add_up(r.rhi,rem4.hi); return r;
}
static TM3_3D inv_sqrt3(const TM3_3D& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inv_sqrt3");
    double x0=x.c0; TM3_3D dx=x; dx.c0=0; TM3_3D dx2=mul3(dx,dx), dx3=mul3(dx2,dx);
    Iv s0=iv_sqrt(Iv(x0)), s03=iv_mul(Iv(x0),s0), s05=iv_mul(s03,Iv(x0)), s07=iv_mul(s05,Iv(x0));
    Iv f0=iv_div_pos(Iv(1),s0), f1=iv_neg(iv_div_pos(Iv(0.5),s03)), f2=iv_div_pos(Iv(0.375),s05), f3=iv_neg(iv_div_pos(Iv(0.3125),s07));
    Iv rem4=iv_mul(iv_div_pos(Iv(35.0/128.0), iv_mul(iv_mul(iv_sqr(Ivx),iv_sqr(Ivx)), iv_sqrt(Ivx))), iv_sqr(iv_sqr(dx.range())));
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
    inline Iv range() const { double p=add_up(add_up(b1(),b2()),b3()); return Iv(sub_dn(add_dn(c0,rlo),p), add_up(add_up(c0,rhi),p)); }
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
    TM3_5D r; r.c0=a.c0+b.c0;
    for(int i=0;i<5;++i) r.c1[i]=a.c1[i]+b.c1[i];
    for(int q=0;q<15;++q) r.c2[q]=a.c2[q]+b.c2[q];
    for(int c=0;c<35;++c) r.c3[c]=a.c3[c]+b.c3[c];
    double mag=add_up(add_up(std::fabs(a.c0),std::fabs(b.c0)),add_up(add_up(a.b1(),b.b1()),add_up(add_up(a.b2(),b.b2()),add_up(a.b3(),b.b3()))));
    double re=add_up(mul_up(1.0e-14,mag),1.0e-290);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static inline TM3_5D neg5(const TM3_5D& a) {
    TM3_5D r=a; r.c0=-a.c0; for(int i=0;i<5;++i)r.c1[i]=-a.c1[i]; for(int q=0;q<15;++q)r.c2[q]=-a.c2[q]; for(int c=0;c<35;++c)r.c3[c]=-a.c3[c];
    r.rlo=-a.rhi; r.rhi=-a.rlo; return r;
}
static inline void acc_scaled5_iv(TM3_5D& dst, const TM3_5D& src, Iv s) {
    if (s.lo == 0.0 && s.hi == 0.0) return;
    double sm = 0.5 * (s.lo + s.hi);
    double se = std::max(sub_up(s.hi, sm), sub_up(sm, s.lo));
    if (se < 0.0) se = 0.0;
    dst.c0 += src.c0 * sm;
    for(int i=0;i<5;++i) dst.c1[i] += src.c1[i] * sm;
    for(int q=0;q<15;++q) dst.c2[q] += src.c2[q] * sm;
    for(int c=0;c<35;++c) dst.c3[c] += src.c3[c] * sm;
    double st = add_up(std::fabs(src.c0), add_up(src.b1(), add_up(src.b2(), src.b3())));
    double dt = add_up(std::fabs(dst.c0), add_up(dst.b1(), add_up(dst.b2(), dst.b3())));
    double prod = mul_up(st, iv_abs_up(s));
    double re = add_up(mul_up(se, st), add_up(mul_up(2.0e-13, add_up(prod, dt)), 1.0e-285));
    Iv rr = iv_mul(Iv(src.rlo, src.rhi), s);
    dst.rlo = sub_dn(add_dn(dst.rlo, rr.lo), re);
    dst.rhi = add_up(add_up(dst.rhi, rr.hi), re);
}
static inline TM3_5D mul_2d_3d(const TM3_2D& a, const TM3_3D& b) {
    TM3_5D r; r.c0=a.c0*b.c0;
    for(int i=0;i<2;++i) r.c1[i]=a.c1[i]*b.c0;
    for(int j=0;j<3;++j) r.c1[j+2]=a.c0*b.c1[j];
    for(int q=0;q<3;++q) r.c2[M2_2to5[q]]=a.c2[q]*b.c0;
    for(int q=0;q<6;++q) r.c2[M2_3to5[q]]=a.c0*b.c2[q];
    for(int i=0;i<2;++i) for(int j=0;j<3;++j) r.c2[Q5_IDX[i][j+2]]=a.c1[i]*b.c1[j];
    for(int c=0;c<4;++c) r.c3[M3_2to5[c]]=a.c3[c]*b.c0;
    for(int c=0;c<10;++c) r.c3[M3_3to5[c]]=a.c0*b.c3[c];
    for(int i=0;i<2;++i) for(int q=0;q<6;++q) r.c3[C5_IDX[i][Q3_I[q]+2][Q3_J[q]+2]]=a.c1[i]*b.c2[q];
    for(int q=0;q<3;++q) for(int j=0;j<3;++j) r.c3[C5_IDX[Q2_I[q]][Q2_J[q]][j+2]]=a.c2[q]*b.c1[j];
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline TM3_5D mul_3d_5d(const TM3_3D& a, const TM3_5D& b) {
    TM3_5D r; r.c0=a.c0*b.c0;
    for(int i=0;i<5;++i) r.c1[i]=a.c0*b.c1[i];
    for(int i=0;i<3;++i) r.c1[i+2]+=a.c1[i]*b.c0;
    for(int q=0;q<15;++q) r.c2[q]=a.c0*b.c2[q];
    for(int q=0;q<6;++q) r.c2[M2_3to5[q]]+=a.c2[q]*b.c0;
    for(int i=0;i<3;++i){ double ai=a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i+2][j]]+=ai*b.c1[j]; }
    for(int c=0;c<35;++c) r.c3[c]=a.c0*b.c3[c];
    for(int c=0;c<10;++c) r.c3[M3_3to5[c]]+=a.c3[c]*b.c0;
    for(int i=0;i<3;++i){ const int* ciq=C5_IQ[i+2]; double ai=a.c1[i]; for(int q=0;q<15;++q) r.c3[ciq[q]]+=ai*b.c2[q]; }
    for(int q=0;q<6;++q){ double aq=a.c2[q]; for(int j=0;j<5;++j) r.c3[C5_Q3_I5[q][j]]+=aq*b.c1[j]; }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline TM3_5D mul5(const TM3_5D& a, const TM3_5D& b) {
    TM3_5D r; r.c0=a.c0*b.c0;
    for(int i=0;i<5;++i) r.c1[i]=a.c0*b.c1[i]+a.c1[i]*b.c0;
    for(int q=0;q<15;++q) r.c2[q]=a.c0*b.c2[q]+a.c2[q]*b.c0;
    for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i][j]]+=ai*b.c1[j]; }
    for(int c=0;c<35;++c) r.c3[c]=a.c0*b.c3[c]+a.c3[c]*b.c0;
    for(int i=0;i<5;++i){ const int* ciq=C5_IQ[i]; double ai=a.c1[i], bi=b.c1[i]; for(int q=0;q<15;++q) r.c3[ciq[q]]+=ai*b.c2[q]+a.c2[q]*bi; }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline TM3_5D sqr5(const TM3_5D& a) {
    TM3_5D r; r.c0=a.c0*a.c0; double two_c0=2.0*a.c0;
    for(int i=0;i<5;++i) r.c1[i]=two_c0*a.c1[i];
    for(int q=0;q<15;++q) r.c2[q]=two_c0*a.c2[q];
    for(int i=0;i<5;++i){
        double ai=a.c1[i]; r.c2[Q5_IDX[i][i]]+=ai*ai; double two_ai=2.0*ai;
        for(int j=i+1;j<5;++j) r.c2[Q5_IDX[i][j]]+=two_ai*a.c1[j];
    }
    for(int c=0;c<35;++c) r.c3[c]=two_c0*a.c3[c];
    for(int i=0;i<5;++i){ const int* ciq=C5_IQ[i]; double two_ai=2.0*a.c1[i]; for(int q=0;q<15;++q) r.c3[ciq[q]]+=two_ai*a.c2[q]; }
    double a1=a.b1(),a2=a.b2(),a3=a.b3();
    double hi_ord=add_up(mul_up(2.0,mul_up(a1,a3)),add_up(mul_up(a2,a2),add_up(mul_up(2.0,mul_up(a2,a3)),mul_up(a3,a3))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3)));
    double re=add_up(mul_up(1.0e-13,mul_up(at,at)),1.0e-280);
    double rm=a.rmag();
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(2.0,mul_up(rm,at)),mul_up(rm,rm)));
    r.rlo=-rem; r.rhi=rem; return r;
}

struct TM3_6D {
    double c0, c1[6], c2[21], c3[56], rlo, rhi;
    TM3_6D() : c0(0), rlo(0), rhi(0) { std::memset(c1,0,sizeof(c1)); std::memset(c2,0,sizeof(c2)); std::memset(c3,0,sizeof(c3)); }
    inline double b1() const { double s=0; for(int i=0;i<6;++i) s=add_up(s,std::fabs(c1[i])); return s; }
    inline double b2() const { double s=0; for(int q=0;q<21;++q) s=add_up(s,std::fabs(c2[q])); return s; }
    inline double b3() const { double s=0; for(int c=0;c<56;++c) s=add_up(s,std::fabs(c3[c])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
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
static inline TM3_6D promote5to6(const TM3_5D& a) {
    TM3_6D r; r.c0=a.c0; r.rlo=a.rlo; r.rhi=a.rhi;
    for(int i=0;i<5;++i) r.c1[i]=a.c1[i];
    for(int q=0;q<15;++q) r.c2[M2_5to6[q]]=a.c2[q];
    for(int c=0;c<35;++c) r.c3[M3_5to6[c]]=a.c3[c];
    return r;
}
static inline TM3_6D mul6(const TM3_6D& a, const TM3_6D& b) {
    TM3_6D r; r.c0=a.c0*b.c0;
    for(int i=0;i<6;++i) r.c1[i]=a.c0*b.c1[i]+a.c1[i]*b.c0;
    for(int q=0;q<21;++q) r.c2[q]=a.c0*b.c2[q]+a.c2[q]*b.c0;
    for(int i=0;i<6;++i){ double ai=a.c1[i]; for(int j=0;j<6;++j) r.c2[Q6_IDX[i][j]]+=ai*b.c1[j]; }
    for(int c=0;c<56;++c) r.c3[c]=a.c0*b.c3[c]+a.c3[c]*b.c0;
    for(int i=0;i<6;++i){ const int* ciq=C6_IQ[i]; double ai=a.c1[i], bi=b.c1[i]; for(int q=0;q<21;++q) r.c3[ciq[q]]+=ai*b.c2[q]+a.c2[q]*bi; }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(2.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline void acc_mul_5d_6d(TM3_6D& dst, const TM3_5D& a, const TM3_6D& b) {
    dst.c0 += a.c0 * b.c0;
    for(int i=0;i<6;++i) dst.c1[i] += a.c0 * b.c1[i];
    for(int i=0;i<5;++i) dst.c1[i] += a.c1[i] * b.c0;
    for(int q=0;q<21;++q) dst.c2[q] += a.c0 * b.c2[q];
    for(int q=0;q<15;++q) dst.c2[M2_5to6[q]] += a.c2[q] * b.c0;
    for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int j=0;j<6;++j) dst.c2[Q6_IDX[i][j]] += ai * b.c1[j]; }
    for(int c=0;c<56;++c) dst.c3[c] += a.c0 * b.c3[c];
    for(int c=0;c<35;++c) dst.c3[M3_5to6[c]] += a.c3[c] * b.c0;
    for(int i=0;i<5;++i){ const int* ciq=C6_IQ[i]; double ai=a.c1[i]; for(int q=0;q<21;++q) dst.c3[ciq[q]] += ai * b.c2[q]; }
    for(int q=0;q<15;++q){ double aq=a.c2[q]; for(int j=0;j<6;++j) dst.c3[C6_Q5_I6[q][j]] += aq * b.c1[j]; }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double prod = mul_up(at, bt);
    double dt = add_up(std::fabs(dst.c0), add_up(dst.b1(), add_up(dst.b2(), dst.b3())));
    double re = add_up(mul_up(3.0e-13, add_up(prod, dt)), 1.0e-280);
    double rem = add_up(add_up(hi_ord,re), add_up(mul_up(a.rmag(),bt), add_up(mul_up(at,b.rmag()), mul_up(a.rmag(),b.rmag()))));
    dst.rlo = sub_dn(dst.rlo, rem); dst.rhi = add_up(dst.rhi, rem);
}

// ===========================================================================
// 4. Shared 102b Polynomial Evaluator Given (uh_5d[3], R_3d[3][3], r_5d, tau)
// ===========================================================================
static inline int pick_recenter_slab_r(double rm) {
    int best = 0; double best_d = 1e300;
    for (int s = 0; s < N_RECENTER_SLABS; ++s) {
        double d = std::fabs(rm - RECENTER_SLABS[s].r0);
        if (d < best_d) { best_d = d; best = s; }
    }
    return best;
}

static TM3_6D eval_102b_poly_collar(
    const TM3_5D uh[3], const TM3_3D R[3][3], const TM3_5D& r_chart, double tau_mid, double tau_hw
) {
    TM3_5D muP[OCT_MAX_ANG_P + 1][3];
    for (int k = 0; k < 3; ++k) {
        muP[1][k] = uh[k];
        muP[2][k] = sqr5(uh[k]);
        for (int p = 3; p <= OCT_MAX_ANG_P; ++p) {
            if (p % 2 == 0) muP[p][k] = sqr5(muP[p/2][k]);
            else muP[p][k] = mul5(muP[p-1][k], uh[k]);
        }
    }
    TM3_5D i4u = add5(add5(muP[4][0], muP[4][1]), muP[4][2]);
    TM3_5D i6u = add5(add5(muP[6][0], muP[6][1]), muP[6][2]);
    constexpr bool need_i4sq = ((E_HAS[3] | E_HAS[7] | E_HAS[8] | E_HAS[9]) != 0);
    TM3_5D i4sq_u;
    if (need_i4sq) i4sq_u = sqr5(i4u);

    TM3_3D MP[OCT_MAX_ANG_P + 1][3][3];
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            MP[1][i][j] = R[i][j];
            for (int d = 2; d <= OCT_MAX_ANG_P; ++d) MP[d][i][j] = mul3(MP[d-1][i][j], R[i][j]);
        }
    }

    TM3_5D mvP[OCT_MAX_ANG_P + 1][3];
    for (int j = 0; j < 3; ++j) {
        TM3_5D acc = neg5(add5(add5(mul_3d_5d(R[0][j], uh[0]), mul_3d_5d(R[1][j], uh[1])), mul_3d_5d(R[2][j], uh[2])));
        mvP[1][j] = acc;
        mvP[2][j] = sqr5(acc);
        for (int q = 3; q <= OCT_MAX_ANG_P; ++q) {
            if (q % 2 == 0) mvP[q][j] = sqr5(mvP[q/2][j]);
            else mvP[q][j] = mul5(mvP[q-1][j], acc);
        }
    }
    TM3_5D i4v = add5(add5(mvP[4][0], mvP[4][1]), mvP[4][2]);
    TM3_5D i6v = add5(add5(mvP[6][0], mvP[6][1]), mvP[6][2]);
    TM3_5D i4sq_v;
    if (need_i4sq) i4sq_v = sqr5(i4v);

    TM3_6D one_p_tau;
    {
        Iv o = iv_add(Iv(1.0), Iv(tau_mid));
        double re = 0.0; fold_coeff(o.lo, o.hi, one_p_tau.c0, re);
        one_p_tau.rlo = -re; one_p_tau.rhi = re;
        one_p_tau.c1[5] = tau_hw;
    }
    TM3_6D r6 = mul6(promote5to6(r_chart), one_p_tau);
    double r_m = r6.c0;
    TM3_6D dr0 = r6;
    dr0.c0 = 0.0;
    double hx = add_up(add_up(dr0.b1(), add_up(dr0.b2(), dr0.b3())), dr0.rmag());

    int s_idx = pick_recenter_slab_r(r_m);
    const SlabRecenterTable& ST = RECENTER_SLABS[s_idx];
    double r0 = ST.r0;
    Iv dm_iv(sub_dn(r_m, r0), sub_up(r_m, r0));
    Iv d_iv(sub_dn(sub_dn(r_m, hx), r0), sub_up(add_up(r_m, hx), r0));
    Iv xmp[MAX_M + 1], xivp[MAX_M + 1];
    xmp[0] = Iv(1.0); xivp[0] = Iv(1.0);
    for (int m = 1; m <= MAX_M; ++m) {
        xmp[m] = iv_mul(xmp[m-1], dm_iv);
        xivp[m] = iv_mul(xivp[m-1], d_iv);
    }
    Iv hx4 = iv_sqr(iv_sqr(Iv(hx)));

    auto eval_rad_derivs = [&](const CertIv* B, Iv& d0, Iv& d1, Iv& d2, Iv& d3, Iv& rem4) {
        d0 = d1 = d2 = d3 = Iv(0.0);
        Iv d4(0.0);
        for (int m = 0; m <= MAX_M; ++m) {
            if (B[m].lo == 0.0 && B[m].hi == 0.0) continue;
            Iv Am(B[m]);
            d0 = iv_add(d0, iv_mul(Am, xmp[m]));
            if (m >= 1) d1 = iv_add(d1, iv_mul(Am, iv_mul(Iv((double)m), xmp[m-1])));
            if (m >= 2) d2 = iv_add(d2, iv_mul(Am, iv_mul(Iv((double)(m*(m-1))/2.0), xmp[m-2])));
            if (m >= 3) d3 = iv_add(d3, iv_mul(Am, iv_mul(Iv((double)(m*(m-1)*(m-2))/6.0), xmp[m-3])));
            if (m >= 4) d4 = iv_add(d4, iv_mul(Am, iv_mul(Iv((double)(m*(m-1)*(m-2)*(m-3))/24.0), xivp[m-4])));
        }
        rem4 = iv_mul(d4, hx4);
        rem4 = Iv(std::min(0.0, rem4.lo), std::max(0.0, rem4.hi));
    };

    TM3_5D A0, A1, A2, A3;
    Iv rem_rad(0.0);
    if (E_HAS[0]) {
        Iv d0, d1, d2, d3, r4;
        eval_rad_derivs(ST.e_poly[0], d0, d1, d2, d3, r4);
        double re0=0, re1=0, re2=0, re3=0;
        fold_coeff(d0.lo, d0.hi, A0.c0, re0); A0.rlo=-re0; A0.rhi=re0;
        fold_coeff(d1.lo, d1.hi, A1.c0, re1); A1.rlo=-re1; A1.rhi=re1;
        fold_coeff(d2.lo, d2.hi, A2.c0, re2); A2.rlo=-re2; A2.rhi=re2;
        fold_coeff(d3.lo, d3.hi, A3.c0, re3); A3.rlo=-re3; A3.rhi=re3;
        rem_rad = iv_add(rem_rad, r4);
    }
    auto acc_group = [&](const CertIv* B, const TM3_5D& ang) {
        Iv d0, d1, d2, d3, r4;
        eval_rad_derivs(B, d0, d1, d2, d3, r4);
        acc_scaled5_iv(A0, ang, d0);
        acc_scaled5_iv(A1, ang, d1);
        acc_scaled5_iv(A2, ang, d2);
        acc_scaled5_iv(A3, ang, d3);
        rem_rad = iv_add(rem_rad, iv_mul(r4, ang.range()));
    };
    if (E_HAS[1]) acc_group(ST.e_poly[1], add5(i4u, i4v));
    if (E_HAS[2]) acc_group(ST.e_poly[2], add5(i6u, i6v));
    if (E_HAS[3]) acc_group(ST.e_poly[3], add5(i4sq_u, i4sq_v));
    if (E_HAS[4]) acc_group(ST.e_poly[4], mul5(i4u, i4v));
    if (E_HAS[5]) acc_group(ST.e_poly[5], add5(mul5(i4u, i6v), mul5(i6u, i4v)));
    if (E_HAS[6]) acc_group(ST.e_poly[6], mul5(i6u, i6v));
    if (E_HAS[7]) acc_group(ST.e_poly[7], add5(mul5(i4u, i4sq_v), mul5(i4sq_u, i4v)));
    if (E_HAS[8]) acc_group(ST.e_poly[8], add5(mul5(i6u, i4sq_v), mul5(i4sq_u, i6v)));
    if (E_HAS[9]) acc_group(ST.e_poly[9], mul5(i4sq_u, i4sq_v));

    bool has_M[OCT_MAX_ANG_P + 1][OCT_MAX_ANG_P + 1] = {};
    static thread_local TM3_5D M_cache[OCT_MAX_ANG_P + 1][OCT_MAX_ANG_P + 1][3];
    auto get_M = [&](int p, int d, int j) -> const TM3_5D& {
        if (!has_M[p][d]) {
            for (int jj = 0; jj < 3; ++jj) {
                TM3_5D acc;
                for (int ii = 0; ii < 3; ++ii) acc = add5(acc, mul_3d_5d(MP[d][ii][jj], muP[p][ii]));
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
            for(int j=0;j<3;++j){ TM3_3D col; for(int i=0;i<3;++i) col=add3(col,MP[d][i][j]); acc=add5(acc,mul_3d_5d(col,mvP[q][j])); }
            return acc;
        }
        if (q == 0) {
            TM3_5D acc;
            for(int i=0;i<3;++i){ TM3_3D row; for(int j=0;j<3;++j) row=add3(row,MP[d][i][j]); acc=add5(acc,mul_3d_5d(row,muP[p][i])); }
            return acc;
        }
        TM3_5D acc;
        for(int j=0;j<3;++j) acc = add5(acc, mul5(get_M(p, d, j), mvP[q][j]));
        return acc;
    };

    for (int g = 0; g < N_STEIN_GROUPS; ++g) {
        const SteinGroup& G = STEIN_GROUPS[g];
        TM3_5D S = compute_S(G.p, G.q, G.d);
        if (G.is_pair) S = add5(S, compute_S(G.q, G.p, G.d));
        acc_group(ST.s_poly[g], S);
    }

    TM3_6D dr0_2 = mul6(dr0, dr0);
    TM3_6D dr0_3 = mul6(dr0_2, dr0);
    TM3_6D P = promote5to6(A0);
    acc_mul_5d_6d(P, A1, dr0);
    acc_mul_5d_6d(P, A2, dr0_2);
    acc_mul_5d_6d(P, A3, dr0_3);
    P.rlo = add_dn(P.rlo, rem_rad.lo);
    P.rhi = add_up(P.rhi, rem_rad.hi);
    return P;
}

// ===========================================================================
// 5. Fast Exact FE_UPWARD Non-Active-Facet Pruner (100% Sound!)
// ===========================================================================
static const double OCT_N[8][3] = {
    {-1,-1,-1},{-1,-1,1},{-1,1,-1},{-1,1,1},{1,-1,-1},{1,-1,1},{1,1,-1},{1,1,1}
};
static const double OCT_E[6][3] = {
    {1,1,0},{1,-1,0},{1,0,1},{1,0,-1},{0,1,1},{0,1,-1}
};

static bool other_facet_strictly_dominates(const Iv u[3], const Iv R[3][3], Iv r_chart_iv) {
    if (r_chart_iv.lo > 2.0) return true;

    for (int k = 0; k < 8; ++k) {
        Iv dot(0.0);
        for (int c = 0; c < 3; ++c) dot = iv_add(dot, iv_mul(Iv(OCT_N[k][c]), u[c]));
        if (dot.lo > 0.0) {
            double h2_hi = 0.0;
            for (int j = 0; j < 3; ++j) {
                Iv vj(0.0);
                for (int i = 0; i < 3; ++i) vj = iv_add(vj, iv_mul(R[i][j], Iv(OCT_N[k][i])));
                h2_hi = std::max(h2_hi, iv_abs_up(vj));
            }
            double r_hi = div_up(add_up(1.0, h2_hi), dot.lo);
            if (std::isfinite(r_hi) && r_hi < r_chart_iv.lo) return true;
        }
    }
    for (int k = 0; k < 8; ++k) {
        Iv Rn[3];
        double h1_hi = 0.0;
        for (int i = 0; i < 3; ++i) {
            Iv acc(0.0);
            for (int j = 0; j < 3; ++j) acc = iv_add(acc, iv_mul(R[i][j], Iv(OCT_N[k][j])));
            Rn[i] = acc;
            h1_hi = std::max(h1_hi, iv_abs_up(acc));
        }
        Iv dot(0.0);
        for (int i = 0; i < 3; ++i) dot = iv_add(dot, iv_mul(Rn[i], u[i]));
        if (dot.lo > 0.0) {
            double r_hi = div_up(add_up(h1_hi, 1.0), dot.lo);
            if (std::isfinite(r_hi) && r_hi < r_chart_iv.lo) return true;
        }
    }
    double um[3] = {0.5*(u[0].lo+u[0].hi), 0.5*(u[1].lo+u[1].hi), 0.5*(u[2].lo+u[2].hi)};
    double Rm[3][3];
    for (int i=0;i<3;++i) for(int j=0;j<3;++j) Rm[i][j] = 0.5*(R[i][j].lo + R[i][j].hi);
    double Re_m[6][3];
    for (int b=0;b<6;++b) for(int i=0;i<3;++i)
        Re_m[b][i] = Rm[i][0]*OCT_E[b][0] + Rm[i][1]*OCT_E[b][1] + Rm[i][2]*OCT_E[b][2];
    int best_a = -1, best_b = -1;
    double best_sgn = 1.0, best_r = r_chart_iv.lo;
    for (int a=0;a<6;++a) {
        const double* ea = OCT_E[a];
        for (int b=0;b<6;++b) {
            const double* eb = Re_m[b];
            double wx = ea[1]*eb[2] - ea[2]*eb[1];
            double wy = ea[2]*eb[0] - ea[0]*eb[2];
            double wz = ea[0]*eb[1] - ea[1]*eb[0];
            double dt = wx*um[0] + wy*um[1] + wz*um[2];
            if (std::fabs(dt) < 1e-9) continue;
            double sgn = (dt > 0.0) ? 1.0 : -1.0;
            double h1 = std::max(std::fabs(wx), std::max(std::fabs(wy), std::fabs(wz)));
            double v0 = Rm[0][0]*wx + Rm[1][0]*wy + Rm[2][0]*wz;
            double v1 = Rm[0][1]*wx + Rm[1][1]*wy + Rm[2][1]*wz;
            double v2 = Rm[0][2]*wx + Rm[1][2]*wy + Rm[2][2]*wz;
            double h2 = std::max(std::fabs(v0), std::max(std::fabs(v1), std::fabs(v2)));
            double rm = (h1 + h2) / std::fabs(dt);
            if (rm < best_r) { best_r = rm; best_a = a; best_b = b; best_sgn = sgn; }
        }
    }
    if (best_a >= 0) {
        Iv reb[3];
        for (int i=0;i<3;++i) {
            Iv acc(0.0);
            for (int j=0;j<3;++j) acc = iv_add(acc, iv_mul(R[i][j], Iv(OCT_E[best_b][j])));
            reb[i] = acc;
        }
        Iv w[3] = {
            iv_sub(iv_mul(Iv(OCT_E[best_a][1]), reb[2]), iv_mul(Iv(OCT_E[best_a][2]), reb[1])),
            iv_sub(iv_mul(Iv(OCT_E[best_a][2]), reb[0]), iv_mul(Iv(OCT_E[best_a][0]), reb[2])),
            iv_sub(iv_mul(Iv(OCT_E[best_a][0]), reb[1]), iv_mul(Iv(OCT_E[best_a][1]), reb[0]))
        };
        if (best_sgn < 0.0) { for(int i=0;i<3;++i) w[i] = iv_neg(w[i]); }
        Iv dot(0.0);
        for (int i=0;i<3;++i) dot = iv_add(dot, iv_mul(w[i], u[i]));
        if (dot.lo > 0.0) {
            double h1_hi = std::max(iv_abs_up(w[0]), std::max(iv_abs_up(w[1]), iv_abs_up(w[2])));
            double h2_hi = 0.0;
            for (int j=0;j<3;++j) {
                Iv acc(0.0);
                for (int i=0;i<3;++i) acc = iv_add(acc, iv_mul(R[i][j], w[i]));
                h2_hi = std::max(h2_hi, iv_abs_up(acc));
            }
            double r_hi = div_up(add_up(h1_hi, h2_hi), dot.lo);
            if (std::isfinite(r_hi) && r_hi < r_chart_iv.lo) return true;
        }
    }
    return false;
}

// ===========================================================================
// 6. Chart_FV and Chart_EE Builders (Pure Algebraic TM3!)
// ===========================================================================
struct Box6 { double lo[6], hi[6]; };

static bool eval_chart_fv(const Box6& B, TM3_6D& out_P, bool& pruned) {
    pruned = false;
    double ua_min = (B.lo[0] > 0.0) ? B.lo[0] : ((B.hi[0] < 0.0) ? -B.hi[0] : 0.0);
    double ub_min = (B.lo[1] > 0.0) ? B.lo[1] : ((B.hi[1] < 0.0) ? -B.hi[1] : 0.0);
    if (add_dn(mul_dn(ua_min, ua_min), mul_dn(ub_min, ub_min)) > 2.0) { pruned = true; return true; }
    if (B.lo[3] > B.hi[2]) { pruned = true; return true; }

    double mid[6], hw[6];
    for (int d=0;d<6;++d) {
        mid[d] = 0.5 * (B.lo[d] + B.hi[d]);
        double h1 = sub_up(B.hi[d], mid[d]), h2 = sub_up(mid[d], B.lo[d]);
        hw[d] = (h1 > h2) ? h1 : h2;
    }

    TM3_2D ua = TM3_2D::var(mid[0], hw[0], 0), ub = TM3_2D::var(mid[1], hw[1], 1);
    TM3_2D one2; one2.c0 = 1.0;
    TM3_2D s2u = add2(one2, add2(mul2(ua, ua), mul2(ub, ub)));
    TM3_2D inv_su = inv_sqrt2(s2u);
    TM3_2D su = mul2(s2u, inv_su);
    TM3_2D u2[3];
    for (int i=0;i<3;++i) {
        TM3_2D num;
        double re = 0.0; fold_coeff(Q0_FV_IV[i][0].lo, Q0_FV_IV[i][0].hi, num.c0, re);
        num.rlo = -re; num.rhi = re;
        num = add2(num, scale2_iv(ua, Q0_FV_IV[i][1]));
        num = add2(num, scale2_iv(ub, Q0_FV_IV[i][2]));
        u2[i] = mul2(num, inv_su);
    }

    TM3_3D p = TM3_3D::var(mid[2], hw[2], 0), q = TM3_3D::var(mid[3], hw[3], 1), tp = TM3_3D::var(mid[4], hw[4], 2);
    TM3_3D one3 = TM3_3D::con(1.0);
    TM3_3D inv_sv = inv_sqrt3(add3(one3, add3(mul3(p, p), mul3(q, q))));
    TM3_3D v1 = inv_sv, v2 = mul3(p, inv_sv), v3 = mul3(q, inv_sv);
    TM3_3D id_v = inv3(add3(one3, v1));
    TM3_3D v22 = mul3(mul3(v2, v2), id_v), v23 = mul3(mul3(v2, v3), id_v), v33 = mul3(mul3(v3, v3), id_v);
    TM3_3D AT[3][3] = {
        { v1,        v2,               v3 },
        { neg3(v2),  sub3(one3, v22),  neg3(v23) },
        { neg3(v3),  neg3(v23),        sub3(one3, v33) }
    };
    TM3_3D tps = mul3(tp, tp);
    TM3_3D id_p = inv3(add3(one3, tps));
    TM3_3D cp = mul3(sub3(one3, tps), id_p), sp = mul3(scale3_exact(tp, 2.0), id_p);
    TM3_3D M[3][3];
    for (int j=0;j<3;++j) {
        M[0][j] = AT[0][j];
        M[1][j] = add3(mul3(cp, AT[1][j]), mul3(sp, AT[2][j]));
        M[2][j] = add3(mul3(neg3(sp), AT[1][j]), mul3(cp, AT[2][j]));
    }
    TM3_3D R[3][3];
    for (int i=0;i<3;++i) for(int j=0;j<3;++j) {
        TM3_3D acc;
        for (int k=0;k<3;++k) {
            if (Q0_FV_IV[i][k].lo != 0.0 || Q0_FV_IV[i][k].hi != 0.0)
                acc = add3(acc, scale3_iv(M[k][j], Q0_FV_IV[i][k]));
        }
        R[i][j] = acc;
    }

    TM3_3D h_fv = add3(TM3_3D::con_iv(INV_S3), inv_sv);
    TM3_5D r_fv = mul_2d_3d(su, h_fv);

    Iv u_iv[3] = { u2[0].range(), u2[1].range(), u2[2].range() };
    Iv R_iv[3][3];
    for (int i=0;i<3;++i) for(int j=0;j<3;++j) R_iv[i][j] = R[i][j].range();
    if (other_facet_strictly_dominates(u_iv, R_iv, r_fv.range())) { pruned = true; return true; }

    TM3_5D uh5[3] = { promote2to5(u2[0]), promote2to5(u2[1]), promote2to5(u2[2]) };
    out_P = eval_102b_poly_collar(uh5, R, r_fv, mid[5], hw[5]);
    return true;
}

static bool eval_chart_ee(const Box6& B, int cos_sign, TM3_6D& out_P, bool& pruned) {
    pruned = false;
    double ua_min = (B.lo[0] > 0.0) ? B.lo[0] : ((B.hi[0] < 0.0) ? -B.hi[0] : 0.0);
    double ub_min = (B.lo[1] > 0.0) ? B.lo[1] : ((B.hi[1] < 0.0) ? -B.hi[1] : 0.0);
    if (add_dn(mul_dn(ua_min, ua_min), mul_dn(ub_min, ub_min)) > 2.0) { pruned = true; return true; }
    if (B.lo[2] > B.hi[4]) { pruned = true; return true; }

    double mid[6], hw[6];
    for (int d=0;d<6;++d) {
        mid[d] = 0.5 * (B.lo[d] + B.hi[d]);
        double h1 = sub_up(B.hi[d], mid[d]), h2 = sub_up(mid[d], B.lo[d]);
        hw[d] = (h1 > h2) ? h1 : h2;
    }

    TM3_2D ua = TM3_2D::var(mid[0], hw[0], 0), ub = TM3_2D::var(mid[1], hw[1], 1);
    TM3_2D one2; one2.c0 = 1.0;
    TM3_2D s2u = add2(one2, add2(mul2(ua, ua), mul2(ub, ub)));
    TM3_2D inv_su = inv_sqrt2(s2u);
    TM3_2D su = mul2(s2u, inv_su);

    TM3_3D sa_v = TM3_3D::var(mid[2], hw[2], 0), tt_v = TM3_3D::var(mid[3], hw[3], 1), sp_v = TM3_3D::var(mid[4], hw[4], 2);
    TM3_3D one3 = TM3_3D::con(1.0);
    TM3_3D ca = inv_sqrt3(add3(one3, mul3(sa_v, sa_v)));
    TM3_3D sa = mul3(sa_v, ca);
    TM3_3D cp = inv_sqrt3(add3(one3, mul3(sp_v, sp_v)));
    TM3_3D sp = mul3(sp_v, cp);
    TM3_3D tts = mul3(tt_v, tt_v);
    TM3_3D id_t = inv3(add3(one3, tts));
    TM3_3D ct = mul3(sub3(one3, tts), id_t);
    if (cos_sign < 0) ct = neg3(ct);
    TM3_3D st = mul3(scale3_exact(tt_v, 2.0), id_t);

    TM3_3D ZP[3][3] = {
        { ct,            neg3(mul3(st, cp)), mul3(st, sp) },
        { st,            mul3(ct, cp),       neg3(mul3(ct, sp)) },
        { TM3_3D::con(0), sp,                cp }
    };
    TM3_3D M[3][3];
    for (int j=0;j<3;++j) {
        M[0][j] = ZP[0][j];
        M[1][j] = sub3(mul3(ca, ZP[1][j]), mul3(sa, ZP[2][j]));
        M[2][j] = add3(mul3(sa, ZP[1][j]), mul3(ca, ZP[2][j]));
    }
    TM3_3D T[3][3], R[3][3];
    for (int i=0;i<3;++i) for(int j=0;j<3;++j) {
        TM3_3D acc;
        for (int k=0;k<3;++k)
            if (B0_EE_IV[i][k].lo != 0.0 || B0_EE_IV[i][k].hi != 0.0)
                acc = add3(acc, scale3_iv(M[k][j], B0_EE_IV[i][k]));
        T[i][j] = acc;
    }
    for (int i=0;i<3;++i) for(int j=0;j<3;++j) {
        TM3_3D acc;
        for (int k=0;k<3;++k)
            if (B0_EE_IV[j][k].lo != 0.0 || B0_EE_IV[j][k].hi != 0.0)
                acc = add3(acc, scale3_iv(T[i][k], B0_EE_IV[j][k]));
        R[i][j] = acc;
    }

    TM3_3D w3[3], b2_3[3];
    for (int i=0;i<3;++i) {
        w3[i] = sub3(scale3_iv(ca, B0_EE_IV[i][2]), scale3_iv(sa, B0_EE_IV[i][1]));
        b2_3[i] = add3(scale3_iv(sa, B0_EE_IV[i][2]), scale3_iv(ca, B0_EE_IV[i][1]));
    }
    TM3_2D ua_is = mul2(ua, inv_su), ub_is = mul2(ub, inv_su);
    TM3_5D uh5[3];
    for (int i=0;i<3;++i) {
        TM3_5D acc = mul_2d_3d(inv_su, w3[i]);
        acc = add5(acc, mul_2d_3d(ub_is, b2_3[i]));
        if (B0_EE_IV[i][0].lo != 0.0 || B0_EE_IV[i][0].hi != 0.0)
            acc = add5(acc, promote2to5(scale2_iv(ua_is, B0_EE_IV[i][0])));
        uh5[i] = acc;
    }

    TM3_3D h_ee = scale3_iv(add3(ca, cp), INV_S2);
    TM3_5D r_ee = mul_2d_3d(su, h_ee);

    Iv u_iv[3] = { uh5[0].range(), uh5[1].range(), uh5[2].range() };
    Iv R_iv[3][3];
    for (int i=0;i<3;++i) for(int j=0;j<3;++j) R_iv[i][j] = R[i][j].range();
    if (other_facet_strictly_dominates(u_iv, R_iv, r_ee.range())) { pruned = true; return true; }

    out_P = eval_102b_poly_collar(uh5, R, r_ee, mid[5], hw[5]);
    return true;
}

// ===========================================================================
// 7. Scalar Reference Evaluator & Hardened Built-In Soundness Audit (MAJOR 6)
//    Explicitly catches dropped Lagrange remainders (M1, M3), dropped high-order
//    multiplication terms (M2), broken cubic bounds (M5), unsound pruners (M6),
//    and truncated/gapped root grids (M8, M9)!
// ===========================================================================
static double eval_P_scalar_102b(const double u[3], const double R[3][3], double r) {
    double s = OCT_SA_SQ * r * r;
    double sp[MAX_KT + 1]; sp[0] = 1.0;
    for (int k=1;k<=MAX_KT;++k) sp[k] = sp[k-1] * s;
    double v[3] = {
        -(R[0][0]*u[0] + R[1][0]*u[1] + R[2][0]*u[2]),
        -(R[0][1]*u[0] + R[1][1]*u[1] + R[2][1]*u[2]),
        -(R[0][2]*u[0] + R[1][2]*u[1] + R[2][2]*u[2])
    };
    double uP[OCT_MAX_ANG_P+1][3], vP[OCT_MAX_ANG_P+1][3], RP[OCT_MAX_ANG_P+1][3][3];
    for (int i=0;i<3;++i) {
        uP[0][i]=1; vP[0][i]=1;
        for (int p=1;p<=OCT_MAX_ANG_P;++p){ uP[p][i]=uP[p-1][i]*u[i]; vP[p][i]=vP[p-1][i]*v[i]; }
        for (int j=0;j<3;++j){ RP[0][i][j]=1; for(int d=1;d<=OCT_MAX_ANG_P;++d) RP[d][i][j]=RP[d-1][i][j]*R[i][j]; }
    }
    double i4u = uP[4][0]+uP[4][1]+uP[4][2], i6u = uP[6][0]+uP[6][1]+uP[6][2], i4su = i4u*i4u;
    double i4v = vP[4][0]+vP[4][1]+vP[4][2], i6v = vP[6][0]+vP[6][1]+vP[6][2], i4sv = i4v*i4v;
    double e_ang[10] = {1.0, i4u+i4v, i6u+i6v, i4su+i4sv, i4u*i4v, i4u*i6v+i6u*i4v, i6u*i6v, i4u*i4sv+i4su*i4v, i6u*i4sv+i4su*i6v, i4su*i4sv};
    double P = 0.0;
    for (int ei=0; ei<N_E_GROUPS; ++ei) {
        if (!E_HAS[ei]) continue;
        double pv = 0.0;
        for (int k=0;k<=MAX_KT;++k) pv += 0.5*(E_POLYS[ei][k].lo + E_POLYS[ei][k].hi) * sp[k];
        P += pv * e_ang[ei];
    }
    for (int g=0; g<N_STEIN_GROUPS; ++g) {
        const SteinGroup& G = STEIN_GROUPS[g];
        double pv = 0.0;
        for (int k=G.min_kt; k<=G.max_kt; ++k) pv += 0.5*(G.c[k].lo + G.c[k].hi) * sp[k];
        double s1 = 0.0, s2 = 0.0;
        for (int i=0;i<3;++i) for(int j=0;j<3;++j) {
            s1 += uP[G.p][i] * vP[G.q][j] * RP[G.d][i][j];
            if (G.is_pair) s2 += uP[G.q][i] * vP[G.p][j] * RP[G.d][i][j];
        }
        P += pv * (s1 + s2);
    }
    return P;
}

static double scalar_contact_radius(const double u[3], const double R[3][3]) {
    double rc = 1e300;
    for (int k = 0; k < 8; ++k) {
        double dt = OCT_N[k][0]*u[0] + OCT_N[k][1]*u[1] + OCT_N[k][2]*u[2];
        if (dt > 1e-12) {
            double h2 = 0.0;
            for (int j = 0; j < 3; ++j)
                h2 = std::max(h2, std::fabs(R[0][j]*OCT_N[k][0] + R[1][j]*OCT_N[k][1] + R[2][j]*OCT_N[k][2]));
            rc = std::min(rc, (1.0 + h2) / dt);
        }
        double Rn[3];
        for (int i = 0; i < 3; ++i)
            Rn[i] = R[i][0]*OCT_N[k][0] + R[i][1]*OCT_N[k][1] + R[i][2]*OCT_N[k][2];
        double dt2 = Rn[0]*u[0] + Rn[1]*u[1] + Rn[2]*u[2];
        if (dt2 > 1e-12) {
            double h1 = std::max(std::fabs(Rn[0]), std::max(std::fabs(Rn[1]), std::fabs(Rn[2])));
            rc = std::min(rc, (h1 + 1.0) / dt2);
        }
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
            double dt = std::fabs(wx*u[0] + wy*u[1] + wz*u[2]);
            if (dt > 1e-12) {
                double h1 = std::max(std::fabs(wx), std::max(std::fabs(wy), std::fabs(wz)));
                double v0 = R[0][0]*wx + R[1][0]*wy + R[2][0]*wz;
                double v1 = R[0][1]*wx + R[1][1]*wy + R[2][1]*wz;
                double v2 = R[0][2]*wx + R[1][2]*wy + R[2][2]*wz;
                double h2 = std::max(std::fabs(v0), std::max(std::fabs(v1), std::fabs(v2)));
                rc = std::min(rc, (h1 + h2) / dt);
            }
        }
    }
    return rc;
}

static bool run_tm_unit_mutation_guards() {
    start_tm();
    // Guard M1: wide-box inv_sqrt2 and inv_sqrt3 Lagrange remainder test!
    {
        TM3_2D x2 = TM3_2D::var(1.0, 0.45, 0);
        TM3_2D y2 = inv_sqrt2(x2);
        Iv rg2 = y2.range();
        // At delta = -1 => x = 0.55 => exact 1/sqrt(0.55) = 1.3483997249...
        // Without rem4, degree-3 Taylor at dx=-0.45 gives 1 + 0.225 + 0.0759375 + 0.0284765625 = 1.329414 < 1.3484!
        double exact_hi = 1.0 / std::sqrt(0.55);
        double exact_lo = 1.0 / std::sqrt(1.45);
        if (!(rg2.lo <= exact_lo && exact_hi <= rg2.hi)) {
            std::fprintf(stderr, "UNIT GUARD M1 FAIL (inv_sqrt2): [%.12f, %.12f] misses [%.12f, %.12f]\n", rg2.lo, rg2.hi, exact_lo, exact_hi);
            return false;
        }
        TM3_3D x3 = TM3_3D::var(1.0, 0.45, 0);
        TM3_3D y3 = inv_sqrt3(x3);
        Iv rg3 = y3.range();
        if (!(rg3.lo <= exact_lo && exact_hi <= rg3.hi)) {
            std::fprintf(stderr, "UNIT GUARD M1 FAIL (inv_sqrt3): [%.12f, %.12f]\n", rg3.lo, rg3.hi);
            return false;
        }
        TM3_3D iv3 = inv3(x3);
        Iv rgi = iv3.range();
        if (!(rgi.lo <= 1.0/1.45 && 1.0/0.55 <= rgi.hi)) {
            std::fprintf(stderr, "UNIT GUARD M1 FAIL (inv3)\n");
            return false;
        }
    }
    // Guard M2: wide-box high-order truncation test on mul2, mul3, mul5, sqr5, mul6!
    {
        // p(d) = 0.5*d^3 => p(d)^2 = 0.25*d^6 has ZERO degree<=3 polynomial terms, pure hi_ord = 0.25!
        TM3_5D p5; p5.c3[C5_IDX[0][0][0]] = 0.5;
        TM3_5D q5 = mul5(p5, p5);
        TM3_5D s5 = sqr5(p5);
        if (!(q5.range().hi >= 0.25 && s5.range().hi >= 0.25)) {
            std::fprintf(stderr, "UNIT GUARD M2 FAIL (mul5/sqr5 hi_ord dropped!)\n");
            return false;
        }
        TM3_6D p6; p6.c3[C6_IDX[0][0][0]] = 0.5;
        TM3_6D q6 = mul6(p6, p6);
        if (!(q6.upper_bound() >= 0.25)) {
            std::fprintf(stderr, "UNIT GUARD M2 FAIL (mul6 hi_ord dropped!)\n");
            return false;
        }
        TM3_2D p2; p2.c3[C2_IDX[0][0][0]] = 0.5;
        if (!(mul2(p2, p2).range().hi >= 0.25)) { std::fprintf(stderr, "UNIT GUARD M2 FAIL (mul2)\n"); return false; }
        TM3_3D p3; p3.c3[C3_IDX[0][0][0]] = 0.5;
        if (!(mul3(p3, p3).range().hi >= 0.25)) { std::fprintf(stderr, "UNIT GUARD M2 FAIL (mul3)\n"); return false; }
    }
    // Guard M5: TM3_6D::upper_bound() & lower_bound() must include ALL cubic & off-diagonal quadratic terms!
    {
        for (int c = 0; c < 56; ++c) {
            TM3_6D t; t.c3[c] = 1.0;
            if (!(t.upper_bound() >= 1.0 && t.lower_bound() <= -1.0)) {
                std::fprintf(stderr, "UNIT GUARD M5 FAIL (cubic term c=%d ignored!)\n", c);
                return false;
            }
        }
        for (int q = 0; q < 21; ++q) {
            if (Q6_I[q] == Q6_J[q]) continue;
            TM3_6D t; t.c2[q] = 1.0;
            if (!(t.upper_bound() >= 1.0 && t.lower_bound() <= -1.0)) {
                std::fprintf(stderr, "UNIT GUARD M5 FAIL (cross-quad term q=%d ignored!)\n", q);
                return false;
            }
        }
    }
    // Guard M3: wide radial box test of eval_102b_poly_collar (4th-order radial Taylor remainder must enclose!)
    {
        const double s3 = std::sqrt(3.0);
        TM3_5D uh[3]; uh[0].c0 = 1.0/s3; uh[1].c0 = 1.0/s3; uh[2].c0 = 1.0/s3;
        TM3_3D R[3][3];
        for (int i=0;i<3;++i) for(int j=0;j<3;++j) R[i][j] = TM3_3D::con(i==j ? 1.0 : 0.0);
        TM3_5D r_chart; r_chart.c0 = 2.00;
        // tau_mid = 0.0, tau_hw = 0.30 => r spans [1.40, 2.60] (dr = +-0.60, massive 4th-order radial remainder!)
        TM3_6D P = eval_102b_poly_collar(uh, R, r_chart, 0.0, 0.30);
        double lo_b = P.lower_bound(), hi_b = P.upper_bound();
        finish_tm();
        std::fesetround(FE_TONEAREST);
        double u_s[3] = {1.0/s3, 1.0/s3, 1.0/s3};
        double R_s[3][3] = {{1,0,0},{0,1,0},{0,0,1}};
        for (int k = 0; k <= 20; ++k) {
            double r_k = 2.00 * (1.0 - 0.30 + 0.60 * k / 20.0);
            double ps = eval_P_scalar_102b(u_s, R_s, r_k);
            if (!(lo_b <= ps && ps <= hi_b)) {
                std::fprintf(stderr, "UNIT GUARD M3 FAIL (wide radial remainder at r=%.5f): ps=%.12e not in [%.12e, %.12e]\n", r_k, ps, lo_b, hi_b);
                return false;
            }
        }
        start_tm();
    }
    finish_tm();
    return true;
}

static bool run_collar_soundness_audit(double audit_tau_lo, double audit_tau_hi) {
    if (!run_tm_unit_mutation_guards()) return false;

    std::fesetround(FE_TONEAREST);
    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    auto urand = [&]() { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; return (double)((rng * 2685821657736338717ULL) >> 11) * 0x1.0p-53; };
    const double s3 = std::sqrt(3.0), s2 = std::sqrt(2.0), s6 = std::sqrt(6.0);
    const double Q0[3][3] = {{1/s3, 1/s2, 1/s6}, {1/s3, -1/s2, 1/s6}, {1/s3, 0, -2/s6}};
    const double B0[3][3] = {{1/s2, 0, 1/s2}, {1/s2, 0, -1/s2}, {0, 1, 0}};
    double tau_span = std::max(0.0, audit_tau_hi - audit_tau_lo);
    double tau_box_w = std::min(0.004, tau_span);

    int checked_fv = 0, checked_ee = 0, pruned_fv_ok = 0, pruned_ee_ok = 0;
    for (int trial = 0; trial < 100; ++trial) {
        double p0 = (trial == 0) ? 0.995 : (0.05 + 0.90 * urand());
        double q0 = (trial == 0) ? 0.990 : (p0 * urand());
        double tp0 = (trial == 0) ? 0.13165 : (-0.55 + 1.10 * urand());
        double ua0 = (trial == 0) ? 0.0 : (-0.9 + 1.8 * urand());
        double ub0 = (trial == 0) ? 0.0 : (-0.9 + 1.8 * urand());
        double h = (trial < 20) ? 0.04 : 0.004; // Test BOTH wide (h=0.04) and tight (h=0.004) boxes!
        double t0 = audit_tau_lo + urand() * std::max(0.0, tau_span - tau_box_w);
        Box6 B = {{ua0-h, ub0-h, std::max(0.0,p0-h), std::max(0.0,q0-h), tp0-h, t0},
                  {ua0+h, ub0+h, std::min(1.0,p0+h), std::min(1.0,q0+h), tp0+h, std::min(audit_tau_hi, t0+tau_box_w)}};
        if (B.lo[3] > B.hi[2] || B.hi[5] < B.lo[5]) continue;
        start_tm();
        TM3_6D Ptm; bool pr = false;
        eval_chart_fv(B, Ptm, pr);
        double lo_b = Ptm.lower_bound(), hi_b = Ptm.upper_bound();
        finish_tm();
        std::fesetround(FE_TONEAREST);
        if (pr) {
            // Guard M6: verify pruned box is genuinely non-active or outside domain at corners + midpoint!
            for (int pt = 0; pt < 65; ++pt) {
                double c[6];
                for (int d=0;d<6;++d) c[d] = (pt == 64) ? 0.5*(B.lo[d]+B.hi[d]) : ((pt & (1 << d)) ? B.hi[d] : B.lo[d]);
                double ua=c[0], ub=c[1], p=c[2], q=c[3], tp=c[4];
                if (ua*ua + ub*ub > 2.0 + 1e-12 || q > p + 1e-12) continue;
                double su = std::sqrt(1+ua*ua+ub*ub), sv = std::sqrt(1+p*p+q*q);
                double u[3]; for(int i=0;i<3;++i) u[i]=(Q0[i][0]+ua*Q0[i][1]+ub*Q0[i][2])/su;
                double v1=1/sv, v2=p/sv, v3=q/sv, dv=1+v1;
                double AT[3][3]={{v1,v2,v3},{-v2,1-v2*v2/dv,-v2*v3/dv},{-v3,-v2*v3/dv,1-v3*v3/dv}};
                double cp=(1-tp*tp)/(1+tp*tp), sp=2*tp/(1+tp*tp);
                double M[3][3]; for(int j=0;j<3;++j){ M[0][j]=AT[0][j]; M[1][j]=cp*AT[1][j]+sp*AT[2][j]; M[2][j]=-sp*AT[1][j]+cp*AT[2][j]; }
                double R[3][3]={}; for(int i=0;i<3;++i) for(int j=0;j<3;++j) for(int k=0;k<3;++k) R[i][j]+=Q0[i][k]*M[k][j];
                double r_fv = (1/s3 + 1/sv) * su;
                double rc = scalar_contact_radius(u, R);
                if (!(rc < r_fv + 1e-9)) {
                    std::fprintf(stderr, "PRUNER GUARD M6 FAIL Chart_FV trial=%d pt=%d: rc=%.12f >= r_fv=%.12f!\n", trial, pt, rc, r_fv);
                    return false;
                }
            }
            pruned_fv_ok++;
            continue;
        }
        for (int pt = 0; pt < 65; ++pt) {
            double c[6];
            for (int d=0;d<6;++d) c[d] = (pt == 64) ? 0.5*(B.lo[d]+B.hi[d]) : ((pt & (1 << d)) ? B.hi[d] : B.lo[d]);
            double ua=c[0], ub=c[1], p=c[2], q=c[3], tp=c[4], tau=c[5];
            double su = std::sqrt(1+ua*ua+ub*ub), sv = std::sqrt(1+p*p+q*q);
            double u[3]; for(int i=0;i<3;++i) u[i]=(Q0[i][0]+ua*Q0[i][1]+ub*Q0[i][2])/su;
            double v1=1/sv, v2=p/sv, v3=q/sv, dv=1+v1;
            double AT[3][3]={{v1,v2,v3},{-v2,1-v2*v2/dv,-v2*v3/dv},{-v3,-v2*v3/dv,1-v3*v3/dv}};
            double cp=(1-tp*tp)/(1+tp*tp), sp=2*tp/(1+tp*tp);
            double M[3][3]; for(int j=0;j<3;++j){ M[0][j]=AT[0][j]; M[1][j]=cp*AT[1][j]+sp*AT[2][j]; M[2][j]=-sp*AT[1][j]+cp*AT[2][j]; }
            double R[3][3]={}; for(int i=0;i<3;++i) for(int j=0;j<3;++j) for(int k=0;k<3;++k) R[i][j]+=Q0[i][k]*M[k][j];
            double r = (1+tau)*(1/s3 + 1/sv)*su;
            double ps = eval_P_scalar_102b(u, R, r);
            if (!(lo_b <= ps && ps <= hi_b)) {
                std::fprintf(stderr, "SOUNDNESS FAIL Chart_FV trial=%d pt=%d: ps=%.12e not in [%.12e, %.12e]\n", trial, pt, ps, lo_b, hi_b);
                return false;
            }
        }
        checked_fv++;
    }
    for (int trial = 0; trial < 100; ++trial) {
        int csgn = (trial % 2 == 0) ? 1 : -1;
        double sp0 = (trial < 2) ? (1/s2 - 0.005) : (0.04 + 0.64 * urand());
        double sa0 = (trial < 2) ? (1/s2 - 0.008) : (sp0 * urand());
        double tt0 = (trial < 2) ? 0.005 : (0.04 + 0.92 * urand());
        double ua0 = -0.8 + 1.6 * urand(), ub0 = -0.8 + 1.6 * urand();
        double h = (trial < 20) ? 0.04 : 0.004;
        double t0 = audit_tau_lo + urand() * std::max(0.0, tau_span - tau_box_w);
        Box6 B = {{ua0-h, ub0-h, std::max(0.0,sa0-h), std::max(0.0,tt0-h), std::max(0.0,sp0-h), t0},
                  {ua0+h, ub0+h, std::min(1/s2,sa0+h), std::min(1.0,tt0+h), std::min(1/s2,sp0+h), std::min(audit_tau_hi, t0+tau_box_w)}};
        if (B.lo[2] > B.hi[4] || B.hi[5] < B.lo[5]) continue;
        start_tm();
        TM3_6D Ptm; bool pr = false;
        eval_chart_ee(B, csgn, Ptm, pr);
        double lo_b = Ptm.lower_bound(), hi_b = Ptm.upper_bound();
        finish_tm();
        std::fesetround(FE_TONEAREST);
        if (pr) {
            for (int pt = 0; pt < 65; ++pt) {
                double c[6];
                for (int d=0;d<6;++d) c[d] = (pt == 64) ? 0.5*(B.lo[d]+B.hi[d]) : ((pt & (1 << d)) ? B.hi[d] : B.lo[d]);
                double ua=c[0], ub=c[1], sav=c[2], ttv=c[3], spv=c[4];
                if (ua*ua + ub*ub > 2.0 + 1e-12 || sav > spv + 1e-12) continue;
                double ca=1/std::sqrt(1+sav*sav), sa=sav*ca, cp=1/std::sqrt(1+spv*spv), sp=spv*cp;
                double ct=csgn*(1-ttv*ttv)/(1+ttv*ttv), st=2*ttv/(1+ttv*ttv);
                double ZP[3][3]={{ct,-st*cp,st*sp},{st,ct*cp,-ct*sp},{0,sp,cp}};
                double M[3][3]; for(int j=0;j<3;++j){ M[0][j]=ZP[0][j]; M[1][j]=ca*ZP[1][j]-sa*ZP[2][j]; M[2][j]=sa*ZP[1][j]+ca*ZP[2][j]; }
                double T[3][3]={}, R[3][3]={};
                for(int i=0;i<3;++i) for(int j=0;j<3;++j) for(int k=0;k<3;++k) T[i][j]+=B0[i][k]*M[k][j];
                for(int i=0;i<3;++i) for(int j=0;j<3;++j) for(int k=0;k<3;++k) R[i][j]+=T[i][k]*B0[j][k];
                double su = std::sqrt(1+ua*ua+ub*ub);
                double u[3]; for(int i=0;i<3;++i){ double wi=ca*B0[i][2]-sa*B0[i][1], bi=sa*B0[i][2]+ca*B0[i][1]; u[i]=(ua*B0[i][0]+ub*bi+wi)/su; }
                double r_ee = (ca+cp)/s2 * su;
                double rc = scalar_contact_radius(u, R);
                if (!(rc < r_ee + 1e-9)) {
                    std::fprintf(stderr, "PRUNER GUARD M6 FAIL Chart_EE trial=%d pt=%d: rc=%.12f >= r_ee=%.12f!\n", trial, pt, rc, r_ee);
                    return false;
                }
            }
            pruned_ee_ok++;
            continue;
        }
        for (int pt = 0; pt < 65; ++pt) {
            double c[6];
            for (int d=0;d<6;++d) c[d] = (pt == 64) ? 0.5*(B.lo[d]+B.hi[d]) : ((pt & (1 << d)) ? B.hi[d] : B.lo[d]);
            double ua=c[0], ub=c[1], sav=c[2], ttv=c[3], spv=c[4], tau=c[5];
            double ca=1/std::sqrt(1+sav*sav), sa=sav*ca, cp=1/std::sqrt(1+spv*spv), sp=spv*cp;
            double ct=csgn*(1-ttv*ttv)/(1+ttv*ttv), st=2*ttv/(1+ttv*ttv);
            double ZP[3][3]={{ct,-st*cp,st*sp},{st,ct*cp,-ct*sp},{0,sp,cp}};
            double M[3][3]; for(int j=0;j<3;++j){ M[0][j]=ZP[0][j]; M[1][j]=ca*ZP[1][j]-sa*ZP[2][j]; M[2][j]=sa*ZP[1][j]+ca*ZP[2][j]; }
            double T[3][3]={}, R[3][3]={};
            for(int i=0;i<3;++i) for(int j=0;j<3;++j) for(int k=0;k<3;++k) T[i][j]+=B0[i][k]*M[k][j];
            for(int i=0;i<3;++i) for(int j=0;j<3;++j) for(int k=0;k<3;++k) R[i][j]+=T[i][k]*B0[j][k];
            double su = std::sqrt(1+ua*ua+ub*ub);
            double u[3]; for(int i=0;i<3;++i){ double wi=ca*B0[i][2]-sa*B0[i][1], bi=sa*B0[i][2]+ca*B0[i][1]; u[i]=(ua*B0[i][0]+ub*bi+wi)/su; }
            double r = (1+tau)*(ca+cp)/s2 * su;
            double ps = eval_P_scalar_102b(u, R, r);
            if (!(lo_b <= ps && ps <= hi_b)) {
                std::fprintf(stderr, "SOUNDNESS FAIL Chart_EE trial=%d csgn=%d pt=%d: ps=%.12e not in [%.12e, %.12e]\n", trial, csgn, pt, ps, lo_b, hi_b);
                return false;
            }
        }
        checked_ee++;
    }
    if (!(checked_fv > 15 && checked_ee > 15)) {
        std::fprintf(stderr, "COLLAR SOUNDNESS AUDIT FAIL: insufficient active boxes (FV=%d, EE=%d)\n", checked_fv, checked_ee);
        return false;
    }
    std::printf("COLLAR SOUNDNESS AUDIT PASS: TM guards (M1/M2/M3/M5/M6) + Chart_FV (%d active, %d pruned x 65 pts) + Chart_EE (%d active, %d pruned x 65 pts) verified!\n",
                checked_fv, pruned_fv_ok, checked_ee, pruned_ee_ok);
    std::fflush(stdout);
    start_tm();
    return true;
}

// Guard M8/M9: verify root grid endpoints & empirical coverage of 250 random chart points!
static bool verify_collar_root_grid(const std::vector<Box6>& roots, int mode, double r_u_hi, double inv_s3_hi, double inv_s2_hi, double tau_lo, double tau_hi) {
    if ((int)roots.size() != 1152) {
        std::fprintf(stderr, "ROOT GRID FAIL: expected 1152 roots, got %zu\n", roots.size());
        return false;
    }
    for (const Box6& b : roots) {
        for (int d = 0; d < 6; ++d) {
            if (!std::isfinite(b.lo[d]) || !std::isfinite(b.hi[d]) || b.lo[d] > b.hi[d]) return false;
        }
        if (b.lo[5] != tau_lo || b.hi[5] != tau_hi) return false;
    }
    // Check 250 deterministic points spanning the FULL theoretical domain (including boundaries!)
    uint64_t rng = 0x123456789abcdef0ULL;
    auto urand = [&]() { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; return (double)((rng * 2685821657736338717ULL) >> 11) * 0x1.0p-53; };
    const double s2 = std::sqrt(2.0), s3 = std::sqrt(3.0);
    for (int k = 0; k < 250; ++k) {
        double pt[6];
        if (k < 4) {
            // Exact boundary extremes of disk ua^2 + ub^2 = 2
            double ang = k * 1.5707963267948966;
            pt[0] = s2 * std::cos(ang);
            pt[1] = s2 * std::sin(ang);
        } else {
            double rad = std::sqrt(2.0 * urand());
            double ang = 6.283185307179586 * urand();
            pt[0] = rad * std::cos(ang);
            pt[1] = rad * std::sin(ang);
        }
        if (mode == 0) {
            pt[2] = (k == 0) ? 1.0 : ((k == 1) ? 0.0 : urand());
            pt[3] = (k == 0) ? 1.0 : ((k == 1) ? 0.0 : pt[2] * urand());
            pt[4] = (k == 0) ? (1.0 / s3) : ((k == 1) ? (-1.0 / s3) : ((-1.0 + 2.0 * urand()) / s3));
        } else {
            pt[4] = (k == 0) ? (1.0 / s2) : ((k == 1) ? 0.0 : (urand() / s2));
            pt[2] = (k == 0) ? (1.0 / s2) : ((k == 1) ? 0.0 : (pt[4] * urand()));
            pt[3] = (k == 0) ? 1.0 : ((k == 1) ? 0.0 : urand());
        }
        pt[5] = (k == 0) ? tau_lo : ((k == 1) ? tau_hi : (tau_lo + (tau_hi - tau_lo) * urand()));
        bool hit = false;
        for (const Box6& b : roots) {
            if (b.lo[0] <= pt[0] && pt[0] <= b.hi[0] &&
                b.lo[1] <= pt[1] && pt[1] <= b.hi[1] &&
                b.lo[2] <= pt[2] && pt[2] <= b.hi[2] &&
                b.lo[3] <= pt[3] && pt[3] <= b.hi[3] &&
                b.lo[4] <= pt[4] && pt[4] <= b.hi[4] &&
                b.lo[5] <= pt[5] && pt[5] <= b.hi[5]) { hit = true; break; }
        }
        if (!hit) {
            std::fprintf(stderr, "ROOT GRID COVERAGE GUARD M8/M9 FAIL (mode=%d pt #%d): uncovered point!\n", mode, k);
            return false;
        }
    }
    (void)r_u_hi; (void)inv_s3_hi; (void)inv_s2_hi;
    return true;
}

// ===========================================================================
// 8. Work-Stealing Branch-and-Bound Driver
// ===========================================================================
static int g_mode = 0; // 0 = FV, 1 = EE_pos, 2 = EE_neg
static int g_max_depth = 68;
static long long g_max_nodes = 0;
static long long g_uncert_cap = 8;
static int g_num_threads = 6;

static std::atomic<long long> g_nodes(0), g_neg(0), g_pruned(0), g_uncert(0);
static std::atomic<int> g_reached_depth(0);

struct WorkItem { Box6 B; int depth; };
static std::mutex g_mtx;
static std::condition_variable g_cv;
static std::vector<WorkItem> g_stack;
static int g_active = 0;
static bool g_done = false;
static std::atomic<int> g_idle(0);

static void certify_box(const Box6& B, int depth) {
    struct Frame { Box6 b; int d; };
    std::vector<Frame> stk;
    stk.reserve(128);
    stk.push_back({B, depth});

    while (!stk.empty()) {
        if (g_max_nodes > 0 && g_nodes.load(std::memory_order_relaxed) >= g_max_nodes) return;
        if (g_uncert_cap > 0 && g_uncert.load(std::memory_order_relaxed) >= g_uncert_cap) return;

        Frame cur = stk.back(); stk.pop_back();
        g_nodes.fetch_add(1, std::memory_order_relaxed);
        int prev_d = g_reached_depth.load(std::memory_order_relaxed);
        while (cur.d > prev_d && !g_reached_depth.compare_exchange_weak(prev_d, cur.d, std::memory_order_relaxed)) {}

        TM3_6D P; bool pr = false;
        if (g_mode == 0) eval_chart_fv(cur.b, P, pr);
        else eval_chart_ee(cur.b, (g_mode == 1) ? 1 : -1, P, pr);

        if (pr) { g_pruned.fetch_add(1, std::memory_order_relaxed); continue; }
        double ub = P.upper_bound();
        if (std::isfinite(ub) && ub < 0.0) { g_neg.fetch_add(1, std::memory_order_relaxed); continue; }
        double lb = P.lower_bound();
        if (!std::isfinite(ub) || !std::isfinite(lb) || lb > 0.0 || cur.d >= g_max_depth) {
            long long u_id = g_uncert.fetch_add(1) + 1;
            if (u_id <= 5) {
                std::printf("  [UNCERT #%lld mode=%d d=%d] lb=%.3e ub=%.3e mid=(%.4f,%.4f,%.4f,%.4f,%.4f,%.5f)\n",
                            u_id, g_mode, cur.d, lb, ub,
                            0.5*(cur.b.lo[0]+cur.b.hi[0]), 0.5*(cur.b.lo[1]+cur.b.hi[1]),
                            0.5*(cur.b.lo[2]+cur.b.hi[2]), 0.5*(cur.b.lo[3]+cur.b.hi[3]),
                            0.5*(cur.b.lo[4]+cur.b.hi[4]), 0.5*(cur.b.lo[5]+cur.b.hi[5]));
            }
            continue;
        }
        int best_dim = 0;
        if (cur.d % 4 == 3) {
            double best_w = -1.0;
            for (int k = 0; k < 5; ++k) {
                double w = cur.b.hi[k] - cur.b.lo[k];
                if (w > best_w) { best_w = w; best_dim = k; }
            }
        } else {
            double sc[6]; P.dim_scores(sc);
            double best_s = -1.0;
            for (int k = 0; k < 6; ++k) {
                if (cur.b.hi[k] <= cur.b.lo[k]) continue;
                if (sc[k] > best_s) { best_s = sc[k]; best_dim = k; }
            }
        }
        double m = 0.5 * (cur.b.lo[best_dim] + cur.b.hi[best_dim]);
        Box6 L = cur.b, R = cur.b; L.hi[best_dim] = m; R.lo[best_dim] = m;

        if (g_idle.load(std::memory_order_relaxed) > 0 && cur.d <= 28) {
            std::lock_guard<std::mutex> lk(g_mtx);
            g_stack.push_back({R, cur.d + 1});
            g_cv.notify_one();
            stk.push_back({L, cur.d + 1});
        } else {
            stk.push_back({R, cur.d + 1});
            stk.push_back({L, cur.d + 1});
        }
    }
}

int main(int argc, char** argv) {
    std::string bin_sha = compute_self_sha256(argv[0]);
    start_tm();
    init_tables();
    init_algebraic_constants();

    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <FV|EE_pos|EE_neg> [--tau-lo 0.0] [--tau-hi 0.010001] [--threads 6] [--depth 68] [--bench N] [--max-nodes M]\n", argv[0]);
        return 2;
    }
    const char* mode_s = argv[1];
    if (std::strcmp(mode_s, "FV") == 0) g_mode = 0;
    else if (std::strcmp(mode_s, "EE_pos") == 0) g_mode = 1;
    else if (std::strcmp(mode_s, "EE_neg") == 0) g_mode = 2;
    else { std::fprintf(stderr, "Unknown mode: %s\n", mode_s); return 2; }

    auto parse_double_rnd = [](const char* s, int rmode, double& out) -> bool {
        if (!s || !*s) return false;
        if (std::fesetround(rmode) || std::fegetround() != rmode) return false;
        char* end = nullptr;
        out = std::strtod(s, &end);
        bool ok = (end != s && *end == '\0' && std::isfinite(out));
        start_tm();
        return ok;
    };
    auto parse_ll = [](const char* s, long long& out) -> bool {
        if (!s || !*s) return false;
        char* end = nullptr;
        out = std::strtoll(s, &end, 10);
        return (end != s && *end == '\0');
    };

    double tau_lo = 0.0;
    double tau_hi = div_up(10001.0, 1000000.0);
    int bench_n = 0;
    for (int i = 2; i < argc; ++i) {
        long long iv_tmp = 0;
        if (std::strcmp(argv[i], "--tau-lo") == 0 && i+1 < argc) {
            if (!parse_double_rnd(argv[++i], FE_DOWNWARD, tau_lo)) { std::fprintf(stderr, "Invalid --tau-lo\n"); return 2; }
        } else if (std::strcmp(argv[i], "--tau-hi") == 0 && i+1 < argc) {
            if (!parse_double_rnd(argv[++i], FE_UPWARD, tau_hi)) { std::fprintf(stderr, "Invalid --tau-hi\n"); return 2; }
        } else if (std::strcmp(argv[i], "--threads") == 0 && i+1 < argc) {
            if (!parse_ll(argv[++i], iv_tmp) || iv_tmp < 1 || iv_tmp > 256) { std::fprintf(stderr, "Invalid --threads (must be 1..256)\n"); return 2; }
            g_num_threads = (int)iv_tmp;
        } else if (std::strcmp(argv[i], "--depth") == 0 && i+1 < argc) {
            if (!parse_ll(argv[++i], iv_tmp) || iv_tmp < 0 || iv_tmp > 200) { std::fprintf(stderr, "Invalid --depth\n"); return 2; }
            g_max_depth = (int)iv_tmp;
        } else if (std::strcmp(argv[i], "--bench") == 0 && i+1 < argc) {
            if (!parse_ll(argv[++i], iv_tmp) || iv_tmp < 0 || iv_tmp > 1000000) { std::fprintf(stderr, "Invalid --bench\n"); return 2; }
            bench_n = (int)iv_tmp;
        } else if (std::strcmp(argv[i], "--max-nodes") == 0 && i+1 < argc) {
            if (!parse_ll(argv[++i], iv_tmp) || iv_tmp < 0) { std::fprintf(stderr, "Invalid --max-nodes\n"); return 2; }
            g_max_nodes = iv_tmp;
        } else {
            std::fprintf(stderr, "Unknown or incomplete CLI option: %s\n", argv[i]);
            return 2;
        }
    }
    if (g_num_threads < 1 || !std::isfinite(tau_lo) || !std::isfinite(tau_hi) ||
        tau_lo < 0.0 || tau_hi < tau_lo || g_max_depth < 0) {
        std::fprintf(stderr, "Invalid certification parameters\n");
        return 2;
    }
    finish_tm();
    if (!run_collar_soundness_audit(tau_lo, tau_hi)) return 2;

    double r_u_hi = sqrt_up(2.0);
    double inv_s3_hi = INV_S3.hi;
    double inv_s2_hi = INV_S2.hi;

    std::vector<Box6> roots;
    if (g_mode == 0) {
        const int NU = 6, NP = 3, NT = 4;
        double ug[NU+1], pg[NP+1], tg[NT+1];
        for (int i=0;i<=NU;++i) ug[i] = (i==0)?(-r_u_hi):((i==NU)?r_u_hi:(-r_u_hi + (2.0*r_u_hi)*i/NU));
        for (int i=0;i<=NP;++i) pg[i] = (i==0)?0.0:((i==NP)?1.0:(1.0*i/NP));
        for (int i=0;i<=NT;++i) tg[i] = (i==0)?(-inv_s3_hi):((i==NT)?inv_s3_hi:(-inv_s3_hi + (2.0*inv_s3_hi)*i/NT));
        if (!(ug[0] == -r_u_hi && ug[NU] == r_u_hi && pg[0] == 0.0 && pg[NP] == 1.0 && tg[0] == -inv_s3_hi && tg[NT] == inv_s3_hi))
            fail_tm("FV root grid endpoint invariant");
        for(int ia=0;ia<NU;++ia) for(int ib=0;ib<NU;++ib) {
            double uam = (ug[ia]>0)?ug[ia]:((ug[ia+1]<0)?-ug[ia+1]:0.0);
            double ubm = (ug[ib]>0)?ug[ib]:((ug[ib+1]<0)?-ug[ib+1]:0.0);
            if (add_dn(mul_dn(uam,uam), mul_dn(ubm,ubm)) > 2.0) continue;
            for(int ip=0;ip<NP;++ip) for(int iq=0;iq<NP;++iq) {
                if (pg[iq] > pg[ip+1]) continue;
                for(int it=0;it<NT;++it)
                    roots.push_back({{ug[ia],ug[ib],pg[ip],pg[iq],tg[it],tau_lo},{ug[ia+1],ug[ib+1],pg[ip+1],pg[iq+1],tg[it+1],tau_hi}});
            }
        }
    } else {
        const int NU = 6, NS = 3, NT = 4;
        double ug[NU+1], sg[NS+1], tg[NT+1];
        for (int i=0;i<=NU;++i) ug[i] = (i==0)?(-r_u_hi):((i==NU)?r_u_hi:(-r_u_hi + (2.0*r_u_hi)*i/NU));
        for (int i=0;i<=NS;++i) sg[i] = (i==0)?0.0:((i==NS)?inv_s2_hi:(inv_s2_hi*i/NS));
        for (int i=0;i<=NT;++i) tg[i] = (i==0)?0.0:((i==NT)?1.0:(1.0*i/NT));
        if (!(ug[0] == -r_u_hi && ug[NU] == r_u_hi && sg[0] == 0.0 && sg[NS] == inv_s2_hi && tg[0] == 0.0 && tg[NT] == 1.0))
            fail_tm("EE root grid endpoint invariant");
        for(int ia=0;ia<NU;++ia) for(int ib=0;ib<NU;++ib) {
            double uam = (ug[ia]>0)?ug[ia]:((ug[ia+1]<0)?-ug[ia+1]:0.0);
            double ubm = (ug[ib]>0)?ug[ib]:((ug[ib+1]<0)?-ug[ib+1]:0.0);
            if (add_dn(mul_dn(uam,uam), mul_dn(ubm,ubm)) > 2.0) continue;
            for(int isa=0;isa<NS;++isa) for(int isp=0;isp<NS;++isp) {
                if (sg[isa] > sg[isp+1]) continue;
                for(int it=0;it<NT;++it)
                    roots.push_back({{ug[ia],ug[ib],sg[isa],tg[it],sg[isp],tau_lo},{ug[ia+1],ug[ib+1],sg[isa+1],tg[it+1],sg[isp+1],tau_hi}});
            }
        }
    }
    if (!verify_collar_root_grid(roots, g_mode, r_u_hi, inv_s3_hi, inv_s2_hi, tau_lo, tau_hi)) return 2;

    int total_roots = (int)roots.size();
    std::vector<Box6> run_roots;
    if (bench_n > 0 && bench_n < total_roots) {
        for (int i = 0; i < bench_n; ++i) run_roots.push_back(roots[(int)((long long)i * total_roots / bench_n)]);
    } else {
        run_roots = roots;
    }

    auto t0 = std::chrono::steady_clock::now();
    g_stack.clear();
    for (int k = (int)run_roots.size() - 1; k >= 0; --k) g_stack.push_back({run_roots[k], 0});
    g_active = 0; g_done = false; g_idle.store(0);
    std::vector<std::thread> pool;
    for (int t = 0; t < g_num_threads; ++t) {
        pool.emplace_back([&]() {
            start_tm();
            while (true) {
                WorkItem it;
                {
                    std::unique_lock<std::mutex> lk(g_mtx);
                    while (g_stack.empty() && !g_done) {
                        if (g_active == 0) { g_done = true; g_cv.notify_all(); break; }
                        g_idle.fetch_add(1); g_cv.wait(lk); g_idle.fetch_sub(1);
                    }
                    if (g_done && g_stack.empty()) break;
                    it = g_stack.back(); g_stack.pop_back(); g_active++;
                }
                certify_box(it.B, it.depth);
                {
                    std::lock_guard<std::mutex> lk(g_mtx);
                    g_active--;
                    if (g_active == 0 && g_stack.empty()) { g_done = true; g_cv.notify_all(); }
                }
            }
            finish_tm();
        });
    }
    for (auto& th : pool) th.join();
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    long long sel = (long long)run_roots.size();
    long long n_tot = g_nodes.load(), n_neg = g_neg.load(), n_pr = g_pruned.load(), n_unc = g_uncert.load();
    double est = dt * ((double)total_roots / std::max(1LL, sel));
    bool capped = (g_max_nodes > 0 && n_tot >= g_max_nodes);
    bool partial = (sel != (long long)total_roots);
    bool queue_clean = (g_num_threads >= 1 && total_roots == 1152 && sel > 0 && g_done && g_active == 0 && g_stack.empty());
    __int128 lhs_tree = (__int128)n_tot;
    __int128 rhs_tree = (__int128)2 * ((__int128)n_neg + (__int128)n_pr) - (__int128)sel;
    bool tree_ok = (n_tot >= sel && lhs_tree == rhs_tree);
    bool strict_pass = (!capped && !partial && g_max_nodes == 0 && queue_clean && n_unc == 0 && tree_ok);
    const char* st = capped ? "CAPPED" : ((n_unc == 0 && queue_clean && tree_ok) ? (partial ? "PARTIAL" : "PASS") : "FAIL");
    finish_tm();
    // MINOR 10: switch to FE_TONEAREST purely for human-readable decimal formatting (exact hex unaffected)
    std::fesetround(FE_TONEAREST);
    std::printf("COLLAR_%s tau=[%.6f, %.6f] hex=[%a, %a] (%lld/%d roots, %d threads): wall=%.3fs (est_full=%.2fs) | nodes=%lld (%.0f/s) maxD=%d | neg=%lld pruned=%lld uncert=%lld tree_ok=%d | hdr=%s src=%s -> %s\n",
                mode_s, tau_lo, tau_hi, tau_lo, tau_hi, sel, total_roots, g_num_threads, dt, est,
                n_tot, n_tot/std::max(1e-6, dt), g_reached_depth.load(),
                n_neg, n_pr, n_unc, (int)tree_ok, CERT_HDR_SHA256, CERT_SRC_SHA256, st);
    std::printf("PROVENANCE: header=%s hdr_sha256=%s src_sha256=%s bin_sha256=%s\n",
                CERT_HEADER, CERT_HDR_SHA256, CERT_SRC_SHA256, bin_sha.c_str());
    if (strict_pass) return 0;
    return (capped || partial) ? 3 : 1;
}
