# Certified Upper Bound for Congruent Packings of Regular Octahedra in $\mathbb{R}^3$ (Tao Constant `102b`, `v1.0.0`)

- **Author:** Anders Houlberg (`ORCID: 0009-0001-5943-3957`, `anders@ainders.dk`, Ainders Math Lab, Copenhagen)
- **Release:** `v1.0.0` (18 December 2026)
- **Zenodo Version DOI:** https://doi.org/10.5281/zenodo.25371349 (Concept DOI: https://doi.org/10.5281/zenodo.25371348)
- **GitHub Repository:** https://github.com/joangorting/ainders-octahedron-packing-102b
- **Verification Archive:** `tao_102b_v1_0_0_verification.zip`
- **Licensing:** Code, certificates, and Lean 4.34.1 formalizations under MIT (`LICENSE`, preserving Chucheng Xiang's MIT License on adapted `proof_s28_s5` code from `xccElephant/dodecahedron-packing-bounds` `@8ee13e8`); manuscript text and tables under CC BY 4.0.

**Certified Theorem:** Every congruent packing of regular octahedra $K_{\mathrm{oct}} = \{x \in \mathbb{R}^3 : |x_1| + |x_2| + |x_3| \le 1\}$ in $\mathbb{R}^3$ (allowing arbitrary translations and independent rotations in $\mathrm{SO}(3)$) has upper packing density
$$\delta_{\max}(K_{\mathrm{oct}}) < 0.979959080 \qquad (\text{exact raw bound } < 0.967570057108,\; s = 11/8,\; \varepsilon = 17/4000).$$

This improves Chucheng Xiang's standing certified bound `0.995449115*` ([`aiXiv:2612.03868`](https://github.com/xccElephant/platonic-packing-bounds), Constant `102b` in the Optimization Problems registry, where `*` denotes a minimal level of available verification) by **`0.015490035`** (`1.549` percentage points)—and improves upon `d3lefts` (GitHub)'s concurrent open PR [`teorth/optimizationproblems#1052`](https://github.com/teorth/optimizationproblems/pull/1052) (`0.990242542*`, 17 Dec 2026, retaining Xiang's witness at `eps = 1/4000`) by **`0.010283462`** (`1.028` percentage points)—closing **`> 32.2%`** of the gap between Xiang's bound and Minkowski's 1904 optimal lattice packing density `18/19 = 0.947368421...`. For fixed-orientation translative packings of regular octahedra, Dostert, Guzmán, de Oliveira Filho, and Vallentin (2017) proved the sharper upper bound `0.972912750`; the present result applies to arbitrary congruent packings with free rotations.

**Release Provenance (`RC3 -> v1.0.0`):** Relative to frozen audited RC3 (`tao_102b_rc3_verification.zip`, SHA-256 `e1c1a47612f1c32f2a68247fa09c474dd49fa02d9161cd6133afe67939753f0b`), `v1.0.0` updates only release identifiers, archive filename, Zenodo DOI, and GitHub URL in `paper/main.tex` and `README.md`, deterministically rebuilds `paper/main.pdf`, and regenerates `SHA256SUMS.txt`. All 35 remaining core files (`LICENSE`, `cert_102b_record.json`, `cert_102b_record.h`, `certify_102b_tm3.cpp`, `gen_recentered_102b.py`, `verify_exact_102b_record.py`, `verify_shards_102b.py`, `paper/references.bib`, all 12 `lean_bundle/` files, and all 15 `logs_rc1/` files) are 100% SHA-256 byte-identical to RC3.

## Attribution & Original Contributions

The zero-FMA `FE_UPWARD` 6D third-order Taylor-model C++ certifier (`certify_102b_tm3.cpp`) and both standalone Python verifier architectures (`verify_exact_102b_record.py`, `verify_shards_102b.py`) are adapted from Chucheng Xiang's MIT-licensed software release:

- **Upstream source:** Chucheng Xiang, `dodecahedron-packing-bounds`, `proof_s28_s5`, `v1.0.0`, commit `8ee13e80c7379ed272e8237c00f8a4f1a500e9bd` (`https://github.com/xccElephant/dodecahedron-packing-bounds/tree/8ee13e80c7379ed272e8237c00f8a4f1a500e9bd/proof_s28_s5`).
- Xiang's MIT copyright notice (`Copyright (c) 2026 Chucheng Xiang`) is preserved verbatim in `LICENSE` and in the adapted source headers.

**Our original contributions in this package:**
1. Exact-$\mathbb{Q}$ multi-spin $O_h$ Legendre harmonic kernel family (`S0`–`S3`, 59 basis functions including the degree-8 octahedral invariant $I_8$ and degree-7 spin-1 covariants, folding 486 symmetric pairs into 42 canonical invariants) and sealed record witness `cert_102b_record.json` (`59/59` strictly positive exact rational `LDL^T` pivots).
2. Exact-$\mathbb{Q}$ dyadic near-midpoint radial re-centering across 11 contiguous finite slabs (`10,626` outward-rounded intervals) plus exact reciprocal tail `tau = 1/r` covering `[5.50, +inf)`.
3. Exact `2,304x` fundamental domain reduction (`(O_h x O_h)^+` + pair-exchange symmetry `I_4(u) <= I_4(v)`), implicit-function analytic-center `TM1` overlap witness, and two-sided `FE_UPWARD` linear-combination contact-boundary pruner, hardened with full `tm_guard` runtime checks and SHA-256 log provenance binding.
4. Standalone pure-`Init` Lean 4.34.1 verification kernel (`lean_bundle/`, zero Mathlib, zero `sorry`, zero `native_decide`, replayed with `leanchecker -v --fresh Tao102b`, 30 audited theorems) certifying all `59/59` Bareiss `LDL^T` pivots, harmonicity and Bombieri reproducing identities, exact factor-2 Gaussian rescaling identity, rational volume factor `4/3`, rational comparison for $\pi^{3/2}$, analytic inner-overlap junction, and strict numerical inequality chain (with honest $\mathbb{Q} \to \mathbb{R}$ scope documented in `paper/main.tex` Remark 4).

## Archive Contents (`tao_102b_v1_0_0_verification.zip`: 39 files; 38 entries in `SHA256SUMS.txt`)

- `cert_102b_record.json` — Exact-$\mathbb{Q}$ sealed 4-block PSD witness (`DEN = 10^28`, `sa = 11/8`, `eps = 17/4000`).
- `cert_102b_record.h` — Exact-$\mathbb{Q}$ outward-rounded raw + 11-slab near-midpoint re-centered C++ header.
- `gen_recentered_102b.py` — Standalone zero-dependency, zero-`assert` exact-$\mathbb{Q}$ header generator (rejects `-O`/`-OO`); regenerates `cert_102b_record.h` byte-for-byte.
- `certify_102b_tm3.cpp` — Zero-FMA `FE_UPWARD` 6D `TM3` certifier (`FMA_CNT = 0`, `tm_guard` hardened).
- `verify_exact_102b_record.py` — Standalone zero-dependency, zero-`assert` exact-$\mathbb{Q}$ verifier (rejects `-O`/`-OO`).
- `verify_shards_102b.py` — Standalone zero-dependency, zero-`assert` IEEE-754 hex slab-chain & SHA-256 provenance verifier (rejects `-O`/`-OO`).
- `logs_rc1/` — Unchanged RC1 production certification logs (`slab_0.log` .. `slab_11.log`), `RUN_PROVENANCE.json`, `EXACT_VERIFY.log`, and `SLAB_SUMMARY.log`.
- `lean_bundle/` — Pure-`Init` Lean 4.34.1 kernel (`Tao102b`), `check_axioms.lean` (30 theorems), and `lean_link_102b.py`.
- `paper/` — Tectonic 0.17.0 manuscript (`main.tex`, `references.bib`, reproducible 0-warning `main.pdf`).
- `LICENSE` & `SHA256SUMS.txt` (38 entries covering every file except `SHA256SUMS.txt` itself).

## Clean-Unpack Verification Commands

Use Python 3.12 or newer for the header generator. Run the commands from the root of the unpacked archive. The Lean theorem on packing density assumes the analytic and interval bound. Steps 1–4 check the archived inputs and logs. To repeat the interval calculation, use the commands following step 5.

```bash
# 1. Verify cryptographic checksums (38/38 OK for 39-file archive)
shasum -a 256 -c SHA256SUMS.txt

# 2. Verify all 5/5 exact-Q certificate & header gates (stdlib only, rejects -O/-OO)
python3 -I verify_exact_102b_record.py cert_102b_record.json cert_102b_record.h

# 2b. Optional: regenerate cert_102b_record.h from scratch and verify byte-identity
python3 -I gen_recentered_102b.py cert_102b_record.json /tmp/cert_102b_regen.h \
  --slabs 1.159:1.35,1.35:1.55,1.55:1.75,1.75:1.95,1.95:2.15,2.15:2.40,2.40:2.70,2.70:3.05,3.05:3.50,3.50:4.20,4.20:5.50
cmp cert_102b_record.h /tmp/cert_102b_regen.h && rm -f /tmp/cert_102b_regen.h

# 3. Verify all 12/12 zero-ULP-gap slabs, binary-tree conservation, and SHA-256 provenance
#    (Note: verify_shards_102b.py verifies live JSON/header/C++ hashes and slab logs;
#     the recorded binary hash and FMA count in RUN_PROVENANCE.json are self-reported —
#     re-verify by compiling and running the fail-closed FMA gate in step 5 below.)
python3 -I verify_shards_102b.py cert_102b_record.json logs_rc1 cert_102b_record.h certify_102b_tm3.cpp

# 4. Verify Lean 4.34.1 JSON link, clean build, fresh kernel replay, and axioms (30/30)
python3 -I lean_bundle/lean_link_102b.py cert_102b_record.json lean_bundle/Tao102b/Cert102b.lean
(cd lean_bundle && lake --wfail build && lake env leanchecker -v --fresh Tao102b && lake env lean check_axioms.lean)

# 5. Recompile certifier & run fail-closed FMA_CNT = 0 audit
#    (Note: the recorded arm64 binary hash bbe3304d... in RUN_PROVENANCE.json is toolchain-
#     and output-path-specific to Apple clang 21.0.0 with an absolute -o .../certify_102b_record
#     path; referees on any platform should compile fresh and verify FMA == 0 below.)
set -euo pipefail
HDR_SHA=$(shasum -a 256 cert_102b_record.h | awk '{print $1}')
SRC_SHA=$(shasum -a 256 certify_102b_tm3.cpp | awk '{print $1}')
clang++ -O2 -std=c++17 -frounding-math -ffp-contract=off -pthread \
  -DCERT_HEADER=\"cert_102b_record.h\" \
  -DCERT_HDR_SHA256=\"$HDR_SHA\" -DCERT_SRC_SHA256=\"$SRC_SHA\" \
  certify_102b_tm3.cpp -o certify_102b_record
objdump -d certify_102b_record > dis.txt
INS=$(grep -Ec '^[[:space:]]*[0-9a-f]+:' dis.txt || true)
MUL=$(grep -Eic '\b(fmul|v?mul[sp]d)\b' dis.txt || true)
FMA=$(grep -Eic '\b(v?f(n?m(add|sub)|mla|mls)[a-z0-9.]*)\b' dis.txt || true)
if [ "$INS" -gt 5000 ] && [ "$MUL" -gt 0 ] && [ "$FMA" -eq 0 ]; then
  echo "FMA_CNT=0 OK ($INS insns, $MUL FP multiplies)"
else
  echo "FMA AUDIT FAILED (INS=$INS, MUL=$MUL, FMA=$FMA)"; exit 1
fi
rm -f dis.txt
```


## Independent interval replay

After step 5, run these Bash commands in the same directory. The thread count can be reduced. These commands produce fresh logs separately from the archived Apple logs.

```bash
set -euo pipefail
mkdir -p local_replay
r=(1.159 1.35 1.55 1.75 1.95 2.15 2.40 2.70 3.05 3.50 4.20 5.50)
for i in {0..10}; do
  ./certify_102b_record "${r[i]}" "${r[i+1]}" --threads 8 >"local_replay/slab_${i}.log"
done
./certify_102b_record --tail 5.50 --threads 8 >local_replay/slab_11.log
```

Record your compiler, flags, binary hash, FMA audit and thread count separately. Check the resulting PASS status, all 640 roots per slab, hex endpoints, tree counters and provenance against the archived logs. Timing, thread counts and the resulting binary hash may differ.
