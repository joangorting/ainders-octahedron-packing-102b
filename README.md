# Tao Constant 102b (`v2.0.0`) — Congruent Packing Bound for Regular Octahedra

- **Author:** Anders Houlberg (`ORCID: 0009-0001-5943-3957`, `anders@ainders.dk`, Ainders Math Lab, Copenhagen)
- **Release:** `v2.0.0` (20 December 2026)
- **Zenodo Version DOI:** https://doi.org/10.5281/zenodo.25448100 (Concept DOI: https://doi.org/10.5281/zenodo.25371348)
- **GitHub Repository:** https://github.com/joangorting/ainders-octahedron-packing-102b (tag `v2.0.0`)
- **Verification Archive:** `tao_102b_v2_0_0_verification.zip`

**Main Theorem:** For the regular octahedron $O = \{y \in \mathbb{R}^3 : |y_1| + |y_2| + |y_3| \le 1\}$ (unit circumradius, inradius $1/\sqrt{3}$, volume $V(O) = 4/3$), the maximum congruent ($SE(3)$) packing density in $\mathbb{R}^3$ satisfies:
$$\delta_T(O) \le \delta_{\mathrm{pack}}(O) \le 0.972854901$$
(exact rational upper bound `0.972854900519201...`, zero inflation $\Delta = 0$), strictly improving upon the Dostert–Guzmán–Oliveira Filho–Vallentin (2017) translative bound `0.972912750` and our earlier `v1.0.0` congruent bound `0.979959080` (DOI `10.5281/zenodo.25371349`).

This release (`v2.0.0`) is **100% self-contained** (source-only with no prebuilt binaries or build caches, zero hardcoded paths, zero external repo imports, and 100% of shipped files manifested in `SHA256SUMS.txt`).

**Release Provenance (`RC3 -> v2.0.0`):** Relative to the frozen audited `RC3` verification archive (`tao_102b_v2_rc3_verification.zip`, SHA-256 `097c8860dadd41387c4b0d4fb111466bf18ff2df0fb90291375ce3c213493c38`), `v2.0.0` updates only release metadata (version labels, GitHub URL/tag, Zenodo DOI, and platform-scope clarification) in `README.md` and `paper/tao_102b_v2_octahedra.tex`, rebuilds `paper/tao_102b_v2_octahedra.pdf`, and regenerates `SHA256SUMS.txt`. All 51 remaining manifested files — including all Lean 4 sources (`lean/`), all 22 proof/audit logs (`logs/`), both C++ certifiers, both headers, both JSON witnesses, `Makefile`, `LICENSE`, and all verification/test scripts — are 100% SHA-256 byte-identical to audited `RC3`.

## Contents

- **Witnesses & Headers:**
  - `cert_102b_f4_record_d0.json` — Exact-$\mathbb{Q}$ 8-block, 119-pivot ($E_3 + F_4$, spin $\ell \le 4$) PSD witness & 42-group canonical polynomial
  - `oh_f4_fold_exact.json` — Exact-$\mathbb{Q}$ $46 \to 42$ $F_4 \to E_3$ folding table
  - `cert_102b_f4_record_d0.h`, `cert_102b_f4_record_bulk_eps01.h` — Outward-rounded, slab-midpoint recentered C++ headers (reproducible byte-identically via `gen_recentered_102b.py`)
- **Symbolic, Exact-$\mathbb{Q}$, Quadrature, Coverage & Mutation Verifiers:**
  - `verify_exact_102b_f4.py` — Zero-dependency (Python stdlib only) 7-gate exact-$\mathbb{Q}$ verifier with strict full-file canonical header grammar, Machin $\pi^3$ lower bound, exact `SQRT2_M1_IV`/`T_OH_HI` checks, and explicit $(p,q)$ symmetry assertions
  - `prove_oh_f4_fold_symbolic.py` — 100% zero-sampling symbolic polynomial proof in $\mathbb{Z}[u_1,u_2,u_3,t_1,t_2,t_3]$ of all 46 $F_4 \to E_3$ fold identities and all 10 $E_3$ reductions
  - `verify_2chart_collar_coverage.py` — Zero-dependency constructive 2-chart collar coverage, degenerate tie-case, and zero-overlap-leakage audit
  - `verify_quadrature_crosscheck.py` — Independent $22^3$-node Gauss–Hermite quadrature cross-check of the matrix-coefficient Gram form ($< 10^{-11}$ bound relative error, $< 10^{-9}$ scaled pose error across 10 poses) + Machin $\pi^3$ derivation
  - `audit_fma.py` — Disassembly zero-FMA auditor (`x86_64`, `AArch64`/SVE, `POWER`, `s390x`, `RISC-V` scalar/vector, and libm `fma` calls; zero `fmax`/`fmaxnm` false positives; 40 synthetic unit tests)
  - `test_soundness_collar.cpp`, `test_soundness_bulk.cpp` — External `#include`-harnesses compiling directly against the unmodified `certify_102b_collar.cpp` and `certify_102b_bulk.cpp` sources, verifying all 27 collar and 29 bulk TM/radial/TM1/pruner/domain paths (including straddling-surface overlap/facet guards and S-lemma exercise with `slem_verified >= 50`)
  - `test_negative_controls.py` — 49 adversarial negative controls & compiled C++ mutation guards (header/log/CLI/FMA bypasses, 5 startup-audit mutations, all 9 collar sibling mutations, and all 16 bulk sibling mutations — for the listed mutations)
  - `verify_full_cert_logs_102b.py` — Hardened proof-log, hex-overlap, binary-tree identity, and runtime `bin_sha256` provenance auditor
  - `verify_all.py` — Master verification orchestrator (compiles temporary binaries automatically if absent, leaving the source tree clean)
- **Hardened Hardware `FE_UPWARD` C++17 Certifiers & Build:**
  - `certify_102b_collar.cpp`, `certify_102b_bulk.cpp` — Zero-FMA hardware-directed `FE_UPWARD` TM3 certifiers with runtime IEEE-754 rounding self-tests, built-in startup audits, strict CLI parsing, in-binary `__int128` tree accounting, and runtime self-hashed `bin_sha256` provenance
  - `Makefile`, `run_full_cert_102b_v2.sh` — Portable build & full 15-run certification runner
- **Certification Proof Logs (`logs/`):**
  - All 15 hardened certification logs (`collar_FV.log`, `collar_EE_pos.log`, `collar_EE_neg.log`, `slab_0.log`–`slab_11.log`), totaling `6,364,839,288` branch-and-bound nodes (`uncert=0`, `tree_ok=1` everywhere), plus `FMA_*.log`, `EXACT_VERIFY.log`, `COLLAR_COVERAGE_AUDIT.log`, and `FULL_LOG_AUDIT.log`.
- **Formal Verification & Manuscript:**
  - `lean/` — Pure Lean 4 (`v4.33.1`, zero Mathlib, zero `sorry`, standard axioms only, verified by `leanchecker`) formalizing Bareiss soundness, positive definiteness of all 8 integer PSD blocks (119/119 pivots), the exact rational bound formula from the shipped Gram constants and $v_0$, the exact rational Machin partial-sum and ceiling/Dostert/v1.0.0 inequalities ($\le 0.972854901 < 0.972912750 < 0.979959080$), the `SQRT2_M1_IV` rational enclosure, and the rational collar-to-bulk seam inequality $3(1.165)^2 < 4(1.01)^2$. (Analytic convergence of Machin's series for $\pi$, the positive-type theorem, Gaussian contraction/folding, and interval $P < 0$ certification are verified by the complementary paper, symbolic, quadrature, and C++ layers.)
  - `paper/tao_102b_v2_octahedra.tex` & `paper/tao_102b_v2_octahedra.pdf` — Complete referee-grade manuscript including full proofs of the 2-chart zero-inflation collar coverage theorem and bulk geometric reductions.

## Execution Provenance & Platform Scope

- **Actual execution environment:** All 15 shipped certification logs in `logs/` were produced on **Apple Silicon (`arm64`, macOS, Apple Clang)** across two Mac Studios:
  - Primary host (`logs/FMA_COLLAR.log`, `logs/FMA_BULK.log`): `collar_FV`, `collar_EE_pos`, `collar_EE_neg`, `slab_0`–`slab_3`, `slab_9`–`slab_11`.
  - Secondary host `studio64` (`logs/FMA_BULK_S64.log`): `slab_4`–`slab_8`, compiled from the identical unmodified `certify_102b_bulk.cpp` and `cert_102b_f4_record_bulk_eps01.h` (producing a distinct zero-FMA `arm64` executable SHA-256 whose disassembly is recorded in `logs/FMA_BULK_S64.log` and cross-checked by `verify_full_cert_logs_102b.py`).
- **Immutability of audited binaries vs. external soundness harnesses:** The shipped 15 logs were generated by the exact unmodified `certify_102b_collar.cpp` and `certify_102b_bulk.cpp` sources; `test_soundness_collar.cpp`, `test_soundness_bulk.cpp`, and `test_negative_controls.py` independently `#include` and audit those exact unmodified sources across all 27 collar and 29 bulk code paths without altering a single byte of the production certifiers.
- **Verification & platform scope:** Lean 4 (`lean/`, zero `sorry`, `leanchecker`, standard axioms only) verifies the algebraic core (Bareiss soundness, PSD of all 8 integer blocks / 119 pivots, exact rational bound formula and Machin partial-sum inequalities, `SQRT2_M1_IV` enclosure, and collar-to-bulk seam inequality). All 15 full interval certification logs (`6,364,839,288` nodes) were generated on Apple Silicon (`arm64`, macOS, Apple Clang) and independently audited on Linux x86_64 via their logs, complemented on Linux x86_64 by a full GCC replay of `slab_9` (`3.50` to `4.20`) and 8 GCC/Clang spot checks across collar and bulk branches. Check FMA imports in the symbol table as well as native instructions. The separate Linux checks do not constitute a full fresh Linux recomputation of all 15 interval trees, and macOS vs. Linux Tectonic PDF builds are locally deterministic on each platform rather than claimed byte-identical across platforms.

## Quick Verification Commands

```bash
# 1. Verify manifest integrity (100% of shipped files)
shasum -a 256 -c SHA256SUMS.txt

# 2. Clean build, zero-FMA audit, external soundness harnesses, and 49 mutation suite
make clean && make all test-soundness verify-exact verify-coverage test-neg
# Optional symbol-table FMA import check (ELF: also run `nm -D -u`):
# nm -u certify_102b_f4_collar certify_102b_f4_bulk | grep -E '(^|[[:space:]])_*fma' || echo "NO DIRECT FMA IMPORTS"

# 3. Symbolic zero-sampling fold proof + 22^3 Gauss-Hermite quadrature cross-check
SYM_PY=/path/to/python-with-sympy-numpy make verify-fold verify-quadrature

# 4. Full one-command verification including all 15 shipped logs
SYM_PY=/path/to/python-with-sympy-numpy make verify-all

# 5. Formal Lean 4 build + axiom audit + leanchecker
make lean

# 6. Rebuild PDF manuscript
make paper
```

Full 15-run certification replay from scratch (3 collar charts + 12 bulk slabs):
```bash
THREADS=12 CXX=c++ ./run_full_cert_102b_v2.sh logs_cert
```

## License

Dual-licensed: MIT License for all code, scripts, data, and Lean 4 formalization; CC BY 4.0 for the manuscript text and tables. See `LICENSE`.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
