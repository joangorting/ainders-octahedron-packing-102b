#!/usr/bin/env bash
# Self-Contained Portable Certification Runner for Tao Constant 102b v2 RC1
# Usage:
#   THREADS=12 CXX=clang++ ./run_full_cert_102b_v2.sh [logdir]
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LOGDIR="${1:-$DIR/logs_cert}"
THREADS="${THREADS:-8}"
CXX="${CXX:-clang++}"
PYTHON="${PYTHON:-python3}"
OBJDUMP="${OBJDUMP:-objdump}"

mkdir -p "$LOGDIR"

if command -v sha256sum >/dev/null 2>&1; then
  SHA256_CMD="sha256sum"
else
  SHA256_CMD="shasum -a 256"
fi

echo "=== STEP 1: ZERO-DEPENDENCY EXACT-Q VERIFIER (ALL 7/7 GATES) ==="
"$PYTHON" -I "$DIR/verify_exact_102b_f4.py" \
  "$DIR/cert_102b_f4_record_d0.json" \
  "$DIR/oh_f4_fold_exact.json" \
  "$DIR/cert_102b_f4_record_d0.h" \
  "$DIR/cert_102b_f4_record_bulk_eps01.h" \
  "1/100" | tee "$LOGDIR/EXACT_VERIFY.log"

echo "=== STEP 2: SELF-CONTAINED 2-CHART COLLAR COVERAGE AUDIT ==="
"$PYTHON" -I "$DIR/verify_2chart_collar_coverage.py" 8000 | tee "$LOGDIR/COLLAR_COVERAGE_AUDIT.log"

echo "=== STEP 3: COMPILE HARDENED ZERO-FMA COLLAR & FAT-BULK CERTIFIERS ($CXX) ==="
H_COL_SHA=$($SHA256_CMD "$DIR/cert_102b_f4_record_d0.h" | awk '{print $1}')
S_COL_SHA=$($SHA256_CMD "$DIR/certify_102b_collar.cpp" | awk '{print $1}')
H_BLK_SHA=$($SHA256_CMD "$DIR/cert_102b_f4_record_bulk_eps01.h" | awk '{print $1}')
S_BLK_SHA=$($SHA256_CMD "$DIR/certify_102b_bulk.cpp" | awk '{print $1}')

"$CXX" -O3 -std=c++17 -Wall -Wextra -frounding-math -ffp-contract=off -pthread \
  -I"$DIR" -DCERT_HEADER=\"cert_102b_f4_record_d0.h\" \
  -DCERT_HDR_SHA256=\"$H_COL_SHA\" -DCERT_SRC_SHA256=\"$S_COL_SHA\" \
  "$DIR/certify_102b_collar.cpp" -o "$DIR/certify_102b_f4_collar"
"$PYTHON" -I -S -B "$DIR/audit_fma.py" "$DIR/certify_102b_f4_collar" "$OBJDUMP" | tee "$LOGDIR/FMA_COLLAR.log"

"$CXX" -O3 -std=c++17 -Wall -Wextra -frounding-math -ffp-contract=off -pthread \
  -I"$DIR" -DCERT_HEADER=\"cert_102b_f4_record_bulk_eps01.h\" \
  -DCERT_HDR_SHA256=\"$H_BLK_SHA\" -DCERT_SRC_SHA256=\"$S_BLK_SHA\" \
  "$DIR/certify_102b_bulk.cpp" -o "$DIR/certify_102b_f4_bulk"
"$PYTHON" -I -S -B "$DIR/audit_fma.py" "$DIR/certify_102b_f4_bulk" "$OBJDUMP" | tee "$LOGDIR/FMA_BULK.log"

echo "=== STEP 4: FULL 2-CHART ZERO-INFLATION COLLAR (tau in [0, 0.010001], $THREADS THREADS) ==="
for M in FV EE_pos EE_neg; do
  echo "--- Running COLLAR $M ---"
  "$DIR/certify_102b_f4_collar" "$M" --tau-lo 0.0 --tau-hi 0.010001 --depth 68 --threads "$THREADS" | tee "$LOGDIR/collar_${M}.log"
done

echo "=== STEP 5: FULL 12-SLAB FAT BULK (r in [1.165, +inf), $THREADS THREADS) ==="
R=(1.165 1.35 1.55 1.75 1.95 2.15 2.40 2.70 3.05 3.50 4.20 5.50)
for i in {0..10}; do
  echo "--- Running BULK slab_${i} [${R[$i]}, ${R[$((i+1))]}] ---"
  "$DIR/certify_102b_f4_bulk" "${R[$i]}" "${R[$((i+1))]}" --threads "$THREADS" | tee "$LOGDIR/slab_${i}.log"
done
echo "--- Running BULK slab_11 (TAIL >= 5.50) ---"
"$DIR/certify_102b_f4_bulk" --tail 5.50 --threads "$THREADS" | tee "$LOGDIR/slab_11.log"

echo "=== STEP 6: HARDENED PROOF-LOG, HEX-OVERLAP, TREE & PROVENANCE AUDIT ==="
"$PYTHON" -I "$DIR/verify_full_cert_logs_102b.py" "$DIR" "$LOGDIR" "cert_102b_f4_record_bulk_eps01.h" | tee "$LOGDIR/FULL_LOG_AUDIT.log"
echo "=== ALL 3 COLLAR CHARTS + 12 FAT BULK SLABS + 7/7 EXACT GATES + LOG AUDIT PASSED! ==="
