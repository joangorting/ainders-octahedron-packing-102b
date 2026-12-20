# Self-Contained Portable Makefile for Tao Constant 102b v2 RC1
# Supports macOS (clang++) and Linux x86_64/arm64 (g++ or clang++) with ZERO hardcoded paths.

CXX      ?= c++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra -frounding-math -ffp-contract=off -pthread
PYTHON   ?= python3
SYM_PY   ?= $(PYTHON)
OBJDUMP  ?= objdump
THREADS  ?= 8
TECTONIC ?= tectonic

SHA256_CMD := $(shell command -v sha256sum >/dev/null 2>&1 && echo "sha256sum" || echo "shasum -a 256")

COL_HDR := cert_102b_f4_record_d0.h
BLK_HDR := cert_102b_f4_record_bulk_eps01.h
COL_CPP := certify_102b_collar.cpp
BLK_CPP := certify_102b_bulk.cpp
COL_BIN := certify_102b_f4_collar
BLK_BIN := certify_102b_f4_bulk
TST_COL := test_soundness_collar
TST_BLK := test_soundness_bulk

.PHONY: all build audit-fma verify-exact verify-coverage verify-fold verify-quadrature test-soundness test-neg lean paper verify-all headers clean

all: build audit-fma

headers:
	$(PYTHON) -I gen_recentered_102b.py cert_102b_f4_record_d0.json $(COL_HDR) --eps-override 0 \
	  --slabs "1.15:1.35,1.35:1.55,1.55:1.75,1.75:1.95,1.95:2.15,2.15:2.40,2.40:2.70,2.70:3.05,3.05:3.50,3.50:4.20,4.20:5.50"
	$(PYTHON) -I gen_recentered_102b.py cert_102b_f4_record_d0.json $(BLK_HDR) --eps-override 1/100 \
	  --slabs "1.165:1.35,1.35:1.55,1.55:1.75,1.75:1.95,1.95:2.15,2.15:2.40,2.40:2.70,2.70:3.05,3.05:3.50,3.50:4.20,4.20:5.50"

$(COL_BIN): $(COL_CPP) $(COL_HDR)
	@H_SHA=$$($(SHA256_CMD) $(COL_HDR) | awk '{print $$1}'); \
	 S_SHA=$$($(SHA256_CMD) $(COL_CPP) | awk '{print $$1}'); \
	 $(CXX) $(CXXFLAGS) -I. -DCERT_HEADER=\"$(COL_HDR)\" \
	   -DCERT_HDR_SHA256=\"$$H_SHA\" -DCERT_SRC_SHA256=\"$$S_SHA\" \
	   $(COL_CPP) -o $(COL_BIN) -lm

$(BLK_BIN): $(BLK_CPP) $(BLK_HDR)
	@H_SHA=$$($(SHA256_CMD) $(BLK_HDR) | awk '{print $$1}'); \
	 S_SHA=$$($(SHA256_CMD) $(BLK_CPP) | awk '{print $$1}'); \
	 $(CXX) $(CXXFLAGS) -I. -DCERT_HEADER=\"$(BLK_HDR)\" \
	   -DCERT_HDR_SHA256=\"$$H_SHA\" -DCERT_SRC_SHA256=\"$$S_SHA\" \
	   $(BLK_CPP) -o $(BLK_BIN) -lm

$(TST_COL): test_soundness_collar.cpp $(COL_CPP) $(COL_HDR)
	$(CXX) $(CXXFLAGS) -I. -DCERT_HEADER=\"$(COL_HDR)\" test_soundness_collar.cpp -o $(TST_COL) -lm

$(TST_BLK): test_soundness_bulk.cpp $(BLK_CPP) $(BLK_HDR)
	$(CXX) $(CXXFLAGS) -I. -DCERT_HEADER=\"$(BLK_HDR)\" test_soundness_bulk.cpp -o $(TST_BLK) -lm

build: $(COL_BIN) $(BLK_BIN)

audit-fma: build
	$(PYTHON) -I -S -B audit_fma.py --test
	$(PYTHON) -I -S -B audit_fma.py ./$(COL_BIN) $(OBJDUMP)
	$(PYTHON) -I -S -B audit_fma.py ./$(BLK_BIN) $(OBJDUMP)

verify-exact:
	$(PYTHON) -I verify_exact_102b_f4.py cert_102b_f4_record_d0.json oh_f4_fold_exact.json $(COL_HDR) $(BLK_HDR) 1/100

verify-coverage:
	$(PYTHON) -I verify_2chart_collar_coverage.py 8000

verify-fold:
	$(SYM_PY) -I prove_oh_f4_fold_symbolic.py oh_f4_fold_exact.json

verify-quadrature:
	$(SYM_PY) -I verify_quadrature_crosscheck.py cert_102b_f4_record_d0.json

test-soundness: $(TST_COL) $(TST_BLK)
	./$(TST_COL)
	./$(TST_BLK)

test-neg: build
	CXX=$(CXX) $(PYTHON) -I test_negative_controls.py

lean:
	cd lean && lake build && lake env lean check_axioms.lean && lake env leanchecker Tao102bV2

paper:
	cd paper && $(TECTONIC) tao_102b_v2_octahedra.tex

verify-all:
	$(PYTHON) -I verify_all.py --sym-python $(SYM_PY) --cxx $(CXX) --logdir logs

clean:
	rm -f $(COL_BIN) $(BLK_BIN) $(TST_COL) $(TST_BLK)
