"""
Standalone Zero-Dependency Verifier linking Tao102b/Cert102b.lean embedded literals
to cert_102b_record.json bit-for-bit (Python stdlib ONLY: ast, fractions, json, re, sys).
"""
import ast
import fractions
import json
import re
import sys

if not __debug__:
    raise SystemExit("Verification requires normal Python mode. Omit -O and -OO.")

F = fractions.Fraction


def check(cond, msg):
    if not cond:
        raise SystemExit(f"LEAN_LINK FAIL: {msg}")


def extract_int(src, name):
    m = re.search(rf"def\s+{name}\s*:\s*Int\s*:=\s*(-?\d+)", src)
    check(m is not None, f"Missing Int def {name}")
    return int(m.group(1))


def extract_mat(src, name):
    m = re.search(rf"def\s+{name}\s*:\s*List\s*\(List\s+Int\)\s*:=\s*(\[[\s\S]*?\n\])", src)
    check(m is not None, f"Missing matrix def {name}")
    return ast.literal_eval(m.group(1))


def main():
    check(len(sys.argv) == 3, "Usage: python3 -I lean_link_102b.py <cert_102b_record.json> <Cert102b.lean>")
    J = json.load(open(sys.argv[1]))
    src = open(sys.argv[2]).read()

    check(extract_int(src, "cert102b_DEN_int") == int(J["DEN"]), "DEN mismatch")
    sa_Q = F(J["sa"])
    eps_Q = F(J["eps_cert"])
    check(F(extract_int(src, "cert102b_sa_num"), extract_int(src, "cert102b_sa_den")) == sa_Q, "sa mismatch")
    check(F(extract_int(src, "cert102b_eps_num"), extract_int(src, "cert102b_eps_den")) == eps_Q, "eps mismatch")

    for b in ("S0", "S1", "S2", "S3"):
        M = extract_mat(src, f"W_{b}")
        check(M == J["W_int"][b], f"W_{b} matrix mismatch against JSON")

    raw_Q = F(J["raw_hi_Q"])
    eff_Q = F(J["eff_hi_Q"])
    check(F(extract_int(src, "json_raw_num"), extract_int(src, "json_raw_den")) == raw_Q, "raw_hi_Q mismatch")
    check(F(extract_int(src, "json_eff_num"), extract_int(src, "json_eff_den")) == eff_Q, "eff_hi_Q mismatch")

    tot_p = sum(len(J["W_int"][b]) for b in ("S0", "S1", "S2", "S3"))
    print(f"[LEAN_LINK PASS] All 4 W_int blocks ({tot_p} pivots), DEN, sa, eps, raw_hi_Q, and eff_hi_Q in Cert102b.lean match cert_102b_record.json bit-for-bit!")


if __name__ == "__main__":
    main()
