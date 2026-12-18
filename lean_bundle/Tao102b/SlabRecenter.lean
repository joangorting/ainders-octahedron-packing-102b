import Tao102b.RatUtil

/-!
# Exact-ℚ Slab-Midpoint Re-Centering Theorem (`Tao102b.SlabRecenter`)

Proves the exact algebraic binomial re-centering identity used in the 10-slab
zero-FMA `TM3` certifier:
  `∑_{k=0}^M c_k (s^2)^k r^{2k} = ∑_{j=0}^{2M} b_j (r - r_0)^j`,
where `b_j = ∑_{k=0}^M 1_{j ≤ 2k} c_k (s^2)^k C(2k, j) r_0^{2k - j}`.
Because this identity is exact over `ℚ`, slab-midpoint re-centering introduces
ZERO approximation error while eliminating raw-monomial cancellation blowup.
-/

namespace Tao102b

/-- Binomial expansion `(a + b)^m = ∑_{j=0}^m C(m, j) a^{m - j} b^j` over `ℚ`. -/
theorem ratPow_add_binomial (a b : Rat) (m : Nat) :
    ratPow (a + b) m =
      sumRange (m + 1) (fun j => (natChoose m j : Rat) * ratPow a (m - j) * ratPow b j) := by
  induction m with
  | zero =>
    simp [ratPow, sumRange, natChoose]; grind
  | succ m ih =>
    rw [ratPow_succ, ih]
    have hdist : (a + b) * sumRange (m + 1) (fun j => (natChoose m j : Rat) * ratPow a (m - j) * ratPow b j) =
        sumRange (m + 1) (fun j => (natChoose m j : Rat) * ratPow a (m + 1 - j) * ratPow b j) +
        sumRange (m + 1) (fun j => (natChoose m j : Rat) * ratPow a (m - j) * ratPow b (j + 1)) := by
      have h1 : (a + b) * sumRange (m + 1) (fun j => (natChoose m j : Rat) * ratPow a (m - j) * ratPow b j) =
          a * sumRange (m + 1) (fun j => (natChoose m j : Rat) * ratPow a (m - j) * ratPow b j) +
          b * sumRange (m + 1) (fun j => (natChoose m j : Rat) * ratPow a (m - j) * ratPow b j) := by grind
      rw [h1, ← sumRange_mul_left, ← sumRange_mul_left]
      congr 1
      · apply sumRange_congr; intro j hj
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub, ratPow_succ]; grind
      · apply sumRange_congr; intro j _
        rw [ratPow_succ]; grind
    rw [hdist]
    -- Split RHS sumRange (m + 2) into j = 0, 1..m, j = m + 1 using Pascal's identity
    have hsplit_rhs :
        sumRange (m + 2) (fun j => (natChoose (m + 1) j : Rat) * ratPow a (m + 1 - j) * ratPow b j) =
        ratPow a (m + 1) +
          sumRange m (fun j => (natChoose (m + 1) (j + 1) : Rat) * ratPow a (m - j) * ratPow b (j + 1)) +
          ratPow b (m + 1) := by
      rw [sumRange_succ]
      have hlast : (natChoose (m + 1) (m + 1) : Rat) * ratPow a (m + 1 - (m + 1)) * ratPow b (m + 1) =
          ratPow b (m + 1) := by
        rw [natChoose_self, Nat.sub_self, ratPow_zero]; grind
      rw [hlast]
      congr 1
      have hshift : ∀ k (f : Nat → Rat), sumRange (k + 1) f = f 0 + sumRange k (fun j => f (j + 1)) := by
        intro k f
        induction k with
        | zero => simp [sumRange]; grind
        | succ k' ihk => rw [sumRange_succ, ihk, sumRange_succ]; grind
      rw [hshift m]
      have hfirst : (natChoose (m + 1) 0 : Rat) * ratPow a (m + 1 - 0) * ratPow b 0 = ratPow a (m + 1) := by
        simp [natChoose, ratPow]
      rw [hfirst]
      congr 1
      apply sumRange_congr; intro j _
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub]
    have hsplit_A :
        sumRange (m + 1) (fun j => (natChoose m j : Rat) * ratPow a (m + 1 - j) * ratPow b j) =
        ratPow a (m + 1) +
          sumRange m (fun j => (natChoose m (j + 1) : Rat) * ratPow a (m - j) * ratPow b (j + 1)) := by
      have hshift : ∀ k (f : Nat → Rat), sumRange (k + 1) f = f 0 + sumRange k (fun j => f (j + 1)) := by
        intro k f
        induction k with
        | zero => simp [sumRange]; grind
        | succ k' ihk => rw [sumRange_succ, ihk, sumRange_succ]; grind
      rw [hshift m]
      have hfirst : (natChoose m 0 : Rat) * ratPow a (m + 1 - 0) * ratPow b 0 = ratPow a (m + 1) := by
        simp [natChoose, ratPow]
      rw [hfirst]
      congr 1
      apply sumRange_congr; intro j _
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub]
    have hsplit_B :
        sumRange (m + 1) (fun j => (natChoose m j : Rat) * ratPow a (m - j) * ratPow b (j + 1)) =
        sumRange m (fun j => (natChoose m j : Rat) * ratPow a (m - j) * ratPow b (j + 1)) +
          ratPow b (m + 1) := by
      rw [sumRange_succ]
      have hlast : (natChoose m m : Rat) * ratPow a (m - m) * ratPow b (m + 1) = ratPow b (m + 1) := by
        rw [natChoose_self, Nat.sub_self, ratPow_zero]; grind
      rw [hlast]
    rw [hsplit_rhs, hsplit_A, hsplit_B]
    have hmid :
        sumRange m (fun j => (natChoose (m + 1) (j + 1) : Rat) * ratPow a (m - j) * ratPow b (j + 1)) =
        sumRange m (fun j => (natChoose m (j + 1) : Rat) * ratPow a (m - j) * ratPow b (j + 1)) +
        sumRange m (fun j => (natChoose m j : Rat) * ratPow a (m - j) * ratPow b (j + 1)) := by
      rw [← sumRange_add]
      apply sumRange_congr; intro j _
      simp only [natChoose, rat_natCast_add]
      grind
    rw [hmid]; grind

/-- Exact-ℚ slab-midpoint re-centered polynomial coefficient `b_j` for `j ∈ {0, ..., 2M}`. -/
def recenterEvenPolyQ (M : Nat) (c : Nat → Rat) (saSq r0 : Rat) (j : Nat) : Rat :=
  sumRange (M + 1) (fun k =>
    if j ≤ 2 * k then
      c k * ratPow saSq k * (natChoose (2 * k) j : Rat) * ratPow r0 (2 * k - j)
    else 0)

/-- **THEOREM (Exact-ℚ Slab-Midpoint Re-Centering Identity):**
    For ALL degrees `M`, ALL rational coefficient sequences `c`, ALL scaling factors `saSq`,
    and ALL midpoints `r0` and radii `r`:
      `∑_{k=0}^M c_k (saSq)^k r^{2k} = ∑_{j=0}^{2M} recenterEvenPolyQ(M, c, saSq, r0, j) · (r - r0)^j`. -/
theorem recenterEvenPolyQ_eval_eq (M : Nat) (c : Nat → Rat) (saSq r0 r : Rat) :
    sumRange (M + 1) (fun k => c k * ratPow saSq k * ratPow r (2 * k)) =
      sumRange (2 * M + 1) (fun j => recenterEvenPolyQ M c saSq r0 j * ratPow (r - r0) j) := by
  have hterm : ∀ k, k < M + 1 →
      c k * ratPow saSq k * ratPow r (2 * k) =
        sumRange (2 * M + 1) (fun j =>
          (if j ≤ 2 * k then c k * ratPow saSq k * (natChoose (2 * k) j : Rat) * ratPow r0 (2 * k - j) else 0) *
            ratPow (r - r0) j) := by
    intro k hk
    have hr : r = r0 + (r - r0) := by grind
    have hpow : ratPow r (2 * k) = ratPow (r0 + (r - r0)) (2 * k) := congrArg (fun x => ratPow x (2 * k)) hr
    rw [hpow]
    rw [ratPow_add_binomial r0 (r - r0) (2 * k), ← sumRange_mul_left]
    -- Extend sum from `2 * k + 1` to `2 * M + 1` by padding zeros for `j > 2 * k`
    have hext : ∀ n, 2 * k + 1 ≤ n →
        sumRange n (fun j =>
          (if j ≤ 2 * k then c k * ratPow saSq k * (natChoose (2 * k) j : Rat) * ratPow r0 (2 * k - j) else 0) *
            ratPow (r - r0) j) =
        sumRange (2 * k + 1) (fun j =>
          c k * ratPow saSq k * ((natChoose (2 * k) j : Rat) * ratPow r0 (2 * k - j) * ratPow (r - r0) j)) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n' ihn =>
        by_cases heq : n' = 2 * k
        · subst heq
          apply sumRange_congr; intro j hj
          have hle : j ≤ 2 * k := by omega
          simp only [hle, ↓reduceIte]; grind
        · have hle : 2 * k + 1 ≤ n' := by omega
          have hnot : ¬ (n' ≤ 2 * k) := by omega
          rw [sumRange_succ, ihn hle]
          simp only [hnot, ↓reduceIte]; grind
    rw [hext (2 * M + 1) (by omega)]
  rw [sumRange_congr hterm, sumRange_swap]
  apply sumRange_congr; intro j _
  unfold recenterEvenPolyQ
  rw [sumRange_mul_right]

end Tao102b
