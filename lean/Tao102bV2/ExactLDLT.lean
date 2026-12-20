import Tao102bV2.RatUtil

/-!
# Exact Rational `LDL^T` & Bareiss Positive-Definiteness Certification (`Tao102bV2.ExactLDLT`)

Contains:
1. **General `RationalLDLT` Positive-Definiteness Theorem**:
   For ANY dimension `n`, if `M = L D L^T` with `D_k > 0` for all `k < n`, then
   `v^T M v = ∑_k D_k (L^T v)_k^2 ≥ 0` for all `v : Nat → ℚ` (and strictly `> 0`
   for `v ≠ 0` whenever `L` is unit lower-triangular).
2. **Verified Exact-Integer Bareiss Schur-Complement Checker (`checkBareissPD`)**:
   Proves `checkBareissPD_sound`: if `checkBareissPD n 1 A = true` (which checks
   symmetry at every step, exact divisibility of every Schur-complement numerator,
   and strict positivity of all `n` leading principal minors `d_k > 0`), then
   `A` (and `(1 / DEN) · A` for any `DEN > 0`) is strictly positive definite over `ℚ`.
-/

namespace Tao102bV2

/-! ## 1. General Exact Rational `LDL^T` Theorem -/

/-- Exact rational `LDL^T` factorization witness for an `n × n` matrix `M`. -/
structure RationalLDLT (n : Nat) (M : Nat → Nat → Rat) where
  L : Nat → Nat → Rat
  D : Nat → Rat
  hunit : ∀ i, i < n → L i i = 1
  hlower : ∀ i j, i < n → j < n → i < j → L i j = 0
  hpos : ∀ k, k < n → 0 < D k
  hfac : ∀ i j, i < n → j < n → M i j = sumRange n (fun k => L i k * D k * L j k)

/-- Quadratic form `v^T M v = ∑_{i<n} ∑_{j<n} v_i M_{i,j} v_j`. -/
def quadFormFn (n : Nat) (M : Nat → Nat → Rat) (v : Nat → Rat) : Rat :=
  sumRange n (fun i => sumRange n (fun j => v i * M i j * v j))

/-- Exact sum-of-squares identity `v^T (L D L^T) v = ∑_{k<n} D_k (∑_{i<n} L_{i,k} v_i)^2`. -/
theorem ldlt_quadForm_eq {n : Nat} {M : Nat → Nat → Rat} (w : RationalLDLT n M) (v : Nat → Rat) :
    quadFormFn n M v =
      sumRange n (fun k => w.D k * (sumRange n (fun i => w.L i k * v i)) *
        (sumRange n (fun j => w.L j k * v j))) := by
  unfold quadFormFn
  have h1 : sumRange n (fun i => sumRange n (fun j => v i * M i j * v j)) =
      sumRange n (fun i => sumRange n (fun j =>
        sumRange n (fun k => w.D k * (w.L i k * v i) * (w.L j k * v j)))) := by
    apply sumRange_congr; intro i hi
    apply sumRange_congr; intro j hj
    rw [w.hfac i j hi hj, ← sumRange_mul_left, ← sumRange_mul_right]
    apply sumRange_congr; intro k _
    grind
  rw [h1]
  have h2 : sumRange n (fun i => sumRange n (fun j =>
        sumRange n (fun k => w.D k * (w.L i k * v i) * (w.L j k * v j)))) =
      sumRange n (fun i => sumRange n (fun k =>
        sumRange n (fun j => w.D k * (w.L i k * v i) * (w.L j k * v j)))) := by
    apply sumRange_congr; intro i _
    exact sumRange_swap n n _
  rw [h2, sumRange_swap]
  apply sumRange_congr; intro k _
  have h3 : sumRange n (fun i => sumRange n (fun j => w.D k * (w.L i k * v i) * (w.L j k * v j))) =
      sumRange n (fun i => (w.D k * (w.L i k * v i)) * sumRange n (fun j => w.L j k * v j)) := by
    apply sumRange_congr; intro i _
    rw [sumRange_mul_left]
  rw [h3, sumRange_mul_right, sumRange_mul_left]

/-- **THEOREM (Exact Rational `LDL^T` Positive Semidefiniteness):**
    If `M = L D L^T` with `D_k > 0`, then `v^T M v ≥ 0` for ALL `v : Nat → ℚ`. -/
theorem ldlt_quadForm_nonneg {n : Nat} {M : Nat → Nat → Rat} (w : RationalLDLT n M) (v : Nat → Rat) :
    0 ≤ quadFormFn n M v := by
  rw [ldlt_quadForm_eq w v]
  apply sumRange_nonneg
  intro k hk
  have hD : 0 < w.D k := w.hpos k hk
  let s := sumRange n (fun i => w.L i k * v i)
  have hsq : 0 ≤ s * s := rat_sq_nonneg s
  have hre : w.D k * s * s = w.D k * (s * s) := by grind
  change 0 ≤ w.D k * s * s
  rw [hre]
  exact Rat.mul_nonneg (by grind) hsq

/-- **THEOREM (Exact Rational `LDL^T` Strict Positive Definiteness):**
    If `M = L D L^T` with `L` unit lower-triangular and `D_k > 0`, then
    for every `v` with some `k < n` such that `v k ≠ 0`, `v^T M v > 0`. -/
theorem ldlt_quadForm_pos {n : Nat} {M : Nat → Nat → Rat} (w : RationalLDLT n M) (v : Nat → Rat)
    (hne : ∃ k, k < n ∧ v k ≠ 0) : 0 < quadFormFn n M v := by
  have hstrong : ∀ (H : ∀ k, k < n → sumRange n (fun i => w.L i k * v i) = 0),
      ∀ r k, k < n → n - 1 - k ≤ r → v k = 0 := by
    intro H r
    induction r with
    | zero =>
      intro k hk hle
      have hsum := H k hk
      have hn : n = k + 1 := by omega
      have hsplit : sumRange n (fun i => w.L i k * v i) =
          sumRange k (fun i => w.L i k * v i) + w.L k k * v k := by
        rw [congrArg (fun m => sumRange m (fun i => w.L i k * v i)) hn, sumRange_succ]
      have hpref : sumRange k (fun i => w.L i k * v i) = 0 := by
        have hz : ∀ i, i < k → w.L i k * v i = 0 := fun i hi => by
          rw [w.hlower i k (by omega) hk hi]; grind
        rw [sumRange_congr hz]
        exact sumRange_zero_fn k
      rw [hsplit, hpref, w.hunit k hk] at hsum
      grind
    | succ r ih =>
      intro k hk hle
      have hsum := H k hk
      have hsplit : ∀ m, m ≤ n →
          sumRange m (fun i => w.L i k * v i) = if m ≤ k then 0 else v k := by
        intro m hm
        induction m with
        | zero => simp [sumRange]
        | succ m' ihm =>
          rw [sumRange_succ, ihm (by omega)]
          by_cases hlt : m' < k
          · have h1 : m' + 1 ≤ k := by omega
            have h2 : m' ≤ k := by omega
            simp only [h1, h2, ↓reduceIte, w.hlower m' k (by omega) hk hlt]
            grind
          · by_cases heq : m' = k
            · subst heq
              have h1 : ¬ (m' + 1 ≤ m') := by omega
              have h2 : m' ≤ m' := Nat.le_refl _
              simp only [h1, h2, ↓reduceIte, w.hunit m' hk]
              grind
            · have h1 : ¬ (m' + 1 ≤ k) := by omega
              have h2 : ¬ (m' ≤ k) := by omega
              have hv0 : v m' = 0 := ih m' (by omega) (by omega)
              simp only [h1, h2, ↓reduceIte, hv0]
              grind
      have hnot : ¬ (n ≤ k) := by omega
      have hs := hsplit n (Nat.le_refl n)
      simp only [hnot, ↓reduceIte] at hs
      rw [hs] at hsum
      exact hsum
  have hsum_pos : ∀ m (f : Nat → Rat), (∀ i, i < m → 0 ≤ f i) →
      (∃ i, i < m ∧ 0 < f i) → 0 < sumRange m f := by
    intro m f hf hex0
    induction m with
    | zero => rcases hex0 with ⟨_, hi, _⟩; omega
    | succ m' ih =>
      rcases hex0 with ⟨i0, hi0, hpos0⟩
      rw [sumRange_succ]
      by_cases heq : i0 = m'
      · rw [heq] at hpos0
        have h1 : 0 ≤ sumRange m' f := sumRange_nonneg m' f (fun j hj => hf j (Nat.lt_succ_of_lt hj))
        grind
      · have h1 : 0 < sumRange m' f := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) ⟨i0, by omega, hpos0⟩
        have h2 : 0 ≤ f m' := hf m' (Nat.lt_succ_self m')
        grind
  rw [ldlt_quadForm_eq w v]
  have hex : ∃ k, k < n ∧ sumRange n (fun i => w.L i k * v i) ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    have hzero : ∀ k, k < n → sumRange n (fun i => w.L i k * v i) = 0 := by
      intro k hk
      apply Classical.byContradiction
      intro hne'
      exact hall ⟨k, hk, hne'⟩
    rcases hne with ⟨k0, hk0, hvk0⟩
    exact hvk0 (hstrong hzero n k0 hk0 (by omega))
  rcases hex with ⟨k0, hk0, hsk0⟩
  apply hsum_pos
  · intro k hk
    have hD := w.hpos k hk
    have hsq := rat_sq_nonneg (sumRange n (fun i => w.L i k * v i))
    have hre : w.D k * sumRange n (fun i => w.L i k * v i) * sumRange n (fun i => w.L i k * v i) =
        w.D k * (sumRange n (fun i => w.L i k * v i) * sumRange n (fun i => w.L i k * v i)) := by grind
    rw [hre]; exact Rat.mul_nonneg (by grind) hsq
  · refine ⟨k0, hk0, ?_⟩
    have hD := w.hpos k0 hk0
    have hsq := rat_sq_pos_of_ne_zero hsk0
    have hre : w.D k0 * sumRange n (fun i => w.L i k0 * v i) * sumRange n (fun i => w.L i k0 * v i) =
        w.D k0 * (sumRange n (fun i => w.L i k0 * v i) * sumRange n (fun i => w.L i k0 * v i)) := by grind
    rw [hre]; exact rat_mul_pos hD hsq

/-! ## 2. Verified Exact-Integer Bareiss Positive-Definiteness Checker -/

/-- Exact dot product of an `Int` list and a `Rat` list. -/
def dotIntRat : List Int → List Rat → Rat
  | [], _ => 0
  | _, [] => 0
  | a :: as, v :: vs => (a : Rat) * v + dotIntRat as vs

/-- Auxiliary row-wise accumulator for `v^T A v`. -/
def quadFormAux (v : List Rat) : List (List Int) → List Rat → Rat
  | [], _ => 0
  | _, [] => 0
  | row :: rows, vi :: vis => vi * dotIntRat row v + quadFormAux v rows vis

/-- Full quadratic form `v^T A v` for a matrix `A : List (List Int)` and vector `v : List Rat`. -/
def quadFormFull (A : List (List Int)) (v : List Rat) : Rat :=
  quadFormAux v A v

/-- Predicate: `v` has at least one nonzero entry. -/
def listNonzero : List Rat → Prop
  | [] => False
  | x :: xs => x ≠ 0 ∨ listNonzero xs

/-- Bareiss row shrink: checks `(dk * aij - ai0 * aj0) % dPrev == 0` and outputs quotient. -/
def bareissShrinkRow (dk dPrev : Int) : List Int → Int → List Int → Option (List Int)
  | [], _, [] => some []
  | aj0 :: cRest, ai0, aij :: rRest =>
    let num := dk * aij - ai0 * aj0
    if num % dPrev == 0 then
      match bareissShrinkRow dk dPrev cRest ai0 rRest with
      | some tail => some ((num / dPrev) :: tail)
      | none => none
    else none
  | _, _, _ => none

/-- Bareiss matrix shrink: simultaneously verifies first-row/first-column symmetry (`ai0 == aj0_i`)
    and computes the exact integer Schur complement `A'`. -/
def bareissShrinkMat (dk dPrev : Int) (row0Rest : List Int) :
    List Int → List (List Int) → Option (List (List Int))
  | [], [] => some []
  | b0 :: bs, r :: rs =>
    match r with
    | [] => none
    | ai0 :: rRest =>
      if ai0 == b0 then
        match bareissShrinkRow dk dPrev row0Rest ai0 rRest with
        | some newRow =>
          match bareissShrinkMat dk dPrev row0Rest bs rs with
          | some newRows => some (newRow :: newRows)
          | none => none
        | none => none
      else none
  | _, _ => none

/-- Exact pure-kernel Bareiss positive-definiteness checker (structurally recursive on `n`).
    Checks:
    1. Matrix has exact size `n × n`.
    2. Symmetry at every elimination step (`A[i,0] = A[0,i]`).
    3. Every leading principal minor `d_k > 0`.
    4. Exact integer divisibility `(d_k * A[i,j] - A[i,0] * A[0,j]) % dPrev == 0`. -/
def checkBareissPD : Nat → Int → List (List Int) → Bool
  | 0, _, [] => true
  | 0, _, _ :: _ => false
  | _ + 1, _, [] => false
  | n + 1, dPrev, r0 :: rs =>
    match r0 with
    | [] => false
    | dk :: row0Rest =>
      if decide (0 < dk) then
        match bareissShrinkMat dk dPrev row0Rest row0Rest rs with
        | some Anew => checkBareissPD n dk Anew
        | none => false
      else false

private theorem rat_intCast_pos {z : Int} (hz : 0 < z) : (0 : Rat) < (z : Rat) := by
  cases z with
  | ofNat k =>
    cases k with
    | zero => exact False.elim (absurd hz (by decide))
    | succ k' =>
      have h : (0 : Rat) < ((k' + 1 : Nat) : Rat) := rat_ofNat_pos (Nat.succ_pos k')
      have heq : ((Int.ofNat (k' + 1) : Int) : Rat) = ((k' + 1 : Nat) : Rat) := rfl
      rw [heq]; exact h
  | negSucc _ => omega

private theorem int_div_exact_rat {num dPrev : Int} (hmod : num % dPrev = 0) :
    (dPrev : Rat) * ((num / dPrev : Int) : Rat) = (num : Rat) := by
  have hint : dPrev * (num / dPrev) = num := by
    have h := Int.emod_add_mul_ediv num dPrev
    omega
  have hcast : ((dPrev * (num / dPrev) : Int) : Rat) = (dPrev : Rat) * ((num / dPrev : Int) : Rat) := by
    grind
  rw [← hcast, hint]

private theorem bareissShrinkRow_dot {dk dPrev : Int}
    (col0 : List Int) (ai0 : Int) (rRest newRow : List Int) (u : List Rat)
    (hlen : col0.length = u.length)
    (hshrink : bareissShrinkRow dk dPrev col0 ai0 rRest = some newRow) :
    (dPrev : Rat) * dotIntRat newRow u =
      (dk : Rat) * dotIntRat rRest u - (ai0 : Rat) * dotIntRat col0 u := by
  induction col0 generalizing rRest newRow u with
  | nil =>
    cases rRest with
    | nil =>
      simp only [bareissShrinkRow, Option.some.injEq] at hshrink
      subst hshrink
      cases u with
      | nil => simp [dotIntRat]; grind
      | cons _ _ => simp at hlen
    | cons _ _ => simp [bareissShrinkRow] at hshrink
  | cons aj0 cRest ih =>
    cases rRest with
    | nil => simp [bareissShrinkRow] at hshrink
    | cons aij rTail =>
      cases u with
      | nil => simp at hlen
      | cons uj uTail =>
        simp only [bareissShrinkRow] at hshrink
        split at hshrink
        · rename_i hmod
          cases hrec : bareissShrinkRow dk dPrev cRest ai0 rTail with
          | none => simp [hrec] at hshrink
          | some tail =>
            simp [hrec] at hshrink
            subst hshrink
            have hih := ih rTail tail uTail (by simp at hlen; omega) hrec
            have hmod0 : (dk * aij - ai0 * aj0) % dPrev = 0 := by
              simpa [beq_iff_eq] using hmod
            have hexact := int_div_exact_rat hmod0
            have hnumcast : ((dk * aij - ai0 * aj0 : Int) : Rat) =
                (dk : Rat) * (aij : Rat) - (ai0 : Rat) * (aj0 : Rat) := by grind
            rw [hnumcast] at hexact
            simp only [dotIntRat]
            grind
        · simp at hshrink

private theorem bareissShrinkMat_quad {dk dPrev : Int}
    (row0Rest bs : List Int) (rs newRows : List (List Int)) (v0 : Rat) (u us : List Rat)
    (hlen0 : row0Rest.length = u.length) (hlenb : bs.length = us.length)
    (hshrink : bareissShrinkMat dk dPrev row0Rest bs rs = some newRows) :
    (dPrev : Rat) * quadFormAux u newRows us =
      (dk : Rat) * quadFormAux (v0 :: u) rs us
        - (dk : Rat) * v0 * dotIntRat bs us
        - dotIntRat bs us * dotIntRat row0Rest u := by
  induction bs generalizing rs newRows us with
  | nil =>
    cases rs with
    | nil =>
      simp only [bareissShrinkMat, Option.some.injEq] at hshrink
      subst hshrink
      cases us with
      | nil => simp [quadFormAux, dotIntRat]; grind
      | cons _ _ => simp at hlenb
    | cons _ _ => simp [bareissShrinkMat] at hshrink
  | cons b0 bs' ih =>
    cases rs with
    | nil => simp [bareissShrinkMat] at hshrink
    | cons r rs' =>
      cases us with
      | nil => simp at hlenb
      | cons ui us' =>
        cases r with
        | nil => simp [bareissShrinkMat] at hshrink
        | cons ai0 rRest =>
          simp only [bareissShrinkMat] at hshrink
          split at hshrink
          · rename_i hsym
            have hsym_eq : ai0 = b0 := by simpa [beq_iff_eq] using hsym
            cases hrow : bareissShrinkRow dk dPrev row0Rest ai0 rRest with
            | none => simp [hrow] at hshrink
            | some newRow =>
              cases hrest : bareissShrinkMat dk dPrev row0Rest bs' rs' with
              | none => simp [hrow, hrest] at hshrink
              | some restRows =>
                simp [hrow, hrest] at hshrink
                subst hshrink
                have hdot := bareissShrinkRow_dot row0Rest ai0 rRest newRow u hlen0 hrow
                have hih := ih rs' restRows us' (by simp at hlenb; omega) hrest
                simp only [quadFormAux, dotIntRat, hsym_eq] at hdot ⊢
                grind
          · simp at hshrink

private theorem bareissShrinkMat_row0_len {dk dPrev : Int}
    (row0Rest bs : List Int) (rs newRows : List (List Int))
    (hshrink : bareissShrinkMat dk dPrev row0Rest bs rs = some newRows) :
    bs.length = rs.length ∧ newRows.length = bs.length := by
  induction bs generalizing rs newRows with
  | nil =>
    cases rs with
    | nil =>
      simp only [bareissShrinkMat, Option.some.injEq] at hshrink
      subst hshrink; exact ⟨rfl, rfl⟩
    | cons _ _ => simp [bareissShrinkMat] at hshrink
  | cons b0 bs' ih =>
    cases rs with
    | nil => simp [bareissShrinkMat] at hshrink
    | cons r rs' =>
      cases r with
      | nil => simp [bareissShrinkMat] at hshrink
      | cons ai0 rRest =>
        simp only [bareissShrinkMat] at hshrink
        split at hshrink
        · cases hrow : bareissShrinkRow dk dPrev row0Rest ai0 rRest with
          | none => simp [hrow] at hshrink
          | some newRow =>
            cases hrest : bareissShrinkMat dk dPrev row0Rest bs' rs' with
            | none => simp [hrow, hrest] at hshrink
            | some restRows =>
              simp [hrow, hrest] at hshrink
              subst hshrink
              have ⟨h1, h2⟩ := ih rs' restRows hrest
              simp [h1, h2]
        · simp at hshrink

private theorem checkBareissPD_len {n : Nat} {dPrev : Int} {A : List (List Int)}
    (h : checkBareissPD n dPrev A = true) : A.length = n := by
  induction n generalizing dPrev A with
  | zero =>
    cases A with
    | nil => rfl
    | cons _ _ => simp [checkBareissPD] at h
  | succ n ih =>
    cases A with
    | nil => simp [checkBareissPD] at h
    | cons r0 rs =>
      cases r0 with
      | nil => simp [checkBareissPD] at h
      | cons dk row0Rest =>
        simp only [checkBareissPD] at h
        split at h
        · cases hsh : bareissShrinkMat dk dPrev row0Rest row0Rest rs with
          | none => simp [hsh] at h
          | some Anew =>
            simp [hsh] at h
            have hAnew := ih h
            have ⟨h1, h2⟩ := bareissShrinkMat_row0_len row0Rest row0Rest rs Anew hsh
            simp; omega
        · simp at h

private theorem dotIntRat_zero_of_not_nonzero (a : List Int) (u : List Rat)
    (h : ¬ listNonzero u) : dotIntRat a u = 0 := by
  induction a generalizing u with
  | nil => simp [dotIntRat]
  | cons a0 as ih =>
    cases u with
    | nil => simp [dotIntRat]
    | cons x xs =>
      have hx0 : x = 0 := by
        apply Classical.byContradiction
        intro hne; exact h (Or.inl hne)
      have hxs : ¬ listNonzero xs := fun hz => h (Or.inr hz)
      simp only [dotIntRat, hx0]
      rw [ih xs hxs]; grind

/-- **THEOREM (Soundness of Pure-Kernel Bareiss Positive-Definiteness Checker):**
    If `0 < dPrev` and `checkBareissPD n dPrev A = true`, then `A` is strictly positive definite
    over `ℚ`: for every `v : List Rat` of length `n`, `0 ≤ quadFormFull A v`, and if `listNonzero v`
    then `0 < quadFormFull A v`. -/
theorem checkBareissPD_sound : ∀ (n : Nat) (dPrev : Int) (A : List (List Int)),
    0 < dPrev → checkBareissPD n dPrev A = true →
    ∀ (v : List Rat), v.length = n →
      0 ≤ quadFormFull A v ∧ (listNonzero v → 0 < quadFormFull A v) := by
  intro n
  induction n with
  | zero =>
    intro dPrev A _ hchk v hv
    cases A with
    | nil =>
      cases v with
      | nil => exact ⟨by simp [quadFormFull, quadFormAux], fun h => False.elim h⟩
      | cons _ _ => simp at hv
    | cons _ _ => simp [checkBareissPD] at hchk
  | succ n ih =>
    intro dPrev A hdPrev hchk v hv
    cases A with
    | nil => simp [checkBareissPD] at hchk
    | cons r0 rs =>
      cases r0 with
      | nil => simp [checkBareissPD] at hchk
      | cons dk row0Rest =>
        simp only [checkBareissPD] at hchk
        split at hchk
        · rename_i hdk_dec
          have hdk : 0 < dk := of_decide_eq_true hdk_dec
          cases hsh : bareissShrinkMat dk dPrev row0Rest row0Rest rs with
          | none => simp [hsh] at hchk
          | some Anew =>
            simp [hsh] at hchk
            cases v with
            | nil => simp at hv
            | cons v0 u =>
              have hu_len : u.length = n := by simp at hv; omega
              have hAnew_len : Anew.length = n := checkBareissPD_len hchk
              have ⟨h1, h2⟩ := bareissShrinkMat_row0_len row0Rest row0Rest rs Anew hsh
              have hrow0_len : row0Rest.length = u.length := by omega
              have hquad_sh := bareissShrinkMat_quad row0Rest row0Rest rs Anew v0 u u hrow0_len hrow0_len hsh
              have ⟨hge_sub, hpos_sub⟩ := ih dk Anew hdk hchk u hu_len
              have hmaster : (dk : Rat) * quadFormFull ((dk :: row0Rest) :: rs) (v0 :: u) =
                  ((dk : Rat) * v0 + dotIntRat row0Rest u) * ((dk : Rat) * v0 + dotIntRat row0Rest u) +
                    (dPrev : Rat) * quadFormFull Anew u := by
                simp only [quadFormFull, quadFormAux, dotIntRat] at hquad_sh ⊢
                grind
              have hdk_rat : (0 : Rat) < (dk : Rat) := rat_intCast_pos hdk
              have hdPrev_rat : (0 : Rat) < (dPrev : Rat) := rat_intCast_pos hdPrev
              have hsq : 0 ≤ ((dk : Rat) * v0 + dotIntRat row0Rest u) * ((dk : Rat) * v0 + dotIntRat row0Rest u) :=
                rat_sq_nonneg _
              have hterm2 : 0 ≤ (dPrev : Rat) * quadFormFull Anew u :=
                Rat.mul_nonneg (by grind) hge_sub
              constructor
              · apply rat_le_of_mul_pos_le hdk_rat
                rw [hmaster]; grind
              · intro hnz
                apply rat_lt_of_mul_pos_lt hdk_rat
                rw [hmaster]
                by_cases hu_nz : listNonzero u
                · have hsub_pos : 0 < quadFormFull Anew u := hpos_sub hu_nz
                  have h2pos : 0 < (dPrev : Rat) * quadFormFull Anew u := rat_mul_pos hdPrev_rat hsub_pos
                  grind
                · have hv0_ne : v0 ≠ 0 := by
                    cases hnz with
                    | inl h => exact h
                    | inr h => exact False.elim (hu_nz h)
                  have hdot0 : dotIntRat row0Rest u = 0 := dotIntRat_zero_of_not_nonzero row0Rest u hu_nz
                  rw [hdot0]
                  have hprod_ne : (dk : Rat) * v0 ≠ 0 := by
                    intro h0
                    have : (dk : Rat)⁻¹ * ((dk : Rat) * v0) = 0 := by rw [h0]; grind
                    have : ((dk : Rat)⁻¹ * (dk : Rat)) * v0 = 0 := by grind
                    rw [Rat.inv_mul_cancel _ (by grind)] at this; grind
                  have hsq_pos : 0 < ((dk : Rat) * v0 + 0) * ((dk : Rat) * v0 + 0) := by
                    have hne2 : (dk : Rat) * v0 + 0 ≠ 0 := by grind
                    exact rat_sq_pos_of_ne_zero hne2
                  grind
        · simp at hchk

/-- Scaling by `1 / DEN` with `DEN > 0` preserves strict positive definiteness. -/
theorem checkBareissPD_scaled_sound (n : Nat) (A : List (List Int)) (DEN : Rat)
    (hDEN : 0 < DEN) (hchk : checkBareissPD n 1 A = true)
    (v : List Rat) (hv : v.length = n) :
    0 ≤ (1 / DEN) * quadFormFull A v ∧ (listNonzero v → 0 < (1 / DEN) * quadFormFull A v) := by
  have ⟨hge, hpos⟩ := checkBareissPD_sound n 1 A (by omega) hchk v hv
  have hinv : 0 < (1 / DEN) := rat_div_pos (by decide) hDEN
  exact ⟨Rat.mul_nonneg (by grind) hge, fun hnz => rat_mul_pos hinv (hpos hnz)⟩

end Tao102bV2
