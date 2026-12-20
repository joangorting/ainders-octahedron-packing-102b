import Init

/-!
# Exact Rational Arithmetic Helpers (`Tao102bV2.RatUtil`)

Pure-`Init` (zero Mathlib) exact rational arithmetic lemmas, 3D vectors/matrices,
and finite-sum helpers used across the `Tao102bV2` formalization.
-/

namespace Tao102bV2

/-- Sum of `f k` for `k = 0, 1, ..., n - 1`. -/
def sumRange (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | n + 1 => sumRange n f + f n

theorem sumRange_zero (f : Nat → Rat) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Rat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_add (n : Nat) (f g : Nat → Rat) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]; grind
  | succ n ih =>
    simp only [sumRange_succ, ih]
    grind

theorem sumRange_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumRange n (fun k => c * f k) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ, ih]
    grind

theorem sumRange_mul_right (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumRange n (fun k => f k * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ, ih]
    grind

theorem sumRange_congr {n : Nat} {f g : Nat → Rat}
    (h : ∀ k, k < n → f k = g k) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange_succ]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange_succ, ih]; grind

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Rat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
      sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange_zero]
    symm
    exact sumRange_zero_fn n
  | succ m ih =>
    simp only [sumRange_succ, ih]
    rw [← sumRange_add]

theorem sumRange_nonneg (n : Nat) (f : Nat → Rat)
    (h : ∀ k, k < n → 0 ≤ f k) : 0 ≤ sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ]
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    grind

/-- Exact integer power on `Rat`. -/
def ratPow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => x * ratPow x n

theorem ratPow_zero (x : Rat) : ratPow x 0 = 1 := rfl
theorem ratPow_succ (x : Rat) (n : Nat) : ratPow x (n + 1) = x * ratPow x n := rfl

theorem ratPow_one (x : Rat) : ratPow x 1 = x := by
  simp [ratPow]

theorem ratPow_add (x : Rat) (a b : Nat) :
    ratPow x (a + b) = ratPow x a * ratPow x b := by
  induction a with
  | zero => simp [ratPow]
  | succ a ih =>
    rw [Nat.succ_add, ratPow_succ, ratPow_succ, ih]
    grind

theorem ratPow_mul (x : Rat) (a b : Nat) :
    ratPow x (a * b) = ratPow (ratPow x a) b := by
  induction b with
  | zero => simp [ratPow]
  | succ b ih =>
    rw [Nat.mul_succ, ratPow_add, ih, ratPow_succ]
    grind

theorem ratPow_mul_base (x y : Rat) (n : Nat) :
    ratPow (x * y) n = ratPow x n * ratPow y n := by
  induction n with
  | zero => simp [ratPow]
  | succ n ih =>
    simp only [ratPow_succ, ih]
    grind

theorem ratPow_one_base (n : Nat) : ratPow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ratPow_succ, ih]

theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hge : 0 ≤ a * b := Rat.mul_nonneg (by grind) (by grind)
  have hne : a * b ≠ 0 := by
    intro h
    have h1 : a * b * b⁻¹ = 0 := by rw [h]; grind
    have h2 : a * (b * b⁻¹) = 0 := by grind
    rw [Rat.mul_inv_cancel b (by grind)] at h2
    grind
  grind

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have h1 : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    rwa [h2] at h1

theorem rat_sq_pos_of_ne_zero {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact rat_mul_pos h h
  · have hpos : 0 < -x := by grind
    have h1 : 0 < (-x) * (-x) := rat_mul_pos hpos hpos
    have h2 : (-x) * (-x) = x * x := by grind
    rwa [h2] at h1

theorem rat_inv_pos {b : Rat} (hb : 0 < b) : 0 < b⁻¹ := by
  by_cases h : 0 < b⁻¹
  · exact h
  · have hle : 0 ≤ -b⁻¹ := by grind
    have hmul : 0 ≤ b * (-b⁻¹) := Rat.mul_nonneg (by grind) hle
    have h1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
    grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact rat_mul_pos ha (rat_inv_pos hb)

theorem rat_le_of_mul_pos_le {c x y : Rat} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  have hdiff : 0 ≤ c * (y - x) := by grind
  have hmul : 0 ≤ c⁻¹ * (c * (y - x)) := Rat.mul_nonneg (by have := rat_inv_pos hc; grind) hdiff
  have h1 : c⁻¹ * (c * (y - x)) = (c⁻¹ * c) * (y - x) := by grind
  rw [h1, Rat.inv_mul_cancel c (by grind)] at hmul
  grind

theorem rat_lt_of_mul_pos_lt {c x y : Rat} (hc : 0 < c) (h : c * x < c * y) : x < y := by
  have hdiff : 0 < c * (y - x) := by grind
  have hmul : 0 < c⁻¹ * (c * (y - x)) := rat_mul_pos (rat_inv_pos hc) hdiff
  have h1 : c⁻¹ * (c * (y - x)) = (c⁻¹ * c) * (y - x) := by grind
  rw [h1, Rat.inv_mul_cancel c (by grind)] at hmul
  grind

theorem rat_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  cases n with
  | zero => omega
  | succ k =>
    have hk : (0 : Rat) ≤ (k : Rat) := by
      induction k with
      | zero => simp
      | succ m ih =>
        have : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
        grind
    have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    grind

/-- Exact `Nat` factorial. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem natFact_ne_zero_rat (n : Nat) : (natFact n : Rat) ≠ 0 := by
  have h := rat_ofNat_pos (natFact_pos n)
  grind

/-- Exact binomial coefficient. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_eq_zero_of_lt {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [natChoose]
      rw [ih (by omega), ih (by omega)]

theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [natChoose, ih, natChoose_eq_zero_of_lt (Nat.lt_succ_self n)]

/-- Exact 3D rational vector. -/
structure Vec3 where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, Repr

def Vec3.dot (u v : Vec3) : Rat :=
  u.x * v.x + u.y * v.y + u.z * v.z

def Vec3.normSq (u : Vec3) : Rat := u.dot u

/-- Exact 3x3 rational matrix. -/
structure Mat3 where
  r0 : Vec3
  r1 : Vec3
  r2 : Vec3
  deriving DecidableEq, Repr

def Mat3.mulVec (M : Mat3) (v : Vec3) : Vec3 :=
  ⟨M.r0.dot v, M.r1.dot v, M.r2.dot v⟩


theorem rat_natCast_add (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  induction b with
  | zero => simp; grind
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    have h2 : (((a + b) + 1 : Nat) : Rat) = ((a + b : Nat) : Rat) + 1 := by grind
    have h3 : ((b + 1 : Nat) : Rat) = (b : Rat) + 1 := by grind
    rw [h2, ih, h3]; grind

theorem rat_natCast_mul (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, rat_natCast_add, ih, rat_natCast_add]; grind

end Tao102bV2
