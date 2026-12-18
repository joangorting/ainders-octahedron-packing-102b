import Tao102b.RatUtil

/-!
# Universal Pure-ℚ Multi-Covariant Legendre Harmonic Kernel Family (`Tao102b.LegendreKernel`)

Proves over rational coordinates (`Vec3`, `Mat3` over `ℚ`) for ALL spins `ℓ : Nat` and ALL
finite rational unit-axis families `axes` (which directly includes `O_h` `E_3`; the extension
to real unit axes such as `I_h` `M_6` with `(m_i·m_j)^2 = 1/5` and real rotations `R ∈ SO(3)`
follows on paper by polynomial density of rational unit vectors in `S^2` and rational rotations
in `SO(3)` — see manuscript Section 3):
1. Exact rational recurrence of the monic Legendre coefficients `α_{ℓ,t}`.
2. Universal harmonicity `Δ_w (‖w‖^ℓ P̃_ℓ(m·w/‖w‖)) = 0` for every unit axis `m` and every `ℓ : Nat`.
3. Exact Bombieri adjointness `⟨‖w‖^2 f, g⟩_{B,d+2} = 1/((d+2)(d+1)) ⟨f, Δg⟩_{B,d}`.
4. Universal pure-ℚ Bombieri reproducing kernel:
     `⟨H^{(k1,ℓ)}_y, π_ℓ(R) H^{(k2,ℓ)}_z⟩_{B,ℓ} = ∑_{i,j} (m_i·y)^{k1} (m_j·z)^{k2} P̃_ℓ(m_i · R m_j)`.
-/

namespace Tao102b

/-! ## 1. Monic Legendre Polynomials over ℚ -/

/-- Descending odd product `∏_{j=1}^{t} (2ℓ - 2j + 1)`. -/
def oddProd (ell : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => (2 * ell - 2 * t - 1) * oddProd ell t

theorem oddProd_pos (ell t : Nat) (h : 2 * t ≤ ell) : 0 < oddProd ell t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih =>
    have h1 : 0 < 2 * ell - 2 * t - 1 := by omega
    have h2 : 0 < oddProd ell t := ih (by omega)
    exact Nat.mul_pos h1 h2

/-- Exact rational coefficients `α_{ℓ,t}` of the monic degree-`ℓ` Legendre polynomial
    `P̃_ℓ(x) = ∑_{t=0}^{ℓ/2} α_{ℓ,t} x^{ℓ - 2t}`. -/
def monicLegendreCoeff (ell t : Nat) : Rat :=
  if 2 * t ≤ ell then
    (ratPow (-1) t * (natFact ell : Rat)) /
      ((natFact (ell - 2 * t) : Rat) * ratPow 2 t * (natFact t : Rat) * (oddProd ell t : Rat))
  else 0

theorem monicLegendreCoeff_zero (ell : Nat) : monicLegendreCoeff ell 0 = 1 := by
  simp only [monicLegendreCoeff, Nat.mul_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
    ratPow_zero, natFact, oddProd]
  have hf := natFact_ne_zero_rat ell
  have h1 : (natFact ell : Rat) * 1 * ((1 : Nat) : Rat) * ((1 : Nat) : Rat) = (natFact ell : Rat) := by grind
  rw [Rat.div_def, h1]
  have h2 : 1 * (natFact ell : Rat) = (natFact ell : Rat) := by grind
  rw [h2, Rat.mul_inv_cancel _ hf]

/-- Explicit closed-form values for `S0, S1, S2, S3, S4, S5`. -/
theorem monicLegendreCoeff_S0 : monicLegendreCoeff 0 0 = 1 := by
  simp [monicLegendreCoeff, ratPow, natFact, oddProd]; grind
theorem monicLegendreCoeff_S1 : monicLegendreCoeff 1 0 = 1 := by
  simp [monicLegendreCoeff, ratPow, natFact, oddProd]; grind
theorem monicLegendreCoeff_S2 : monicLegendreCoeff 2 1 = -1 / 3 := by
  simp [monicLegendreCoeff, ratPow, natFact, oddProd]; grind
theorem monicLegendreCoeff_S3 : monicLegendreCoeff 3 1 = -3 / 5 := by
  simp [monicLegendreCoeff, ratPow, natFact, oddProd]; grind
theorem monicLegendreCoeff_S4_1 : monicLegendreCoeff 4 1 = -6 / 7 := by
  simp [monicLegendreCoeff, ratPow, natFact, oddProd]; grind
theorem monicLegendreCoeff_S4_2 : monicLegendreCoeff 4 2 = 3 / 35 := by
  simp [monicLegendreCoeff, ratPow, natFact, oddProd]; grind
theorem monicLegendreCoeff_S5_1 : monicLegendreCoeff 5 1 = -10 / 9 := by
  simp [monicLegendreCoeff, ratPow, natFact, oddProd]; grind
theorem monicLegendreCoeff_S5_2 : monicLegendreCoeff 5 2 = 5 / 21 := by
  simp [monicLegendreCoeff, ratPow, natFact, oddProd]; grind

private theorem rat_mul_ne_zero {u v : Rat} (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := by
  intro huv
  have h1 : u⁻¹ * (u * v) = 0 := by rw [huv]; grind
  have h2 : (u⁻¹ * u) * v = 0 := by grind
  rw [Rat.inv_mul_cancel u hu] at h2
  grind

private theorem rat_inv_mul_eq {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := rat_mul_ne_zero ha hb
  have hmul : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    have : (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by grind
    rw [this, Rat.mul_inv_cancel a ha, Rat.mul_inv_cancel b hb]; grind
  have h2 := congrArg (fun z => (a * b)⁻¹ * z) hmul
  have hL : (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹)) = ((a * b)⁻¹ * (a * b)) * (a⁻¹ * b⁻¹) := by grind
  rw [hL, Rat.inv_mul_cancel _ hab] at h2
  grind

/-- Exact telescoping recurrence for all `ℓ, t : Nat` with `2t + 2 ≤ ℓ`:
    `α_{ℓ,t} · (ℓ - 2t)(ℓ - 2t - 1) + α_{ℓ,t+1} · 2(t+1)(2ℓ - 2t - 1) = 0`. -/
theorem monicLegendreCoeff_recurrence (ell t : Nat) (h : 2 * t + 2 ≤ ell) :
    monicLegendreCoeff ell t * ((ell - 2 * t : Nat) : Rat) * ((ell - 2 * t - 1 : Nat) : Rat) +
      monicLegendreCoeff ell (t + 1) * (2 : Rat) * ((t + 1 : Nat) : Rat) * ((2 * ell - 2 * t - 1 : Nat) : Rat) = 0 := by
  have ht0 : 2 * t ≤ ell := by omega
  have ht1 : 2 * (t + 1) ≤ ell := by omega
  simp only [monicLegendreCoeff, ht0, ht1, ↓reduceIte]
  have hsub : ell - 2 * t = (ell - 2 * (t + 1)) + 2 := by omega
  have hsub1 : ell - 2 * t - 1 = (ell - 2 * (t + 1)) + 1 := by omega
  have hfact_sub : natFact (ell - 2 * t) =
      (ell - 2 * t) * (ell - 2 * t - 1) * natFact (ell - 2 * (t + 1)) := by
    rw [hsub1, hsub]
    simp only [natFact]
    grind
  have ha_ne : ((ell - 2 * t : Nat) : Rat) ≠ 0 := by
    have := rat_ofNat_pos (show 0 < ell - 2 * t by omega); grind
  have hb_ne : ((ell - 2 * t - 1 : Nat) : Rat) ≠ 0 := by
    have := rat_ofNat_pos (show 0 < ell - 2 * t - 1 by omega); grind
  have hm_ne : (natFact (ell - 2 * (t + 1)) : Rat) ≠ 0 := natFact_ne_zero_rat _
  have hp2_ne : ratPow 2 t ≠ 0 := by
    clear ha_ne hb_ne hm_ne hfact_sub hsub hsub1 ht0 ht1 h
    induction t with
    | zero => decide
    | succ k ih => exact rat_mul_ne_zero (by decide) ih
  have hft_ne : (natFact t : Rat) ≠ 0 := natFact_ne_zero_rat t
  have hod_ne : (oddProd ell t : Rat) ≠ 0 := by
    have := rat_ofNat_pos (oddProd_pos ell t ht0); grind
  have ht1_ne : ((t + 1 : Nat) : Rat) ≠ 0 := by
    have := rat_ofNat_pos (Nat.succ_pos t); grind
  have ho1_ne : ((2 * ell - 2 * t - 1 : Nat) : Rat) ≠ 0 := by
    have := rat_ofNat_pos (show 0 < 2 * ell - 2 * t - 1 by omega); grind
  let D : Rat := (natFact (ell - 2 * (t + 1)) : Rat) * ratPow 2 t * (natFact t : Rat) * (oddProd ell t : Rat)
  have hD_ne : D ≠ 0 := rat_mul_ne_zero (rat_mul_ne_zero (rat_mul_ne_zero hm_ne hp2_ne) hft_ne) hod_ne
  let A : Rat := ((ell - 2 * t : Nat) : Rat) * ((ell - 2 * t - 1 : Nat) : Rat)
  let B : Rat := 2 * ((t + 1 : Nat) : Rat) * ((2 * ell - 2 * t - 1 : Nat) : Rat)
  let N : Rat := ratPow (-1) t * (natFact ell : Rat)
  have hA_ne : A ≠ 0 := rat_mul_ne_zero ha_ne hb_ne
  have hB_ne : B ≠ 0 := rat_mul_ne_zero (rat_mul_ne_zero (by decide) ht1_ne) ho1_ne
  have hD0 : (natFact (ell - 2 * t) : Rat) * ratPow 2 t * (natFact t : Rat) * (oddProd ell t : Rat) = A * D := by
    rw [hfact_sub]
    have hcast : (((ell - 2 * t) * (ell - 2 * t - 1) * natFact (ell - 2 * (t + 1)) : Nat) : Rat) =
        ((ell - 2 * t : Nat) : Rat) * ((ell - 2 * t - 1 : Nat) : Rat) * (natFact (ell - 2 * (t + 1)) : Rat) := by grind
    rw [hcast]; grind
  have hD1 : (natFact (ell - 2 * (t + 1)) : Rat) * ratPow 2 (t + 1) * (natFact (t + 1) : Rat) * (oddProd ell (t + 1) : Rat) = B * D := by
    simp only [ratPow_succ, natFact, oddProd]
    have hc1 : (((t + 1) * natFact t : Nat) : Rat) = ((t + 1 : Nat) : Rat) * (natFact t : Rat) := by grind
    have hc2 : (((2 * ell - 2 * t - 1) * oddProd ell t : Nat) : Rat) =
        ((2 * ell - 2 * t - 1 : Nat) : Rat) * (oddProd ell t : Rat) := by grind
    rw [hc1, hc2]; grind
  rw [hD0, hD1, ratPow_succ (-1) t]
  have hsimp1 : (N / (A * D)) * ((ell - 2 * t : Nat) : Rat) * ((ell - 2 * t - 1 : Nat) : Rat) = N / D := by
    rw [Rat.div_def, Rat.div_def, rat_inv_mul_eq hA_ne hD_ne]
    have hre : N * (A⁻¹ * D⁻¹) * ((ell - 2 * t : Nat) : Rat) * ((ell - 2 * t - 1 : Nat) : Rat) =
        (N * D⁻¹) * (A⁻¹ * A) := by grind
    rw [hre, Rat.inv_mul_cancel _ hA_ne]; grind
  have hsimp2 : ((-1 * ratPow (-1) t * (natFact ell : Rat)) / (B * D)) * 2 * ((t + 1 : Nat) : Rat) *
      ((2 * ell - 2 * t - 1 : Nat) : Rat) = -(N / D) := by
    rw [Rat.div_def, Rat.div_def, rat_inv_mul_eq hB_ne hD_ne]
    have hre : (-1 * ratPow (-1) t * (natFact ell : Rat)) * (B⁻¹ * D⁻¹) * 2 * ((t + 1 : Nat) : Rat) *
        ((2 * ell - 2 * t - 1 : Nat) : Rat) = -(N * D⁻¹) * (B⁻¹ * B) := by grind
    rw [hre, Rat.inv_mul_cancel _ hB_ne]; grind
  rw [hsimp1, hsimp2]; grind

/-- Evaluation of the monic Legendre polynomial `P̃_ℓ(x)`. -/
def monicLegendreEval (ell : Nat) (x : Rat) : Rat :=
  sumRange (ell / 2 + 1) (fun t => monicLegendreCoeff ell t * ratPow x (ell - 2 * t))

/-! ## 2. Formal Polynomial Ring `ℚ[w₁, w₂, w₃]` & Differential Operators -/

/-- Formal polynomial `∑_{a,b,c} f a b c · w₁^a w₂^b w₃^c` over `ℚ`. -/
abbrev Poly3 := Nat → Nat → Nat → Rat

def polyZero : Poly3 := fun _ _ _ => 0
def polyOne : Poly3 := fun a b c => if a == 0 && b == 0 && c == 0 then 1 else 0
def polyAdd (f g : Poly3) : Poly3 := fun a b c => f a b c + g a b c
def polySmul (s : Rat) (f : Poly3) : Poly3 := fun a b c => s * f a b c

def polySumRange (n : Nat) (f : Nat → Poly3) : Poly3 :=
  match n with
  | 0 => polyZero
  | n + 1 => polyAdd (polySumRange n f) (f n)

def mulW1 (f : Poly3) : Poly3 := fun a b c => match a with | 0 => 0 | a' + 1 => f a' b c
def mulW2 (f : Poly3) : Poly3 := fun a b c => match b with | 0 => 0 | b' + 1 => f a b' c
def mulW3 (f : Poly3) : Poly3 := fun a b c => match c with | 0 => 0 | c' + 1 => f a b c'

def mulLin (m : Vec3) (f : Poly3) : Poly3 :=
  polyAdd (polyAdd (polySmul m.x (mulW1 f)) (polySmul m.y (mulW2 f))) (polySmul m.z (mulW3 f))

def mulR2 (f : Poly3) : Poly3 :=
  polyAdd (polyAdd (mulW1 (mulW1 f)) (mulW2 (mulW2 f))) (mulW3 (mulW3 f))

def d1 (f : Poly3) : Poly3 := fun a b c => ((a + 1 : Nat) : Rat) * f (a + 1) b c
def d2 (f : Poly3) : Poly3 := fun a b c => ((b + 1 : Nat) : Rat) * f a (b + 1) c
def d3 (f : Poly3) : Poly3 := fun a b c => ((c + 1 : Nat) : Rat) * f a b (c + 1)

def dirDeriv (m : Vec3) (f : Poly3) : Poly3 :=
  polyAdd (polyAdd (polySmul m.x (d1 f)) (polySmul m.y (d2 f))) (polySmul m.z (d3 f))

def lap (f : Poly3) : Poly3 :=
  polyAdd (polyAdd (d1 (d1 f)) (d2 (d2 f))) (d3 (d3 f))

def eulerOp (f : Poly3) : Poly3 :=
  fun a b c => ((a + b + c : Nat) : Rat) * f a b c

/-- `(m · w)^p` as a formal polynomial in `ℚ[w₁, w₂, w₃]`. -/
def powLin (m : Vec3) : Nat → Poly3
  | 0 => polyOne
  | p + 1 => mulLin m (powLin m p)

/-- `‖w‖^{2t} · f(w)` as a formal polynomial in `ℚ[w₁, w₂, w₃]`. -/
def powR2 : Nat → Poly3 → Poly3
  | 0, f => f
  | t + 1, f => mulR2 (powR2 t f)

/-- Universal solid harmonic `H̃_ℓ(m; w) = ‖w‖^ℓ P̃_ℓ(m·w / ‖w‖) = ∑_{t=0}^{ℓ/2} α_{ℓ,t} ‖w‖^{2t} (m·w)^{ℓ-2t}`. -/
def legendreSolid (ell : Nat) (m : Vec3) : Poly3 :=
  polySumRange (ell / 2 + 1) (fun t =>
    polySmul (monicLegendreCoeff ell t) (powR2 t (powLin m (ell - 2 * t))))

/-- Multi-covariant solid harmonic `H^{(k,ℓ)}_y(w) = ∑_{m ∈ axes} (m · y)^k H̃_ℓ(m; w)`. -/
def spinCovariant (axes : List Vec3) (k ell : Nat) (y : Vec3) : Poly3 :=
  match axes with
  | [] => polyZero
  | m :: ms => polyAdd (polySmul (ratPow (m.dot y) k) (legendreSolid ell m)) (spinCovariant ms k ell y)

/-! ## 3. Universal Harmonicity Proof (`Δ H^{(k,ℓ)}_y = 0` for ALL `ℓ : Nat`) -/

theorem polyAdd_assoc (f g h : Poly3) : polyAdd (polyAdd f g) h = polyAdd f (polyAdd g h) := by
  funext a b c; simp only [polyAdd]; grind

theorem polyZero_add (f : Poly3) : polyAdd polyZero f = f := by
  funext a b c; simp only [polyAdd, polyZero]; grind

theorem polySmul_zero (s : Rat) : polySmul s polyZero = polyZero := by
  funext a b c; simp only [polySmul, polyZero]; grind

theorem polySmul_add (s : Rat) (f g : Poly3) :
    polySmul s (polyAdd f g) = polyAdd (polySmul s f) (polySmul s g) := by
  funext a b c; simp only [polySmul, polyAdd]; grind

theorem polySmul_smul (s t : Rat) (f : Poly3) :
    polySmul s (polySmul t f) = polySmul (s * t) f := by
  funext a b c; simp only [polySmul]; grind

theorem lap_zero : lap polyZero = polyZero := by
  funext a b c; simp only [lap, d1, d2, d3, polyAdd, polyZero]; grind

theorem lap_add (f g : Poly3) : lap (polyAdd f g) = polyAdd (lap f) (lap g) := by
  funext a b c; simp only [lap, d1, d2, d3, polyAdd]; grind

theorem lap_smul (s : Rat) (f : Poly3) : lap (polySmul s f) = polySmul s (lap f) := by
  funext a b c; simp only [lap, d1, d2, d3, polyAdd, polySmul]; grind

theorem lap_polySumRange (n : Nat) (f : Nat → Poly3) :
    lap (polySumRange n f) = polySumRange n (fun k => lap (f k)) := by
  induction n with
  | zero => exact lap_zero
  | succ n ih => simp only [polySumRange, lap_add, ih]

theorem mulW1_smul (s : Rat) (f : Poly3) : mulW1 (polySmul s f) = polySmul s (mulW1 f) := by
  funext a b c; cases a <;> simp [mulW1, polySmul]

theorem mulW2_smul (s : Rat) (f : Poly3) : mulW2 (polySmul s f) = polySmul s (mulW2 f) := by
  funext a b c; cases b <;> simp [mulW2, polySmul]

theorem mulW3_smul (s : Rat) (f : Poly3) : mulW3 (polySmul s f) = polySmul s (mulW3 f) := by
  funext a b c; cases c <;> simp [mulW3, polySmul]

theorem mulW1_add (f g : Poly3) : mulW1 (polyAdd f g) = polyAdd (mulW1 f) (mulW1 g) := by
  funext a b c; cases a <;> (simp [mulW1, polyAdd]; try grind)

theorem mulW2_add (f g : Poly3) : mulW2 (polyAdd f g) = polyAdd (mulW2 f) (mulW2 g) := by
  funext a b c; cases b <;> (simp [mulW2, polyAdd]; try grind)

theorem mulW3_add (f g : Poly3) : mulW3 (polyAdd f g) = polyAdd (mulW3 f) (mulW3 g) := by
  funext a b c; cases c <;> (simp [mulW3, polyAdd]; try grind)

theorem mulW1_zero : mulW1 polyZero = polyZero := by
  funext a b c; cases a <;> rfl

theorem mulW2_zero : mulW2 polyZero = polyZero := by
  funext a b c; cases b <;> rfl

theorem mulW3_zero : mulW3 polyZero = polyZero := by
  funext a b c; cases c <;> rfl

theorem mulR2_smul (s : Rat) (f : Poly3) : mulR2 (polySmul s f) = polySmul s (mulR2 f) := by
  simp only [mulR2, mulW1_smul, mulW2_smul, mulW3_smul, polySmul_add]

theorem mulR2_add (f g : Poly3) : mulR2 (polyAdd f g) = polyAdd (mulR2 f) (mulR2 g) := by
  funext a b c
  simp only [mulR2, mulW1_add, mulW2_add, mulW3_add, polyAdd]
  grind

theorem mulR2_zero : mulR2 polyZero = polyZero := by
  funext a b c
  simp only [mulR2, mulW1_zero, mulW2_zero, mulW3_zero, polyAdd, polyZero]
  grind

theorem mulLin_smul (m : Vec3) (s : Rat) (f : Poly3) : mulLin m (polySmul s f) = polySmul s (mulLin m f) := by
  funext a b c
  simp only [mulLin, mulW1_smul, mulW2_smul, mulW3_smul, polyAdd, polySmul]
  grind

theorem mulLin_zero (m : Vec3) : mulLin m polyZero = polyZero := by
  funext a b c
  simp only [mulLin, mulW1_zero, mulW2_zero, mulW3_zero, polyAdd, polySmul, polyZero]
  grind

theorem dirDeriv_mulLin (m n : Vec3) (f : Poly3) :
    dirDeriv m (mulLin n f) = polyAdd (polySmul (m.dot n) f) (mulLin n (dirDeriv m f)) := by
  funext a b c
  simp only [dirDeriv, mulLin, d1, d2, d3, mulW1, mulW2, mulW3, polyAdd, polySmul, Vec3.dot]
  cases a <;> cases b <;> cases c <;> grind

theorem dirDeriv_powLin (m n : Vec3) (p : Nat) :
    dirDeriv m (powLin n p) =
      match p with
      | 0 => polyZero
      | p' + 1 => polySmul (((p' + 1 : Nat) : Rat) * m.dot n) (powLin n p') := by
  induction p with
  | zero =>
    funext a b c
    simp only [powLin, dirDeriv, d1, d2, d3, polyAdd, polySmul, polyOne, polyZero]
    grind
  | succ p ih =>
    simp only [powLin, dirDeriv_mulLin, ih]
    cases p with
    | zero =>
      rw [mulLin_zero]
      funext a b c
      simp only [polyAdd, polySmul, polyZero]
      grind
    | succ p' =>
      rw [mulLin_smul]
      funext a b c
      simp only [powLin, polyAdd, polySmul]
      grind

theorem lap_mulLin (m : Vec3) (f : Poly3) :
    lap (mulLin m f) = polyAdd (polySmul 2 (dirDeriv m f)) (mulLin m (lap f)) := by
  funext a b c
  simp only [lap, dirDeriv, mulLin, d1, d2, d3, mulW1, mulW2, mulW3, polyAdd, polySmul]
  cases a <;> cases b <;> cases c <;> grind

theorem lap_powLin (m : Vec3) (hm : m.normSq = 1) (p : Nat) :
    lap (powLin m p) =
      if 2 ≤ p then polySmul (((p : Nat) : Rat) * ((p - 1 : Nat) : Rat)) (powLin m (p - 2))
      else polyZero := by
  have hdot : m.dot m = 1 := hm
  induction p with
  | zero =>
    have h0 : ¬ (2 ≤ 0) := by omega
    simp only [h0, ↓reduceIte]
    funext a b c
    simp only [powLin, lap, d1, d2, d3, polyAdd, polyOne, polyZero]
    grind
  | succ p ih =>
    simp only [powLin, lap_mulLin, dirDeriv_powLin, ih]
    cases p with
    | zero =>
      have h0 : ¬ (2 ≤ 0) := by omega
      have h1 : ¬ (2 ≤ 1) := by omega
      simp only [h0, h1, ↓reduceIte, mulLin_zero]
      funext a b c
      simp only [polyAdd, polySmul, polyZero]; grind
    | succ p' =>
      cases p' with
      | zero =>
        have h1 : ¬ (2 ≤ 1) := by omega
        have h2 : 2 ≤ 2 := by omega
        simp only [h1, h2, ↓reduceIte, mulLin_zero, hdot]
        funext a b c
        simp only [polyAdd, polySmul, polyZero]; grind
      | succ p'' =>
        have h2a : 2 ≤ p'' + 1 + 1 := by omega
        have h2b : 2 ≤ p'' + 1 + 1 + 1 := by omega
        simp only [h2a, h2b, ↓reduceIte, mulLin_smul, hdot]
        have heq1 : (p'' + 1 + 1 + 1 - 2) = p'' + 1 := by omega
        have heq2 : (p'' + 1 + 1 - 2) = p'' := by omega
        have heq3 : (p'' + 1 + 1 + 1 - 1) = p'' + 2 := by omega
        have heq4 : (p'' + 1 + 1 - 1) = p'' + 1 := by omega
        rw [heq1, heq2, heq3, heq4]
        funext a b c
        simp only [powLin, polyAdd, polySmul]
        grind

theorem lap_mulR2 (f : Poly3) :
    lap (mulR2 f) = polyAdd (polyAdd (polySmul 6 f) (polySmul 4 (eulerOp f))) (mulR2 (lap f)) := by
  funext a b c
  simp only [lap, mulR2, eulerOp, d1, d2, d3, mulW1, mulW2, mulW3, polyAdd, polySmul]
  cases a with
  | zero =>
    cases b with
    | zero =>
      cases c with
      | zero => grind
      | succ c' => cases c' <;> grind
    | succ b' =>
      cases b' <;> cases c with
      | zero => grind
      | succ c' => cases c' <;> grind
  | succ a' =>
    cases a' <;> cases b with
    | zero =>
      cases c with
      | zero => grind
      | succ c' => cases c' <;> grind
    | succ b' =>
      cases b' <;> cases c with
      | zero => grind
      | succ c' => cases c' <;> grind

theorem eulerOp_powLin (m : Vec3) (p : Nat) :
    eulerOp (powLin m p) = polySmul (p : Rat) (powLin m p) := by
  induction p with
  | zero =>
    funext a b c
    simp only [powLin, eulerOp, polySmul, polyOne]
    cases a <;> cases b <;> cases c <;> grind
  | succ p ih =>
    funext a b c
    have h1 := congrFun (congrFun (congrFun ih (a - 1)) b) c
    have h2 := congrFun (congrFun (congrFun ih a) (b - 1)) c
    have h3 := congrFun (congrFun (congrFun ih a) b) (c - 1)
    simp only [powLin, eulerOp, mulLin, mulW1, mulW2, mulW3, polyAdd, polySmul] at h1 h2 h3 ⊢
    cases a <;> cases b <;> cases c <;> grind

theorem eulerOp_powR2 (t : Nat) (f : Poly3) (d : Nat) (hf : eulerOp f = polySmul (d : Rat) f) :
    eulerOp (powR2 t f) = polySmul ((2 * t + d : Nat) : Rat) (powR2 t f) := by
  induction t with
  | zero => simpa [powR2] using hf
  | succ t ih =>
    funext a b c
    have h1 := congrFun (congrFun (congrFun ih (a - 2)) b) c
    have h2 := congrFun (congrFun (congrFun ih a) (b - 2)) c
    have h3 := congrFun (congrFun (congrFun ih a) b) (c - 2)
    simp only [powR2, eulerOp, mulR2, mulW1, mulW2, mulW3, polyAdd, polySmul] at h1 h2 h3 ⊢
    cases a with
    | zero =>
      cases b with
      | zero =>
        cases c with
        | zero => grind
        | succ c' => cases c' <;> grind
      | succ b' =>
        cases b' <;> cases c with
        | zero => grind
        | succ c' => cases c' <;> grind
    | succ a' =>
      cases a' <;> cases b with
      | zero =>
        cases c with
        | zero => grind
        | succ c' => cases c' <;> grind
      | succ b' =>
        cases b' <;> cases c with
        | zero => grind
        | succ c' => cases c' <;> grind

/-- Master Laplacian formula on `‖w‖^{2t} (m·w)^p` for any unit axis `m` (`m·m = 1`). -/
theorem lap_powR2_powLin (m : Vec3) (hm : m.normSq = 1) (t p : Nat) :
    lap (powR2 t (powLin m p)) =
      polyAdd
        (if 1 ≤ t then polySmul ((2 * t * (2 * t + 2 * p + 1) : Nat) : Rat) (powR2 (t - 1) (powLin m p))
         else polyZero)
        (if 2 ≤ p then polySmul ((p * (p - 1) : Nat) : Rat) (powR2 t (powLin m (p - 2)))
         else polyZero) := by
  induction t with
  | zero =>
    have h0 : ¬ (1 ≤ 0) := by omega
    simp only [powR2, h0, ↓reduceIte, polyZero_add]
    rw [lap_powLin m hm p]
    by_cases hp : 2 ≤ p
    · simp only [hp, ↓reduceIte]
      funext a b c; simp only [polySmul, rat_natCast_mul]
    · simp only [hp, ↓reduceIte]
  | succ t ih =>
    simp only [powR2, lap_mulR2, eulerOp_powR2 t (powLin m p) p (eulerOp_powLin m p), ih]
    rw [mulR2_add]
    by_cases ht : 1 ≤ t
    · have ht1 : 1 ≤ t + 1 := by omega
      simp only [ht, ht1, ↓reduceIte, Nat.succ_sub_one, mulR2_smul]
      have hpow : mulR2 (powR2 (t - 1) (powLin m p)) = powR2 t (powLin m p) := by
        cases t with | zero => omega | succ t' => rfl
      rw [hpow]
      by_cases hp : 2 ≤ p
      · simp only [hp, ↓reduceIte, mulR2_smul]
        funext a b c; simp only [polyAdd, polySmul]
        have hcoef : (6 : Rat) + 4 * ((2 * t + p : Nat) : Rat) + ((2 * t * (2 * t + 2 * p + 1) : Nat) : Rat) =
            ((2 * (t + 1) * (2 * (t + 1) + 2 * p + 1) : Nat) : Rat) := by grind
        grind
      · simp only [hp, ↓reduceIte, mulR2_zero]
        funext a b c; simp only [polyAdd, polySmul, polyZero]
        have hcoef : (6 : Rat) + 4 * ((2 * t + p : Nat) : Rat) + ((2 * t * (2 * t + 2 * p + 1) : Nat) : Rat) =
            ((2 * (t + 1) * (2 * (t + 1) + 2 * p + 1) : Nat) : Rat) := by grind
        grind
    · have ht0 : t = 0 := by omega
      subst ht0
      have h10 : ¬ (1 ≤ 0) := by omega
      have h11 : 1 ≤ 1 := by omega
      simp only [h10, h11, ↓reduceIte, Nat.succ_sub_one, mulR2_zero, powR2]
      by_cases hp : 2 ≤ p
      · simp only [hp, ↓reduceIte, mulR2_smul]
        funext a b c; simp only [polyAdd, polySmul, polyZero]
        have hcoef : (6 : Rat) + 4 * ((2 * 0 + p : Nat) : Rat) =
            ((2 * 1 * (2 * 1 + 2 * p + 1) : Nat) : Rat) := by
          simp only [rat_natCast_add, rat_natCast_mul]; grind
        grind
      · simp only [hp, ↓reduceIte, mulR2_zero]
        funext a b c; simp only [polyAdd, polySmul, polyZero]
        have hcoef : (6 : Rat) + 4 * ((2 * 0 + p : Nat) : Rat) =
            ((2 * 1 * (2 * 1 + 2 * p + 1) : Nat) : Rat) := by
          simp only [rat_natCast_add, rat_natCast_mul]; grind
        grind

/-- **THEOREM 1 (Universal Harmonicity for ALL Spins `ℓ : Nat`):**
    For EVERY spin `ℓ : Nat` and EVERY unit axis `m` (`m·m = 1`), `Δ_w H̃_ℓ(m; w) = 0`. -/
theorem lap_legendreSolid_eq_zero (ell : Nat) (m : Vec3) (hm : m.normSq = 1) :
    lap (legendreSolid ell m) = polyZero := by
  have htel : ∀ k, k ≤ ell / 2 + 1 →
      polySumRange k (fun t =>
        lap (polySmul (monicLegendreCoeff ell t) (powR2 t (powLin m (ell - 2 * t))))) =
      match k with
      | 0 => polyZero
      | k' + 1 =>
        if 2 ≤ ell - 2 * k' then
          polySmul (monicLegendreCoeff ell k' * (((ell - 2 * k') * (ell - 2 * k' - 1) : Nat) : Rat))
            (powR2 k' (powLin m (ell - 2 * k' - 2)))
        else polyZero := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [polySumRange, ih (by omega), lap_smul, lap_powR2_powLin m hm k (ell - 2 * k)]
      cases k with
      | zero =>
        have h10 : ¬ (1 ≤ 0) := by omega
        simp only [h10, ↓reduceIte, polyZero_add]
        by_cases hp : 2 ≤ ell - 2 * 0
        · simp only [hp, ↓reduceIte, polySmul_smul]
        · simp only [hp, ↓reduceIte, polySmul_zero]
      | succ k' =>
        have hprev : 2 ≤ ell - 2 * k' := by omega
        have hk1 : 1 ≤ k' + 1 := by omega
        have hsub : ell - 2 * k' - 2 = ell - 2 * (k' + 1) := by omega
        have hrec := monicLegendreCoeff_recurrence ell k' (by omega)
        simp only [hprev, hk1, ↓reduceIte, Nat.succ_sub_one]
        rw [hsub]
        have hcancel :
            polyAdd
              (polySmul (monicLegendreCoeff ell k' * (((ell - 2 * k') * (ell - 2 * k' - 1) : Nat) : Rat))
                (powR2 k' (powLin m (ell - 2 * (k' + 1)))))
              (polySmul (monicLegendreCoeff ell (k' + 1))
                (polySmul ((2 * (k' + 1) * (2 * (k' + 1) + 2 * (ell - 2 * (k' + 1)) + 1) : Nat) : Rat)
                  (powR2 k' (powLin m (ell - 2 * (k' + 1)))))) = polyZero := by
          funext a b c
          simp only [polyAdd, polySmul, polyZero]
          have heq : 2 * (k' + 1) + 2 * (ell - 2 * (k' + 1)) + 1 = 2 * ell - 2 * k' - 1 := by omega
          rw [heq]
          have hc1 : (((ell - 2 * k') * (ell - 2 * k' - 1) : Nat) : Rat) =
              ((ell - 2 * k' : Nat) : Rat) * ((ell - 2 * k' - 1 : Nat) : Rat) := by grind
          have hc2 : ((2 * (k' + 1) * (2 * ell - 2 * k' - 1) : Nat) : Rat) =
              2 * ((k' + 1 : Nat) : Rat) * ((2 * ell - 2 * k' - 1 : Nat) : Rat) := by grind
          rw [hc1, hc2]
          have : monicLegendreCoeff ell k' * (((ell - 2 * k' : Nat) : Rat) * ((ell - 2 * k' - 1 : Nat) : Rat)) *
                powR2 k' (powLin m (ell - 2 * (k' + 1))) a b c +
              monicLegendreCoeff ell (k' + 1) * ((2 * ((k' + 1 : Nat) : Rat) * ((2 * ell - 2 * k' - 1 : Nat) : Rat)) *
                powR2 k' (powLin m (ell - 2 * (k' + 1))) a b c) =
              (monicLegendreCoeff ell k' * ((ell - 2 * k' : Nat) : Rat) * ((ell - 2 * k' - 1 : Nat) : Rat) +
                monicLegendreCoeff ell (k' + 1) * 2 * ((k' + 1 : Nat) : Rat) * ((2 * ell - 2 * k' - 1 : Nat) : Rat)) *
                powR2 k' (powLin m (ell - 2 * (k' + 1))) a b c := by grind
          rw [this, hrec]; grind
        rw [polySmul_add, ← polyAdd_assoc, hcancel, polyZero_add]
        by_cases hp : 2 ≤ ell - 2 * (k' + 1)
        · simp only [hp, ↓reduceIte, polySmul_smul]
        · simp only [hp, ↓reduceIte, polySmul_zero]
  unfold legendreSolid
  rw [lap_polySumRange, htel (ell / 2 + 1) (Nat.le_refl _)]
  have hlast : ¬ (2 ≤ ell - 2 * (ell / 2)) := by omega
  simp only [hlast, ↓reduceIte]

/-- **COROLLARY (Multi-Covariant Harmonicity for Rational Unit Axis Families):**
    For ANY finite family of rational unit axes `axes : List Vec3` (e.g., `O_h` `E_3`; real unit
    axes such as `I_h` `M_6` follow on paper by polynomial density in `S^2`), ANY `k, ℓ : Nat`,
    and ANY `y : Vec3`, `Δ_w H^{(k,ℓ)}_y(w) = 0`. -/
theorem lap_spinCovariant_eq_zero (axes : List Vec3)
    (hunit : ∀ m, m ∈ axes → m.normSq = 1) (k ell : Nat) (y : Vec3) :
    lap (spinCovariant axes k ell y) = polyZero := by
  induction axes with
  | nil => exact lap_zero
  | cons m ms ih =>
    simp only [spinCovariant, lap_add, lap_smul]
    rw [lap_legendreSolid_eq_zero ell m (hunit m (List.mem_cons_self ..)), polySmul_zero]
    rw [ih (fun u hu => hunit u (List.mem_cons_of_mem m hu)), polyZero_add]

/-! ## 4. Exact Bombieri Inner Product & Universal Reproducing Kernel Theorem -/

/-- Sum of `F a b c` over all monomials `a + b + c = d`. -/
def sumDeg (d : Nat) (F : Nat → Nat → Nat → Rat) : Rat :=
  sumRange (d + 1) (fun a => sumRange (d + 1 - a) (fun b => F a b (d - a - b)))

theorem sumDeg_add (d : Nat) (F G : Nat → Nat → Nat → Rat) :
    sumDeg d (fun a b c => F a b c + G a b c) = sumDeg d F + sumDeg d G := by
  unfold sumDeg
  rw [← sumRange_add]
  apply sumRange_congr
  intro a _
  rw [← sumRange_add]

theorem sumDeg_mul_left (d : Nat) (s : Rat) (F : Nat → Nat → Nat → Rat) :
    sumDeg d (fun a b c => s * F a b c) = s * sumDeg d F := by
  unfold sumDeg
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro a _
  rw [← sumRange_mul_left]

theorem sumDeg_congr (d : Nat) (F G : Nat → Nat → Nat → Rat)
    (h : ∀ a b c, a + b + c = d → F a b c = G a b c) : sumDeg d F = sumDeg d G := by
  unfold sumDeg
  apply sumRange_congr
  intro a ha
  apply sumRange_congr
  intro b hb
  exact h a b (d - a - b) (by omega)

theorem sumRange_shift_zero (n : Nat) (f : Nat → Rat) (h0 : f 0 = 0) :
    sumRange (n + 1) f = sumRange n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumRange, h0]; grind
  | succ n ih =>
    rw [sumRange_succ, ih, sumRange_succ]

theorem sumDeg_shift1 (d : Nat) (G : Nat → Nat → Nat → Rat) :
    sumDeg (d + 1) (fun a b c => match a with | 0 => 0 | a' + 1 => G a' b c) = sumDeg d G := by
  unfold sumDeg
  rw [sumRange_shift_zero (d + 1) _ (by exact sumRange_zero_fn _)]
  apply sumRange_congr
  intro a ha
  have h1 : d + 1 + 1 - (a + 1) = d + 1 - a := by omega
  rw [h1]
  apply sumRange_congr
  intro b hb
  have h2 : d + 1 - (a + 1) - b = d - a - b := by omega
  rw [h2]

theorem sumDeg_shift2 (d : Nat) (G : Nat → Nat → Nat → Rat) :
    sumDeg (d + 1) (fun a b c => match b with | 0 => 0 | b' + 1 => G a b' c) = sumDeg d G := by
  unfold sumDeg
  rw [sumRange_succ]
  have hlast : sumRange (d + 1 + 1 - (d + 1))
      (fun b => match b with | 0 => 0 | b' + 1 => G (d + 1) b' (d + 1 - (d + 1) - b)) = 0 := by
    have h1 : d + 1 + 1 - (d + 1) = 1 := by omega
    rw [h1]; simp [sumRange]; grind
  rw [hlast]
  rw [Rat.add_zero]
  apply sumRange_congr
  intro a ha
  have h1 : d + 1 + 1 - a = (d + 1 - a) + 1 := by omega
  rw [h1]
  rw [sumRange_shift_zero (d + 1 - a)
    (fun b => match b with | 0 => 0 | b' + 1 => G a b' (d + 1 - a - b)) rfl]
  apply sumRange_congr
  intro b hb
  have h2 : d + 1 - a - (b + 1) = d - a - b := by omega
  rw [h2]

theorem sumDeg_shift3 (d : Nat) (G : Nat → Nat → Nat → Rat) :
    sumDeg (d + 1) (fun a b c => match c with | 0 => 0 | c' + 1 => G a b c') = sumDeg d G := by
  unfold sumDeg
  rw [sumRange_succ]
  have hlast : sumRange (d + 1 + 1 - (d + 1))
      (fun b => match d + 1 - (d + 1) - b with | 0 => 0 | c' + 1 => G (d + 1) b c') = 0 := by
    have h1 : d + 1 + 1 - (d + 1) = 1 := by omega
    rw [h1]; simp [sumRange]; grind
  rw [hlast]
  rw [Rat.add_zero]
  apply sumRange_congr
  intro a ha
  have h1 : d + 1 + 1 - a = (d + 1 - a) + 1 := by omega
  rw [h1, sumRange_succ]
  dsimp only
  have hz : (match d + 1 - a - (d + 1 - a) with | 0 => (0 : Rat) | c' + 1 => G a (d + 1 - a) c') = 0 := by
    have h0 : d + 1 - a - (d + 1 - a) = 0 := by omega
    rw [h0]
  rw [hz]
  rw [Rat.add_zero]
  apply sumRange_congr
  intro b hb
  have h2 : d + 1 - a - b = (d - a - b) + 1 := by omega
  rw [h2]

/-- Exact Bombieri inner product on degree-`d` homogeneous polynomials in `ℚ[w₁, w₂, w₃]`:
    `⟨f, g⟩_{B,d} = (1 / d!) ∑_{a+b+c=d} a! b! c! · f_{a,b,c} · g_{a,b,c}`. -/
def bombieri (d : Nat) (f g : Poly3) : Rat :=
  (1 / (natFact d : Rat)) *
    sumDeg d (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * f a b c * g a b c)

/-- Evaluation of the degree-`d` homogeneous part of `g` at `m : Vec3`. -/
def evalPoly (d : Nat) (g : Poly3) (m : Vec3) : Rat :=
  sumDeg d (fun a b c => g a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c)

theorem bombieri_add_left (d : Nat) (f1 f2 g : Poly3) :
    bombieri d (polyAdd f1 f2) g = bombieri d f1 g + bombieri d f2 g := by
  unfold bombieri
  have h : sumDeg d (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * (f1 a b c + f2 a b c) * g a b c) =
      sumDeg d (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * f1 a b c * g a b c +
        ((natFact a * natFact b * natFact c : Nat) : Rat) * f2 a b c * g a b c) := by
    apply sumDeg_congr; intro a b c _; grind
  simp only [polyAdd]
  rw [h, sumDeg_add]
  grind

theorem bombieri_add_right (d : Nat) (f g1 g2 : Poly3) :
    bombieri d f (polyAdd g1 g2) = bombieri d f g1 + bombieri d f g2 := by
  unfold bombieri
  have h : sumDeg d (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * f a b c * (g1 a b c + g2 a b c)) =
      sumDeg d (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * f a b c * g1 a b c +
        ((natFact a * natFact b * natFact c : Nat) : Rat) * f a b c * g2 a b c) := by
    apply sumDeg_congr; intro a b c _; grind
  simp only [polyAdd]
  rw [h, sumDeg_add]
  grind

theorem bombieri_smul_left (d : Nat) (s : Rat) (f g : Poly3) :
    bombieri d (polySmul s f) g = s * bombieri d f g := by
  unfold bombieri
  have h : sumDeg d (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * (s * f a b c) * g a b c) =
      sumDeg d (fun a b c => s * (((natFact a * natFact b * natFact c : Nat) : Rat) * f a b c * g a b c)) := by
    apply sumDeg_congr; intro a b c _; grind
  simp only [polySmul]
  rw [h, sumDeg_mul_left]
  grind

theorem bombieri_smul_right (d : Nat) (s : Rat) (f g : Poly3) :
    bombieri d f (polySmul s g) = s * bombieri d f g := by
  unfold bombieri
  have h : sumDeg d (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * f a b c * (s * g a b c)) =
      sumDeg d (fun a b c => s * (((natFact a * natFact b * natFact c : Nat) : Rat) * f a b c * g a b c)) := by
    apply sumDeg_congr; intro a b c _; grind
  simp only [polySmul]
  rw [h, sumDeg_mul_left]
  grind

theorem bombieri_zero_left (d : Nat) (g : Poly3) : bombieri d polyZero g = 0 := by
  unfold bombieri
  have h : sumDeg d (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * polyZero a b c * g a b c) =
      sumDeg d (fun _ _ _ => 0) := by
    apply sumDeg_congr; intro a b c _; simp [polyZero]
  rw [h]; unfold sumDeg
  rw [sumRange_congr (fun a _ => sumRange_zero_fn (d + 1 - a)), sumRange_zero_fn]; grind

theorem bombieri_zero_right (d : Nat) (f : Poly3) : bombieri d f polyZero = 0 := by
  unfold bombieri
  have h : sumDeg d (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * f a b c * polyZero a b c) =
      sumDeg d (fun _ _ _ => 0) := by
    apply sumDeg_congr; intro a b c _; simp [polyZero]
  rw [h]; unfold sumDeg
  rw [sumRange_congr (fun a _ => sumRange_zero_fn (d + 1 - a)), sumRange_zero_fn]; grind

theorem bombieri_polySumRange_left (d n : Nat) (f : Nat → Poly3) (g : Poly3) :
    bombieri d (polySumRange n f) g = sumRange n (fun k => bombieri d (f k) g) := by
  induction n with
  | zero => exact bombieri_zero_left d g
  | succ n ih => simp only [polySumRange, sumRange_succ, bombieri_add_left, ih]

theorem inv_fact_succ (d : Nat) :
    (1 : Rat) / (natFact (d + 1) : Rat) = (1 / ((d + 1 : Nat) : Rat)) * (1 / (natFact d : Rat)) := by
  have hd1 : ((d + 1 : Nat) : Rat) ≠ 0 := by
    have := rat_ofNat_pos (Nat.succ_pos d); grind
  have hfd : (natFact d : Rat) ≠ 0 := natFact_ne_zero_rat d
  have hfc : (natFact (d + 1) : Rat) = ((d + 1 : Nat) : Rat) * (natFact d : Rat) := by
    simp only [natFact]; grind
  rw [hfc, Rat.div_def, Rat.div_def, Rat.div_def, rat_inv_mul_eq hd1 hfd]
  grind

/-- Coordinate adjointness of `w_i` and `∂/∂w_i` under the Bombieri inner product. -/
theorem bombieri_mulW1 (d : Nat) (f g : Poly3) :
    bombieri (d + 1) (mulW1 f) g = (1 / ((d + 1 : Nat) : Rat)) * bombieri d f (d1 g) := by
  unfold bombieri
  have hshift : sumDeg (d + 1) (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * mulW1 f a b c * g a b c) =
      sumDeg (d + 1) (fun a b c => match a with
        | 0 => 0
        | a' + 1 => ((natFact a' * natFact b * natFact c : Nat) : Rat) * f a' b c * d1 g a' b c) := by
    apply sumDeg_congr; intro a b c _
    cases a with
    | zero => simp [mulW1]
    | succ a' =>
      simp only [mulW1, d1, natFact]
      have hcast : ((( (a' + 1) * natFact a' * natFact b * natFact c : Nat)) : Rat) =
          ((a' + 1 : Nat) : Rat) * ((natFact a' * natFact b * natFact c : Nat) : Rat) := by grind
      rw [hcast]; grind
  rw [hshift, sumDeg_shift1, inv_fact_succ]; grind

theorem bombieri_mulW2 (d : Nat) (f g : Poly3) :
    bombieri (d + 1) (mulW2 f) g = (1 / ((d + 1 : Nat) : Rat)) * bombieri d f (d2 g) := by
  unfold bombieri
  have hshift : sumDeg (d + 1) (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * mulW2 f a b c * g a b c) =
      sumDeg (d + 1) (fun a b c => match b with
        | 0 => 0
        | b' + 1 => ((natFact a * natFact b' * natFact c : Nat) : Rat) * f a b' c * d2 g a b' c) := by
    apply sumDeg_congr; intro a b c _
    cases b with
    | zero => simp [mulW2]
    | succ b' =>
      simp only [mulW2, d2, natFact]
      have hcast : (((natFact a * ((b' + 1) * natFact b') * natFact c : Nat)) : Rat) =
          ((b' + 1 : Nat) : Rat) * ((natFact a * natFact b' * natFact c : Nat) : Rat) := by grind
      rw [hcast]; grind
  rw [hshift, sumDeg_shift2, inv_fact_succ]; grind

theorem bombieri_mulW3 (d : Nat) (f g : Poly3) :
    bombieri (d + 1) (mulW3 f) g = (1 / ((d + 1 : Nat) : Rat)) * bombieri d f (d3 g) := by
  unfold bombieri
  have hshift : sumDeg (d + 1) (fun a b c => ((natFact a * natFact b * natFact c : Nat) : Rat) * mulW3 f a b c * g a b c) =
      sumDeg (d + 1) (fun a b c => match c with
        | 0 => 0
        | c' + 1 => ((natFact a * natFact b * natFact c' : Nat) : Rat) * f a b c' * d3 g a b c') := by
    apply sumDeg_congr; intro a b c _
    cases c with
    | zero => simp [mulW3]
    | succ c' =>
      simp only [mulW3, d3, natFact]
      have hcast : (((natFact a * natFact b * ((c' + 1) * natFact c') : Nat)) : Rat) =
          ((c' + 1 : Nat) : Rat) * ((natFact a * natFact b * natFact c' : Nat) : Rat) := by grind
      rw [hcast]; grind
  rw [hshift, sumDeg_shift3, inv_fact_succ]; grind

/-- Linear-form adjointness: `⟨(m·w) f, g⟩_{B,d+1} = 1/(d+1) ⟨f, D_m g⟩_{B,d}`. -/
theorem bombieri_mulLin (d : Nat) (m : Vec3) (f g : Poly3) :
    bombieri (d + 1) (mulLin m f) g = (1 / ((d + 1 : Nat) : Rat)) * bombieri d f (dirDeriv m g) := by
  simp only [mulLin, dirDeriv, bombieri_add_left, bombieri_add_right,
    bombieri_smul_left, bombieri_smul_right, bombieri_mulW1, bombieri_mulW2, bombieri_mulW3]
  grind

/-- Exact adjointness of `‖w‖²` and `Δ_w`: `⟨‖w‖² f, g⟩_{B,d+2} = 1/((d+2)(d+1)) ⟨f, Δg⟩_{B,d}`. -/
theorem bombieri_mulR2 (d : Nat) (f g : Poly3) :
    bombieri (d + 2) (mulR2 f) g =
      (1 / ((d + 2 : Nat) : Rat)) * (1 / ((d + 1 : Nat) : Rat)) * bombieri d f (lap g) := by
  simp only [mulR2, lap, bombieri_add_left, bombieri_add_right,
    bombieri_mulW1, bombieri_mulW2, bombieri_mulW3]
  grind

/-- Any harmonic polynomial is Bombieri-orthogonal to every multiple of `‖w‖²`. -/
theorem bombieri_mulR2_eq_zero_of_lap (d : Nat) (f g : Poly3) (hg : lap g = polyZero) :
    bombieri (d + 2) (mulR2 f) g = 0 := by
  rw [bombieri_mulR2, hg, bombieri_zero_right]; grind

/-- Euler evaluation identity: `evalPoly d (D_m g) m = (d + 1) · evalPoly (d + 1) g m`. -/
theorem evalPoly_dirDeriv (d : Nat) (g : Poly3) (m : Vec3) :
    evalPoly d (dirDeriv m g) m = ((d + 1 : Nat) : Rat) * evalPoly (d + 1) g m := by
  unfold evalPoly
  have hsplit :
      sumDeg d (fun a b c => dirDeriv m g a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c) =
      sumDeg d (fun a b c => ((a + 1 : Nat) : Rat) * g (a + 1) b c * ratPow m.x (a + 1) * ratPow m.y b * ratPow m.z c) +
      sumDeg d (fun a b c => ((b + 1 : Nat) : Rat) * g a (b + 1) c * ratPow m.x a * ratPow m.y (b + 1) * ratPow m.z c) +
      sumDeg d (fun a b c => ((c + 1 : Nat) : Rat) * g a b (c + 1) * ratPow m.x a * ratPow m.y b * ratPow m.z (c + 1)) := by
    rw [← sumDeg_add, ← sumDeg_add]
    apply sumDeg_congr; intro a b c _
    simp only [dirDeriv, d1, d2, d3, polyAdd, polySmul, ratPow_succ]
    grind
  rw [hsplit]
  have hs1 : sumDeg d (fun a b c => ((a + 1 : Nat) : Rat) * g (a + 1) b c * ratPow m.x (a + 1) * ratPow m.y b * ratPow m.z c) =
      sumDeg (d + 1) (fun a b c => (a : Rat) * g a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c) := by
    rw [← sumDeg_shift1]
    apply sumDeg_congr; intro a b c _
    cases a with | zero => grind | succ a' => rfl
  have hs2 : sumDeg d (fun a b c => ((b + 1 : Nat) : Rat) * g a (b + 1) c * ratPow m.x a * ratPow m.y (b + 1) * ratPow m.z c) =
      sumDeg (d + 1) (fun a b c => (b : Rat) * g a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c) := by
    rw [← sumDeg_shift2]
    apply sumDeg_congr; intro a b c _
    cases b with | zero => grind | succ b' => rfl
  have hs3 : sumDeg d (fun a b c => ((c + 1 : Nat) : Rat) * g a b (c + 1) * ratPow m.x a * ratPow m.y b * ratPow m.z (c + 1)) =
      sumDeg (d + 1) (fun a b c => (c : Rat) * g a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c) := by
    rw [← sumDeg_shift3]
    apply sumDeg_congr; intro a b c _
    cases c with | zero => grind | succ c' => rfl
  rw [hs1, hs2, hs3, ← sumDeg_add, ← sumDeg_add, ← sumDeg_mul_left]
  apply sumDeg_congr
  intro a b c habc
  have hc : ((a : Rat) + (b : Rat) + (c : Rat)) = ((d + 1 : Nat) : Rat) := by
    rw [← rat_natCast_add, ← rat_natCast_add, habc]
  have hre : (a : Rat) * g a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c +
      (b : Rat) * g a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c +
      (c : Rat) * g a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c =
      ((a : Rat) + (b : Rat) + (c : Rat)) * (g a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c) := by grind
  rw [hre, hc]

/-- Exact Bombieri reproducing property of `(m·w)^d`: `⟨(m·w)^d, g⟩_{B,d} = g_d(m)`. -/
theorem bombieri_powLin_eq_evalPoly (d : Nat) (m : Vec3) (g : Poly3) :
    bombieri d (powLin m d) g = evalPoly d g m := by
  induction d generalizing g with
  | zero =>
    simp only [bombieri, evalPoly, sumDeg, sumRange, powLin, polyOne, natFact, ratPow]
    have h0 : (0 - 0 - 0 : Nat) = 0 := rfl
    rw [h0]
    simp only [natFact, ratPow]
    grind
  | succ d ih =>
    rw [powLin, bombieri_mulLin, ih, evalPoly_dirDeriv]
    have hd1 : ((d + 1 : Nat) : Rat) ≠ 0 := by
      have := rat_ofNat_pos (Nat.succ_pos d); grind
    rw [Rat.div_def]
    have hre : 1 * ((d + 1 : Nat) : Rat)⁻¹ * (((d + 1 : Nat) : Rat) * evalPoly (d + 1) g m) =
        (((d + 1 : Nat) : Rat)⁻¹ * ((d + 1 : Nat) : Rat)) * evalPoly (d + 1) g m := by grind
    rw [hre, Rat.inv_mul_cancel _ hd1]; grind

theorem evalPoly_add (d : Nat) (f g : Poly3) (m : Vec3) :
    evalPoly d (polyAdd f g) m = evalPoly d f m + evalPoly d g m := by
  unfold evalPoly
  have h : sumDeg d (fun a b c => (f a b c + g a b c) * ratPow m.x a * ratPow m.y b * ratPow m.z c) =
      sumDeg d (fun a b c => f a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c +
        g a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c) := by
    apply sumDeg_congr; intro a b c _; grind
  simp only [polyAdd]; rw [h, sumDeg_add]

theorem evalPoly_smul (d : Nat) (s : Rat) (f : Poly3) (m : Vec3) :
    evalPoly d (polySmul s f) m = s * evalPoly d f m := by
  unfold evalPoly
  have h : sumDeg d (fun a b c => (s * f a b c) * ratPow m.x a * ratPow m.y b * ratPow m.z c) =
      sumDeg d (fun a b c => s * (f a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c)) := by
    apply sumDeg_congr; intro a b c _; grind
  simp only [polySmul]; rw [h, sumDeg_mul_left]

theorem evalPoly_zero (d : Nat) (m : Vec3) : evalPoly d polyZero m = 0 := by
  unfold evalPoly
  have h : sumDeg d (fun a b c => polyZero a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c) =
      sumDeg d (fun _ _ _ => 0) := by
    apply sumDeg_congr; intro a b c _; simp [polyZero]
  rw [h]; unfold sumDeg
  rw [sumRange_congr (fun a _ => sumRange_zero_fn (d + 1 - a)), sumRange_zero_fn]

theorem evalPoly_polySumRange (d n : Nat) (f : Nat → Poly3) (m : Vec3) :
    evalPoly d (polySumRange n f) m = sumRange n (fun k => evalPoly d (f k) m) := by
  induction n with
  | zero => exact evalPoly_zero d m
  | succ n ih => simp only [polySumRange, sumRange_succ, evalPoly_add, ih]

theorem evalPoly_mulW1 (d : Nat) (f : Poly3) (m : Vec3) :
    evalPoly (d + 1) (mulW1 f) m = m.x * evalPoly d f m := by
  unfold evalPoly
  have h : sumDeg (d + 1) (fun a b c => mulW1 f a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c) =
      sumDeg (d + 1) (fun a b c => match a with
        | 0 => 0
        | a' + 1 => m.x * (f a' b c * ratPow m.x a' * ratPow m.y b * ratPow m.z c)) := by
    apply sumDeg_congr; intro a b c _
    cases a with
    | zero => simp [mulW1]
    | succ a' => simp only [mulW1, ratPow_succ]; grind
  rw [h, sumDeg_shift1, sumDeg_mul_left]

theorem evalPoly_mulW2 (d : Nat) (f : Poly3) (m : Vec3) :
    evalPoly (d + 1) (mulW2 f) m = m.y * evalPoly d f m := by
  unfold evalPoly
  have h : sumDeg (d + 1) (fun a b c => mulW2 f a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c) =
      sumDeg (d + 1) (fun a b c => match b with
        | 0 => 0
        | b' + 1 => m.y * (f a b' c * ratPow m.x a * ratPow m.y b' * ratPow m.z c)) := by
    apply sumDeg_congr; intro a b c _
    cases b with
    | zero => simp [mulW2]
    | succ b' => simp only [mulW2, ratPow_succ]; grind
  rw [h, sumDeg_shift2, sumDeg_mul_left]

theorem evalPoly_mulW3 (d : Nat) (f : Poly3) (m : Vec3) :
    evalPoly (d + 1) (mulW3 f) m = m.z * evalPoly d f m := by
  unfold evalPoly
  have h : sumDeg (d + 1) (fun a b c => mulW3 f a b c * ratPow m.x a * ratPow m.y b * ratPow m.z c) =
      sumDeg (d + 1) (fun a b c => match c with
        | 0 => 0
        | c' + 1 => m.z * (f a b c' * ratPow m.x a * ratPow m.y b * ratPow m.z c')) := by
    apply sumDeg_congr; intro a b c _
    cases c with
    | zero => simp [mulW3]
    | succ c' => simp only [mulW3, ratPow_succ]; grind
  rw [h, sumDeg_shift3, sumDeg_mul_left]

theorem evalPoly_mulLin (d : Nat) (n : Vec3) (f : Poly3) (m : Vec3) :
    evalPoly (d + 1) (mulLin n f) m = n.dot m * evalPoly d f m := by
  simp only [mulLin, evalPoly_add, evalPoly_smul, evalPoly_mulW1, evalPoly_mulW2, evalPoly_mulW3, Vec3.dot]
  grind

theorem evalPoly_mulR2 (d : Nat) (f : Poly3) (m : Vec3) :
    evalPoly (d + 2) (mulR2 f) m = m.normSq * evalPoly d f m := by
  simp only [mulR2, evalPoly_add, evalPoly_mulW1, evalPoly_mulW2, evalPoly_mulW3, Vec3.normSq, Vec3.dot]
  grind

theorem evalPoly_powLin (p : Nat) (n m : Vec3) :
    evalPoly p (powLin n p) m = ratPow (n.dot m) p := by
  induction p with
  | zero =>
    simp only [evalPoly, sumDeg, sumRange, powLin, polyOne, ratPow]
    have h0 : (0 - 0 - 0 : Nat) = 0 := rfl
    rw [h0]
    simp only [ratPow]
    grind
  | succ p ih =>
    rw [powLin, evalPoly_mulLin, ih, ratPow_succ]

theorem evalPoly_powR2 (t p : Nat) (f : Poly3) (m : Vec3) :
    evalPoly (2 * t + p) (powR2 t f) m = ratPow m.normSq t * evalPoly p f m := by
  induction t with
  | zero => simp [powR2, ratPow]
  | succ t ih =>
    have hdeg : 2 * (t + 1) + p = (2 * t + p) + 2 := by omega
    rw [hdeg, powR2, evalPoly_mulR2, ih, ratPow_succ]
    grind

theorem evalPoly_legendreSolid (ell : Nat) (n m : Vec3) (hm : m.normSq = 1) :
    evalPoly ell (legendreSolid ell n) m = monicLegendreEval ell (m.dot n) := by
  unfold legendreSolid monicLegendreEval
  rw [evalPoly_polySumRange]
  apply sumRange_congr
  intro t ht
  have hdeg : ell = 2 * t + (ell - 2 * t) := by omega
  rw [evalPoly_smul]
  have hterm : evalPoly ell (powR2 t (powLin n (ell - 2 * t))) m =
      evalPoly (2 * t + (ell - 2 * t)) (powR2 t (powLin n (ell - 2 * t))) m := by rw [← hdeg]
  rw [hterm, evalPoly_powR2, hm, ratPow_one_base, evalPoly_powLin]
  have hdot : n.dot m = m.dot n := by simp only [Vec3.dot]; grind
  rw [hdot]; grind

/-- **THEOREM 2 (Universal Pure-ℚ Bombieri Reproducing Kernel for ALL Spins `ℓ : Nat`):**
    For EVERY `ℓ : Nat` and ANY unit vectors `m, n` (`m·m = 1`, `n·n = 1`):
    `⟨H̃_ℓ(m; ·), H̃_ℓ(n; ·)⟩_{B,ℓ} = P̃_ℓ(m · n)`. -/
theorem bombieri_legendreSolid_eq_monicLegendre (ell : Nat) (m n : Vec3)
    (hm : m.normSq = 1) (hn : n.normSq = 1) :
    bombieri ell (legendreSolid ell m) (legendreSolid ell n) = monicLegendreEval ell (m.dot n) := by
  have hlap : lap (legendreSolid ell n) = polyZero := lap_legendreSolid_eq_zero ell n hn
  have hterms : ∀ t, t < ell / 2 + 1 →
      bombieri ell (polySmul (monicLegendreCoeff ell t) (powR2 t (powLin m (ell - 2 * t))))
        (legendreSolid ell n) =
      if t == 0 then evalPoly ell (legendreSolid ell n) m else 0 := by
    intro t ht
    cases t with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, monicLegendreCoeff_zero, Nat.mul_zero, Nat.sub_zero,
        powR2, bombieri_smul_left, bombieri_powLin_eq_evalPoly]
      grind
    | succ t' =>
      have hdeg : ell = (ell - 2) + 2 := by omega
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, powR2, bombieri_smul_left]
      have hbz : bombieri ell (mulR2 (powR2 t' (powLin m (ell - 2 * (t' + 1))))) (legendreSolid ell n) =
          bombieri ((ell - 2) + 2) (mulR2 (powR2 t' (powLin m (ell - 2 * (t' + 1))))) (legendreSolid ell n) := by
        rw [← hdeg]
      rw [hbz, bombieri_mulR2_eq_zero_of_lap (ell - 2) _ _ hlap]
      grind
  have hsum : ∀ k, 1 ≤ k → k ≤ ell / 2 + 1 →
      sumRange k (fun t => bombieri ell (polySmul (monicLegendreCoeff ell t)
        (powR2 t (powLin m (ell - 2 * t)))) (legendreSolid ell n)) =
      evalPoly ell (legendreSolid ell n) m := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k' ih =>
      cases k' with
      | zero =>
        rw [sumRange_succ, sumRange_zero, hterms 0 (by omega)]
        simp; grind
      | succ k'' =>
        rw [sumRange_succ, ih (by omega) (by omega), hterms (k'' + 1) (by omega)]
        simp; grind
  have hleft : bombieri ell (legendreSolid ell m) (legendreSolid ell n) =
      sumRange (ell / 2 + 1) (fun t => bombieri ell (polySmul (monicLegendreCoeff ell t)
        (powR2 t (powLin m (ell - 2 * t)))) (legendreSolid ell n)) := by
    unfold legendreSolid
    exact bombieri_polySumRange_left ell (ell / 2 + 1) _ _
  rw [hleft, hsum (ell / 2 + 1) (by omega) (Nat.le_refl _)]
  exact evalPoly_legendreSolid ell n m hm

/-- Clean non-nested inner sum over `axes2`. -/
def axisInnerSum (m1 : Vec3) (axes2 : List Vec3) (k1 k2 ell : Nat) (y z : Vec3) (R : Mat3) : Rat :=
  match axes2 with
  | [] => 0
  | m2 :: ms2 =>
    ratPow (m1.dot y) k1 * ratPow (m2.dot z) k2 * monicLegendreEval ell (m1.dot (R.mulVec m2)) +
      axisInnerSum m1 ms2 k1 k2 ell y z R

def axisDoubleSum (axes1 axes2 : List Vec3) (k1 k2 ell : Nat) (y z : Vec3) (R : Mat3) : Rat :=
  match axes1 with
  | [] => 0
  | m1 :: ms1 => axisInnerSum m1 axes2 k1 k2 ell y z R + axisDoubleSum ms1 axes2 k1 k2 ell y z R

/-- Rotated covariant `π_ℓ(R) H^{(k,ℓ)}_z(w) = ∑_{m ∈ axes} (m·z)^k H̃_ℓ(R m; w)`. -/
def rotSpinCovariant (axes : List Vec3) (k ell : Nat) (z : Vec3) (R : Mat3) : Poly3 :=
  match axes with
  | [] => polyZero
  | m :: ms => polyAdd (polySmul (ratPow (m.dot z) k) (legendreSolid ell (R.mulVec m))) (rotSpinCovariant ms k ell z R)

theorem bombieri_legendre_rotSpinCovariant (m1 : Vec3) (hm1 : m1.normSq = 1)
    (axes2 : List Vec3) (R : Mat3) (hunit2 : ∀ m, m ∈ axes2 → (R.mulVec m).normSq = 1)
    (k1 k2 ell : Nat) (y z : Vec3) :
    bombieri ell (polySmul (ratPow (m1.dot y) k1) (legendreSolid ell m1))
      (rotSpinCovariant axes2 k2 ell z R) =
    axisInnerSum m1 axes2 k1 k2 ell y z R := by
  induction axes2 with
  | nil => simp [rotSpinCovariant, axisInnerSum, bombieri_zero_right]
  | cons m2 ms2 ih =>
    simp only [rotSpinCovariant, axisInnerSum, bombieri_add_right, bombieri_smul_left, bombieri_smul_right]
    rw [bombieri_legendreSolid_eq_monicLegendre ell m1 (R.mulVec m2) hm1 (hunit2 m2 (List.mem_cons_self ..))]
    have ih' := ih (fun u hu => hunit2 u (List.mem_cons_of_mem m2 hu))
    simp only [bombieri_smul_left] at ih'
    rw [← ih']
    grind

/-- **THEOREM 3 (Multi-Covariant Pure-ℚ Bombieri Reproducing Kernel):**
    For ANY finite rational unit-axis family `axes : List Vec3` (e.g., `O_h` `E_3`; real unit
    axes such as `I_h` `M_6` and real rotations `R ∈ SO(3)` follow on paper by polynomial density),
    ANY rational matrix `R : Mat3` preserving unit length of axes (where `rotSpinCovariant` acts
    directly on axes via `R.mulVec m`, equivalent to `g(R^T w)` for orthogonal `R`),
    ANY `k1, k2, ℓ : Nat`, and ANY `y, z : Vec3`:
    `⟨H^{(k1,ℓ)}_y, rotSpinCovariant(R) H^{(k2,ℓ)}_z⟩_{B,ℓ} = ∑_{i,j} (m_i·y)^{k1} (m_j·z)^{k2} P̃_ℓ(m_i · R m_j)`. -/
theorem bombieri_spinCovariant_eq_legendre
    (axes : List Vec3) (R : Mat3)
    (hunit : ∀ m, m ∈ axes → m.normSq = 1)
    (hrot : ∀ m, m ∈ axes → (R.mulVec m).normSq = 1)
    (k1 k2 ell : Nat) (y z : Vec3) :
    bombieri ell (spinCovariant axes k1 ell y) (rotSpinCovariant axes k2 ell z R) =
      axisDoubleSum axes axes k1 k2 ell y z R := by
  suffices ∀ a1, (∀ m, m ∈ a1 → m.normSq = 1) →
      bombieri ell (spinCovariant a1 k1 ell y) (rotSpinCovariant axes k2 ell z R) =
        axisDoubleSum a1 axes k1 k2 ell y z R from this axes hunit
  intro a1 ha1
  induction a1 with
  | nil => simp [spinCovariant, axisDoubleSum, bombieri_zero_left]
  | cons m1 ms1 ih =>
    simp only [spinCovariant, axisDoubleSum, bombieri_add_left]
    rw [bombieri_legendre_rotSpinCovariant m1 (ha1 m1 (List.mem_cons_self ..)) axes R hrot k1 k2 ell y z]
    rw [ih (fun u hu => ha1 u (List.mem_cons_of_mem m1 hu))]

end Tao102b

namespace Tao102b

/-! ## Factor-2 Gaussian Rescaling & Exact `O_h` Spin-1 Normalization (`H^{(1,1)}_y(w) = 2(y·w)`) -/

/-- Exact rational exponent identity for the rescaled Gaussian kernel
    `ψ(y) = φ(2 s y) exp(-2 s² ‖y‖²)`: under `Z = 2 s y - s x`,
    `2 s² ‖y‖² + 2 s² ‖y - x‖² = s² ‖x‖² + ‖2 s y - s x‖²`.
    Hence `exp(-2 s² ‖y‖²) exp(-2 s² ‖y - x‖²) = exp(-s² ‖x‖²) exp(-‖Z‖²)`
    with `Z ~ N(0, I/2)` (exact factor 2!). -/
theorem gaussian_factor2_exponent_identity (s : Rat) (y x : Vec3) :
    let Z : Vec3 := ⟨2 * s * y.x - s * x.x, 2 * s * y.y - s * x.y, 2 * s * y.z - s * x.z⟩
    let d : Vec3 := ⟨y.x - x.x, y.y - x.y, y.z - x.z⟩
    2 * (s * s) * y.normSq + 2 * (s * s) * d.normSq = (s * s) * x.normSq + Z.normSq := by
  simp only [Vec3.normSq, Vec3.dot]
  grind

/-- The 6 signed octahedral vertices `±e_1, ±e_2, ±e_3 ∈ ℤ^3 ⊂ ℚ^3`. -/
def ohVerts6 : List Vec3 :=
  [⟨1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, -1⟩]

def mat3Id : Mat3 := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

theorem mat3Id_mulVec (v : Vec3) : mat3Id.mulVec v = v := by
  cases v with
  | mk x y z =>
    simp only [mat3Id, Mat3.mulVec, Vec3.dot]
    congr 1 <;> grind

theorem ohVerts6_unit : ∀ m, m ∈ ohVerts6 → m.normSq = 1 := by
  intro m hm
  simp only [ohVerts6, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [Vec3.normSq, Vec3.dot]; grind)

theorem monicLegendreEval_one (x : Rat) : monicLegendreEval 1 x = x := by
  have h0 : monicLegendreCoeff 1 0 = 1 := monicLegendreCoeff_S1
  unfold monicLegendreEval
  rw [show 1 / 2 + 1 = 1 from rfl, sumRange_succ, sumRange_zero, h0]
  simp only [Nat.mul_zero, Nat.sub_zero, ratPow]
  grind

/-- Exact spin-1 `O_h` covariant evaluation over `ohVerts6 = {±e_1, ±e_2, ±e_3}`:
    `∑_{v ∈ ±E_3} (v·y)(v·w) = 2(y·w)` (exact factor 2!). -/
theorem ohVerts6_spin1_eval (y w : Vec3) :
    evalPoly 1 (spinCovariant ohVerts6 1 1 y) w = 2 * y.dot w := by
  have h1 : ∀ (m : Vec3), m.normSq = 1 → evalPoly 1 (legendreSolid 1 m) w = m.dot w := by
    intro m hm
    have hL : legendreSolid 1 m = powLin m 1 := by
      unfold legendreSolid
      rw [show 1 / 2 + 1 = 1 from rfl]
      funext a b c
      simp only [polySumRange, polyAdd, polySmul, polyZero, monicLegendreCoeff_S1, powR2]
      grind
    rw [hL]
    simp only [evalPoly, sumDeg, sumRange, powLin, mulLin, mulW1, mulW2, mulW3,
      polyAdd, polySmul, polyOne, ratPow, Vec3.dot]
    have hr0 : ratPow w.z 0 = 1 := rfl
    rw [hr0]; grind
  have hu := ohVerts6_unit
  simp only [ohVerts6, spinCovariant, evalPoly_add, evalPoly_smul, evalPoly_zero]
  rw [h1 ⟨1,0,0⟩ (hu _ (by simp [ohVerts6])),
      h1 ⟨-1,0,0⟩ (hu _ (by simp [ohVerts6])),
      h1 ⟨0,1,0⟩ (hu _ (by simp [ohVerts6])),
      h1 ⟨0,-1,0⟩ (hu _ (by simp [ohVerts6])),
      h1 ⟨0,0,1⟩ (hu _ (by simp [ohVerts6])),
      h1 ⟨0,0,-1⟩ (hu _ (by simp [ohVerts6]))]
  simp only [ratPow, Vec3.dot]
  grind

/-- Exact Bombieri inner product of `H^{(1,1)}_y(w) = 2(y·w)` over `ohVerts6`:
    `⟨H^{(1,1)}_y, H^{(1,1)}_z⟩_{B,1} = 4 (y · z)` (leading to `G_{00}^{(1)} = E[4‖Z‖²] = 6` for `Z ~ N(0, I/2)`). -/
theorem ohVerts6_spin1_bombieri (y z : Vec3) :
    bombieri 1 (spinCovariant ohVerts6 1 1 y) (spinCovariant ohVerts6 1 1 z) = 4 * y.dot z := by
  have hrot : ∀ m, m ∈ ohVerts6 → (mat3Id.mulVec m).normSq = 1 := by
    intro m hm; rw [mat3Id_mulVec]; exact ohVerts6_unit m hm
  have hrot_eq : rotSpinCovariant ohVerts6 1 1 z mat3Id = spinCovariant ohVerts6 1 1 z := by
    simp only [ohVerts6, rotSpinCovariant, spinCovariant, mat3Id_mulVec]
  rw [← hrot_eq, bombieri_spinCovariant_eq_legendre ohVerts6 mat3Id ohVerts6_unit hrot 1 1 1 y z]
  simp only [ohVerts6, axisDoubleSum, axisInnerSum, mat3Id_mulVec, monicLegendreEval_one,
    Vec3.dot, ratPow]
  grind

end Tao102b
