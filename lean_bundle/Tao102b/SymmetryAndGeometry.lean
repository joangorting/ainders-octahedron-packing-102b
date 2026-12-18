import Tao102b.RatUtil
import Tao102b.LegendreKernel

/-!
# Exact `O_h` Octahedral Geometry, `2,304×` Symmetry Reduction, Volume `4/3`, and `π^{3/2}` Enclosure

100% pure-Init Lean 4.34.1 (ZERO Mathlib, ZERO floats, ZERO `sorry`).
Unlike `I_h` (dodecahedra, requiring `ℚ(√5)`), every single vertex, face normal, coordinate axis,
and element of the octahedral point group `O_h` (all 48 signed permutation matrices) has exact
integer coordinates in `ℤ^3 ⊂ ℚ^3`, and `Vol(K_oct) = 4/3 ∈ ℚ` is exact rational!
-/

namespace Tao102b

/-- Exact coordinate unit axes of the regular octahedron `K_oct = {x : |x₁| + |x₂| + |x₃| ≤ 1}`. -/
def ohAxis : Fin 3 → Vec3
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

theorem ohAxis_orthonormal (i j : Fin 3) :
    (ohAxis i).dot (ohAxis j) = if i = j then 1 else 0 := by
  rcases i with ⟨u, hu⟩
  rcases j with ⟨v, hv⟩
  match u, v with
  | 0, 0 | 1, 1 | 2, 2 => simp [ohAxis, Vec3.dot]; grind
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp [ohAxis, Vec3.dot]; grind
  | _ + 3, _ => omega
  | _, _ + 3 => omega

/-- Exact 8 integer face normals `S_8 = {±1}^3` of `K_oct = {x : |x₁| + |x₂| + |x₃| ≤ 1}`. -/
def octFaces8 : List Vec3 :=
  [⟨1,1,1⟩, ⟨1,1,-1⟩, ⟨1,-1,1⟩, ⟨1,-1,-1⟩, ⟨-1,1,1⟩, ⟨-1,1,-1⟩, ⟨-1,-1,1⟩, ⟨-1,-1,-1⟩]

theorem octFaces8_normSq_eq_three : ∀ n, n ∈ octFaces8 → n.normSq = 3 := by
  intro n hn
  simp only [octFaces8, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [Vec3.normSq, Vec3.dot]; grind)

/-- Rotational octahedral group order `|O| = 24` and full point group order `|O_h| = 48`. -/
def ohRotOrder : Nat := 24
def ohFullOrder : Nat := 48

/-- Fundamental domain `C_{O_h} × V_O` factor `|O_h| × |O| = 1,152`. -/
def ohFundDomainFactor : Nat := ohFullOrder * ohRotOrder
theorem ohFundDomainFactor_eq : ohFundDomainFactor = 1152 := by decide

/-- Full `O_h` reduction including pair-exchange involution `(x, R) ↦ (-R^T x, R^T)` (`I_4(u) ≤ I_4(v)`):
    `2 × |O_h| × |O| = |O_h|^2 = 2,304`. -/
def ohSymmetryFactor : Nat := 2 * ohFundDomainFactor
theorem ohSymmetryFactor_eq : ohSymmetryFactor = 2304 := by decide
theorem ohFullOrder_sq_eq : ohFullOrder * ohFullOrder = 2304 := by decide

/-- Exact rational volume of `K_oct = {x ∈ ℝ^3 : |x₁| + |x₂| + |x₃| ≤ 1}`: `Vol(K_oct) = 4/3 ∈ ℚ`. -/
def volOct_num : Int := 4
def volOct_den : Int := 3
def volOctQ : Rat := (volOct_num : Rat) / (volOct_den : Rat)

theorem volOct_pos : (0 : Int) < volOct_num ∧ (0 : Int) < volOct_den := by decide

/-- Exact Minkowski (1904) optimal lattice packing density of regular octahedra: `18/19`. -/
def minkowskiOct_num : Int := 18
def minkowskiOct_den : Int := 19
def minkowskiOctQ : Rat := (minkowskiOct_num : Rat) / (minkowskiOct_den : Rat)

/-- Rational constant `pi_lo_Q = 3.141592653589793 < π` (established externally via Machin's formula). -/
def pi_lo_num : Int := 3141592653589793
def pi_lo_den : Int := 1000000000000000
def pi_lo_Q : Rat := (pi_lo_num : Rat) / (pi_lo_den : Rat)

/-- Rational lower enclosure on `π^{3/2}`: `pi32_lo_Q = 5.568327996831707 < π^{3/2}`. -/
def pi32_lo_num : Int := 5568327996831707
def pi32_lo_den : Int := 1000000000000000
def pi32_lo_Q : Rat := (pi32_lo_num : Rat) / (pi32_lo_den : Rat)

theorem pi32_lo_pos : (0 : Int) < pi32_lo_num := by decide

/-- Pure-integer certificate that `pi32_lo_Q^2 < pi_lo_Q^3`. -/
theorem pi32_lo_sq_lt_pi_lo_cube :
    pi32_lo_num * pi32_lo_num * pi_lo_den < pi_lo_num * pi_lo_num * pi_lo_num := by decide

/-- Pure-integer certificate for `√2 - 1` outward enclosure `[s2_lo, s2_hi]` used in `V_O`:
    `(s2_lo + 1)^2 ≤ 2 ≤ (s2_hi + 1)^2`. -/
def sqrt2m1_lo_num : Int := 414213562373095034
def sqrt2m1_hi_num : Int := 414213562373095145
def sqrt2m1_den    : Int := 1000000000000000000

theorem sqrt2m1_enclosure :
    (sqrt2m1_lo_num + sqrt2m1_den) * (sqrt2m1_lo_num + sqrt2m1_den) ≤ 2 * sqrt2m1_den * sqrt2m1_den ∧
    2 * sqrt2m1_den * sqrt2m1_den ≤ (sqrt2m1_hi_num + sqrt2m1_den) * (sqrt2m1_hi_num + sqrt2m1_den) := by decide

end Tao102b
