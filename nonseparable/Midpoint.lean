import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped RealInnerProductSpace
namespace ChebyshevCandidate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem midpoint_identity (a r : E) (q h : ℝ) :
    ((q+h)^2 * ‖a+r‖^2 + (q-h)^2 * ‖a-r‖^2)/2 - q^2 * ‖a‖^2 =
      ‖h • a + (2*q) • r‖^2 + (h^2-3*q^2)*‖r‖^2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem midpoint_term_lower (a r : E) (q h : ℝ) :
    -(3*q^2*‖r‖^2) ≤ ((q+h)^2 * ‖a+r‖^2+(q-h)^2*‖a-r‖^2)/2-q^2*‖a‖^2 := by
  rw [midpoint_identity]
  nlinarith [sq_nonneg ‖h • a + (2*q) • r‖, mul_nonneg (sq_nonneg h) (sq_nonneg ‖r‖)]

def negSq (v : ℝ) := (max (-v) 0)^2

theorem negative_midpoint_deficit (u v : ℝ) :
    (max (-u) 0 - max (-v) 0)^2 / 4 ≤
      (negSq u + negSq v)/2 - negSq ((u+v)/2) := by
  have h1 : 0 ≤ max (-u) 0 := le_max_right _ _
  have h2 : 0 ≤ max (-v) 0 := le_max_right _ _
  have h3 : max (-((u+v)/2)) 0 ≤ (max (-u) 0 + max (-v) 0)/2 := by
    apply max_le
    · linarith [le_max_left (-u) 0, le_max_left (-v) 0]
    · linarith
  have h4 : 0 ≤ max (-((u+v)/2)) 0 := le_max_right _ _
  unfold negSq
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by linarith : 0 ≤
    (max (-u) 0 + max (-v) 0)/2 + max (-((u+v)/2)) 0)]

theorem half_weight_difference (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a+b ≤ 2) :
    ((a^2-b^2)/2)^2 ≤ (a-b)^2 := by
  have hfac : ((a^2-b^2)/2)^2 = (a-b)^2*((a+b)/2)^2 := by ring
  rw [hfac]
  have h : ((a+b)/2)^2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2-a-b) (by linarith : 0 ≤ 2+a+b)]
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (sub_nonneg.mpr h)]

end ChebyshevCandidate
