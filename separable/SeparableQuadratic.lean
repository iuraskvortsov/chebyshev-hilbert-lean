import SeparableIntervals
import SeparableConvexity

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Topology

noncomputable section
namespace SeparableChebyshev

abbrev pairVolume := intervalVolume.prod intervalVolume

def outerWeight (q : ℝ) (s : Interval) := max ((s:ℝ) - q) 0
def innerWeight (q : ℝ) (p : Interval × Interval) := max (q - max (p.1:ℝ) (p.2:ℝ)) 0
def difference (z : Block) (p : Interval × Interval) := z p.1 - z p.2

/-- Equation (1), with the second integral written on the product measure. -/
def energy (q : ℝ) (z : Block) :=
  (∫ s, outerWeight q s ^ 2 * z s ^ 2 ∂intervalVolume) +
  (∫ p, innerWeight q p ^ 2 * difference z p ^ 2 ∂pairVolume)

theorem outerWeight_mem {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (s : Interval) :
    outerWeight q s ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _, max_le (by linarith [s.property.2, hq.1]) zero_le_one⟩

theorem innerWeight_mem {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (p : Interval × Interval) :
    innerWeight q p ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _, max_le (by linarith [le_max_left (p.1:ℝ) (p.2:ℝ),p.1.property.1,hq.2]) zero_le_one⟩

theorem square_le_one {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : t^2 ≤ 1 := by
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.2]

theorem integral_sq_block (z : Block) : (∫ s, z s ^ 2 ∂intervalVolume) = ‖z‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem integrable_sq_fst (z : Block) :
    Integrable (fun p : Interval × Interval ↦ z p.1 ^ 2) pairVolume := by
  simpa only [mul_one] using (Lp.memLp z).integrable_sq.mul_prod
    (integrable_const (μ := intervalVolume) (1:ℝ))

theorem integrable_sq_snd (z : Block) :
    Integrable (fun p : Interval × Interval ↦ z p.2 ^ 2) pairVolume := by
  simpa only [one_mul] using (integrable_const (μ := intervalVolume) (1:ℝ)).mul_prod
    (Lp.memLp z).integrable_sq

theorem integrable_cross (z : Block) :
    Integrable (fun p : Interval × Interval ↦ z p.1 * z p.2) pairVolume := by
  have h := MemLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp z)
  exact h.mul_prod h

theorem difference_sq_eq (z : Block) :
    (fun p ↦ difference z p ^ 2) = fun p ↦ z p.1 ^ 2 + z p.2 ^ 2 - 2 * (z p.1 * z p.2) := by
  funext p
  dsimp only [difference]
  ring

theorem integrable_difference_sq (z : Block) :
    Integrable (fun p ↦ difference z p ^ 2) pairVolume := by
  rw [difference_sq_eq]
  exact ((integrable_sq_fst z).add (integrable_sq_snd z)).sub ((integrable_cross z).const_mul 2)

theorem integral_difference_sq (z : Block) :
    (∫ p, difference z p ^ 2 ∂pairVolume) = 2 * ‖z‖^2 - 2 * (∫ s, z s ∂intervalVolume)^2 := by
  have hsum : Integrable (fun p : Interval × Interval ↦ z p.1 ^ 2 + z p.2 ^ 2) pairVolume :=
    (integrable_sq_fst z).add (integrable_sq_snd z)
  rw [difference_sq_eq, integral_sub hsum
    ((integrable_cross z).const_mul 2), integral_add (integrable_sq_fst z) (integrable_sq_snd z),
    integral_const_mul, integral_prod_mul, integral_fun_fst (fun s ↦ z s^2),
    integral_fun_snd (fun s ↦ z s^2), integral_sq_block]
  simp only [measureReal_univ_eq_one, one_smul]
  ring

theorem integrable_outer {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (z : Block) :
    Integrable (fun s ↦ outerWeight q s ^ 2 * z s ^ 2) intervalVolume := by
  apply (Lp.memLp z).integrable_sq.bdd_mul
  · exact (((continuous_subtype_val.sub continuous_const).max continuous_const).pow 2).aestronglyMeasurable
  · exact ⟨1, fun s ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (outerWeight q s))] using square_le_one (outerWeight_mem hq s)⟩

theorem integrable_inner {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (z : Block) :
    Integrable (fun p ↦ innerWeight q p ^ 2 * difference z p ^ 2) pairVolume := by
  apply (integrable_difference_sq z).bdd_mul
  · exact (((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).max
      (continuous_subtype_val.comp continuous_snd))).max continuous_const).pow 2).aestronglyMeasurable
  · exact ⟨1, fun p ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (innerWeight q p))] using square_le_one (innerWeight_mem hq p)⟩

theorem energy_nonneg (q : ℝ) (z : Block) : 0 ≤ energy q z :=
  add_nonneg (integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem energy_le {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (z : Block) :
    energy q z ≤ 3 * ‖z‖^2 := by
  have ho := integral_mono (integrable_outer hq z) (Lp.memLp z).integrable_sq
    (fun s ↦ mul_le_of_le_one_left (sq_nonneg _) (square_le_one (outerWeight_mem hq s)))
  have hi := integral_mono (integrable_inner hq z) (integrable_difference_sq z)
    (fun p ↦ mul_le_of_le_one_left (sq_nonneg _) (square_le_one (innerWeight_mem hq p)))
  rw [integral_sq_block] at ho
  rw [integral_difference_sq] at hi
  dsimp only [energy]
  linarith [sq_nonneg (∫ s, z s ∂intervalVolume)]

theorem energy_eq_zero_iff {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (z : Block) :
    energy q z = 0 ↔
      (∀ᵐ s ∂intervalVolume, outerWeight q s ^ 2 * z s ^ 2 = 0) ∧
      (∀ᵐ p ∂pairVolume, innerWeight q p ^ 2 * difference z p ^ 2 = 0) := by
  have ho : 0 ≤ fun s : Interval ↦ outerWeight q s ^ 2 * z s ^ 2 :=
    fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi : 0 ≤ fun p : Interval × Interval ↦ innerWeight q p ^ 2 * difference z p ^ 2 :=
    fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [energy, add_eq_zero_iff_of_nonneg (integral_nonneg ho) (integral_nonneg hi),
    integral_eq_zero_iff_of_nonneg ho (integrable_outer hq z),
    integral_eq_zero_iff_of_nonneg hi (integrable_inner hq z)]
  rfl

end SeparableChebyshev
