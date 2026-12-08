import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace SeparableChebyshev

abbrev Interval := Ioo (0:ℝ) 1
attribute [local instance] Measure.Subtype.measureSpace
abbrev intervalVolume : Measure Interval := volume
abbrev Block := Lp ℝ 2 intervalVolume

instance intervalVolume_probability : IsProbabilityMeasure intervalVolume where
  measure_univ := by
    rw [Measure.Subtype.volume_univ measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
    norm_num

def cut (q : ℝ) : Set Interval := {s | (s:ℝ) < q}
theorem cut_measurable (q : ℝ) : MeasurableSet (cut q) :=
  measurableSet_lt measurable_subtype_coe measurable_const

theorem volume_cut {q : ℝ} (hq : q ≤ 1) : intervalVolume (cut q) = ENNReal.ofReal q := by
  change volume (((↑) : Interval → ℝ) ⁻¹' Iio q) = _
  rw [volume_preimage_coe measurableSet_Ioo.nullMeasurableSet measurableSet_Iio]
  have he : Iio q ∩ Ioo (0:ℝ) 1 = Ioo 0 q := by
    ext x
    constructor
    · exact fun h ↦ ⟨h.2.1,h.1⟩
    · exact fun h ↦ ⟨h.2,h.1,h.2.trans_le hq⟩
  rw [he, Real.volume_Ioo, sub_zero]

def flag (q : ℝ) : Block := indicatorConstLp 2 (cut_measurable q) (measure_ne_top _ _) 1

def direction (q : ℝ) : Block := (Real.sqrt q)⁻¹ • flag q

theorem flag_ae (q : ℝ) :
    ⇑(flag q) =ᵐ[intervalVolume] (cut q).indicator (fun _ ↦ (1:ℝ)) :=
  indicatorConstLp_coeFn

theorem inner_flag {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) :
    ⟪flag p, flag q⟫_ℝ = min p q := by
  rw [flag, L2.inner_indicatorConstLp_one]
  have he := ae_restrict_of_ae (μ := intervalVolume) (s := cut p) (flag_ae q)
  change (∫ s in cut p, flag q s ∂intervalVolume) = min p q
  rw [integral_congr_ae he, integral_indicator (cut_measurable q), Measure.restrict_restrict (cut_measurable q)]
  have hset : cut q ∩ cut p = cut (min p q) := by
    ext s
    change ((s:ℝ) < q ∧ (s:ℝ) < p) ↔ (s:ℝ) < min p q
    rw [lt_min_iff, and_comm]
  rw [hset, setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_cut ((min_le_left _ _).trans hp1)]
  exact ENNReal.toReal_ofReal (le_min hp hq)

theorem norm_flag_sq {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : ‖flag q‖^2 = q := by
  simpa only [real_inner_self_eq_norm_sq, min_self] using inner_flag hq.1 hq.2 hq.1

theorem norm_direction {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) : ‖direction q‖ = 1 := by
  have hs : ‖flag q‖ = Real.sqrt q := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt (norm_flag_sq ⟨hq.1.le,hq.2⟩)
  simp [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg q),
    hs, ne_of_gt (Real.sqrt_pos.2 hq.1)]

theorem norm_sub_flag_sq {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    ‖flag p - flag q‖^2 = |p-q| := by
  rw [norm_sub_sq_real, norm_flag_sq hp, norm_flag_sq hq, inner_flag hp.1 hp.2 hq.1]
  rcases le_total p q with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem flag_continuous : ContinuousOn flag (Icc (0:ℝ) 1) := by
  intro q hq
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε^2, sq_pos_of_pos hε, ?_⟩
  intro p hp hd
  rw [Real.dist_eq] at hd
  rw [dist_eq_norm]
  nlinarith [norm_sub_flag_sq hp hq, norm_nonneg (flag p - flag q)]

theorem direction_continuous : ContinuousOn direction (Ioc (0:ℝ) 1) := by
  exact (Real.continuous_sqrt.continuousOn.inv₀ (fun _ h ↦ (Real.sqrt_pos.2 h.1).ne')).smul
    (flag_continuous.mono (fun _ h ↦ ⟨h.1.le,h.2⟩))

end SeparableChebyshev
