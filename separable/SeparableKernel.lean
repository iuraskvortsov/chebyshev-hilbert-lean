import SeparableQuadratic

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Topology

noncomputable section
namespace SeparableChebyshev
attribute [local instance] Measure.Subtype.measureSpace

theorem ae_interval_ne (q : ℝ) : ∀ᵐ s : Interval ∂intervalVolume, (s:ℝ) ≠ q := by
  rw [ae_iff]
  have he : {s : Interval | ¬(s:ℝ) ≠ q} = ((↑) : Interval → ℝ) ⁻¹' {q} := by
    ext s
    simp
  rw [he, volume_preimage_coe measurableSet_Ioo.nullMeasurableSet (measurableSet_singleton q)]
  exact measure_mono_null inter_subset_left (measure_singleton q)

theorem energy_zero_definite {z : Block} (h : energy 0 z = 0) : z = 0 := by
  apply Lp.ext
  have ho := ((energy_eq_zero_iff (q := 0) (by norm_num [mem_Icc]) z).mp h).1
  filter_upwards [ho, Lp.coeFn_zero ℝ 2 intervalVolume] with s hs hz
  rw [hz]
  change z s = 0
  have hw : 0 < outerWeight 0 s := by simpa [outerWeight, max_eq_left s.property.1.le] using s.property.1
  exact (sq_eq_zero_iff).mp ((mul_eq_zero.mp hs).resolve_left (sq_pos_of_pos hw).ne')

theorem flag_description_of_energy_zero {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) {z : Block}
    (h : energy q z = 0) : ∃ c : ℝ, z = c • flag q := by
  obtain ⟨ho,hi⟩ := (energy_eq_zero_iff ⟨hq.1.le,hq.2⟩ z).mp h
  have hcut : intervalVolume (cut q) ≠ 0 := by
    rw [volume_cut hq.2]
    exact ENNReal.ofReal_ne_zero_iff.mpr hq.1
  obtain ⟨s, hs, hslice⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hcut
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hi))
  refine ⟨z s, Lp.ext ?_⟩
  filter_upwards [ho, hslice, ae_interval_ne q, flag_ae q, Lp.coeFn_smul (z s) (flag q)] with t ht hst hne hf hm
  rw [hm]
  change z t = z s * flag q t
  rw [hf]
  by_cases htq : t ∈ cut q
  · rw [indicator_of_mem htq, mul_one]
    have hw : 0 < innerWeight q (s,t) :=
      lt_max_of_lt_left (sub_pos.mpr (max_lt (show (s:ℝ) < q from hs) (show (t:ℝ) < q from htq)))
    have hd := sq_eq_zero_iff.mp ((mul_eq_zero.mp hst).resolve_left (sq_pos_of_pos hw).ne')
    exact (sub_eq_zero.mp hd).symm
  · rw [indicator_of_not_mem htq, mul_zero]
    have hgt : q < (t:ℝ) := lt_of_le_of_ne (le_of_not_gt (show ¬(t:ℝ) < q from htq)) hne.symm
    have hw : 0 < outerWeight q t := lt_max_of_lt_left (sub_pos.mpr hgt)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (sq_pos_of_pos hw).ne')

theorem coe_smul_flag (q c : ℝ) :
    ∀ᵐ s ∂intervalVolume, (c • flag q) s = (cut q).indicator (fun _ ↦ c) s := by
  filter_upwards [flag_ae q, Lp.coeFn_smul c (flag q)] with s hs hc
  rw [hc]
  change c * flag q s = _
  rw [hs]
  by_cases h : s ∈ cut q <;> simp [h]

theorem ae_pair_of_ae {P : Interval → Prop} (h : ∀ᵐ s ∂intervalVolume, P s) :
    ∀ᵐ p ∂pairVolume, P p.1 ∧ P p.2 := by
  have hf : ∀ᵐ p ∂pairVolume, P p.1 := Measure.quasiMeasurePreserving_fst.tendsto_ae h
  have hs : ∀ᵐ p ∂pairVolume, P p.2 := Measure.quasiMeasurePreserving_snd.tendsto_ae h
  exact hf.and hs

theorem energy_smul_flag {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (c : ℝ) : energy q (c • flag q) = 0 := by
  apply (energy_eq_zero_iff hq _).mpr
  constructor
  · filter_upwards [coe_smul_flag q c] with s hs
    rw [hs]
    by_cases h : s ∈ cut q
    · have hw : outerWeight q s = 0 := max_eq_right (sub_nonpos.mpr (show (s:ℝ) < q from h).le)
      rw [hw]
      ring
    · simp [indicator_of_not_mem h]
  · filter_upwards [ae_pair_of_ae (coe_smul_flag q c)] with p hp
    rcases hp with ⟨hs,ht⟩
    dsimp only [difference]
    rw [hs,ht]
    by_cases h : max (p.1:ℝ) (p.2:ℝ) < q
    · rw [indicator_of_mem (show p.1 ∈ cut q from (le_max_left _ _).trans_lt h),
          indicator_of_mem (show p.2 ∈ cut q from (le_max_right _ _).trans_lt h)]
      simp
    · rw [show innerWeight q p = 0 from max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
      ring

theorem energy_kernel {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) (z : Block) :
    energy q z = 0 ↔ ∃ c : ℝ, z = c • direction q := by
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq.1).ne'
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := flag_description_of_energy_zero hq h
    exact ⟨c * Real.sqrt q, by simp [direction, smul_smul, mul_assoc, hs]⟩
  · rintro ⟨c,rfl⟩
    simpa [direction,smul_smul] using energy_smul_flag ⟨hq.1.le,hq.2⟩ (c * (Real.sqrt q)⁻¹)

end SeparableChebyshev
