import SeparableHilbert
import SeparableOperators
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Submodule TopologicalSpace
open scoped InnerProductSpace ENNReal Topology
noncomputable section
namespace SeparableChebyshev

def cutoff (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)
theorem cutoff_pos (n : ℕ) : 0 < cutoff n := by unfold cutoff; positivity
theorem cutoff_antitone : Antitone cutoff := fun i j h ↦
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right h 1)
theorem cutoff_le_half (n : ℕ) : cutoff n ≤ 1/2 := by
  simpa [cutoff] using cutoff_antitone (Nat.zero_le n)
theorem cutoff_tendsto : Tendsto cutoff atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_const (1/2:ℝ)
  change Tendsto (fun n : ℕ ↦ (1/2:ℝ)^(n+1)) atTop (𝓝 0)
  simpa [pow_succ] using h

def trimmed (n : ℕ) (z : Block) : Block :=
  ((Lp.memLp z).indicator (cut_measurable (cutoff n)).compl).toLp _

theorem trimmed_ae (n : ℕ) (z : Block) :
    ⇑(trimmed n z) =ᵐ[intervalVolume] (cut (cutoff n))ᶜ.indicator z :=
  MemLp.coeFn_toLp _

theorem trimmed_tendsto (z : Block) : Tendsto (fun n ↦ trimmed n z) atTop (𝓝 z) := by
  let f := fun n ↦ (cut (cutoff n)).indicator (fun s : Interval ↦ z s ^ 2)
  have hm (n : ℕ) : AEStronglyMeasurable (f n) intervalVolume :=
    (Lp.memLp z).integrable_sq.1.indicator (cut_measurable _)
  have hb (n : ℕ) : ∀ᵐ s ∂intervalVolume, ‖f n s‖ ≤ z s ^ 2 := by
    apply Eventually.of_forall
    intro s
    by_cases h : s ∈ cut (cutoff n) <;> simp [f,h,Real.norm_eq_abs,sq_nonneg]
  have hl : ∀ᵐ s : Interval ∂intervalVolume, Tendsto (fun n ↦ f n s) atTop (𝓝 (0:ℝ)) := by
    apply Eventually.of_forall
    intro s
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [cutoff_tendsto.eventually_lt_const s.property.1] with n hn
    have h : s ∉ cut (cutoff n) := not_lt.mpr hn.le
    simp [f,h]
  have hlim := tendsto_integral_of_dominated_convergence (fun s : Interval ↦ z s ^ 2)
    hm (Lp.memLp z).integrable_sq hb hl
  have he (n : ℕ) : ‖trimmed n z-z‖^2 = ∫ s, f n s ∂intervalVolume := by
    rw [← integral_sq_block]
    apply integral_congr_ae
    filter_upwards [trimmed_ae n z,Lp.coeFn_sub (trimmed n z) z] with s ht hs
    rw [hs,Pi.sub_apply,ht]
    by_cases h : s ∈ cut (cutoff n) <;> simp [f,h]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖trimmed n z-z‖^2) atTop (𝓝 0) := by
    simpa only [he,integral_zero] using hlim
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]
    using Real.continuous_sqrt.continuousAt.tendsto.comp hsq

theorem trimmed_direction_inner (z : Block) (k : ℕ) {q : ℝ} (hq : q ≤ cutoff k) :
    ⟪trimmed k z, direction q⟫_ℝ = 0 := by
  rw [direction,real_inner_smul_right,L2.inner_def]
  suffices h : (∫ s, ⟪trimmed k z s,flag q s⟫_ℝ ∂intervalVolume) = 0 by rw [h,mul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [trimmed_ae k z,flag_ae q] with s ht hf
  rw [ht,hf]
  by_cases h : s ∈ cut q
  · have h' : s ∈ cut (cutoff k) := (show (s:ℝ) < q from h).trans_le hq
    simp [h']
  · simp [h]

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

def testVector (j k i : ℕ) : Model := lp.single 2 (j+1) (trimmed k (denseSeq Block i))

def testSet (N : ℕ) : Set Model := {axis 0 1} ∪
  range (fun t : Fin N × Fin N × Fin N ↦ testVector t.1 t.2.1 t.2.2)

def testSpan (N : ℕ) : Submodule ℝ Model := span ℝ (testSet N)
instance testSpan_finite (N : ℕ) : FiniteDimensional ℝ (testSpan N) :=
  FiniteDimensional.span_of_finite ℝ ((finite_singleton _).union (finite_range _))

theorem testSpan_monotone : Monotone testSpan := by
  intro n m h
  apply span_mono
  rintro v (hs | ⟨⟨j,k,i⟩,rfl⟩)
  · exact Or.inl hs
  · exact Or.inr ⟨⟨j.castLE h,k.castLE h,i.castLE h⟩,rfl⟩

theorem testVector_mem (j k i : ℕ) : testVector j k i ∈ ⨆ N, testSpan N := by
  let N := j+k+i+1
  apply (le_iSup testSpan N)
  exact subset_span (Or.inr ⟨⟨⟨j,by dsimp [N]; omega⟩,⟨k,by dsimp [N]; omega⟩,⟨i,by dsimp [N]; omega⟩⟩,rfl⟩)

theorem testSpan_dense : (⨆ N, testSpan N).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro u hu
  change u = 0
  apply lp.ext
  funext n
  cases n with
  | zero =>
    have hscalar : axis 0 1 ∈ ⨆ N, testSpan N :=
      le_iSup testSpan 0 (subset_span (Or.inl (mem_singleton _)))
    have h := inner_right_of_mem_orthogonal hscalar hu
    rw [axis,lp.inner_single_left] at h
    let t : ℝ := u 0
    change ⟪(1:ℝ),t⟫_ℝ = 0 at h
    change t = 0
    simpa using h
  | succ j =>
    let z : Block := u (j+1)
    have hall (i k : ℕ) : ⟪trimmed k (denseSeq Block i),z⟫_ℝ = 0 := by
      have h := inner_right_of_mem_orthogonal (testVector_mem j k i) hu
      simpa only [testVector,lp.inner_single_left,z] using h
    have hseq (i : ℕ) : ⟪denseSeq Block i,z⟫_ℝ = 0 := by
      have h := (trimmed_tendsto (denseSeq Block i)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))
      exact tendsto_nhds_unique h (by simpa only [hall] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop)))
    have hf : ∀ w : Block, ⟪w,z⟫_ℝ = 0 :=
      fun w ↦ (denseRange_denseSeq Block).induction_on w (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hseq
    exact inner_self_eq_zero.mp (hf z)

def projection (N : ℕ) : Model →L[ℝ] Model :=
  (testSpan N).subtypeL.comp (testSpan N).orthogonalProjection

theorem projection_contraction (N : ℕ) (u : Model) : ‖projection N u‖ ≤ ‖u‖ := by
  change ‖(testSpan N).orthogonalProjection u‖ ≤ ‖u‖
  calc _ ≤ ‖(testSpan N).orthogonalProjection‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (testSpan N).orthogonalProjection_norm_le (norm_nonneg _)
    _ = _ := one_mul _

theorem projection_tendsto (u : Model) : Tendsto (fun N ↦ projection N u) atTop (𝓝 u) :=
  orthogonalProjection_tendsto_self testSpan testSpan_monotone u testSpan_dense.ge

theorem projection_axis_zero (N j : ℕ) {q : ℝ} (hq : q ≤ cutoff N) : projection N (axis (j+1) q) = 0 := by
  let e := axis (j+1) q
  have hspan : testSpan N ≤ (ℝ ∙ e)ᗮ := by
    apply span_le.mpr
    rintro v (hs | ⟨⟨i,k,t⟩,rfl⟩)
    · obtain rfl : v = axis 0 1 := hs
      apply (mem_orthogonal_singleton_iff_inner_left ..).mpr
      simp [e,axis,lp.inner_single_left,lp.coeFn_single]
    · apply (mem_orthogonal_singleton_iff_inner_left ..).mpr
      change ⟪testVector i k t,axis (j+1) q⟫_ℝ = 0
      by_cases hij : (i:ℕ) = j
      · subst j
        simpa only [testVector,axis,lp.inner_single_left,lp.coeFn_single,Pi.single_eq_same] using
          trimmed_direction_inner (denseSeq Block t) k (hq.trans (cutoff_antitone k.isLt.le))
      · simp [testVector,axis,lp.inner_single_left,lp.coeFn_single,Pi.single_eq_of_ne (Nat.succ_ne_succ.mpr hij)]
  have he : e ∈ (testSpan N)ᗮ := ((testSpan N).mem_orthogonal _).mpr
    (fun v hv ↦ (mem_orthogonal_singleton_iff_inner_left ..).mp (hspan hv))
  exact congrArg ((testSpan N).subtypeL) (((testSpan N).orthogonalProjection_eq_zero_iff).mpr he)

end SeparableChebyshev
