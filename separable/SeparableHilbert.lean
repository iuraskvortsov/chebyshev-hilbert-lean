import SeparableIntervals
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Logic.Denumerable

open MeasureTheory Set Filter Submodule
open scoped InnerProductSpace ENNReal Topology

noncomputable section
namespace SeparableChebyshev

def Fiber : ℕ → Type
  | 0 => ℝ
  | _+1 => Block

instance fiberGroup : (n : ℕ) → NormedAddCommGroup (Fiber n)
  | 0 => inferInstanceAs (NormedAddCommGroup ℝ)
  | _+1 => inferInstanceAs (NormedAddCommGroup Block)
instance fiberInner : (n : ℕ) → InnerProductSpace ℝ (Fiber n)
  | 0 => inferInstanceAs (InnerProductSpace ℝ ℝ)
  | _+1 => inferInstanceAs (InnerProductSpace ℝ Block)
instance fiberComplete : (n : ℕ) → CompleteSpace (Fiber n)
  | 0 => inferInstanceAs (CompleteSpace ℝ)
  | _+1 => inferInstanceAs (CompleteSpace Block)

abbrev Model := lp Fiber 2
abbrev Standard := lp (fun _ : ℕ ↦ ℝ) 2

def coordinate (n : ℕ) : Model →L[ℝ] Fiber n :=
  LinearMap.mkContinuous
    (⟨⟨fun u : Model ↦ u n,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩ : Model →ₗ[ℝ] Fiber n) 1
    (fun u ↦ by simpa only [one_mul] using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) u n)

@[simp] theorem coordinate_apply (n : ℕ) (u : Model) : coordinate n u = u n := rfl

theorem coordinate_norm_le (n : ℕ) (u : Model) : ‖u n‖ ≤ ‖u‖ :=
  lp.norm_apply_le_norm (by norm_num) u n

def axis : (n : ℕ) → ℝ → Model
  | 0, _ => lp.single 2 0 (1:ℝ)
  | n+1, q => lp.single 2 (n+1) (direction q)

theorem axis_norm (n : ℕ) {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) : ‖axis n q‖ = 1 := by
  cases n with
  | zero => rw [axis,lp.norm_single (by norm_num)]; exact (norm_one : ‖(1:ℝ)‖ = 1)
  | succ n => rw [axis,lp.norm_single (by norm_num)]; exact norm_direction hq

theorem axis_other (i j : ℕ) (h : i ≠ j) (q : ℝ) : (axis i q) j = 0 := by
  cases i <;> simp [axis,lp.coeFn_single,Pi.single_eq_of_ne h.symm]

theorem coord_norm_sq_summable (u : Model) : Summable (fun i ↦ ‖u i‖^2) := by
  simpa using (lp.memℓp u).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)

theorem coord_norm_sq_tendsto (u : Model) : Tendsto (fun i ↦ ‖u i‖^2) atTop (𝓝 0) :=
  (coord_norm_sq_summable u).tendsto_atTop_zero

theorem countable_orthonormal {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] {f : ι → E} (hf : Orthonormal ℝ f) : Countable ι := by
  classical
  let s := TopologicalSpace.denseSeq E
  obtain ⟨k,hk⟩ := Classical.axiomOfChoice (fun i ↦ (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt
    (f i) (by norm_num : (0:ℝ) < 1/3))
  apply Function.Injective.countable (f := k)
  intro i j he
  by_contra hne
  have hsep := norm_sub_sq_real (f i) (f j)
  rw [hf.norm_eq_one i,hf.norm_eq_one j,hf.inner_eq_zero hne] at hsep
  have h1 := hk i
  have h2 := hk j
  rw [he] at h1
  have hd := dist_triangle (f i) (s (k j)) (f j)
  change dist (f i) (s (k j)) < 1/3 at h1
  change dist (f j) (s (k j)) < 1/3 at h2
  rw [dist_comm (s (k j)) (f j)] at hd
  have hsmall : ‖f i-f j‖ ≤ 1 := by rw [← dist_eq_norm]; linarith
  nlinarith [mul_nonneg (norm_nonneg (f i-f j)) (sub_nonneg.mpr hsmall)]

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

instance fiberSeparable : (n : ℕ) → TopologicalSpace.SeparableSpace (Fiber n)
  | 0 => inferInstanceAs (TopologicalSpace.SeparableSpace ℝ)
  | _+1 => inferInstanceAs (TopologicalSpace.SeparableSpace Block)

private def indexSet (n : ℕ) : Set (Fiber n) := Classical.choose (exists_hilbertBasis ℝ (Fiber n))
private def fiberBasis (n : ℕ) : HilbertBasis (indexSet n) ℝ (Fiber n) :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℝ (Fiber n)))

private instance countableIndex (n : ℕ) : Countable (indexSet n) :=
  countable_orthonormal (fiberBasis n).orthonormal

private def unitFiber : (n : ℕ) → Fiber n
  | 0 => (1:ℝ)
  | _+1 => direction 1
private theorem unitFiber_norm : ∀ n, ‖unitFiber n‖ = 1
  | 0 => (norm_one : ‖(1:ℝ)‖ = 1)
  | _+1 => norm_direction (by norm_num [mem_Ioc])

private theorem index_nonempty (n : ℕ) : Nonempty (indexSet n) := by
  by_contra h
  letI : IsEmpty (indexSet n) := not_nonempty_iff.mp h
  have hz : (fiberBasis n).repr (unitFiber n) = 0 := by
    ext i
    exact isEmptyElim i
  have he := (fiberBasis n).repr.norm_map (unitFiber n)
  rw [hz,norm_zero,unitFiber_norm] at he
  norm_num at he

private abbrev WholeIndex := (n : ℕ) × indexSet n
private def basicVector (i : WholeIndex) : Model := lp.single 2 i.1 (fiberBasis i.1 i.2)

private theorem basic_orthonormal : Orthonormal ℝ basicVector := by
  classical
  refine ⟨fun i ↦ ?_,fun i j h ↦ ?_⟩
  · exact (lp.norm_single (by norm_num) _ _).trans ((fiberBasis i.1).orthonormal.norm_eq_one i.2)
  · rcases i with ⟨a,i⟩
    rcases j with ⟨b,j⟩
    by_cases he : a = b
    · subst b
      have hij : i ≠ j := fun e ↦ h (by subst j; rfl)
      simpa only [basicVector,lp.inner_single_left,lp.coeFn_single,Pi.single_eq_same] using
        (fiberBasis a).orthonormal.inner_eq_zero hij
    · simp [basicVector,lp.inner_single_left,lp.coeFn_single,Pi.single_eq_of_ne he]

private theorem basic_orthogonal_bot : (span ℝ (range basicVector))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  apply lp.ext
  funext n
  change x n = 0
  apply (fiberBasis n).repr.injective
  rw [map_zero]
  apply lp.ext
  funext i
  rw [HilbertBasis.repr_apply_apply]
  change ⟪fiberBasis n i,x n⟫_ℝ = 0
  have h := inner_right_of_mem_orthogonal
    (subset_span (show basicVector ⟨n,i⟩ ∈ range basicVector from mem_range_self _)) hx
  simpa only [basicVector,lp.inner_single_left] using h

/-- The Fourier map in §9 is an isometry onto all of real ℓ²(ℕ). -/
def standardCoordinates : Model ≃ₗᵢ[ℝ] Standard := by
  classical
  letI : Infinite WholeIndex := Infinite.of_injective
    (fun n : ℕ ↦ (⟨n,Classical.choice (index_nonempty n)⟩ : WholeIndex))
    (fun _ _ h ↦ congrArg Sigma.fst h)
  let e := Classical.choice (inferInstance : Nonempty (ℕ ≃ WholeIndex))
  have hv := basic_orthonormal.comp e e.injective
  apply HilbertBasis.repr (HilbertBasis.mkOfOrthogonalEqBot hv ?_)
  rw [show range (basicVector ∘ e) = range basicVector from e.surjective.range_comp basicVector]
  exact basic_orthogonal_bot

end SeparableChebyshev
