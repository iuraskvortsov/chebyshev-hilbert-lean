import Geometry
import WeakBall
import Mathlib.Analysis.Convex.Function

open Set Metric
open scoped InnerProductSpace

noncomputable section
namespace SeparableChebyshev

open ChebyshevCandidate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The concrete estimate in §§6–7. The upper bound suffices for the first-order test. -/
def HasFlatExit (F : E → ℝ) : Prop :=
  ∀ u, ‖u‖ < 1 → ∃ (e : E) (t K : ℝ), ‖e‖ = 1 ∧ 0 < t ∧ 0 ≤ K ∧
    ‖u + t • e‖ = 1 ∧ F (u + t • e) = F u ∧
    ∀ h : ℝ, ‖u + h • e‖ ≤ 1 → F (u + h • e) - F u ≤ K * h^2

/-- Strict Jensen inequality between two *distinct* sphere points, as obtained in §8. -/
def StrictSphereChords (F : E → ℝ) : Prop :=
  ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 → v ≠ w →
    F (((1:ℝ)/2) • v + ((1:ℝ)/2) • w) < (F v + F w)/2

private theorem unitBall_iff (z : E) : z ∈ unitBall E ↔ ‖z‖ ≤ 1 := by
  simp [unitBall, Metric.mem_closedBall]

theorem flat_exit_normal_nonneg {F : E → ℝ} {x u e : E} (hu : ‖u‖ < 1)
    (he : ‖e‖ = 1) {K : ℝ} (hK : 0 ≤ K)
    (hquad : ∀ h : ℝ, ‖u + h • e‖ ≤ 1 → F (u + h • e) - F u ≤ K * h^2)
    (hmax : ∀ v : E, ‖v‖ ≤ 1 → ⟪x,v⟫_ℝ - F v ≤ ⟪x,u⟫_ℝ - F u) :
    0 ≤ ⟪x,e⟫_ℝ := by
  by_contra! hneg
  let s := min ((1 - ‖u‖) / 2) ((-⟪x,e⟫_ℝ) / (2 * (K + 1)))
  have hden : 0 < 2 * (K + 1) := by linarith
  have hs : 0 < s := lt_min (by linarith) (div_pos (neg_pos.mpr hneg) hden)
  have hsmall : s ≤ (1 - ‖u‖)/2 := min_le_left _ _
  have hscaled : s * (2 * (K + 1)) ≤ -⟪x,e⟫_ℝ :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hv : ‖u + (-s) • e‖ ≤ 1 := by
    calc
      _ ≤ ‖u‖ + ‖(-s) • e‖ := norm_add_le _ _
      _ ≤ 1 := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs, he, mul_one]; linarith
  have hm := hmax (u + (-s) • e) hv
  rw [inner_add_right, real_inner_smul_right] at hm
  have hq := hquad (-s) hv
  have hmul : s * (-⟪x,e⟫_ℝ) ≤ s * (K*s) := by nlinarith
  have hdiv := (mul_le_mul_left hs).mp hmul
  nlinarith [mul_nonneg hs.le hK]

theorem sphere_max_of_ball_max {F : E → ℝ} (hexit : HasFlatExit F)
    (x u : E) (hu : ‖u‖ ≤ 1)
    (hmax : ∀ v : E, ‖v‖ ≤ 1 → ⟪x,v⟫_ℝ - F v ≤ ⟪x,u⟫_ℝ - F u) :
    ∃ n : E, ‖n‖ = 1 ∧ ∀ v : E, ‖v‖ ≤ 1 → ⟪x,v⟫_ℝ - F v ≤ ⟪x,n⟫_ℝ - F n := by
  rcases hu.lt_or_eq with hi | hb
  · obtain ⟨e,t,K,he,ht,hK,hboundary,hflat,hquad⟩ := hexit u hi
    have hnormal := flat_exit_normal_nonneg hi he hK hquad hmax
    refine ⟨u + t • e, hboundary, fun v hv ↦ (hmax v hv).trans ?_⟩
    rw [inner_add_right, real_inner_smul_right, hflat]
    linarith [mul_nonneg ht.le hnormal]
  · exact ⟨u, hb, hmax⟩

variable [CompleteSpace E]

theorem ball_score_max {F : E → ℝ} (hcv : ConvexOn ℝ (unitBall E) F)
    (hc : ContinuousOn F (unitBall E)) (x : E) :
    ∃ u : E, ‖u‖ ≤ 1 ∧ ∀ v : E, ‖v‖ ≤ 1 → ⟪x,v⟫_ℝ - F v ≤ ⟪x,u⟫_ℝ - F u := by
  let score := fun v : E ↦ ⟪x,v⟫_ℝ - F v
  have hcon : ContinuousOn score (unitBall E) :=
    ((continuous_const.inner continuous_id).continuousOn).sub hc
  have hconc : ConcaveOn ℝ (unitBall E) score := by
    refine ⟨hcv.1, ?_⟩
    intro u hu v hv a b ha hb hab
    have h := hcv.2 hu hv ha hb hab
    simp only [score, inner_add_right, real_inner_smul_right, smul_eq_mul] at h ⊢
    linarith
  obtain ⟨u,hu,hmax⟩ := ball_has_max score
    (fun _ _ ↦ Metric.isClosed_closedBall.isClosed_le continuousOn_const hcon)
    (fun z _ ↦ hconc.convex_ge (score z))
  exact ⟨u,(unitBall_iff u).mp hu, fun v hv ↦ hmax v ((unitBall_iff v).mpr hv)⟩

theorem unique_sphere_peak {F : E → ℝ} (hcv : ConvexOn ℝ (unitBall E) F)
    (hc : ContinuousOn F (unitBall E)) (hexit : HasFlatExit F)
    (hstrict : StrictSphereChords F) (x : E) : ∃! n : E, UnitPeak F x n := by
  obtain ⟨u,hu,hmax⟩ := ball_score_max hcv hc x
  obtain ⟨n,hn,hglobal⟩ := sphere_max_of_ball_max hexit x u hu hmax
  refine ⟨n, ⟨hn, fun v hv ↦ hglobal v hv.le⟩, ?_⟩
  intro v hv
  by_contra hne
  have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
  have hsum : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  have hmid := hcv.1 ((unitBall_iff v).mpr hv.1.le) ((unitBall_iff n).mpr hn.le) hhalf hhalf hsum
  have hbound := hglobal _ ((unitBall_iff _).mp hmid)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hbound
  have hother := hv.2 n hn
  have hs := hstrict v n hv.1 hn hne
  linarith

/-- The halfspace description uses one supporting sphere point, with no upper bound on the centre. -/
theorem counterexample_of_geometry {F : E → ℝ} (hcv : ConvexOn ℝ (unitBall E) F)
    (hc : ContinuousOn F (unitBall E)) (hnon : ∀ v : E, ‖v‖ = 1 → 0 ≤ F v)
    (hexit : HasFlatExit F) (hstrict : StrictSphereChords F) :
    ∃ A : Set E, A.Nonempty ∧ IsClosed A ∧ (¬Convex ℝ A) ∧
      ∀ x : E, ∃! y : E, y ∈ A ∧ ∀ z ∈ A, dist x y ≤ dist x z := by
  let A := HalfspaceUnion F
  have hproj (x : E) : ∃! y : E, IsNearest A x y :=
    halfspaceUnion_nearest F x (unique_sphere_peak hcv hc hexit hstrict x)
  obtain ⟨e,he,_⟩ := unique_sphere_peak hcv hc hexit hstrict (0:E)
  let R := 1 + max (F e) (F (-e))
  have far (n : E) (hn : ‖n‖ = 1) (hb : 1 + F n ≤ R) : R • n ∈ A := by
    refine ⟨n,hn,?_⟩
    simpa only [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] using hb
  have hp := far e he.1 (add_le_add_left (le_max_left _ _) 1)
  have hm := far (-e) (by simp [he.1]) (add_le_add_left (le_max_right _ _) 1)
  have hout : (0:E) ∉ A := by
    rintro ⟨n,hn,h⟩
    simp only [inner_zero_left] at h
    linarith [hnon n hn]
  refine ⟨A,⟨_,hp⟩,?_,?_,?_⟩
  · rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨y,hy,_⟩ := hproj x
    by_cases heq : y = x
    · simpa only [heq] using hy.1
    · have hpos : 0 < dist x y := dist_pos.mpr (Ne.symm heq)
      obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hx _ hpos
      have hmin : dist x y ≤ dist x z := by
        simpa only [dist_eq_norm',ge_iff_le] using hy.2 z hz
      exact (not_lt_of_ge hmin hd).elim
  · intro hA
    have h := hA hp hm (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2+1/2=1)
    exact hout (by simpa using h)
  · intro x
    simpa only [IsNearest, dist_eq_norm', ge_iff_le] using hproj x

#print axioms counterexample_of_geometry
end SeparableChebyshev
