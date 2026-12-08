import SeparableRigidity
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set
noncomputable section
namespace SeparableChebyshev

theorem model_counterexample : ∃ A : Set Model, A.Nonempty ∧ IsClosed A ∧ (¬ Convex ℝ A) ∧
    ∀ x : Model, ∃! y : Model, y ∈ A ∧ ∀ z ∈ A, dist x y ≤ dist x z := by
  have hB : ChebyshevCandidate.unitBall Model = Ball := by
    ext x
    simp [ChebyshevCandidate.unitBall,Metric.mem_closedBall,Ball]
  have hc : ContinuousOn F (ChebyshevCandidate.unitBall Model) := hB ▸ F_continuous
  have hmid : MidConvexOn (ChebyshevCandidate.unitBall Model) F := by rw [hB]; exact F_mid
  have hcv : ConvexOn ℝ (ChebyshevCandidate.unitBall Model) F :=
    convexOn_of_midConvexOn (convex_closedBall _ _) hc hmid
  exact counterexample_of_geometry hcv hc (fun _ hx ↦ F_nonneg hx.le) flat_exit strict_chords

/-- The minimizer is quantified in the standard sequence space and minimizes over the whole set. -/
theorem counterexample_min :
    ∃ A : Set (lp (fun _ : ℕ ↦ ℝ) 2), A.Nonempty ∧ IsClosed A ∧ (¬ Convex ℝ A) ∧
      ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, ∃! y : lp (fun _ : ℕ ↦ ℝ) 2,
        y ∈ A ∧ ∀ z ∈ A, dist x y ≤ dist x z := by
  obtain ⟨S,hne,hcl,hnc,hproj⟩ := model_counterexample
  let e := standardCoordinates
  refine ⟨e '' S,hne.image e,e.toHomeomorph.isClosedMap S hcl,?_,?_⟩
  · intro h
    have hh := h.linear_preimage e.toLinearEquiv.toLinearMap
    change Convex ℝ (e ⁻¹' (e '' S)) at hh
    rw [Set.preimage_image_eq _ e.injective] at hh
    exact hnc hh
  · intro X
    obtain ⟨x,rfl⟩ := e.surjective X
    obtain ⟨y,⟨hy,hmin⟩,huniq⟩ := hproj x
    refine ⟨e y,⟨⟨y,hy,rfl⟩,?_⟩,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      simpa only [e.dist_map] using hmin z hz
    · rintro _ ⟨⟨z,hz,rfl⟩,hzmin⟩
      apply congrArg e
      apply huniq z
      refine ⟨hz,fun t ht ↦ ?_⟩
      simpa only [e.dist_map] using hzmin (e t) ⟨t,ht,rfl⟩

/-- Unconditional counterexample to convexity in full real ℓ²(ℕ), using the ordinary metric infimum. -/
theorem counterexample :
    ∃ A : Set (lp (fun _ : ℕ ↦ ℝ) 2), A.Nonempty ∧ IsClosed A ∧ (¬ Convex ℝ A) ∧
      ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, ∃! y : lp (fun _ : ℕ ↦ ℝ) 2,
        y ∈ A ∧ dist x y = Metric.infDist x A := by
  obtain ⟨A,hne,hcl,hnc,hproj⟩ := counterexample_min
  refine ⟨A,hne,hcl,hnc,fun x ↦ ?_⟩
  obtain ⟨y,⟨hy,hmin⟩,huniq⟩ := hproj x
  refine ⟨y,⟨hy,le_antisymm ((Metric.le_infDist hne).mpr (fun _ hz ↦ hmin _ hz))
    (Metric.infDist_le_dist_of_mem hy)⟩,?_⟩
  rintro w ⟨hw,hd⟩
  exact huniq w ⟨hw,fun z hz ↦ hd.trans_le (Metric.infDist_le_dist_of_mem hz)⟩

#print axioms counterexample
end SeparableChebyshev
