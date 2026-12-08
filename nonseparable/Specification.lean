import Counterexample
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace ChebyshevSpecification

/-- The counterexample refutes the universal assertion using the ordinary metric
infimum and with both quantifiers ranging over the given complete real Hilbert space. -/
theorem general_is_false : ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H], ∀ A : Set H, A.Nonempty →
    (∀ x : H, ∃! y : H, y ∈ A ∧ dist x y = Metric.infDist x A) → Convex ℝ A) := by
  intro hall
  obtain ⟨A,hA,_,hnc,hp⟩ := ChebyshevCandidate.chebyshev_counterexample
  apply hnc
  apply hall (ℓ²(ℝ × ℝ, ℝ)) A hA
  intro x
  obtain ⟨y,⟨hy,hmin⟩,hu⟩ := hp x
  refine ⟨y,⟨hy,le_antisymm ((Metric.le_infDist hA).mpr (fun _ hz ↦ hmin _ hz))
    (Metric.infDist_le_dist_of_mem hy)⟩,?_⟩
  rintro w ⟨hw,hd⟩
  apply hu w
  exact ⟨hw,fun z hz ↦ hd.trans_le (Metric.infDist_le_dist_of_mem hz)⟩

#print axioms general_is_false
end ChebyshevSpecification
