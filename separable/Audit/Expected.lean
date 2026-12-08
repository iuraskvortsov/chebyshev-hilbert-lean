import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/- This statement is elaborated using only mathlib's topology, metric and linear structure. -/
noncomputable section
namespace SeparableAudit

abbrev H := lp (fun _ : Nat ↦ Real) 2

def Chebyshev (A : Set H) : Prop :=
  ∀ x : H, ∃! y : H, y ∈ A ∧ dist x y = Metric.infDist x A

def Required : Prop :=
  ∃ A : Set H, Set.Nonempty A ∧ IsClosed A ∧ (¬ Convex Real A) ∧ Chebyshev A

def UniversalConvexity : Prop :=
  ∀ A : Set H, Set.Nonempty A → Chebyshev A → Convex Real A

example : CompleteSpace H := inferInstance
example : InnerProductSpace Real H := inferInstance

theorem standard_separable : TopologicalSpace.SeparableSpace H := by
  let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hs := ((Set.countable_range b).isSeparable.span (R := ℝ)).closure
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  exact TopologicalSpace.isSeparable_univ_iff.mp (hd.closure_eq ▸ hs)

end SeparableAudit

