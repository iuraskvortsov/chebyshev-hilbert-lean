import Audit.Expected
import SeparableProof

namespace SeparableAudit

theorem the_required_statement : Required := SeparableChebyshev.counterexample

theorem universal_convexity_refuted : ¬ UniversalConvexity := by
  intro h
  obtain ⟨A, hne, _, hnc, nearest⟩ := the_required_statement
  exact hnc (h A hne nearest)

#print axioms universal_convexity_refuted
end SeparableAudit

