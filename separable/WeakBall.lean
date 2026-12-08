import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual

open Set Metric NormedSpace
open scoped InnerProductSpace
noncomputable section
namespace ChebyshevCandidate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

abbrev unitBall (E : Type*) [NormedAddCommGroup E] := Metric.closedBall (0:E) 1

theorem weak_compact_ball : IsCompact ((toWeakSpace ℝ E) '' unitBall E) := by
  let R := InnerProductSpace.toDual ℝ E
  let g (l : WeakDual ℝ E) : WeakSpace ℝ E := toWeakSpace ℝ E (R.symm (WeakDual.toNormedDual l))
  have hg : Continuous g := by
    apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ E).flip
    intro f
    have ef : (fun l : WeakDual ℝ E => (topDualPairing ℝ E).flip (g l) f) =
        (fun l : WeakDual ℝ E => l (R.symm f)) := by
      funext l
      change f (R.symm (WeakDual.toNormedDual l)) = l (R.symm f)
      rw [← InnerProductSpace.toDual_symm_apply (y := f), real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [ef]
    exact WeakDual.eval_continuous _
  have hK := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : Dual ℝ E) (1:ℝ)).image hg
  convert hK using 1
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Dual.toWeakDual (R u), ?_, ?_⟩
    · change R u ∈ Metric.closedBall 0 1
      simpa [unitBall, Metric.mem_closedBall] using hu
    · change toWeakSpace ℝ E (R.symm (R u)) = _
      simp
  · rintro ⟨l, hl, rfl⟩
    refine ⟨R.symm (WeakDual.toNormedDual l), ?_, rfl⟩
    change WeakDual.toNormedDual l ∈ Metric.closedBall 0 1 at hl
    simpa [unitBall, Metric.mem_closedBall] using hl

theorem ball_has_max (f : E → ℝ)
    (cls : ∀ b ∈ unitBall E, IsClosed {u ∈ unitBall E | f b ≤ f u})
    (cvx : ∀ b ∈ unitBall E, Convex ℝ {u ∈ unitBall E | f b ≤ f u}) :
    ∃ u ∈ unitBall E, ∀ v ∈ unitBall E, f v ≤ f u := by
  classical
  let B := unitBall E
  let T := toWeakSpace ℝ E
  have h0 : (0:E) ∈ B := by simp [B,unitBall]
  let b0 : B := ⟨0,h0⟩
  letI : Nonempty B := ⟨b0⟩
  let L (b : B) : Set E := {u ∈ B | f b ≤ f u}
  let K (b : B) := T '' L b
  have hk (b : B) : IsClosed (K b) := by
    have hcl : closure (K b) = K b :=
      ((cvx b b.2).toWeakSpace_closure ℝ).symm.trans (by rw [(cls b b.2).closure_eq])
    rw [← hcl]
    exact isClosed_closure
  have hd : Directed (· ⊇ ·) K := by
    intro a b
    have sub (i j : B) (h : f i ≤ f j) : K j ⊆ K i := by
      apply image_mono
      intro u hu
      exact ⟨hu.1,h.trans hu.2⟩
    rcases le_total (f a) (f b) with h|h
    · exact ⟨b,sub a b h,Subset.rfl⟩
    · exact ⟨a,Subset.rfl,sub b a h⟩
  have hn (b : B) : (K b).Nonempty := ⟨T b,b,⟨b.2,le_rfl⟩,rfl⟩
  have hco (b : B) : IsCompact (K b) := weak_compact_ball.of_isClosed_subset (hk b)
    (image_mono (fun _ hu => hu.1))
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hd hn hco hk
  have all := mem_iInter.mp hy
  obtain ⟨u,hu,he⟩ := all b0
  refine ⟨u,hu.1,?_⟩
  intro v hv
  obtain ⟨w,hw,hwe⟩ := all (⟨v,hv⟩ : B)
  have hwu : w = u := T.injective (hwe.trans he.symm)
  simpa [hwu] using hw.2

end ChebyshevCandidate
