import EnergyBase
import WeakBall
import Mathlib.Topology.Semicontinuous

open Set Metric NormedSpace
open scoped InnerProductSpace
noncomputable section
namespace ChebyshevCandidate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem max_of_weak_closed (f : E → ℝ)
    (cls : ∀ b ∈ unitBall E, IsClosed ((toWeakSpace ℝ E) '' {u ∈ unitBall E | f b ≤ f u})) :
    ∃ u ∈ unitBall E, ∀ v ∈ unitBall E, f v ≤ f u := by
  classical
  let B := unitBall E
  let T := toWeakSpace ℝ E
  have h0 : (0:E) ∈ B := by simp [B,unitBall]
  let b0 : B := ⟨0,h0⟩
  letI : Nonempty B := ⟨b0⟩
  let L (b : B) : Set E := {u ∈ B | f b ≤ f u}
  let K (b : B) := T '' L b
  have hk (b : B) : IsClosed (K b) := cls b b.2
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


theorem lsc_nonneg_tsum {X I : Type*} [TopologicalSpace X] (f : I → X → ℝ)
    (hs : ∀ x, Summable fun i ↦ f i x) (hn : ∀ i x, 0 ≤ f i x)
    (hc : ∀ i, LowerSemicontinuous (f i)) : LowerSemicontinuous (fun x ↦ ∑' i, f i x) := by
  classical
  have h (x : X) := isLUB_hasSum (fun i ↦ hn i x) (hs x).hasSum
  have he : (fun x ↦ ∑' i, f i x) = (fun x ↦ ⨆ s : Finset I, ∑ i ∈ s, f i x) :=
    funext (fun x ↦ (h x).ciSup_eq.symm)
  rw [he]
  exact lowerSemicontinuous_ciSup (fun x ↦ (h x).bddAbove) (fun s ↦ lowerSemicontinuous_sum (fun i _ ↦ hc i))

theorem inner_weak (a : E) : Continuous fun x : WeakSpace ℝ E ↦ ⟪a,(toWeakSpace ℝ E).symm x⟫_ℝ :=
  WeakBilin.eval_continuous (topDualPairing ℝ E).flip (InnerProductSpace.toDualMap ℝ E a)

variable {I : Type*}
local notation "V" => HVec I
private abbrev unweak {J : Type*} (x : WeakSpace ℝ (HVec J)) : HVec J := (toWeakSpace ℝ (HVec J)).symm x

theorem coord_weak (i : I) : Continuous fun x : WeakSpace ℝ V ↦ (unweak x) i := by
  classical
  simpa only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] using
    inner_weak (lp.single 2 i (1:ℝ) : V)

theorem energy_weak_lsc (c : I → V) (hc : ∀ i, ‖c i‖ ≤ 1) :
    LowerSemicontinuous fun x : WeakSpace ℝ V ↦ energy c (unweak x) := by
  classical
  have hp (i : I) : Continuous fun x : WeakSpace ℝ V ↦ posV (unweak x) i :=
    (coord_weak i).max continuous_const
  have hn (i : I) : Continuous fun x : WeakSpace ℝ V ↦ negV (unweak x) i :=
    (coord_weak i).neg.max continuous_const
  have hw (j : I) : Continuous fun x : WeakSpace ℝ V ↦ weight (unweak x) j := (hn j).pow 2
  have hfirst : LowerSemicontinuous fun x : WeakSpace ℝ V ↦ ∑' i, 100*(negV (unweak x) i)^2 :=
    lsc_nonneg_tsum _ (fun x ↦ (coordinate_sq_summable (negV (unweak x))).mul_left 100)
      (fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
      (fun i ↦ (continuous_const.mul ((hn i).pow 2)).lowerSemicontinuous)
  have hterm (i : I) : LowerSemicontinuous fun x : WeakSpace ℝ V ↦ term c (posV (unweak x)) (weight (unweak x)) i := by
    let A (j : I) (x : WeakSpace ℝ V) := (posV (unweak x) i)^2 * (weight (unweak x) j-c i j)^2
    have aid (x : WeakSpace ℝ V) : term c (posV (unweak x)) (weight (unweak x)) i = ∑' j, A j x := by
      unfold term A
      rw [tsum_mul_left,squared_norm]
      rfl
    simp_rw [aid]
    apply lsc_nonneg_tsum
    · intro x
      exact (coordinate_sq_summable (weight (unweak x)-c i)).mul_left ((posV (unweak x) i)^2)
    · exact fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact fun j ↦ (((hp i).pow 2).mul (((hw j).sub continuous_const).pow 2)).lowerSemicontinuous
  have hcharge := lsc_nonneg_tsum _ (fun x : WeakSpace ℝ V ↦ sum_term c hc (posV (unweak x)) (weight (unweak x)))
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hterm
  simpa only [tsum_mul_left, ←squared_norm,energy,charge] using hfirst.add hcharge

theorem price_attained (c : I → V) (hc : ∀ i, ‖c i‖ ≤ 1) (x : V) :
    ∃ u : V, ‖u‖ ≤ 1 ∧ ∀ v : V, ‖v‖ ≤ 1 → ⟪x,v⟫_ℝ-energy c v ≤ ⟪x,u⟫_ℝ-energy c u := by
  let T := toWeakSpace ℝ V
  let f (u : V) := ⟪x,u⟫_ℝ-energy c u
  have hl := (energy_weak_lsc c hc).add (inner_weak x).neg.lowerSemicontinuous
  have cls (b : V) (_ : b ∈ unitBall V) :
      IsClosed (T '' {u ∈ unitBall V | f b ≤ f u}) := by
    let S := (fun w : WeakSpace ℝ V ↦ energy c (unweak w) + -⟪x,unweak w⟫_ℝ) ⁻¹' Iic (-f b)
    have eq : T '' {u ∈ unitBall V | f b ≤ f u} = T '' unitBall V ∩ S := by
      ext w
      constructor
      · rintro ⟨a,⟨ha,hfa⟩,rfl⟩
        refine ⟨⟨a,ha,rfl⟩,?_⟩
        change energy c a + -⟪x,a⟫_ℝ ≤ -f b
        change f b ≤ ⟪x,a⟫_ℝ-energy c a at hfa
        linarith
      · rintro ⟨⟨a,ha,rfl⟩,hma⟩
        refine ⟨a,⟨ha,?_⟩,rfl⟩
        change energy c a + -⟪x,a⟫_ℝ ≤ -f b at hma
        change f b ≤ ⟪x,a⟫_ℝ-energy c a
        linarith
    rw [eq]
    have hcl : closure (T '' unitBall V) = T '' unitBall V :=
      ((convex_closedBall (0:V) 1).toWeakSpace_closure ℝ).symm.trans (by rw [Metric.isClosed_closedBall.closure_eq])
    have hcb : IsClosed (T '' unitBall V) := hcl ▸ isClosed_closure
    exact hcb.inter (hl.isClosed_preimage _)
  simpa only [unitBall,Metric.mem_closedBall,dist_zero_right,f] using max_of_weak_closed f cls
end ChebyshevCandidate
