import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Real.Cardinality

open Set Cardinal
open scoped Cardinal InnerProductSpace
noncomputable section
namespace ChebyshevCandidate

abbrev Index := ℝ × ℝ
abbrev Ambient := ℓ²(Index, ℝ)

theorem coordinate_sq_summable {I : Type*} (f : ℓ²(I, ℝ)) :
    Summable (fun i => (f i)^2) := by
  simpa [pow_two] using lp.summable_inner (𝕜 := ℝ) f f

theorem support_countable {I : Type*} (f : ℓ²(I, ℝ)) : (Function.support f).Countable := by
  simpa [Function.support] using (coordinate_sq_summable f).countable_support

private theorem enumerate_exists (f : Ambient) :
    ∃ a : ℕ → Index, insert 0 (Function.support f) = range a :=
  ((support_countable f).insert 0).exists_eq_range (by exact ⟨0, mem_insert _ _⟩)

private def indices (f : Ambient) : ℕ → Index := Classical.choose (enumerate_exists f)
private def records (f : Ambient) (k : ℕ) : Index × ℝ := (indices f k, f (indices f k))

private theorem recover_nonzero {f g : Ambient} (e : records f = records g)
    (i : Index) (hi : f i ≠ 0) : f i = g i := by
  have hmem : i ∈ insert 0 (Function.support f) := mem_insert_of_mem _ hi
  rw [Classical.choose_spec (enumerate_exists f)] at hmem
  obtain ⟨k,hk⟩ := hmem
  change indices f k = i at hk
  have eq := congrFun e k
  have first := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  change indices f k = indices g k at first
  change f (indices f k) = g (indices g k) at second
  rwa [← first, hk] at second

private theorem records_injective : Function.Injective records := by
  intro f g e
  apply Subtype.ext
  funext i
  by_cases h : f i = 0
  · by_cases k : g i = 0
    · exact h.trans k.symm
    · exact (recover_nonzero e.symm i k).symm
  · exact recover_nonzero e i h

private theorem code_exists : Nonempty ((ℕ → Index × ℝ) ↪ ℝ) := by
  apply (Cardinal.le_def _ _).mp
  apply le_of_eq
  simp [Index, Cardinal.mk_arrow, Cardinal.mk_prod, Cardinal.mk_real,
    Cardinal.continuum_mul_self, Cardinal.continuum_power_aleph0]

private def code (f : Ambient) : ℝ := (Classical.choice code_exists) (records f)
private theorem code_injective : Function.Injective code :=
  (Classical.choice code_exists).injective.comp records_injective

private theorem unused_exists (f : Ambient) : ∃ r : ℝ, f (code f,r) = 0 := by
  by_contra! h
  have hi : Function.Injective (fun r : ℝ => (code f,r)) :=
    fun a b hab => congrArg Prod.snd hab
  have hc := (support_countable f).preimage hi
  apply Cardinal.not_countable_real
  apply hc.mono
  intro r _
  exact h r

def label (f : Ambient) : Index := (code f, Classical.choose (unused_exists f))
theorem label_fresh (f : Ambient) : f (label f) = 0 :=
  Classical.choose_spec (unused_exists f)
theorem label_injective : Function.Injective label := by
  intro f g h
  exact code_injective (congrArg Prod.fst h)

end ChebyshevCandidate
