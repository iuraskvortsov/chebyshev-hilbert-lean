import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped InnerProductSpace
namespace ChebyshevCandidate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def UnitPeak (F : E → ℝ) (x n : E) : Prop :=
  ‖n‖ = 1 ∧ ∀ v : E, ‖v‖ = 1 → ⟪x,v⟫_ℝ - F v ≤ ⟪x,n⟫_ℝ - F n

def HalfspaceUnion (F : E → ℝ) : Set E :=
  {y | ∃ n : E, ‖n‖ = 1 ∧ 1 + F n ≤ ⟪y,n⟫_ℝ}

def IsNearest (A : Set E) (x y : E) : Prop :=
  y ∈ A ∧ ∀ z ∈ A, ‖z-x‖ ≥ ‖y-x‖

theorem halfspaceUnion_nearest (F : E → ℝ) (x : E)
    (peak : ∃! n : E, UnitPeak F x n) : ∃! y : E, IsNearest (HalfspaceUnion F) x y := by
  classical
  by_cases hx : x ∈ HalfspaceUnion F
  · refine ⟨x, ⟨hx, ?_⟩, ?_⟩
    · intro z _
      simpa using norm_nonneg (z - x)
    · intro z hz
      have h := hz.2 x hx
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg (z-x))))
  obtain ⟨n, hn, hnu⟩ := peak
  let d := 1 + F n - ⟪x,n⟫_ℝ
  have hd : 0 < d := by
    dsimp [d]
    by_contra! h
    exact hx ⟨n, hn.1, by linarith⟩
  let y := x + d • n
  have hy : y ∈ HalfspaceUnion F := by
    refine ⟨n, hn.1, ?_⟩
    simp only [y, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn.1]
    dsimp [d]
    ring_nf
    exact le_rfl
  have hdist : ‖y - x‖ = d := by
    simp [y, norm_smul, Real.norm_eq_abs, abs_of_pos hd, hn.1]
  have bound (z m : E) (hm : ‖m‖ = 1) (hmz : 1 + F m ≤ ⟪z,m⟫_ℝ) :
      d ≤ ⟪z-x,m⟫_ℝ := by
    rw [inner_sub_left]
    have hpeak := hn.2 m hm
    dsimp [d]
    linarith
  have cs (z m : E) (hm : ‖m‖ = 1) : ⟪z-x,m⟫_ℝ ≤ ‖z-x‖ := by
    simpa [hm] using real_inner_le_norm (z-x) m
  refine ⟨y, ⟨hy, ?_⟩, ?_⟩
  · rintro z ⟨m,hm,hmz⟩
    rw [hdist]
    exact (bound z m hm hmz).trans (cs z m hm)
  · intro z hz
    obtain ⟨m,hm,hmz⟩ := hz.1
    have hzy := hz.2 y hy
    rw [hdist] at hzy
    have he := le_antisymm ((cs z m hm).trans hzy) (bound z m hm hmz)
    have hnorm : ‖z-x‖ = d := le_antisymm hzy ((bound z m hm hmz).trans (cs z m hm))
    have hmpeak : UnitPeak F x m := by
      refine ⟨hm, fun v hv ↦ ?_⟩
      have h1 := hn.2 v hv
      rw [inner_sub_left] at he
      dsimp [d] at he
      linarith
    have hmn := hnu m hmpeak
    subst m
    have hzero : ‖(z-x) - d • n‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, he, hnorm, norm_smul, Real.norm_eq_abs,
        abs_of_pos hd, hn.1]
      ring
    have hvec : (z-x) - d • n = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg ((z-x) - d • n)])
    have hzsum := sub_eq_iff_eq_add.mp (sub_eq_zero.mp hvec)
    simpa [y, add_comm] using hzsum

end ChebyshevCandidate
