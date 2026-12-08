import Boundary

open Set
open scoped InnerProductSpace
noncomputable section
namespace ChebyshevCandidate

theorem price_bound {u : Ambient} (hu : ‖u‖ ≤ 1) : energy anchor u ≤ 104 := by
  have hw := weight_norm_ball hu
  have hneg : ‖negV u‖^2 ≤ 1 := by
    have h := (negV_norm _).trans hu
    nlinarith [norm_nonneg (negV u)]
  have hpos : ‖posV u‖^2 ≤ 1 := by
    have h := (posV_norm _).trans hu
    nlinarith [norm_nonneg (posV u)]
  have hi (i : Index) : term anchor (posV u) (weight u) i ≤ (posV u i)^2*4 := by
    have hd : ‖weight u-anchor i‖ ≤ 2 := by linarith [norm_sub_le (weight u) (anchor i),anchor_norm i]
    have hsq : ‖weight u-anchor i‖^2 ≤ 4 := by nlinarith [norm_nonneg (weight u-anchor i)]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have ht := (sum_term anchor anchor_norm (posV u) (weight u)).tsum_le_tsum hi
    ((coordinate_sq_summable (posV u)).mul_right 4)
  rw [tsum_mul_right,←squared_norm] at ht
  change charge anchor (posV u) (weight u) ≤ ‖posV u‖^2*4 at ht
  unfold energy
  linarith

def counterexample : Set Ambient := HalfspaceUnion (energy anchor)
theorem far_point {n : Ambient} (hn : ‖n‖=1) : (105:ℝ) • n ∈ counterexample := by
  refine ⟨n,hn,?_⟩
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
  linarith [price_bound hn.le]
theorem origin_outside : (0:Ambient) ∉ counterexample := by
  rintro ⟨n,_,hn⟩
  simp only [inner_zero_left] at hn
  linarith [energy_nonneg anchor n]
theorem counterexample_nonempty : counterexample.Nonempty := by
  let e : Ambient := axis (0:Index) 1
  have h : ‖e‖=1 := by simp [e]
  exact ⟨_,far_point h⟩
theorem counterexample_nonconvex : ¬Convex ℝ counterexample := by
  let e : Ambient := axis (0:Index) 1
  have h : ‖e‖=1 := by simp [e]
  have h' : ‖-e‖=1 := by rw [norm_neg,h]
  intro hc
  have hm := hc (far_point h) (far_point h') (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2+1/2=1)
  have hs : ((1:ℝ)/2) • ((105:ℝ) • e) + ((1:ℝ)/2) • ((105:ℝ) • (-e)) = 0 := by simp
  exact origin_outside (hs ▸ hm)

theorem counterexample_projection (x : Ambient) : ∃! y, IsNearest counterexample x y :=
  halfspaceUnion_nearest (energy anchor) x (unique_unit_peak x)

theorem counterexample_closed : IsClosed counterexample := by
  rw [←closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨y,hy,_⟩ := counterexample_projection x
  by_cases h : y=x
  · simpa only [h] using hy.1
  · have hpos : 0 < dist x y := dist_pos.mpr (Ne.symm h)
    obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hx _ hpos
    have hm : dist x y ≤ dist x z := by
      simpa only [dist_eq_norm',ge_iff_le] using hy.2 z hz
    exact False.elim ((not_lt_of_ge hm) hd)

/-- A closed, nonempty, nonconvex subset of a single complete real Hilbert space has
a unique nearest member for each center in the entire ambient space. -/
theorem chebyshev_counterexample :
    ∃ A : Set (ℓ²(ℝ × ℝ, ℝ)), A.Nonempty ∧ IsClosed A ∧ (¬Convex ℝ A) ∧
      ∀ x : ℓ²(ℝ × ℝ, ℝ), ∃! y : ℓ²(ℝ × ℝ, ℝ), y ∈ A ∧
        ∀ z ∈ A, dist x y ≤ dist x z := by
  refine ⟨counterexample,counterexample_nonempty,counterexample_closed,counterexample_nonconvex,?_⟩
  intro x
  simpa only [IsNearest,dist_eq_norm',ge_iff_le] using counterexample_projection x

#print axioms chebyshev_counterexample

end ChebyshevCandidate
