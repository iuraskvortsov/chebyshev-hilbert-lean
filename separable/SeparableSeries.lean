import SeparableRecurrence

open Set Filter
noncomputable section
namespace SeparableChebyshev

theorem weighted_geometric (c : ℝ) (n : ℕ) :
    coefficient n * (c * 2500^n) = (c/10000) * (1/4:ℝ)^n := by
  unfold coefficient
  rw [pow_succ,show (1/4:ℝ) = (1/10000:ℝ)*2500 by norm_num,mul_pow]
  ring

theorem summable_majorant_bound (c : ℝ) :
    Summable (fun n ↦ coefficient n * (c * 2500^n)) := by
  simp only [weighted_geometric]
  exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).mul_left _

section Potential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E} {C : ℕ → E → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem summable_potential_of_bounds {u : E}
    (h : ∀ n, C n u ∈ Icc (0:ℝ) (100*2500^n)) :
    Summable (fun n ↦ coefficient n * C n u) :=
  .of_nonneg_of_le (fun n ↦ mul_nonneg (coefficient_pos n).le (h n).1)
    (fun n ↦ mul_le_mul_of_nonneg_left (h n).2 (coefficient_pos n).le) (summable_majorant_bound 100)

omit [NormedSpace ℝ E] in
theorem potential_continuous (h : ∀ u ∈ B, ∀ n, C n u ∈ Icc (0:ℝ) (100*2500^n))
    (hc : ∀ n, ContinuousOn (C n) B) : ContinuousOn (potential C) B := by
  apply continuousOn_tsum (fun n ↦ continuousOn_const.mul (hc n)) (summable_majorant_bound 100)
  intro n u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (coefficient_pos n).le (h u hu n).1)]
  exact mul_le_mul_of_nonneg_left (h u hu n).2 (coefficient_pos n).le

theorem sum_gap_eq {x y : E} (hx : Summable (fun n ↦ coefficient n * C n x))
    (hy : Summable (fun n ↦ coefficient n * C n y))
    (hm : Summable (fun n ↦ coefficient n * C n (middle x y))) :
    HasSum (fun n ↦ coefficient n * gap (C n) x y) (gap (potential C) x y) := by
  have h := (((hx.hasSum.add hy.hasSum).mul_left ((1:ℝ)/2)).sub hm.hasSum)
  convert h using 1
  · funext n
    simp only [gap]
    ring
  · simp only [gap,potential]
    ring

theorem potential_midConvex (hB : ∀ x ∈ B, ∀ y ∈ B, middle x y ∈ B)
    (h : ∀ u ∈ B, Summable (fun n ↦ coefficient n * C n u))
    (hc : ∀ n, MidConvexOn B (C n)) : MidConvexOn B (potential C) := by
  intro x hx y hy
  have hs := sum_gap_eq (h x hx) (h y hy) (h _ (hB x hx y hy))
  rw [← hs.tsum_eq]
  exact tsum_nonneg (fun n ↦ mul_nonneg (coefficient_pos n).le (hc n x hx y hy))

theorem zero_gaps_of_potential {x y : E} (hx : Summable (fun n ↦ coefficient n * C n x))
    (hy : Summable (fun n ↦ coefficient n * C n y))
    (hm : Summable (fun n ↦ coefficient n * C n (middle x y)))
    (hn : ∀ n, 0 ≤ gap (C n) x y) (hz : gap (potential C) x y = 0) :
    ∀ n, gap (C n) x y = 0 := by
  have hs := sum_gap_eq hx hy hm
  intro n
  have h := hs.summable.le_tsum n (fun i _ ↦ mul_nonneg (coefficient_pos i).le (hn i))
  rw [hs.tsum_eq,hz] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h (coefficient_pos n)) (hn n)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem potential_nonneg {u : E} (h : ∀ n, 0 ≤ C n u) : 0 ≤ potential C u :=
  tsum_nonneg (fun n ↦ mul_nonneg (coefficient_pos n).le (h n))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem potential_increment {u v : E} {t k : ℝ}
    (hu : Summable (fun n ↦ coefficient n * C n u))
    (hv : Summable (fun n ↦ coefficient n * C n v))
    (hd : ∀ n, C n v - C n u ≤ (k*2500^n)*t^2) :
    potential C v - potential C u ≤ (∑' n, coefficient n * (k*2500^n))*t^2 := by
  have h := (hv.sub hu).tsum_le_tsum (g := fun n ↦ coefficient n * (k*2500^n)*t^2)
    (fun n ↦ by
      change coefficient n * C n v - coefficient n * C n u ≤ coefficient n * (k*2500^n)*t^2
      linarith only [mul_le_mul_of_nonneg_left (hd n) (coefficient_pos n).le])
    ((summable_majorant_bound k).mul_right _)
  rwa [hv.tsum_sub hu,(summable_majorant_bound k).tsum_mul_right] at h

end Potential
end SeparableChebyshev
