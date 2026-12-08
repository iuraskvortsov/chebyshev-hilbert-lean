import SeparableProjections
import SeparableCosts

open Set Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace SeparableChebyshev

abbrev Ball : Set Model := {u | ‖u‖ ≤ 1}

theorem ball_middle {x y : Model} (hx : x ∈ Ball) (hy : y ∈ Ball) : middle x y ∈ Ball :=
  middle_unit_norm hx hy

theorem abs_sq_sub_unit {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |a^2-b^2| ≤ 2*|a-b| := by
  have h := diff_sq_weights ha hb (le_refl |a-b|)
  have k := diff_sq_weights hb ha (le_refl |b-a|)
  rw [abs_sub_comm b a] at k
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem square_middle_le {a b v : ℝ} (hv : 0 ≤ v) (h : v ≤ (a+b)/2) : v^2 ≤ (a^2+b^2)/2 := by
  nlinarith only [sq_le_sq' (by linarith : -((a+b)/2) ≤ v) h, sq_nonneg (a-b)]

theorem inner_lip_unit {e : Model} (he : ‖e‖ = 1) (x y : Model) :
    |⟪x,e⟫_ℝ-⟪y,e⟫_ℝ| ≤ ‖x-y‖ := by
  rw [← inner_sub_left]
  simpa only [he,mul_one] using abs_real_inner_le_norm (x-y) e

def margin (e : Model) (ε : ℝ) (u : Model) : ℝ := max (-⟪u,e⟫_ℝ-ε) 0

theorem margin_unit {e u : Model} (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) (hu : u ∈ Ball) :
    margin e ε u ∈ Icc (0:ℝ) 1 := by
  have h := abs_real_inner_le_norm u e
  rw [he,mul_one] at h
  refine ⟨le_max_right _ _,max_le ?_ zero_le_one⟩
  linarith [(abs_le.mp h).1, (show ‖u‖ ≤ 1 from hu)]

theorem margin_mid (e : Model) (ε : ℝ) (x y : Model) :
    margin e ε (middle x y) ≤ (margin e ε x + margin e ε y)/2 := by
  simp only [margin,middle,inner_add_left,real_inner_smul_left]
  convert positive_part_mid (-⟪x,e⟫_ℝ-ε) (-⟪y,e⟫_ℝ-ε) using 2; ring

theorem margin_lip {e : Model} (he : ‖e‖ = 1) (ε : ℝ) (x y : Model) :
    |margin e ε x-margin e ε y| ≤ ‖x-y‖ := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [show -⟪x,e⟫_ℝ-ε-(-⟪y,e⟫_ℝ-ε) = ⟪y,e⟫_ℝ-⟪x,e⟫_ℝ by ring,abs_sub_comm]
  exact inner_lip_unit he x y

def gauge (N : ℕ) (e : Model) (ε : ℝ) (u : Model) : ℝ :=
  max (‖projection N u‖^2 + margin e ε u ^ 2 - 1) 0

theorem gauge_unit (N : ℕ) {e u : Model} (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hu : u ∈ Ball) : gauge N e ε u ∈ Icc (0:ℝ) 1 := by
  refine ⟨le_max_right _ _,max_le ?_ zero_le_one⟩
  linarith [square_le_one (margin_unit he hε hu),
    square_le_one (show ‖projection N u‖ ∈ Icc (0:ℝ) 1 from ⟨norm_nonneg _,(projection_contraction N u).trans hu⟩)]

theorem gauge_mid (N : ℕ) (e : Model) (ε : ℝ) (x y : Model) :
    gauge N e ε (middle x y) ≤ (gauge N e ε x + gauge N e ε y)/2 := by
  have hnorm : ‖projection N (middle x y)‖^2 ≤ (‖projection N x‖^2+‖projection N y‖^2)/2 := by
    rw [show projection N (middle x y) = middle (projection N x) (projection N y) by simp [middle]]
    linarith only [norm_middle_deficit (projection N x) (projection N y),sq_nonneg ‖projection N x-projection N y‖]
  have hm := square_middle_le (le_max_right _ 0) (margin_mid e ε x y)
  change margin e ε (middle x y)^2 ≤ _ at hm
  unfold gauge
  apply max_le <;> linarith [le_max_left (‖projection N x‖^2 + margin e ε x ^ 2 - 1) 0,
    le_max_left (‖projection N y‖^2 + margin e ε y ^ 2 - 1) 0,
    le_max_right (‖projection N x‖^2 + margin e ε x ^ 2 - 1) 0,
    le_max_right (‖projection N y‖^2 + margin e ε y ^ 2 - 1) 0]

theorem gauge_lip (N : ℕ) {e : Model} (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    {x y : Model} (hx : x ∈ Ball) (hy : y ∈ Ball) :
    |gauge N e ε x-gauge N e ε y| ≤ 4*‖x-y‖ := by
  have hn := abs_sq_sub_unit (a := ‖projection N x‖) ⟨norm_nonneg _,(projection_contraction N x).trans hx⟩
    (b := ‖projection N y‖) ⟨norm_nonneg _,(projection_contraction N y).trans hy⟩
  have hd := abs_norm_sub_norm_le (projection N x) (projection N y)
  rw [← map_sub] at hd
  have hm := abs_sq_sub_unit (margin_unit he hε hx) (margin_unit he hε hy)
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [show ‖projection N x‖^2+margin e ε x^2-1-(‖projection N y‖^2+margin e ε y^2-1) =
    (‖projection N x‖^2-‖projection N y‖^2)+(margin e ε x^2-margin e ε y^2) by ring]
  apply (abs_add_le ..).trans
  linarith [hd.trans (projection_contraction N (x-y)),margin_lip he ε x y]

theorem sup_term {ι : Type*} {f : ι → ℝ} {K : ℝ} (hb : ∀ i, f i ≤ K) (i : ι) : f i ≤ ⨆ j, f j :=
  le_ciSup ⟨K,forall_mem_range.mpr hb⟩ i

theorem sup_abs_sub {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {K k : ℝ}
    (hf : ∀ i, f i ≤ K) (hg : ∀ i, g i ≤ K) (h : ∀ i, |f i-g i| ≤ k) :
    |(⨆ i, f i)-(⨆ i, g i)| ≤ k := by
  have hor {a b : ι → ℝ} (hb : ∀ i, b i ≤ K) (hab : ∀ i, a i-b i ≤ k) :
      (⨆ i, a i) ≤ (⨆ i, b i)+k := ciSup_le fun i ↦ by linarith [hab i,sup_term hb i]
  exact abs_le.mpr ⟨by linarith [hor hf (a := g) (fun i ↦ by linarith [(abs_le.mp (h i)).1])],
    by linarith [hor hg (fun i ↦ (abs_le.mp (h i)).2)]⟩

/-- Every positive supremum is attained, including at a cutoff equality. -/
theorem attained_of_cutoff {f : ℕ → ℝ} (hb : ∀ n, f n ≤ cutoff n) (hp : 0 < ⨆ n, f n) :
    ∃ n, f n = ⨆ k, f k := by
  have hb' (n : ℕ) : f n ≤ 1/2 := (hb n).trans (cutoff_le_half n)
  obtain ⟨i,hi⟩ := (lt_ciSup_iff ⟨1/2,forall_mem_range.mpr hb'⟩).mp hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cutoff_tendsto.eventually_lt_const hi)
  let s := Finset.range (N+i+1)
  have memi : i ∈ s := Finset.mem_range.mpr (by omega)
  obtain ⟨k,_,hk⟩ := s.exists_max_image f ⟨i,memi⟩
  refine ⟨k,le_antisymm (sup_term hb' k) (ciSup_le fun n ↦ ?_)⟩
  by_cases hn : n ∈ s
  · exact hk n hn
  · have hge : N ≤ n := by
      have hh := mt Finset.mem_range.mpr hn
      omega
    exact ((hb n).trans (hN n hge).le).trans (hk i memi)

/-- Equal large terms preserve a positive maximum in both directions. -/
theorem sup_invariant {f g : ℕ → ℝ} {w : ℕ → ℝ} {q : ℝ}
    (hf : ∀ n, f n ≤ w n) (hg : ∀ n, g n ≤ w n) (hw : ∀ n, w n ≤ cutoff n)
    (hp : 0 < ⨆ n, f n) (hq : q ≤ ⨆ n, f n) (he : ∀ n, q ≤ w n → f n = g n) :
    (⨆ n, g n) = ⨆ n, f n := by
  have hb (n : ℕ) : w n ≤ 1/2 := (hw n).trans (cutoff_le_half n)
  obtain ⟨k,hk⟩ := attained_of_cutoff (fun n ↦ (hf n).trans (hw n)) hp
  apply le_antisymm
  · apply ciSup_le
    intro n
    by_cases h : q ≤ w n
    · rw [← he n h]
      exact sup_term (fun j ↦ (hf j).trans (hb j)) n
    · exact (hg n).trans ((le_of_not_ge h).trans hq)
  · rw [← hk,he k (hq.trans (hk ▸ hf k))]
    exact sup_term (fun j ↦ (hg j).trans (hb j)) k

end SeparableChebyshev
