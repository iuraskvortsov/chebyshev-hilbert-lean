import SeparableSelectors
import SeparableSeries

open Set Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace SeparableChebyshev

abbrev r := parameters root select
def prev : ℕ → Model → ℝ
  | 0, _ => 1
  | j+1, u => r j u
def ray (i : ℕ) (u : Model) := axis i (prev i u)

theorem r_half (i : ℕ) {u : Model} (hu : u ∈ Ball) : r i u ∈ Icc (0:ℝ) (1/2) := by
  cases i with
  | zero => exact rootFamily.value_half hu
  | succ j => exact (selectors j (r j u)).value_half hu

theorem r_unit (i : ℕ) {u : Model} (hu : u ∈ Ball) : r i u ∈ Icc (0:ℝ) 1 :=
  ⟨(r_half i hu).1,by linarith [(r_half i hu).2]⟩

theorem r_antitone {u : Model} (hu : u ∈ Ball) : Antitone (fun i ↦ r i u) :=
  antitone_nat_of_succ_le (fun i ↦ select_le i (r_half i hu).1 hu)

theorem prev_unit (i : ℕ) {u : Model} (hu : u ∈ Ball) : prev i u ∈ Icc (0:ℝ) 1 := by
  cases i with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ j => exact r_unit j hu

theorem level_pos (i : ℕ) {u : Model} (hu : u ∈ Ball) (hp : 0 < prev i u) :
    0 < r i u ↔ 1 < ‖u‖^2+margin (ray i u) 0 u^2 := by
  cases i with
  | zero => exact root_pos hu
  | succ j => exact select_pos j (q := r j u) ⟨hp,by linarith [(r_half j hu).2]⟩ hu

theorem axis_dot_bound (i : ℕ) {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) (u : Model) :
    |⟪u,axis i q⟫_ℝ| ≤ ‖u i‖ := by
  cases i with
  | zero =>
    rw [axis,lp.inner_single_right]
    let a : ℝ := u 0
    change |⟪a,(1:ℝ)⟫_ℝ| ≤ ‖a‖
    simp [Real.norm_eq_abs]
  | succ j =>
    rw [axis,lp.inner_single_right]
    simpa only [norm_direction hq,mul_one] using abs_real_inner_le_norm (u (j+1) : Block) (direction q)

structure FirstZero (u : Model) (m : ℕ) : Prop where
  zero : r m u = 0
  before : ∀ i, i < m → 0 < r i u

theorem firstZero_exists {u : Model} (hu : ‖u‖ < 1) : ∃ m, FirstZero u m := by
  classical
  have hb : u ∈ Ball := hu.le
  suffices hz : ∃ i, r i u = 0 from ⟨Nat.find hz,Nat.find_spec hz,
    fun i hi ↦ lt_of_le_of_ne (r_half i hb).1 (Ne.symm (Nat.find_min hz hi))⟩
  by_contra! h
  have hr (i : ℕ) : 0 < r i u := lt_of_le_of_ne (r_half _ hb).1 (Ne.symm (h i))
  have hprev (i : ℕ) : 0 < prev i u := by cases i with
    | zero => exact zero_lt_one
    | succ j => exact hr j
  have hs : 0 < 1-‖u‖^2 := by nlinarith only [mul_pos (sub_pos.mpr hu) (show 0 < 1+‖u‖ by linarith [norm_nonneg u])]
  obtain ⟨i,hi⟩ := ((coord_norm_sq_tendsto u).eventually_lt_const hs).exists
  have hm : margin (ray i u) 0 u ≤ ‖u i‖ := by
    apply max_le _ (norm_nonneg _)
    unfold ray
    linarith only [(abs_le.mp (axis_dot_bound i ⟨hprev i,(prev_unit i hb).2⟩ u)).1]
  have hp := (level_pos i hb (hprev i)).mp (hr i)
  have hn : 0 ≤ margin (ray i u) 0 u := le_max_right _ _
  nlinarith only [hp,hi,pow_le_pow_left₀ hn hm 2]

namespace FirstZero
variable {u : Model} {m : ℕ} (H : FirstZero u m)
include H

theorem prev_pos : 0 < prev m u := by
  cases m with
  | zero => exact zero_lt_one
  | succ j => exact H.before j (Nat.lt_succ_self _)

theorem unit_ray (hu : u ∈ Ball) : ‖ray m u‖ = 1 :=
  axis_norm _ ⟨H.prev_pos,(prev_unit m hu).2⟩

theorem tail_zero (hu : u ∈ Ball) {i : ℕ} (hi : m ≤ i) : r i u = 0 := by
  have h := r_antitone hu hi
  change r i u ≤ r m u at h
  exact le_antisymm (H.zero ▸ h) (r_half _ hu).1

theorem fixed_before (hu : u ∈ Ball) {h : ℝ} (hv : u+h • ray m u ∈ Ball) :
    ∀ i, i < m → r i (u+h • ray m u) = r i u := by
  cases m with
  | zero => exact fun i hi ↦ (Nat.not_lt_zero i hi).elim
  | succ j =>
    let q := r j u
    change u+h • axis (j+1) q ∈ Ball at hv
    intro i hi
    change r i (u+h • axis (j+1) q) = r i u
    induction i with
    | zero =>
      exact rootFamily.invariant hu hv (H.before _ hi) (r_antitone hu (by omega : 0 ≤ j))
        (fun k ↦ axes_orthogonal (by omega : j+1 ≠ 0) q 1)
    | succ i ih =>
      change select i (r i (u+h • axis (j+1) q)) (u+h • axis (j+1) q) = select i (r i u) u
      rw [ih (by omega)]
      exact (selectors i (r i u)).invariant hu hv (H.before _ hi) (r_antitone hu (by omega : i+1 ≤ j))
        (fun k ↦ axes_orthogonal (by omega : j+1 ≠ i+1) q (windowSeq k).s)

theorem fixed_prev (hu : u ∈ Ball) {h : ℝ} (hv : u+h • ray m u ∈ Ball) :
    prev m (u+h • ray m u) = prev m u := by
  cases m with
  | zero => rfl
  | succ j => exact H.fixed_before hu hv j (Nat.lt_succ_self _)

theorem tail_small (hu : u ∈ Ball) {h : ℝ} (hv : u+h • ray m u ∈ Ball) {i : ℕ} (hi : m ≤ i) :
    r i (u+h • ray m u) ≤ 16*h^2 := by
  let v := u+h • ray m u
  apply (r_antitone hv hi).trans
  have hd : ‖v-u‖^2 = h^2 := by
    simp only [v,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,H.unit_ray hu,mul_one,sq_abs]
  suffices hb : r m v ≤ 16*‖v-u‖^2 by rwa [hd] at hb
  cases m with
  | zero => exact rootFamily.at_zero hu hv H.zero
  | succ j =>
    change (selectors j (r j v)).value v ≤ _
    rw [show r j v = r j u from H.fixed_before hu hv j (Nat.lt_succ_self _)]
    exact (selectors j (r j u)).at_zero hu hv H.zero

end FirstZero
end SeparableChebyshev
