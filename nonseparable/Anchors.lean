import EnergyBase
open scoped InnerProductSpace
noncomputable section
namespace ChebyshevCandidate
variable {I : Type*}

def axis (i : I) (a : ℝ) : HVec I := by
  classical
  exact lp.single 2 i a
@[simp] theorem axis_same (i : I) (a : ℝ) : axis i a i = a := by
  classical
  simp [axis,lp.single_apply]
theorem axis_other {i j : I} (h : j ≠ i) (a : ℝ) : axis i a j = 0 := by
  classical
  simp [axis,lp.single_apply,Pi.single_eq_of_ne h]
@[simp] theorem axis_norm (i : I) (a : ℝ) : ‖axis i a‖ = |a| := by
  classical
  exact (lp.norm_single (E := fun _ : I => ℝ) (p := 2) (by norm_num) i a).trans (Real.norm_eq_abs _)
theorem inner_axis (x : HVec I) (i : I) (a : ℝ) : ⟪x,axis i a⟫_ℝ = x i*a := by
  classical
  simp [axis,lp.inner_single_right, mul_comm]
def put (u : HVec I) (i : I) (a : ℝ) := u + axis i (a-u i)
@[simp] theorem put_same (u : HVec I) (i : I) (a : ℝ) : put u i a i = a := by
  change u i + axis i (a-u i) i = a
  rw [axis_same]; ring
theorem put_other (u : HVec I) {i j : I} (h : j ≠ i) (a : ℝ) : put u i a j = u j := by
  change u j + axis i (a-u i) j = u j
  rw [axis_other h,add_zero]
theorem put_norm_sq (u : HVec I) (i : I) (a : ℝ) : ‖put u i a‖^2 = ‖u‖^2-(u i)^2+a^2 := by
  rw [put,norm_add_sq_real,axis_norm,sq_abs,inner_axis]; ring
theorem put_inner (x u : HVec I) (i : I) (a : ℝ) :
    ⟪x,put u i a⟫_ℝ = ⟪x,u⟫_ℝ + x i*(a-u i) := by rw [put,inner_add_right,inner_axis]
theorem put_eq_of_agree {u v : HVec I} {i : I} (h : ∀ j, j ≠ i → u j = v j) :
    put u i (v i) = v := by
  classical
  apply Subtype.ext; funext j
  change put u i (v i) j = v j
  by_cases hj : j=i
  · subst j; exact put_same .. 
  · rw [put_other u hj]; exact h _ hj

private def matched (i : Index) := ∃ u : Ambient, ‖u‖ ≤ 1 ∧ label (weight u) = i
def anchor (i : Index) : Ambient := by
  classical
  exact if h : matched i then weight (Classical.choose h) else -axis i 1
theorem anchor_norm (i : Index) : ‖anchor i‖ ≤ 1 := by
  classical
  unfold anchor
  split_ifs with h
  · exact weight_norm_ball (Classical.choose_spec h).1
  · simp
theorem anchor_at (u : Ambient) (hu : ‖u‖ ≤ 1) : anchor (label (weight u)) = weight u := by
  classical
  let i := label (weight u)
  have h : matched i := ⟨u,hu,rfl⟩
  change anchor i = weight u
  rw [anchor,dif_pos h]
  exact label_injective (Classical.choose_spec h).2
theorem anchor_unique (u : Ambient) {i : Index} (he : weight u = anchor i) : i = label (weight u) := by
  classical
  by_cases h : matched i
  · rw [anchor,dif_pos h] at he
    rw [he]; exact (Classical.choose_spec h).2.symm
  · rw [anchor,dif_neg h] at he
    have at_i := congrArg (fun a : Ambient => a i) he
    change (negV u i)^2 = -(axis i 1 i) at at_i
    rw [axis_same] at at_i
    nlinarith [sq_nonneg (negV u i)]
theorem free_nonneg (u : Ambient) : 0 ≤ u (label (weight u)) := by
  let i := label (weight u)
  have hz : (negV u i)^2 = 0 := label_fresh (weight u)
  change 0 ≤ u i
  have h : -(u i) ≤ negV u i := le_max_left _ _
  nlinarith [le_max_right (-(u i)) 0]

theorem neg_unchanged (u : HVec I) (i : I) {a : ℝ} (h : 0 ≤ u i) (ha : 0 ≤ a) :
    negV (put u i a) = negV u := by
  classical
  apply Subtype.ext; funext j
  change max (-(put u i a j)) 0 = max (-(u j)) 0
  by_cases hj : j=i
  · subst j; rw [put_same,max_eq_right (neg_nonpos.mpr ha),max_eq_right (neg_nonpos.mpr h)]
  · rw [put_other u hj]
theorem energy_free (u : Ambient) (hu : ‖u‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    energy anchor (put u (label (weight u)) a) = energy anchor u := by
  classical
  let i := label (weight u)
  have hn := neg_unchanged u i (free_nonneg u) ha
  have hw : weight (put u i a) = weight u := congrArg sqV hn
  change 100*‖negV (put u i a)‖^2+charge anchor (posV (put u i a)) (weight (put u i a)) =
    100*‖negV u‖^2+charge anchor (posV u) (weight u)
  rw [hn,hw]
  congr 1; apply tsum_congr
  intro j
  by_cases hj : j=i
  · subst j
    have ha0 : anchor i = weight u := anchor_at _ hu
    simp [term,ha0]
  · simp only [term,posV_at,put_other u hj]
end ChebyshevCandidate
