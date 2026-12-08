import SeparableAxial

open Set
open scoped InnerProductSpace
noncomputable section
namespace SeparableChebyshev

theorem middle_apply (x y : Model) (i : ℕ) : (middle x y) i = middle (x i) (y i) := by
  change coordinate i (middle x y) = middle (coordinate i x) (coordinate i y)
  simp only [middle,map_add,map_smul]

theorem mass_gap (x y : Model) (i : ℕ) :
    (mass i x+mass i y)/2-mass i (middle x y) = ‖(x-y) i‖^2/4 := by
  unfold mass
  rw [middle_apply]
  exact norm_middle_deficit (x i) (y i)

theorem loss_gap (x y : Model) (j : ℕ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    (loss j q x+loss j q y)/2-loss j q (middle x y) = energy q ((x-y) (j+1))/4 := by
  unfold loss
  rw [middle_apply]
  exact energy_midpoint_deficit hq (blockAt j x) (blockAt j y)

structure EqualChord (x y : Model) : Prop where
  left : x ∈ Ball
  right : y ∈ Ball
  zero : ∀ i, gap (C i) x y = 0

namespace EqualChord
variable {x y : Model} (H : EqualChord x y)
include H

theorem same (i : ℕ) : r i x = r i y ∧ r i x = r i (middle x y) :=
  parameter_constant_of_zero_gap (C_controls i) H.left H.right (H.zero i)

theorem first_mass : r 0 x^2*‖(x-y) 0‖^2 = 0 := by
  obtain ⟨hy,hm⟩ := H.same 0
  have hz := H.zero 0
  simp only [gap,C_zero,← hy,← hm] at hz
  have h := congrArg (fun t : ℝ ↦ r 0 x^2*t) (mass_gap x y 0)
  dsimp only at h
  linarith only [hz,h]

theorem next_terms (j : ℕ) : energy (r j x) ((x-y) (j+1)) = 0 ∧
    (r (j+1) x)^2 * ‖(x-y) (j+1)‖^2 = 0 := by
  obtain ⟨hy,hm⟩ := H.same (j+1)
  obtain ⟨hp,ht⟩ := H.same j
  have hz := H.zero (j+1)
  simp only [gap,C_succ,← hy,← hm,← hp,← ht] at hz
  have hc := H.zero j
  unfold gap at hc
  have h := congrArg (fun t : ℝ ↦ (r (j+1) x)^2*t) (mass_gap x y (j+1))
  dsimp only at h
  have he := loss_gap x y j (r_unit j H.left)
  have hn := energy_nonneg (r j x) ((x-y) (j+1))
  have hd := mul_nonneg (sq_nonneg (r (j+1) x)) (sq_nonneg ‖(x-y) (j+1)‖)
  constructor <;> linarith only [hz,hc,h,he,hn,hd]

theorem coord_zero_of_pos (i : ℕ) (hp : 0 < r i x) : (x-y) i = 0 := by
  have h : r i x^2*‖(x-y) i‖^2 = 0 := by
    cases i with
    | zero => exact H.first_mass
    | succ j => exact (H.next_terms j).2
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (sq_pos_of_pos hp).ne'))

theorem prev_same (i : ℕ) : prev i x = prev i (middle x y) ∧ prev i y = prev i (middle x y) := by
  cases i with
  | zero => exact ⟨rfl,rfl⟩
  | succ j => exact ⟨(H.same j).2,(H.same j).1.symm.trans (H.same j).2⟩

theorem support {m : ℕ} (hm : FirstZero (middle x y) m) :
    ∃ c : ℝ, x-y = c • ray m (middle x y) := by
  let v := x-y
  have hB := ball_middle H.left H.right
  have outside (i : ℕ) (hi : i ≠ m) : v i = 0 := by
    rcases lt_or_gt_of_ne hi with hl | hg
    · exact H.coord_zero_of_pos i ((H.same i).2 ▸ hm.before i hl)
    · cases i with
      | zero => omega
      | succ j =>
        have hj : r j x = 0 := (H.same j).2.trans (hm.tail_zero hB (by omega))
        have hl := (H.next_terms j).1
        rw [hj] at hl
        exact energy_zero_definite hl
  have inside : ∃ c : ℝ, v m = (c • ray m (middle x y)) m := by
    cases m with
    | zero =>
      let c : ℝ := v 0
      refine ⟨c,?_⟩
      simp only [ray,axis,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_single,Pi.single_eq_same]
      change c = c*(1:ℝ)
      rw [mul_one]
    | succ j =>
      have hp := hm.before j (Nat.lt_succ_self _)
      have hx : 0 < r j x := (H.same j).2 ▸ hp
      obtain ⟨c,hc⟩ := (energy_kernel ⟨hx,(r_unit j H.left).2⟩ _).mp (H.next_terms j).1
      refine ⟨c,?_⟩
      simp only [ray,prev,axis,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_single,Pi.single_eq_same,← (H.same j).2]
      exact hc
  obtain ⟨c,hc⟩ := inside
  refine ⟨c,lp.ext (funext fun i ↦ ?_)⟩
  by_cases h : i = m
  · subst i
    exact hc
  · change v i = (c • axis m (prev m (middle x y))) i
    rw [outside i h,lp.coeFn_smul,Pi.smul_apply,axis_other _ _ (Ne.symm h),smul_zero]

end EqualChord

theorem endpoint_sign {u : Model} (hu : ‖u‖ = 1) {m : ℕ} (hp : 0 < prev m u) (hz : r m u = 0) :
    0 ≤ ⟪u,ray m u⟫_ℝ := by
  by_contra! hn
  have ha : 0 < margin (ray m u) 0 u := lt_max_of_lt_left (by linarith)
  have h := (level_pos m hu.le hp).mpr (by rw [hu]; nlinarith only [sq_pos_of_pos ha])
  rw [hz] at h
  exact (lt_irrefl _ h)

theorem axial_unit_unique {x y e : Model} {c : ℝ} (hx : ‖x‖=1) (hy : ‖y‖=1) (he : ‖e‖=1)
    (hd : x-y=c • e) (hs : 0 ≤ ⟪x,e⟫_ℝ) (ht : 0 ≤ ⟪y,e⟫_ℝ) : x=y := by
  have hxy : x = y+c • e := (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)
  have h := norm_add_sq_real y (c • e)
  rw [← hxy,hx,hy,real_inner_smul_right,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs] at h
  rw [hxy,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one] at hs
  have hc : c*(c+2*⟪y,e⟫_ℝ)=0 := by nlinarith only [h]
  have h0 : c = 0 := (mul_eq_zero.mp hc).elim id (fun hh ↦ by linarith)
  simpa only [h0,zero_smul,add_zero] using hxy

theorem strict_chords : StrictSphereChords F := by
  intro x y hx hy hne
  have hb : x ∈ Ball := hx.le
  have hb' : y ∈ Ball := hy.le
  have hi : ‖middle x y‖ < 1 := by
    have h := norm_middle_deficit x y
    rw [hx,hy] at h
    nlinarith only [h,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),norm_nonneg (middle x y)]
  obtain ⟨m,hm⟩ := firstZero_exists hi
  by_contra! hbad
  have hz : gap F x y = 0 := le_antisymm (by unfold gap; change _ - F (middle x y) ≤ 0; linarith only [show (F x+F y)/2 ≤ F (middle x y) from hbad])
    (F_mid x hb y hb')
  have H : EqualChord x y := ⟨hb,hb',zero_gaps_of_potential (C_summable hb) (C_summable hb')
    (C_summable (ball_middle hb hb')) (fun i ↦ (C_controls i).nonnegative x hb y hb') hz⟩
  obtain ⟨c,hc⟩ := H.support hm
  have hp := H.prev_same m
  have hsx := endpoint_sign hx (hp.1 ▸ hm.prev_pos) ((H.same m).2.trans hm.zero)
  have hsy := endpoint_sign hy (hp.2 ▸ hm.prev_pos) ((H.same m).1.symm.trans ((H.same m).2.trans hm.zero))
  rw [show ray m x = ray m (middle x y) from congrArg (axis m) hp.1] at hsx
  rw [show ray m y = ray m (middle x y) from congrArg (axis m) hp.2] at hsy
  exact hne (axial_unit_unique hx hy (hm.unit_ray (ball_middle hb hb')) hc hsx hsy)

end SeparableChebyshev
