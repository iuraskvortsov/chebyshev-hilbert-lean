import SeparablePotential
import SeparableGeometry

open Set
open scoped InnerProductSpace
noncomputable section
namespace SeparableChebyshev

theorem moved_other (u : Model) (h : ℝ) {i m : ℕ} (hi : m ≠ i) :
    (u+h • ray m u) i = u i := by
  simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,ray,axis_other _ _ hi,smul_zero,add_zero]

def blockAt (j : ℕ) (u : Model) : Block := u (j+1)

theorem moved_block (u : Model) (h : ℝ) (j : ℕ) :
    blockAt j (u+h • ray (j+1) u) = blockAt j u+h • direction (r j u) := by
  simp only [blockAt,ray,prev,axis,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_single,Pi.single_eq_same]

namespace FirstZero
variable {u : Model} {m : ℕ} (H : FirstZero u m)
include H

theorem scalar_changes (hu : u ∈ Ball) {h : ℝ} (hv : u+h • ray m u ∈ Ball) (i : ℕ) :
    let v := u+h • ray m u
    let d := r m v
    |r i v-r i u| ≤ d ∧ |r i v^2-r i u^2| ≤ d ∧
      |r i v^2*mass i v-r i u^2*mass i u| ≤ d := by
  let v := u+h • ray m u
  change |r i v-r i u| ≤ r m v ∧ |r i v^2-r i u^2| ≤ r m v ∧
    |r i v^2*mass i v-r i u^2*mass i u| ≤ r m v
  by_cases hi : i < m
  · have hr : r i v = r i u := H.fixed_before hu hv i hi
    have hm : mass i v = mass i u := congrArg (fun z : Fiber i ↦ ‖z‖^2) (moved_other u h (Ne.symm hi.ne))
    simpa only [hr,hm,sub_self,abs_zero,and_self] using (r_unit m hv).1
  · have him := le_of_not_gt hi
    have hr : r i v ∈ Icc (0:ℝ) 1 := r_unit i hv
    have hM : mass i v ∈ Icc (0:ℝ) 1 := mass_unit i hv
    have hd := r_antitone hv him
    change r i v ≤ r m v at hd
    have hs : r i v^2 ≤ r i v := by nlinarith only [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
    rw [H.tail_zero hu him]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,sub_zero,abs_of_nonneg hr.1,
      abs_of_nonneg (sq_nonneg (r i v)),abs_of_nonneg (mul_nonneg (sq_nonneg (r i v)) hM.1)]
    exact ⟨hd,hs.trans hd,((mul_le_of_le_one_right (sq_nonneg _) (mass_unit i hv).2).trans hs).trans hd⟩

theorem loss_change (hu : u ∈ Ball) {h : ℝ} (hv : u+h • ray m u ∈ Ball) (j : ℕ) :
    let v := u+h • ray m u
    |loss j (r j v) v-loss j (r j u) u| ≤ 6*r m v := by
  let v := u+h • ray m u
  change |loss j (r j v) v-loss j (r j u) u| ≤ 6*r m v
  have hd := (r_unit m hv).1
  change 0 ≤ r m v at hd
  by_cases he : m = j+1
  · subst m
    have hr : r j v = r j u := H.fixed_before hu hv j (Nat.lt_succ_self _)
    change |energy (r j v) (blockAt j v)-energy (r j u) (blockAt j u)| ≤ _
    rw [hr,show blockAt j v = blockAt j u+h • direction (r j u) from moved_block ..,
      energy_shift_direction ⟨H.before j (Nat.lt_succ_self _),(r_unit j hu).2⟩,sub_self,abs_zero]
    linarith
  · have hz : v (j+1) = u (j+1) := moved_other u h he
    simp only [loss,hz]
    have hl := energy_lip_parameter (r_unit j hv) (r_unit j hu)
      (z := u (j+1)) ((coordinate_norm_le _ u).trans hu)
    exact hl.trans (mul_le_mul_of_nonneg_left (H.scalar_changes hu hv j).1 (by norm_num))

theorem layer_change (hu : u ∈ Ball) {h : ℝ} (hv : u+h • ray m u ∈ Ball) :
    ∀ n, let v := u+h • ray m u
         |C n v-C n u| ≤ (100*2500^n)*r m v := by
  let v := u+h • ray m u
  let d := r m v
  have hd : 0 ≤ d := (r_unit m hv).1
  intro n
  change |C n v-C n u| ≤ (100*2500^n)*d
  induction n with
  | zero =>
    obtain ⟨hr,hs,hM⟩ := H.scalar_changes hu hv 0
    change |r 0 v-r 0 u| ≤ d at hr
    change |r 0 v^2-r 0 u^2| ≤ d at hs
    change |r 0 v^2*mass 0 v-r 0 u^2*mass 0 u| ≤ d at hM
    rw [C_zero,C_zero,pow_zero,mul_one,abs_le]
    constructor <;> linarith only [(abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hs).1,(abs_le.mp hs).2,
      (abs_le.mp hM).1,(abs_le.mp hM).2,hd]
  | succ n ih =>
    obtain ⟨hr,hs,hM⟩ := H.scalar_changes hu hv (n+1)
    change |r (n+1) v-r (n+1) u| ≤ d at hr
    change |r (n+1) v^2-r (n+1) u^2| ≤ d at hs
    change |r (n+1) v^2*mass (n+1) v-r (n+1) u^2*mass (n+1) u| ≤ d at hM
    have hL := H.loss_change hu hv n
    change |loss n (r n v) v-loss n (r n u) u| ≤ 6*d at hL
    have hd' : d ≤ (2500:ℝ)^n*d := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ)≤2500) (n := n)) hd
    rw [C_succ,C_succ,pow_succ (2500:ℝ) n,abs_le]
    constructor <;> linarith only [(abs_le.mp ih).1,(abs_le.mp ih).2,(abs_le.mp hr).1,(abs_le.mp hr).2,
      (abs_le.mp hs).1,(abs_le.mp hs).2,(abs_le.mp hM).1,(abs_le.mp hM).2,(abs_le.mp hL).1,(abs_le.mp hL).2,hd',hd]

theorem endpoint_parameter (hu : u ∈ Ball) {t : ℝ} (hn : ‖u+t • ray m u‖ = 1)
    (hs : 0 ≤ ⟪u+t • ray m u,ray m u⟫_ℝ) : r m (u+t • ray m u) = 0 := by
  let v := u+t • ray m u
  have hv : v ∈ Ball := hn.le
  change 0 ≤ ⟪v,ray m u⟫_ℝ at hs
  have hp : prev m v = prev m u := H.fixed_prev hu hv
  have he : ray m v = ray m u := congrArg (axis m) hp
  apply le_antisymm _ (r_unit m hv).1
  by_contra! hpos
  have hh := (level_pos m hv (hp ▸ H.prev_pos)).mp hpos
  have hm : margin (ray m v) 0 v = 0 := by
    simp only [margin,he,sub_zero,max_eq_right (neg_nonpos.mpr hs)]
  rw [hm,show ‖v‖=1 from hn] at hh
  norm_num at hh

end FirstZero

theorem forward_sphere {u e : Model} (hu : ‖u‖ < 1) (he : ‖e‖ = 1) :
    ∃ t : ℝ, 0 < t ∧ ‖u+t • e‖ = 1 ∧ 0 ≤ ⟪u+t • e,e⟫_ℝ := by
  let c := ⟪u,e⟫_ℝ
  let s := Real.sqrt (c^2+1-‖u‖^2)
  have h : c^2 < c^2+1-‖u‖^2 := by nlinarith only [mul_pos (sub_pos.mpr hu) (show 0 < 1+‖u‖ by linarith [norm_nonneg u])]
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have h2 : s^2 = c^2+1-‖u‖^2 := Real.sq_sqrt ((sq_nonneg c).trans h.le)
  have hc : c < s := by nlinarith only [h,h2,hs,sq_nonneg (s-c)]
  refine ⟨s-c,sub_pos.mpr hc,?_,?_⟩
  · have hh := norm_add_sq_real u ((s-c) • e)
    rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs] at hh
    change ‖u+(s-c) • e‖^2 = ‖u‖^2+2*((s-c)*c)+(s-c)^2 at hh
    nlinarith only [hh,h2,norm_nonneg (u+(s-c) • e),sq_nonneg (‖u+(s-c) • e‖-1)]
  · rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
    change 0 ≤ c+(s-c)
    linarith

theorem flat_exit : HasFlatExit F := by
  intro u hu
  obtain ⟨m,H⟩ := firstZero_exists hu
  have hb : u ∈ Ball := hu.le
  have he := H.unit_ray hb
  obtain ⟨t,ht,hn,hs⟩ := forward_sphere hu he
  let K := ∑' n, coefficient n * (1600*2500^n)
  have hK : 0 ≤ K := tsum_nonneg (fun n ↦ mul_nonneg (coefficient_pos n).le (by positivity))
  refine ⟨ray m u,t,K,he,ht,hK,hn,?_,?_⟩
  · let v := u+t • ray m u
    have hv : v ∈ Ball := hn.le
    have hz : r m v = 0 := H.endpoint_parameter hb hn hs
    apply tsum_congr
    intro i
    have h := H.layer_change hb hv i
    change |C i v-C i u| ≤ (100*2500^i)*r m v at h
    rw [hz,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
    exact congrArg (fun x : ℝ ↦ coefficient i*x) h
  · intro h hv
    apply potential_increment (C_summable hb) (C_summable hv)
    intro i
    have h1 := (le_abs_self _).trans (H.layer_change hb hv i)
    have h2 := H.tail_small hb hv (le_refl m)
    calc _ ≤ (100*2500^i)*r m (u+h • ray m u) := h1
         _ ≤ (100*2500^i)*(16*h^2) := mul_le_mul_of_nonneg_left h2 (by positivity)
         _ = _ := by ring

end SeparableChebyshev
