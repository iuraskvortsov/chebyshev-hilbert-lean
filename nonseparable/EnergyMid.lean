import EnergyBase
noncomputable section
namespace ChebyshevCandidate
variable {I : Type*}

theorem term_mid_bound (c : I → HVec I) (hc : ∀ i, ‖c i‖ ≤ 1) {u v : HVec I}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (i : I) :
    term c (posV (midV u v)) (weight (midV u v)) i ≤
      (term c (posV u) (weight u) i + term c (posV v) (weight v) i)/2 +
      (3*‖diffV (weight u) (weight v)‖^2 + 4*gap u v) * (midV (posV u) (posV v) i)^2 := by
  let P := midV (posV u) (posV v) i
  let t := diffV (posV u) (posV v) i
  let Q := midV (weight u) (weight v)
  let r := diffV (weight u) (weight v)
  let z := midV u v
  have qp : P+t = posV u i := by simp only [P,t,mid_at,diff_at]; ring
  have qm : P-t = posV v i := by simp only [P,t,mid_at,diff_at]; ring
  have ap : Q-c i+r = weight u-c i := by
    rw [show Q-c i+r = (Q+r)-c i by abel,mid_add_diff]
  have am : Q-c i-r = weight v-c i := by
    rw [show Q-c i-r = (Q-r)-c i by abel,mid_sub_diff]
  have lo := midpoint_term_lower (Q-c i) r P t
  rw [qp,qm,ap,am] at lo
  have bd := unit_difference (weight_norm_ball (mid_norm hu hv))
    (mid_norm (weight_norm_ball hu) (weight_norm_ball hv)) (hc i)
  have e : ‖weight z-Q‖ ≤ gap u v := by
    rw [norm_sub_rev]; exact eta_norm u v
  have ch : ‖weight z-c i‖^2 - ‖Q-c i‖^2 ≤ 4*gap u v := by
    have h := (le_abs_self _).trans bd
    change ‖weight z-c i‖^2 - ‖Q-c i‖^2 ≤ 4*‖weight z-Q‖ at h
    linarith
  have hps : (posV z i)^2 ≤ P^2 :=
    pow_le_pow_left₀ (le_max_right _ _) (pos_mid_le u v i) 2
  have hp := mul_le_mul_of_nonneg_right hps (sq_nonneg ‖weight z-c i‖)
  have hw := mul_le_mul_of_nonneg_left ch (sq_nonneg P)
  change (posV z i)^2*‖weight z-c i‖^2 ≤
    ((posV u i)^2*‖weight u-c i‖^2+(posV v i)^2*‖weight v-c i‖^2)/2+
    (3*‖r‖^2+4*gap u v)*P^2
  linarith

theorem energy_midpoint_gap (c : I → HVec I) (hc : ∀ i, ‖c i‖ ≤ 1) {u v : HVec I}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    energy c (midV u v) + 84*gap u v ≤ (energy c u+energy c v)/2 := by
  let P := midV (posV u) (posV v)
  let r := diffV (weight u) (weight v)
  let k := 3*‖r‖^2+4*gap u v
  let z := midV u v
  have hK : 0 ≤ k := add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by norm_num) (gap_nonneg _ _))
  have hp : ‖P‖ ≤ 1 := mid_norm ((posV_norm _).trans hu) ((posV_norm _).trans hv)
  have hp2 : ‖P‖^2 ≤ 1 := by nlinarith [norm_nonneg P]
  have hr : ‖r‖^2 ≤ 4*gap u v := weight_diff_norm hu hv
  have hs (a : HVec I) : HasSum (term c (posV a) (weight a)) (charge c (posV a) (weight a)) :=
    (sum_term c hc _ _).hasSum
  have hsq : HasSum (fun i ↦ (P i)^2) (‖P‖^2) := by
    rw [squared_norm]; exact (coordinate_sq_summable _).hasSum
  have hright := (((hs u).add (hs v)).div_const 2).add (hsq.mul_left k)
  have ht := (hs z).summable.tsum_le_tsum (term_mid_bound c hc hu hv) hright.summable
  rw [(hs z).tsum_eq, hright.tsum_eq] at ht
  have hk : k ≤ 16*gap u v := by dsimp [k]; linarith
  have hch : charge c (posV z) (weight z) ≤
      (charge c (posV u) (weight u)+charge c (posV v) (weight v))/2+16*gap u v := by
    exact ht.trans (add_le_add_left ((mul_le_of_le_one_right hK hp2).trans hk) _)
  change 100*‖negV z‖^2+charge c (posV z) (weight z)+84*gap u v ≤
    ((100*‖negV u‖^2+charge c (posV u) (weight u))+(100*‖negV v‖^2+charge c (posV v) (weight v)))/2
  have hg : gap u v = (‖negV u‖^2+‖negV v‖^2)/2-‖negV z‖^2 := gap_eq u v
  linarith

theorem gap_zero_neg_eq {u v : HVec I} (h : gap u v = 0) : negV u = negV v := by
  apply Subtype.ext; funext i
  have hl : eta u v i ≤ gap u v := (eta_sum u v).summable.le_tsum i (fun j _ ↦ eta_pos u v j)
  change negV u i = negV v i
  nlinarith [eta_lower u v i, sq_nonneg (negV u i-negV v i)]

end ChebyshevCandidate
