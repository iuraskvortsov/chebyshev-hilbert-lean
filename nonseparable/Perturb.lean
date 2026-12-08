import Anchors
open scoped InnerProductSpace
noncomputable section
namespace ChebyshevCandidate
variable {I : Type*}

theorem charge_shift (c : I → HVec I) (hc : ∀ i, ‖c i‖ ≤ 1) (p : HVec I)
    {w v : HVec I} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    charge c p v ≤ charge c p w + 4*‖v-w‖*‖p‖^2 := by
  let k := 4*‖v-w‖
  have hi (i : I) : term c p v i ≤ term c p w i + k*(p i)^2 := by
    have hh := (le_abs_self _).trans (unit_difference hv hw (hc i))
    have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg (p i))
    unfold term
    dsimp only [k]
    linarith
  have hs : HasSum (fun i ↦ (p i)^2) (‖p‖^2) := by rw [squared_norm]; exact (coordinate_sq_summable p).hasSum
  have ha := (sum_term c hc p w).hasSum.add (hs.mul_left k)
  have ht := (sum_term c hc p v).tsum_le_tsum hi ha.summable
  rw [ha.tsum_eq] at ht
  exact ht

theorem cross_zero {u : HVec I} {i : I} (h0 : u i=0) {d : ℝ} (hd : 0 ≤ d) :
    posV (put u i (-d)) = posV u ∧ negV (put u i (-d)) = put (negV u) i d ∧
    weight (put u i (-d)) = weight u + axis i (d^2) := by
  classical
  have hpos (j : I) : posV (put u i (-d)) j=posV u j := by
    by_cases hj : j=i
    · subst j; simp [h0,neg_nonpos.mpr hd]
    · simp only [posV_at,put_other u hj]
  have hneg (j : I) : negV (put u i (-d)) j=put (negV u) i d j := by
    by_cases hj : j=i
    · subst j; simp [hd]
    · simp only [negV_at,put_other u hj,put_other (negV u) hj]
  have hw (j : I) : weight (put u i (-d)) j = weight u j + axis i (d^2) j := by
    by_cases hj : j=i
    · subst j; simp [hd,h0]
    · simp only [weight_at,negV_at,put_other u hj,axis_other hj,add_zero]
  exact ⟨Subtype.ext (funext hpos),Subtype.ext (funext hneg),Subtype.ext (funext hw)⟩

theorem negative_shift_energy (c : I → HVec I) (hc : ∀ i, ‖c i‖ ≤ 1) {u : HVec I} {i : I}
    (hu : ‖u‖ ≤ 1) (h0 : u i=0) {d : ℝ} (hd : 0 ≤ d) (hv : ‖put u i (-d)‖ ≤ 1) :
    energy c (put u i (-d)) ≤ energy c u+104*d^2 := by
  let v := put u i (-d)
  obtain ⟨hp,hn,hw⟩ := cross_zero h0 hd
  have hl := charge_shift c hc (posV u) (weight_norm_ball hu) (weight_norm_ball hv)
  have hdis : ‖weight v - weight u‖ = d^2 := by
    change ‖weight (put u i (-d)) - weight u‖ = _
    rw [hw,add_sub_cancel_left,axis_norm,abs_of_nonneg (sq_nonneg _)]
  have hk : ‖posV u‖^2 ≤ 1 := by
    have h := (posV_norm _).trans hu
    nlinarith [norm_nonneg (posV u)]
  have hc0 : 0 ≤ 4*d^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hd0 : negV u i = 0 := by simp [h0]
  change charge c (posV u) (weight v) ≤ charge c (posV u) (weight u)+4*‖weight v-weight u‖*‖posV u‖^2 at hl
  rw [hdis] at hl
  unfold energy
  rw [hp,hn,put_norm_sq,hd0]
  change 100*(‖negV u‖^2-0^2+d^2)+charge c (posV u) (weight v) ≤ _
  linarith [mul_le_of_le_one_right hc0 hk]

theorem put_displacement (u : HVec I) (i : I) (a : ℝ) : ‖put u i a‖ ≤ ‖u‖+|a-u i| := by
  simpa only [put,axis_norm] using norm_add_le u (axis i (a-u i))

end ChebyshevCandidate
