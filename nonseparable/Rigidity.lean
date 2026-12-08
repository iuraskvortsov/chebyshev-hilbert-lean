import EnergyMid
import Anchors
open scoped InnerProductSpace
noncomputable section
namespace ChebyshevCandidate
variable {I : Type*}

theorem scalar_split (a : ℝ) : a = max a 0 - max (-a) 0 := by
  cases le_total a 0 with
  | inl h => rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  | inr h => rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring

theorem scalar_neg_mid {a b : ℝ} (h : max (-a) 0 = max (-b) 0) :
    max (-((a+b)/2)) 0 = max (-a) 0 := by
  by_cases ha : a < 0
  · have e : a=b := by
      by_cases hb : b < 0
      · rw [max_eq_left (by linarith),max_eq_left (by linarith)] at h; linarith
      · rw [max_eq_left (by linarith),max_eq_right (by linarith)] at h; linarith
    rw [←e]; ring_nf
  · have hb : 0 ≤ b := by
      have k := le_max_left (-b) 0
      rw [←h,max_eq_right (by linarith)] at k; linarith
    rw [max_eq_right (by linarith),max_eq_right (by linarith)]

theorem same_neg_mid {u v : HVec I} (hn : negV u = negV v) :
    negV (midV u v) = negV u ∧ posV (midV u v) = midV (posV u) (posV v) := by
  have he (i : I) : negV u i = negV v i := congrArg (fun f : HVec I ↦ f i) hn
  have hz (i : I) : negV (midV u v) i = negV u i := by
    simp only [negV_at,mid_at]; exact scalar_neg_mid (he i)
  refine ⟨Subtype.ext (funext hz),?_⟩
  apply Subtype.ext; funext i
  change posV (midV u v) i = midV (posV u) (posV v) i
  rw [mid_at]
  have cut (w : HVec I) : w i = posV w i - negV w i := scalar_split _
  have e := cut (midV u v)
  rw [mid_at,hz] at e
  linarith [cut u,cut v,he i]

theorem equality_rigid {u v : Ambient} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (h : (energy anchor u + energy anchor v)/2 ≤ energy anchor (midV u v)) :
    ∀ i : Index, i ≠ label (weight u) → u i = v i := by
  let z := midV u v
  have hmid := energy_midpoint_gap anchor anchor_norm hu hv
  have hg : gap u v = 0 := by linarith [gap_nonneg u v]
  have hn := gap_zero_neg_eq hg
  obtain ⟨hnz,hpz⟩ := same_neg_mid hn
  have hvw : weight v = weight u := (congrArg sqV hn).symm
  have hzw : weight z = weight u := congrArg sqV hnz
  let w := weight u
  have hcost : (charge anchor (posV u) w + charge anchor (posV v) w)/2 ≤
      charge anchor (midV (posV u) (posV v)) w := by
    change (100*‖negV u‖^2+charge anchor (posV u) (weight u)+
      (100*‖negV v‖^2+charge anchor (posV v) (weight v)))/2 ≤
      100*‖negV z‖^2+charge anchor (posV z) (weight z) at h
    rw [←hn,hnz,hvw,hzw,hpz] at h
    dsimp only [w]
    linarith
  let t := diffV (posV u) (posV v)
  have hs (p : Ambient) : HasSum (term anchor p w) (charge anchor p w) := (sum_term _ anchor_norm _ _).hasSum
  have hdiff : HasSum (term anchor t w) ((charge anchor (posV u) w + charge anchor (posV v) w)/2 -
      charge anchor (midV (posV u) (posV v)) w) := by
    apply ((((hs (posV u)).add (hs (posV v))).div_const 2).sub (hs (midV (posV u) (posV v)))).congr_fun
    intro i
    simp only [term,t,diff_at,mid_at]; ring
  intro i hi
  have hterm : term anchor t w i ≤ charge anchor t w := hdiff.summable.le_tsum i
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hc : charge anchor t w = _ := hdiff.tsum_eq
  have he : term anchor t w i = 0 := le_antisymm (by linarith) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hne : w-anchor i ≠ 0 := fun hh ↦ hi (anchor_unique u (sub_eq_zero.mp hh))
  have hp : t i = 0 := by
    rcases mul_eq_zero.mp he with ht|hd
    · nlinarith [show (t i)^2=0 from ht]
    · exact False.elim ((ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hne))) hd)
  change diffV (posV u) (posV v) i = 0 at hp
  rw [diff_at] at hp
  have hn_i : negV u i = negV v i := congrArg (fun a : Ambient ↦ a i) hn
  have cut (a : Ambient) : a i = posV a i-negV a i := scalar_split _
  linarith [cut u,cut v]

theorem unit_rigidity {u v : Ambient} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : (energy anchor u + energy anchor v)/2 ≤ energy anchor (midV u v)) : u=v := by
  let i := label (weight u)
  have hagree := equality_rigid hu.le hv.le h
  have hrepl : put u i (v i) = v := put_eq_of_agree hagree
  have normeq := put_norm_sq u i (v i)
  rw [hrepl,hu,hv] at normeq
  have hg : gap u v = 0 := by
    linarith [energy_midpoint_gap anchor anchor_norm hu.le hv.le,gap_nonneg u v]
  have hn := gap_zero_neg_eq hg
  have hw : weight u = weight v := congrArg sqV hn
  have hvi : 0 ≤ v i := by
    change 0 ≤ v (label (weight u)); rw [hw]; exact free_nonneg _
  have hui : 0 ≤ u i := free_nonneg _
  have same : u i=v i := by nlinarith
  apply Subtype.ext; funext j
  change u j=v j
  by_cases eq : j=i
  · simpa only [eq] using same
  · exact hagree j eq
end ChebyshevCandidate
