import Perturb
import Rigidity
import Geometry
import Attainment

open scoped InnerProductSpace
noncomputable section
namespace ChebyshevCandidate

def score (x u : Ambient) := ⟪x,u⟫_ℝ - energy anchor u
def BallPeak (x u : Ambient) := ‖u‖ ≤ 1 ∧ ∀ v : Ambient, ‖v‖ ≤ 1 → score x v ≤ score x u

theorem free_slope {x u : Ambient} (hu : ‖u‖ < 1) (hm : BallPeak x u) :
    x (label (weight u)) = 0 := by
  let i := label (weight u)
  have hi : 0 ≤ u i := free_nonneg u
  let m := (1-‖u‖)/2
  have hmpos : 0 < m := by dsimp [m]; linarith
  have hmargin : ‖u‖+m ≤ 1 := by dsimp [m]; linarith
  have bound (a : ℝ) (h : |a-u i| ≤ m) : ‖put u i a‖ ≤ 1 :=
    (put_displacement ..).trans ((add_le_add_left h _).trans hmargin)
  have slope (a : ℝ) (ha : 0 ≤ a) (hv : ‖put u i a‖ ≤ 1) : x i*(a-u i) ≤ 0 := by
    have h := hm.2 _ hv
    unfold score at h
    rw [put_inner,energy_free u hu.le ha] at h
    linarith
  have up : ‖put u i (u i+m)‖ ≤ 1 := bound _ (by rw [add_sub_cancel_left,abs_of_pos hmpos])
  have hux := slope _ (add_nonneg hi hmpos.le) up
  rw [add_sub_cancel_left] at hux
  have hnonpos : x i ≤ 0 := by nlinarith only [hux,hmpos]
  change x i = 0
  apply le_antisymm hnonpos
  by_contra! hx
  by_cases hzero : u i=0
  · let d := min m ((-x i)/208)
    have hd : 0 < d := lt_min hmpos (by linarith)
    have hd1 : d ≤ m := min_le_left .. 
    have hd2 : d ≤ (-x i)/208 := min_le_right ..
    have hv := bound (-d) (by rw [hzero,sub_zero,abs_neg,abs_of_pos hd]; exact hd1)
    have h := hm.2 _ hv
    have he := negative_shift_energy anchor anchor_norm hu.le hzero hd.le hv
    unfold score at h
    rw [put_inner,hzero,sub_zero] at h
    have hpos : 0 < d*(-x i-104*d) := mul_pos hd (by linarith)
    nlinarith
  · let d := min m (u i)
    have hd : 0 < d := lt_min hmpos (lt_of_le_of_ne hi (Ne.symm hzero))
    have hd1 : d ≤ m := min_le_left ..
    have hd2 : d ≤ u i := min_le_right ..
    have hsub : (u i-d)-u i = -d := by ring
    have hv := bound (u i-d) (by rw [hsub,abs_neg,abs_of_pos hd]; exact hd1)
    have hs := slope _ (sub_nonneg.mpr hd2) hv
    rw [hsub] at hs
    nlinarith only [hs,mul_neg_of_neg_of_pos hx hd]

theorem ball_has_unit_peak (x : Ambient) : ∃ n : Ambient, ‖n‖=1 ∧ BallPeak x n := by
  obtain ⟨u,hu,hm⟩ := price_attained anchor anchor_norm x
  have hbm : BallPeak x u := ⟨hu,hm⟩
  rcases hu.lt_or_eq with hlt|heq
  · let i := label (weight u)
    let a := Real.sqrt (1-‖u‖^2+(u i)^2)
    have hc : 0 ≤ 1-‖u‖^2+(u i)^2 := by
      nlinarith [norm_nonneg u,sq_nonneg (u i),mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ 1+‖u‖)]
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hsq : a^2 = _ := Real.sq_sqrt hc
    have hv : ‖put u i a‖ = 1 := by
      have hn := put_norm_sq u i a
      nlinarith [norm_nonneg (put u i a)]
    have eq : score x (put u i a)=score x u := by
      unfold score
      rw [put_inner,energy_free u hu ha,show x i=0 from free_slope hlt hbm,zero_mul,add_zero]
    exact ⟨put u i a,hv,hv.le,fun v h ↦ eq.symm ▸ hbm.2 v h⟩
  · exact ⟨u,heq,hbm⟩

theorem score_mid_inner (x u v : Ambient) : ⟪x,midV u v⟫_ℝ = (⟪x,u⟫_ℝ+⟪x,v⟫_ℝ)/2 := by
  rw [midV,real_inner_smul_right,inner_add_right]; ring

theorem unique_unit_peak (x : Ambient) : ∃! n : Ambient, UnitPeak (energy anchor) x n := by
  obtain ⟨n,hn,hb⟩ := ball_has_unit_peak x
  refine ⟨n,⟨hn,fun v hv ↦ hb.2 v hv.le⟩,?_⟩
  intro v hv
  have he : score x v = score x n := le_antisymm (hb.2 _ hv.1.le) (hv.2 n hn)
  have hmid := hb.2 _ (mid_norm hv.1.le hn.le)
  apply unit_rigidity hv.1 hn
  unfold score at he hmid
  rw [score_mid_inner] at hmid
  linarith

end ChebyshevCandidate
