import Coordinates
import Midpoint

open scoped InnerProductSpace
noncomputable section
namespace ChebyshevCandidate
variable {I : Type*}

def midV (u v : HVec I) := (2:ℝ)⁻¹ • (u+v)
def diffV (u v : HVec I) := (2:ℝ)⁻¹ • (u-v)

@[simp] theorem mid_at (u v : HVec I) (i : I) : midV u v i = (u i+v i)/2 := by
  change (2:ℝ)⁻¹*(u i+v i) = _
  ring
@[simp] theorem diff_at (u v : HVec I) (i : I) : diffV u v i = (u i-v i)/2 := by
  change (2:ℝ)⁻¹*(u i-v i) = _
  ring
theorem mid_norm {u v : HVec I} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖midV u v‖ ≤ 1 := by
  rw [midV,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith [norm_add_le u v]
theorem mid_add_diff (u v : HVec I) : midV u v + diffV u v = u := by
  apply Subtype.ext; funext i
  change midV u v i + diffV u v i = u i
  rw [mid_at,diff_at]; ring
theorem mid_sub_diff (u v : HVec I) : midV u v - diffV u v = v := by
  apply Subtype.ext; funext i
  change midV u v i - diffV u v i = v i
  rw [mid_at,diff_at]; ring

def term (c : I → HVec I) (p w : HVec I) (i : I) := (p i)^2 * ‖w-c i‖^2
def charge (c : I → HVec I) (p w : HVec I) := ∑' i, term c p w i
def energy (c : I → HVec I) (u : HVec I) := 100*‖negV u‖^2 + charge c (posV u) (weight u)

theorem sum_term (c : I → HVec I) (hc : ∀ i, ‖c i‖ ≤ 1) (p w : HVec I) :
    Summable (term c p w) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) _
    ((coordinate_sq_summable p).mul_right ((‖w‖+1)^2))
  intro i
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add_left (hc i) _)) 2) (sq_nonneg _)
theorem charge_nonneg (c : I → HVec I) (p w : HVec I) : 0 ≤ charge c p w :=
  tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
theorem energy_nonneg (c : I → HVec I) (u : HVec I) : 0 ≤ energy c u := by
  unfold energy
  exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (charge_nonneg _ _ _)

def eta (u v : HVec I) := midV (weight u) (weight v) - weight (midV u v)
def gap (u v : HVec I) := ∑' i, eta u v i
theorem eta_at (u v : HVec I) (i : I) :
    eta u v i = ((negV u i)^2+(negV v i)^2)/2 - (negV (midV u v) i)^2 := by
  change midV (weight u) (weight v) i - weight (midV u v) i = _
  rw [mid_at]; rfl
theorem eta_lower (u v : HVec I) (i : I) :
    (negV u i-negV v i)^2/4 ≤ eta u v i := by
  rw [eta_at]; simpa only [negV_at,mid_at,negSq] using negative_midpoint_deficit (u i) (v i)
theorem eta_pos (u v : HVec I) (i : I) : 0 ≤ eta u v i :=
  (div_nonneg (sq_nonneg _) (by norm_num)).trans (eta_lower u v i)
theorem eta_sum (u v : HVec I) : HasSum (fun i ↦ eta u v i)
    ((‖negV u‖^2+‖negV v‖^2)/2-‖negV (midV u v)‖^2) := by
  have hs (f : HVec I) : HasSum (fun i ↦ (negV f i)^2) (‖negV f‖^2) := by
    rw [squared_norm]; exact (coordinate_sq_summable _).hasSum
  simpa only [eta_at] using (((hs u).add (hs v)).div_const 2).sub (hs (midV u v))
theorem gap_eq (u v : HVec I) :
    gap u v = (‖negV u‖^2+‖negV v‖^2)/2-‖negV (midV u v)‖^2 := (eta_sum u v).tsum_eq
theorem gap_nonneg (u v : HVec I) : 0 ≤ gap u v := tsum_nonneg (eta_pos u v)
theorem eta_norm (u v : HVec I) : ‖eta u v‖ ≤ gap u v :=
  norm_le_coord_sum (eta_pos u v) (eta_sum u v).summable
theorem weight_diff_norm {u v : HVec I} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖diffV (weight u) (weight v)‖^2 ≤ 4*gap u v := by
  have hb (f : HVec I) (hf : ‖f‖ ≤ 1) (i : I) : negV f i ≤ 1 :=
    (le_abs_self _).trans ((coord_abs_le _ _).trans ((negV_norm _).trans hf))
  have h (i : I) : (diffV (weight u) (weight v) i)^2 ≤ 4*eta u v i := by
    rw [diff_at,weight_at,weight_at]
    have hd := half_weight_difference (negV u i) (negV v i) (le_max_right _ _)
      (le_max_right _ _) (by linarith [hb u hu i,hb v hv i])
    linarith [eta_lower u v i]
  rw [squared_norm]
  have hh := (coordinate_sq_summable _).tsum_le_tsum h ((eta_sum u v).summable.mul_left 4)
  simpa only [tsum_mul_left,gap] using hh

theorem pos_mid_le (u v : HVec I) (i : I) :
    posV (midV u v) i ≤ midV (posV u) (posV v) i := by
  simp only [posV_at,mid_at]
  apply max_le
  · linarith [le_max_left (u i) 0,le_max_left (v i) 0]
  · linarith [le_max_right (u i) 0,le_max_right (v i) 0]
end ChebyshevCandidate
