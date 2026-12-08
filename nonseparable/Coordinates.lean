import Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped ENNReal InnerProductSpace
noncomputable section
namespace ChebyshevCandidate

variable {I : Type*}
abbrev HVec (I : Type*) := ℓ²(I, ℝ)

def mkVec (f : I → ℝ) (h : Summable fun i => (f i)^2) : HVec I :=
  ⟨f, (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr (by simpa [Real.norm_eq_abs] using h)⟩

theorem squared_norm (f : HVec I) : ‖f‖^2 = ∑' i, (f i)^2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  simp [pow_two]

theorem coord_abs_le (f : HVec I) (i : I) : |f i| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) f i

theorem norm_le_coord {f g : HVec I} (h : ∀ i, |f i| ≤ |g i|) : ‖f‖ ≤ ‖g‖ := by
  have hsq (i : I) : (f i)^2 ≤ (g i)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have ht := (coordinate_sq_summable f).tsum_le_tsum hsq (coordinate_sq_summable g)
  rw [←squared_norm, ←squared_norm] at ht
  nlinarith [norm_nonneg f, norm_nonneg g]

def posV (f : HVec I) : HVec I :=
  mkVec (fun i => max (f i) 0) (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => by rcases le_total (f i) 0 with hi|hi <;> simp [max_eq_left, max_eq_right, *]
                 <;> positivity) (coordinate_sq_summable f))

def negV (f : HVec I) : HVec I := posV (-f)
@[simp] theorem posV_at (f : HVec I) (i : I) : posV f i = max (f i) 0 := rfl
@[simp] theorem negV_at (f : HVec I) (i : I) : negV f i = max (-(f i)) 0 := rfl

theorem posV_norm (f : HVec I) : ‖posV f‖ ≤ ‖f‖ := by
  apply norm_le_coord
  intro i
  change |max (f i) 0| ≤ |f i|
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem negV_norm (f : HVec I) : ‖negV f‖ ≤ ‖f‖ := by simpa [negV] using posV_norm (-f)

theorem posV_lip (f g : HVec I) : ‖posV f-posV g‖ ≤ ‖f-g‖ := by
  apply norm_le_coord
  exact fun i => abs_max_sub_max_le_abs (f i) (g i) 0

theorem negV_lip (f g : HVec I) : ‖negV f-negV g‖ ≤ ‖f-g‖ := by
  have hvec : (-f) - (-g) = -(f-g) := by abel
  simpa only [negV, hvec, norm_neg] using posV_lip (-f) (-g)

def sqV (f : HVec I) : HVec I :=
  mkVec (fun i => (f i)^2) (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => by
      have h : (f i)^2 ≤ ‖f‖^2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (coord_abs_le f i) 2
      simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg (f i)))
    ((coordinate_sq_summable f).mul_left (‖f‖^2)))

@[simp] theorem sqV_at (f : HVec I) (i : I) : sqV f i = (f i)^2 := rfl

def weight (f : HVec I) := sqV (negV f)
@[simp] theorem weight_at (f : HVec I) (i : I) : weight f i = (negV f i)^2 := rfl

theorem weight_sum (f : HVec I) : ∑' i, weight f i = ‖negV f‖^2 :=
  (squared_norm (negV f)).symm

theorem norm_le_coord_sum {f : HVec I} (hn : ∀ i, 0 ≤ f i) (hs : Summable f) :
    ‖f‖ ≤ ∑' i, f i := by
  have e : ∀ i, (f i)^2 ≤ ‖f‖ * f i := by
    intro i
    have hi := coord_abs_le f i
    rw [abs_of_nonneg (hn i)] at hi
    simpa [pow_two] using mul_le_mul_of_nonneg_right hi (hn i)
  have h := (coordinate_sq_summable f).tsum_le_tsum e (hs.mul_left ‖f‖)
  rw [← squared_norm, tsum_mul_left] at h
  rcases (norm_nonneg f).eq_or_lt with h0|hp
  · rw [←h0]; exact tsum_nonneg hn
  · nlinarith

theorem weight_norm (f : HVec I) : ‖weight f‖ ≤ ‖negV f‖^2 := by
  rw [← weight_sum]
  exact norm_le_coord_sum (fun i => sq_nonneg _) (coordinate_sq_summable (negV f))

theorem weight_norm_ball {f : HVec I} (hf : ‖f‖ ≤ 1) : ‖weight f‖ ≤ 1 := by
  apply (weight_norm f).trans
  have h := (negV_norm f).trans hf
  nlinarith [norm_nonneg (negV f)]

theorem unit_difference {a b c : HVec I} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    |‖a-c‖^2-‖b-c‖^2| ≤ 4*‖a-b‖ := by
  have hk := abs_norm_sub_norm_le (a-c) (b-c)
  have hkb : ‖(a-c)-(b-c)‖ = ‖a-b‖ := by congr 1; abel
  rw [hkb] at hk
  have hsum : ‖a-c‖ + ‖b-c‖ ≤ 4 := by linarith [norm_sub_le a c, norm_sub_le b c]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [mul_le_mul_of_nonneg_right hk (add_nonneg (norm_nonneg (a-c)) (norm_nonneg (b-c))),
    mul_le_mul_of_nonneg_left hsum (norm_nonneg (a-b))]
end ChebyshevCandidate
