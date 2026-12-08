import SeparableEnergyBounds
import Mathlib.Tactic.Module

open Set
open scoped InnerProductSpace
noncomputable section
namespace SeparableChebyshev

theorem energy_lip_parameter {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    {z : Block} (hz : ‖z‖ ≤ 1) : |energy p z-energy q z| ≤ 6*|p-q| := by
  apply abs_le.mpr
  have h := energy_lip_parameter_one_side ⟨q,hq⟩ ⟨p,hp⟩ hz
  change energy q z - energy p z ≤ 6*|q-p| at h
  rw [abs_sub_comm q p] at h
  exact ⟨by linarith,energy_lip_parameter_one_side ⟨p,hp⟩ ⟨q,hq⟩ hz⟩

private theorem square_norm_linear_lip {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (A : E →ₗ[ℝ] D) (hA : ∀ u, ‖A u‖ ≤ 2*‖u‖)
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : |‖A x‖^2-‖A y‖^2| ≤ 8*‖x-y‖ := by
  have hs : ‖A x‖+‖A y‖ ≤ 4 := by linarith [hA x,hA y]
  have hd : |‖A x‖-‖A y‖| ≤ 2*‖x-y‖ := by
    calc |‖A x‖-‖A y‖| ≤ ‖A x-A y‖ := abs_norm_sub_norm_le _ _
      _ = ‖A (x-y)‖ := by rw [map_sub]
      _ ≤ _ := hA _
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith only [mul_le_mul hd hs (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (by positivity : 0 ≤ 2*‖x-y‖)]

theorem energy_lip_block {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) {x y : Block}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : |energy p x-energy p y| ≤ 16*‖x-y‖ := by
  let q : Parameter := ⟨p,hp⟩
  let A := outerObservation.operator (outerMultiplier q)
  let B := innerObservation.operator (innerMultiplier q)
  have hb (z : Block) : ‖A z‖^2 + ‖B z‖^2 ≤ 3*‖z‖^2 := by
    change ‖outerObservation.operator (outerMultiplier q) z‖^2 + ‖innerObservation.operator (innerMultiplier q) z‖^2 ≤ _
    rw [← energy_as_norms]
    exact energy_le hp z
  have hA (z : Block) : ‖A z‖ ≤ 2*‖z‖ := by
    nlinarith [hb z,sq_nonneg ‖B z‖,sq_nonneg ‖z‖,norm_nonneg z,norm_nonneg (A z)]
  have hB (z : Block) : ‖B z‖ ≤ 2*‖z‖ := by
    nlinarith [hb z,sq_nonneg ‖A z‖,sq_nonneg ‖z‖,norm_nonneg z,norm_nonneg (B z)]
  have h1 := square_norm_linear_lip A hA hx hy
  have h2 := square_norm_linear_lip B hB hx hy
  rw [energy_as_norms q,energy_as_norms q]
  change |‖A x‖^2+‖B x‖^2-(‖A y‖^2+‖B y‖^2)| ≤ _
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]

theorem normCost_jointBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    JointBound {z : E | ‖z‖ ≤ 1} (fun q z ↦ q^2 * ‖z‖^2) 3 8 where
  mid x hx y hy p hp q hq := by
    let D := ((1:ℝ)/2) • (x-y)
    let V := middle x y
    have hvx : V+D=x := by dsimp [D,V,middle]; module
    have hvy : V-D=y := by dsimp [D,V,middle]; module
    have h := product_midpoint_identity V D ((p+q)/2) ((p-q)/2)
    rw [hvx,hvy,show (p+q)/2+(p-q)/2=p by ring,show (p+q)/2-(p-q)/2=q by ring] at h
    have hV : ‖V‖^2 ≤ 1 := square_le_one ⟨norm_nonneg _,middle_unit_norm hx hy⟩
    change ((p+q)/2)^2*‖V‖^2+3*((p+q)/2)^2 ≤ (p^2*‖x‖^2+3*p^2+(q^2*‖y‖^2+3*q^2))/2
    nlinarith only [h,sq_nonneg ‖((p+q)/2) • D + (2*((p-q)/2)) • V‖,
      mul_nonneg (sq_nonneg ((p-q)/2)) (sq_nonneg ‖D‖),
      mul_le_mul_of_nonneg_left hV (sq_nonneg ((p-q)/2))]
  lip x hx p hp q hq := by
    have h1 := diff_sq_weights hp hq (le_refl |p-q|)
    have h2 := diff_sq_weights hq hp (le_refl |q-p|)
    rw [abs_sub_comm q p] at h2
    have hnorm : ‖x‖^2 ≤ 1 := square_le_one ⟨norm_nonneg _,hx⟩
    have hb := mul_le_mul_of_nonneg_left hnorm (abs_nonneg (p-q))
    apply abs_le.mpr
    constructor <;> nlinarith only [h1,h2,mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖x‖),hb]

theorem JointBound.pullback {D E : Type*} [AddCommGroup D] [Module ℝ D] [AddCommGroup E]
    [Module ℝ E] {A : Set D} {B : Set E} {f : ℝ → E → ℝ} {a k : ℝ}
    (hf : JointBound B f a k) (T : D →ₗ[ℝ] E) (hT : MapsTo T A B) :
    JointBound A (fun q x ↦ f q (T x)) a k where
  mid x hx y hy p hp q hq := by
    simpa only [middle,map_add,map_smul] using hf.mid _ (hT hx) _ (hT hy) p hp q hq
  lip x hx p hp q hq := hf.lip _ (hT hx) p hp q hq

end SeparableChebyshev
