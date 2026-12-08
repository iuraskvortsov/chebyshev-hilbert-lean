import SeparableOperators

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Topology

noncomputable section
namespace SeparableChebyshev

abbrev Parameter := Icc (0:ℝ) 1
def meanParam (p q : Parameter) : Parameter := ⟨((p:ℝ)+q)/2,
  ⟨by linarith [p.property.1,q.property.1],by linarith [p.property.2,q.property.2]⟩⟩

theorem positive_part_mid (a b : ℝ) :
    max ((a+b)/2) 0 ≤ (max a 0 + max b 0)/2 := by
  apply max_le <;> linarith [le_max_left a 0,le_max_left b 0,le_max_right a 0,le_max_right b 0]

theorem product_gap_scalar {a b m l : ℝ} (hm : 0 ≤ m) (hmid : m ≤ (a+b)/2)
    (hd : |a-b| ≤ l) (x y : ℝ) :
    m^2*((x+y)/2)^2 ≤ (a^2*x^2+b^2*y^2)/2 + (3*l^2/4)*((x+y)/2)^2 := by
  have hm2 := sq_le_sq' (by linarith : -((a+b)/2) ≤ m) hmid
  have hd2 := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
  nlinarith only [mul_le_mul_of_nonneg_right hm2 (sq_nonneg ((x+y)/2)),
    mul_le_mul_of_nonneg_right hd2 (sq_nonneg ((x+y)/2)),
    sq_nonneg (((a+b)/2)*((x-y)/2)+(a-b)*((x+y)/2)),
    mul_nonneg (sq_nonneg ((a-b)/2)) (sq_nonneg ((x-y)/2))]

theorem diff_sq_weights {a b l : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hd : |a-b| ≤ l) : a^2 ≤ b^2 + 2*l := by
  have hd' := (le_abs_self _).trans hd
  have hnn := (abs_nonneg _).trans hd
  nlinarith [mul_nonneg (sub_nonneg.mpr hd') (add_nonneg ha.1 hb.1),
    mul_nonneg hnn (show 0 ≤ 2-(a+b) by linarith [ha.2,hb.2])]

structure WeightFamily (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  weight : Parameter → UnitWeight μ
  mid : ∀ p q t, (weight (meanParam p q)).val t ≤ ((weight p).val t + (weight q).val t)/2
  lip : ∀ p q t, |(weight p).val t-(weight q).val t| ≤ |(p:ℝ)-q|

def outerFamily : WeightFamily Interval intervalVolume where
  weight := outerMultiplier
  mid p q s := by
    change max ((s:ℝ)-((p:ℝ)+q)/2) 0 ≤ _
    rw [show (s:ℝ)-((p:ℝ)+q)/2 = (((s:ℝ)-p)+((s:ℝ)-q))/2 by ring]
    exact positive_part_mid _ _
  lip p q s := by
    have h := abs_max_sub_max_le_abs ((s:ℝ)-p) ((s:ℝ)-q) 0
    rwa [show (s:ℝ)-p-((s:ℝ)-q) = (q:ℝ)-p by ring, abs_sub_comm (q:ℝ) p] at h

def innerFamily : WeightFamily (Interval × Interval) pairVolume where
  weight := innerMultiplier
  mid p q s := by
    let a := max (s.1:ℝ) (s.2:ℝ)
    change max (((p:ℝ)+q)/2-a) 0 ≤ _
    rw [show ((p:ℝ)+q)/2-a = (((p:ℝ)-a)+((q:ℝ)-a))/2 by ring]
    exact positive_part_mid _ _
  lip p q s := by
    let a := max (s.1:ℝ) (s.2:ℝ)
    have h := abs_max_sub_max_le_abs ((p:ℝ)-a) ((q:ℝ)-a) 0
    rwa [show (p:ℝ)-a-((q:ℝ)-a) = (p:ℝ)-q by ring] at h

section ObservationBounds
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem Observation.middle_ae (o : Observation Ω μ) (x y : Block) :
    o.val (middle x y) =ᵐ[μ] fun t ↦ (o.val x t + o.val y t)/2 := by
  filter_upwards [o.add (((1:ℝ)/2) • x) (((1:ℝ)/2) • y),o.smul ((1:ℝ)/2) x,
    o.smul ((1:ℝ)/2) y] with t ha hx hy
  change o.val (((1:ℝ)/2) • x+((1:ℝ)/2) • y) t = _
  rw [ha,hx,hy]
  ring

def Observation.term (o : Observation Ω μ) (w : UnitWeight μ) (z : Block) (t : Ω) : ℝ :=
  w.val t ^ 2 * (o.val z t)^2

theorem Observation.term_integrable (o : Observation Ω μ) (w : UnitWeight μ) (z : Block) :
    Integrable (o.term w z) μ := by
  exact (o.mem z).integrable_sq.bdd_mul (w.measurable.pow 2) ⟨1,fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (w.val t))]
    exact square_le_one (w.bounds t)⟩

theorem Observation.integrated_mid (o : Observation Ω μ) (w : WeightFamily Ω μ)
    (p q : Parameter) (x y : Block) :
    (∫ t, o.term (w.weight (meanParam p q)) (middle x y) t ∂μ) ≤
      ((∫ t, o.term (w.weight p) x t ∂μ) + (∫ t, o.term (w.weight q) y t ∂μ))/2 +
      (3*((p:ℝ)-q)^2/4) * (∫ t, (o.val (middle x y) t)^2 ∂μ) := by
  let A := o.term (w.weight p) x
  let B := o.term (w.weight q) y
  let C := o.term (w.weight (meanParam p q)) (middle x y)
  let V := fun t ↦ o.val (middle x y) t ^ 2
  let k := 3*((p:ℝ)-q)^2/4
  have hA : Integrable A μ := o.term_integrable _ _
  have hB : Integrable B μ := o.term_integrable _ _
  have hC : Integrable C μ := o.term_integrable _ _
  have hV : Integrable V μ := (o.mem _).integrable_sq
  have hAB : Integrable (fun t ↦ A t + B t) μ := hA.add hB
  have hhalf : Integrable (fun t ↦ (1/2:ℝ)*(A t+B t)) μ := hAB.const_mul _
  have hK : Integrable (fun t ↦ k * V t) μ := hV.const_mul _
  have hpw : C ≤ᵐ[μ] fun t ↦ (1/2:ℝ)*(A t+B t) + k * V t := by
    filter_upwards [o.middle_ae x y] with t ht
    change (w.weight (meanParam p q)).val t ^ 2 * o.val (middle x y) t ^ 2 ≤
      (1/2:ℝ)*((w.weight p).val t ^ 2 * (o.val x t)^2 + (w.weight q).val t ^ 2 * (o.val y t)^2) +
      k * o.val (middle x y) t ^ 2
    rw [ht]
    have h := product_gap_scalar ((w.weight (meanParam p q)).bounds t).1
      (w.mid p q t) (w.lip p q t) (o.val x t) (o.val y t)
    rw [sq_abs] at h
    dsimp only [k]
    linarith
  have h := integral_mono_ae hC (hhalf.add hK) hpw
  change (∫ t, C t ∂μ) ≤ (∫ t, (1/2:ℝ)*(A t+B t)+k*V t ∂μ) at h
  rw [integral_add hhalf hK,integral_const_mul,integral_const_mul,integral_add hA hB] at h
  change (∫ t, C t ∂μ) ≤ ((∫ t, A t ∂μ)+(∫ t, B t ∂μ))/2 + k*(∫ t, V t ∂μ)
  linarith

theorem Observation.integrated_lip (o : Observation Ω μ) (w : WeightFamily Ω μ)
    (p q : Parameter) (z : Block) :
    (∫ t, o.term (w.weight p) z t ∂μ) ≤ (∫ t, o.term (w.weight q) z t ∂μ) +
      (2*|(p:ℝ)-q|) * (∫ t, (o.val z t)^2 ∂μ) := by
  let k := 2*|(p:ℝ)-q|
  have hQ := o.term_integrable (w.weight q) z
  have hK : Integrable (fun t ↦ k*(o.val z t)^2) μ := (o.mem z).integrable_sq.const_mul _
  rw [← integral_const_mul,← integral_add hQ hK]
  apply integral_mono (o.term_integrable _ _) (hQ.add hK)
  intro t
  have h := diff_sq_weights ((w.weight p).bounds t) ((w.weight q).bounds t) (w.lip p q t)
  simp only [Pi.add_apply,Observation.term,k]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (o.val z t))]

end ObservationBounds

theorem middle_unit_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖middle x y‖ ≤ 1 := by
  rw [middle, ← smul_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith [norm_add_le x y]

theorem total_observation (z : Block) :
    (∫ t, (outerObservation.val z t)^2 ∂intervalVolume) +
    (∫ t, (innerObservation.val z t)^2 ∂pairVolume) ≤ 3*‖z‖^2 := by
  change (∫ t, z t ^ 2 ∂intervalVolume) + (∫ t, difference z t ^ 2 ∂pairVolume) ≤ _
  rw [integral_sq_block,integral_difference_sq]
  linarith [sq_nonneg (∫ t, z t ∂intervalVolume)]

theorem energy_as_terms (p : Parameter) (x : Block) :
    energy p x = (∫ t, outerObservation.term (outerFamily.weight p) x t ∂intervalVolume) +
      (∫ t, innerObservation.term (innerFamily.weight p) x t ∂pairVolume) := rfl

theorem energy_lip_parameter_one_side (p q : Parameter) {z : Block} (hz : ‖z‖ ≤ 1) :
    energy p z - energy q z ≤ 6 * |(p:ℝ)-q| := by
  have ho := outerObservation.integrated_lip outerFamily p q z
  have hi := innerObservation.integrated_lip innerFamily p q z
  have h := total_observation z
  have hb : ‖z‖^2 ≤ 1 := square_le_one ⟨norm_nonneg _,hz⟩
  rw [energy_as_terms,energy_as_terms]
  linarith [mul_le_mul_of_nonneg_left (show (∫ t, (outerObservation.val z t)^2 ∂intervalVolume) +
      (∫ t, (innerObservation.val z t)^2 ∂pairVolume) ≤ 3 by linarith) (show 0 ≤ 2*|(p:ℝ)-q| by positivity)]

theorem energy_jointBound : JointBound {z : Block | ‖z‖ ≤ 1} energy 9 24 where
  mid x hx y hy p hp q hq := by
    let a : Parameter := ⟨p,hp⟩
    let b : Parameter := ⟨q,hq⟩
    have ho := outerObservation.integrated_mid outerFamily a b x y
    have hi := innerObservation.integrated_mid innerFamily a b x y
    have h := total_observation (middle x y)
    have hb := square_le_one (t := ‖middle x y‖) ⟨norm_nonneg _,middle_unit_norm hx hy⟩
    have hc : (∫ t, (outerObservation.val (middle x y) t)^2 ∂intervalVolume) +
        (∫ t, (innerObservation.val (middle x y) t)^2 ∂pairVolume) ≤ 3 := by linarith
    have hcost := mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*(p-q)^2/4 by positivity)
    change energy (meanParam a b) (middle x y) + 9*((p+q)/2)^2 ≤
      (energy a x+9*p^2+(energy b y+9*q^2))/2
    rw [energy_as_terms (meanParam a b),energy_as_terms a,energy_as_terms b]
    dsimp only [a,b] at ho hi ⊢
    nlinarith only [ho,hi,hcost]
  lip z hz p hp q hq := by
    have one_side (a b : Parameter) :
        (energy a z + 9*(a:ℝ)^2) - (energy b z + 9*(b:ℝ)^2) ≤ 24*|(a:ℝ)-b| := by
      have he := energy_lip_parameter_one_side a b hz
      have hc := diff_sq_weights a.property b.property (le_refl |(a:ℝ)-b|)
      linarith
    apply abs_le.mpr
    have hl := one_side ⟨q,hq⟩ ⟨p,hp⟩
    change energy q z + 9*q^2 - (energy p z + 9*p^2) ≤ 24*|q-p| at hl
    rw [abs_sub_comm q p] at hl
    exact ⟨by linarith, one_side ⟨p,hp⟩ ⟨q,hq⟩⟩

end SeparableChebyshev
