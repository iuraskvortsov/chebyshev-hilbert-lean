import SeparableKernel

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Topology

noncomputable section
namespace SeparableChebyshev

/-- The two observations preceding multiplication by the respective weights in (1). -/
structure Observation (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  val : Block → Ω → ℝ
  mem : ∀ z, MemLp (val z) 2 μ
  add : ∀ x y, val (x+y) =ᵐ[μ] fun t ↦ val x t + val y t
  smul : ∀ (c : ℝ) x, val (c • x) =ᵐ[μ] fun t ↦ c * val x t

def outerObservation : Observation Interval intervalVolume where
  val z := z
  mem := Lp.memLp
  add := Lp.coeFn_add
  smul := Lp.coeFn_smul

def innerObservation : Observation (Interval × Interval) pairVolume where
  val := difference
  mem z := (memLp_two_iff_integrable_sq
    (((Lp.memLp z).1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      ((Lp.memLp z).1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).mpr
        (integrable_difference_sq z)
  add x y := by
    filter_upwards [ae_pair_of_ae (Lp.coeFn_add x y)] with p hp
    dsimp only [difference]
    rw [hp.1,hp.2]
    simp only [Pi.add_apply]
    ring
  smul c x := by
    filter_upwards [ae_pair_of_ae (Lp.coeFn_smul c x)] with p hp
    dsimp only [difference]
    rw [hp.1,hp.2]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

section Multiplier
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure UnitWeight (μ : Measure Ω) where
  val : Ω → ℝ
  measurable : AEStronglyMeasurable val μ
  bounds : ∀ t, val t ∈ Icc (0:ℝ) 1

def Observation.weightedMem (o : Observation Ω μ) (w : UnitWeight μ) (z : Block) :
    MemLp (fun t ↦ w.val t * o.val z t) 2 μ := by
  apply (memLp_two_iff_integrable_sq (w.measurable.mul (o.mem z).1)).mpr
  change Integrable (fun t ↦ (w.val t * o.val z t)^2) μ
  simp only [mul_pow]
  exact (o.mem z).integrable_sq.bdd_mul (w.measurable.pow 2) ⟨1,fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (w.val t))]
    exact square_le_one (w.bounds t)⟩

def Observation.weighted (o : Observation Ω μ) (w : UnitWeight μ) (z : Block) : Lp ℝ 2 μ :=
  (o.weightedMem w z).toLp _

theorem Observation.weighted_ae (o : Observation Ω μ) (w : UnitWeight μ) (z : Block) :
    ⇑(o.weighted w z) =ᵐ[μ] fun t ↦ w.val t * o.val z t := (o.weightedMem w z).coeFn_toLp

def Observation.operator (o : Observation Ω μ) (w : UnitWeight μ) : Block →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := o.weighted w
  map_add' x y := by
    apply Lp.ext
    filter_upwards [o.weighted_ae w (x+y),Lp.coeFn_add (o.weighted w x) (o.weighted w y),
      o.weighted_ae w x,o.weighted_ae w y,o.add x y] with t hl hr hx hy ha
    simp only [hl,hr,ha,Pi.add_apply,hx,hy,mul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [o.weighted_ae w (c • x),Lp.coeFn_smul c (o.weighted w x),
      o.weighted_ae w x,o.smul c x] with t hl hr hx hc
    change (o.weighted w (c • x)) t = (c • o.weighted w x) t
    simp only [hl,hr,hx,hc,Pi.smul_apply,smul_eq_mul]
    ring

theorem Observation.operator_norm_sq (o : Observation Ω μ) (w : UnitWeight μ) (z : Block) :
    ‖o.operator w z‖^2 = ∫ t, w.val t ^ 2 * o.val z t ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [o.weighted_ae w z] with t ht
  change ⟪o.weighted w z t,o.weighted w z t⟫_ℝ = _
  rw [ht,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,mul_pow]

end Multiplier

def outerMultiplier (q : Icc (0:ℝ) 1) : UnitWeight intervalVolume :=
  ⟨outerWeight q, ((continuous_subtype_val.sub continuous_const).max continuous_const).aestronglyMeasurable,
    outerWeight_mem q.property⟩

def innerMultiplier (q : Icc (0:ℝ) 1) : UnitWeight pairVolume :=
  ⟨innerWeight q, ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).max
    (continuous_subtype_val.comp continuous_snd))).max continuous_const).aestronglyMeasurable,
      innerWeight_mem q.property⟩

theorem energy_as_norms (q : Icc (0:ℝ) 1) (z : Block) :
    energy q z = ‖outerObservation.operator (outerMultiplier q) z‖^2 +
      ‖innerObservation.operator (innerMultiplier q) z‖^2 := by
  rw [Observation.operator_norm_sq, Observation.operator_norm_sq]
  rfl

theorem energy_add_kernel {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (x : Block) {z : Block}
    (hz : energy q z = 0) : energy q (x+z) = energy q x := by
  let t : Icc (0:ℝ) 1 := ⟨q,hq⟩
  rw [energy_as_norms t] at hz
  have ho : outerObservation.operator (outerMultiplier t) z = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖innerObservation.operator (innerMultiplier t) z‖]
  have hi : innerObservation.operator (innerMultiplier t) z = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖outerObservation.operator (outerMultiplier t) z‖]
  rw [energy_as_norms t,energy_as_norms t,map_add,map_add,ho,hi,add_zero,add_zero]

theorem energy_shift_direction {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) (z : Block) (h : ℝ) :
    energy q (z+h • direction q) = energy q z :=
  energy_add_kernel ⟨hq.1.le,hq.2⟩ z ((energy_kernel hq _).2 ⟨h,rfl⟩)

theorem norm_middle_deficit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    (‖x‖^2+‖y‖^2)/2 - ‖middle x y‖^2 = ‖x-y‖^2/4 := by
  rw [middle, ← smul_add, norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real, Real.norm_eq_abs]
  norm_num
  ring

theorem energy_midpoint_deficit {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (x y : Block) :
    gap (energy q) x y = energy q (x-y)/4 := by
  let t : Icc (0:ℝ) 1 := ⟨q,hq⟩
  have hO := norm_middle_deficit (outerObservation.operator (outerMultiplier t) x)
    (outerObservation.operator (outerMultiplier t) y)
  have hI := norm_middle_deficit (innerObservation.operator (innerMultiplier t) x)
    (innerObservation.operator (innerMultiplier t) y)
  unfold gap
  rw [energy_as_norms t,energy_as_norms t,energy_as_norms t,energy_as_norms t]
  simp only [middle,map_add,map_sub,map_smul] at *
  linarith

end SeparableChebyshev
