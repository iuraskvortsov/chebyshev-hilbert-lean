import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
open scoped InnerProductSpace

noncomputable section
namespace SeparableChebyshev

section Midpoint
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def middle (x y : E) : E := ((1:ℝ)/2) • x + ((1:ℝ)/2) • y

def gap (f : E → ℝ) (x y : E) : ℝ := (f x + f y)/2 - f (middle x y)

def MidConvexOn (s : Set E) (f : E → ℝ) : Prop := ∀ x ∈ s, ∀ y ∈ s, 0 ≤ gap f x y

theorem middle_mem {s : Set E} (hs : Convex ℝ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    middle x y ∈ s :=
  hs hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem middle_path (x y : E) (a b : ℝ) :
    middle ((1-a) • x + a • y) ((1-b) • x + b • y) =
      (1-(a+b)/2) • x + ((a+b)/2) • y := by
  simp only [middle, smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  congr 1 <;> congr 1 <;> ring

end Midpoint

/-- At a maximum of a midpoint-convex real function on an interval, one of the two
symmetric comparison points can always be taken to be an endpoint. -/
private theorem below_chord_on_Icc {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hmid : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, g ((s+t)/2) ≤ (g s + g t)/2)
    (h0 : g 0 ≤ 0) (h1 : g 1 ≤ 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : g t ≤ 0 := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hc
  apply (hmax ht).trans
  rcases hu with ⟨hul,hur⟩
  by_cases hh : u ≤ 1/2
  · have h2 : 2*u ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have h := hmid 0 (by norm_num [Set.mem_Icc]) (2*u) h2
    rw [show (0+2*u)/2 = u by ring] at h
    have hle : g (2*u) ≤ g u := hmax h2
    linarith
  · have h2 : 2*u-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have h := hmid (2*u-1) h2 1 (by norm_num [Set.mem_Icc])
    rw [show (2*u-1+1)/2 = u by ring] at h
    have hle : g (2*u-1) ≤ g u := hmax h2
    linarith

theorem convexOn_of_midConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ}
    (hc : ContinuousOn f s) (hm : MidConvexOn s f) : ConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  let path := fun t : ℝ ↦ (1-t) • x + t • y
  let g := fun t : ℝ ↦ f (path t) - ((1-t)*f x + t*f y)
  have hp : ∀ t ∈ Icc (0:ℝ) 1, path t ∈ s := fun t ht ↦
    hs hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hpc : Continuous path := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hgc : ContinuousOn g (Icc 0 1) :=
    (hc.comp hpc.continuousOn hp).sub
      ((((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).continuousOn)
  have hgm (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :
      g ((v+w)/2) ≤ (g v+g w)/2 := by
    have h := hm (path v) (hp v hv) (path w) (hp w hw)
    change 0 ≤ (f (path v) + f (path w))/2 - f (middle (path v) (path w)) at h
    rw [show middle (path v) (path w) = path ((v+w)/2) from middle_path x y v w] at h
    dsimp only [g]
    linarith
  have hgb := below_chord_on_Icc hgc hgm (by simp [g,path]) (by simp [g,path])
    (t := b) ⟨hb, by linarith⟩
  have ha' : 1 - b = a := by linarith
  simp only [g,path,ha',smul_eq_mul] at hgb ⊢
  linarith

/-- Identity (9), before integration or taking a supremum. -/
theorem product_midpoint_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V D : E) (G d : ℝ) :
    ((G+d)^2 * ‖V+D‖^2 + (G-d)^2 * ‖V-D‖^2)/2 - G^2 * ‖V‖^2 =
      ‖G • D + (2*d) • V‖^2 + d^2 * ‖D‖^2 - 3*d^2*‖V‖^2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm D V]
  ring

/-- One number controls the four signed midpoint inequalities of (14). -/
structure Controls {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : Set E) (C r : E → ℝ) : Prop where
  linear : ∀ x ∈ B, ∀ y ∈ B, |gap r x y| ≤ gap C x y
  square : ∀ x ∈ B, ∀ y ∈ B, |gap (fun u ↦ (r u)^2) x y| ≤ gap C x y

/-- A row of (8) in its midpoint form. The Lipschitz estimate is for the corrected function. -/
structure JointBound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : Set E) (f : ℝ → E → ℝ) (a k : ℝ) : Prop where
  mid : ∀ x ∈ B, ∀ y ∈ B, ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1,
    f ((p+q)/2) (middle x y) + a*((p+q)/2)^2 ≤ (f p x + a*p^2 + (f q y + a*q^2))/2
  lip : ∀ x ∈ B, ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1,
    |(f p x + a*p^2) - (f q x + a*q^2)| ≤ k*|p-q|

/-- The substitution estimate (11), with both signed parameter deficits retained. -/
theorem composition_gap {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : Set E} (hB : ∀ x ∈ B, ∀ y ∈ B, middle x y ∈ B)
    {r C : E → ℝ} (hr : ∀ u ∈ B, r u ∈ Icc (0:ℝ) 1) (hC : Controls B C r)
    {f : ℝ → E → ℝ} {a k : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hf : JointBound B f a k)
    {x y : E} (hx : x ∈ B) (hy : y ∈ B) :
    -(k+a) * gap C x y ≤ gap (fun u ↦ f (r u) u) x y := by
  let m := middle x y
  let q := (r x + r y)/2
  have hm : m ∈ B := hB x hx y hy
  have hp := hr x hx
  have ht := hr y hy
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨by dsimp [q]; linarith [hp.1,ht.1],
    by dsimp [q]; linarith [hp.2,ht.2]⟩
  have hmid := hf.mid x hx y hy (r x) hp (r y) ht
  change f q m + a*q^2 ≤ _ at hmid
  have hl := (le_abs_self _).trans (hf.lip m hm (r m) (hr m hm) q hq)
  have hlin := hC.linear x hx y hy
  change |q - r m| ≤ gap C x y at hlin
  rw [abs_sub_comm (r m) q] at hl
  have hcost := (mul_le_mul_of_nonneg_left hlin hk)
  have hsq := (le_abs_self _).trans (hC.square x hx y hy)
  change (r x ^ 2 + r y ^ 2)/2 - r m ^ 2 ≤ gap C x y at hsq
  have hcost2 := mul_le_mul_of_nonneg_left hsq ha
  change -(k+a) * gap C x y ≤ (f (r x) x + f (r y) y)/2 - f (r m) m
  linarith

end SeparableChebyshev
