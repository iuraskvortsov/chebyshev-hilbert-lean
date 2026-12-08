import SeparableConvexity
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open Set
noncomputable section
namespace SeparableChebyshev

section Recursion
variable {E : Type*}

/-- Equation (5), indexing functional blocks by natural numbers starting at zero. -/
def parameters (root : E → ℝ) (select : ℕ → ℝ → E → ℝ) : ℕ → E → ℝ
  | 0 => root
  | n+1 => fun u ↦ select n (parameters root select n u) u

def firstControl (r : E → ℝ) : E → ℝ := fun u ↦ r u + (r u)^2

/-- The two intermediate functions in (12) and (13). -/
def nextControl (C r L : E → ℝ) : E → ℝ := fun u ↦ 200*C u+r u+(r u)^2+L u
def addCost (D cost : E → ℝ) : E → ℝ := fun u ↦ 12*D u+cost u

def majorant (r : ℕ → E → ℝ) (L : ℕ → ℝ → E → ℝ) (mass : ℕ → E → ℝ) :
    ℕ → E → ℝ
  | 0 => addCost (firstControl (r 0)) (fun u ↦ (r 0 u)^2 * mass 0 u)
  | n+1 => addCost (nextControl (majorant r L mass n) (r (n+1)) (fun u ↦ L n (r n u) u))
      (fun u ↦ (r (n+1) u)^2 * mass (n+1) u)

def coefficient (n : ℕ) : ℝ := (1/10000:ℝ)^(n+1)
def potential (C : ℕ → E → ℝ) (u : E) : ℝ := ∑' n, coefficient n * C n u

theorem coefficient_pos (n : ℕ) : 0 < coefficient n := by unfold coefficient; positivity

end Recursion

section Gaps
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {B : Set E}

theorem Controls.nonnegative {C r : E → ℝ} (h : Controls B C r) : MidConvexOn B C :=
  fun x hx y hy ↦ (abs_nonneg _).trans (h.linear x hx y hy)

theorem first_controls {r : E → ℝ} (hr : MidConvexOn B r)
    (hs : MidConvexOn B (fun u ↦ (r u)^2)) : Controls B (firstControl r) r := by
  have h (x : E) (hx : x ∈ B) (y : E) (hy : y ∈ B) :
      |gap r x y| ≤ gap (firstControl r) x y ∧
      |gap (fun u ↦ (r u)^2) x y| ≤ gap (firstControl r) x y := by
    have ha := hr x hx y hy
    have hb := hs x hx y hy
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    simp only [gap,firstControl] at *
    constructor <;> linarith
  exact ⟨fun x hx y hy ↦ (h x hx y hy).1,fun x hx y hy ↦ (h x hx y hy).2⟩

theorem next_controls {C r L : E → ℝ} (hc : MidConvexOn B C)
    (h1 : ∀ x ∈ B, ∀ y ∈ B, -14 * gap C x y ≤ gap r x y)
    (h2 : ∀ x ∈ B, ∀ y ∈ B, -52 * gap C x y ≤ gap (fun u ↦ (r u)^2) x y)
    (h3 : ∀ x ∈ B, ∀ y ∈ B, -33 * gap C x y ≤ gap L x y) :
    Controls B (nextControl C r L) r := by
  have h (x : E) (hx : x ∈ B) (y : E) (hy : y ∈ B) :
      |gap r x y| ≤ gap (nextControl C r L) x y ∧
      |gap (fun u ↦ (r u)^2) x y| ≤ gap (nextControl C r L) x y := by
    have ha := h1 x hx y hy
    have hb := h2 x hx y hy
    have hd := h3 x hx y hy
    have hn := hc x hx y hy
    have he : gap (nextControl C r L) x y = 200 * gap C x y + gap r x y +
        gap (fun u ↦ (r u)^2) x y + gap L x y := by simp only [nextControl,gap]; ring
    rw [he,abs_le,abs_le]
    constructor <;> constructor <;> linarith
  exact ⟨fun x hx y hy ↦ (h x hx y hy).1,fun x hx y hy ↦ (h x hx y hy).2⟩

theorem addCost_controls {D r cost : E → ℝ} (hd : Controls B D r)
    (hcost : ∀ x ∈ B, ∀ y ∈ B, -11 * gap D x y ≤ gap cost x y) :
    Controls B (addCost D cost) r := by
  have h (x : E) (hx : x ∈ B) (y : E) (hy : y ∈ B) : gap D x y ≤ gap (addCost D cost) x y := by
    have h := hcost x hx y hy
    simp only [addCost,gap] at *
    linarith
  exact ⟨fun x hx y hy ↦ (hd.linear x hx y hy).trans (h x hx y hy),
    fun x hx y hy ↦ (hd.square x hx y hy).trans (h x hx y hy)⟩

theorem majorant_controls (hB : ∀ x ∈ B, ∀ y ∈ B, middle x y ∈ B)
    {root : E → ℝ} {select L : ℕ → ℝ → E → ℝ} {mass : ℕ → E → ℝ}
    (hr : ∀ n u, u ∈ B → parameters root select n u ∈ Icc (0:ℝ) 1)
    (hroot : MidConvexOn B root) (hroot2 : MidConvexOn B (fun u ↦ (root u)^2))
    (hs : ∀ n, JointBound B (select n) 4 10)
    (hs2 : ∀ n, JointBound B (fun q u ↦ (select n q u)^2) 16 36)
    (hL : ∀ n, JointBound B (L n) 9 24)
    (hM : ∀ n, JointBound B (fun q u ↦ q^2 * mass n u) 3 8) :
    ∀ n, Controls B (majorant (parameters root select) L mass n) (parameters root select n) := by
  intro n
  induction n with
  | zero =>
    apply addCost_controls (first_controls hroot hroot2)
    intro x hx y hy
    convert composition_gap hB (hr 0) (first_controls hroot hroot2)
      (by norm_num) (by norm_num) (hM 0) hx hy using 1; norm_num [parameters]
  | succ n ih =>
    have hD := next_controls (r := parameters root select (n+1))
      (L := fun u ↦ L n (parameters root select n u) u) ih.nonnegative
      (fun x hx y hy ↦ by
        convert composition_gap hB (hr n) ih (by norm_num) (by norm_num) (hs n) hx hy using 1; norm_num [parameters])
      (fun x hx y hy ↦ by
        convert composition_gap hB (hr n) ih (by norm_num) (by norm_num) (hs2 n) hx hy using 1; norm_num [parameters])
      (fun x hx y hy ↦ by
        convert composition_gap hB (hr n) ih (by norm_num) (by norm_num) (hL n) hx hy using 1; norm_num [parameters])
    apply addCost_controls hD
    intro x hx y hy
    convert composition_gap hB (hr (n+1)) hD (by norm_num) (by norm_num) (hM (n+1)) hx hy using 1; norm_num

theorem parameter_constant_of_zero_gap {C r : E → ℝ} (hC : Controls B C r)
    {x y : E} (hx : x ∈ B) (hy : y ∈ B) (hz : gap C x y = 0) :
    r x = r y ∧ r x = r (middle x y) := by
  have h1 := hC.linear x hx y hy
  have h2 := hC.square x hx y hy
  rw [hz,abs_nonpos_iff] at h1 h2
  simp only [gap] at h1 h2
  have hs : (r x-r y)^2 = 0 := by nlinarith [congrArg (fun t : ℝ ↦ t^2) (show (r x+r y)/2 = r (middle x y) by linarith)]
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  exact ⟨he, by linarith⟩

end Gaps

section Bounds
variable {E : Type*} {B : Set E} {r mass : ℕ → E → ℝ} {L : ℕ → ℝ → E → ℝ}

theorem majorant_bounds (hr : ∀ n u, u ∈ B → r n u ∈ Icc (0:ℝ) 1)
    (hL : ∀ n u, u ∈ B → L n (r n u) u ∈ Icc (0:ℝ) 3)
    (hm : ∀ n u, u ∈ B → mass n u ∈ Icc (0:ℝ) 1) {u : E} (hu : u ∈ B) :
    ∀ n, majorant r L mass n u ∈ Icc (0:ℝ) (100*2500^n) := by
  have hsq (n : ℕ) : (r n u)^2 ≤ 1 := by
    have h := hr n u hu
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2),h.2]
  have hh (n : ℕ) : (r n u)^2 * mass n u ≤ 1 :=
    (mul_le_of_le_one_right (sq_nonneg _) (hm n u hu).2).trans (hsq n)
  intro n
  induction n with
  | zero =>
    simp only [majorant,addCost,firstControl,pow_zero,mul_one,mem_Icc]
    constructor
    · nlinarith [(hr 0 u hu).1,mul_nonneg (sq_nonneg (r 0 u)) (hm 0 u hu).1,sq_nonneg (r 0 u)]
    · linarith [(hr 0 u hu).2,hsq 0,hh 0]
  | succ n ih =>
    simp only [majorant,addCost,nextControl,mem_Icc,pow_succ]
    constructor
    · linarith [ih.1,(hr (n+1) u hu).1,sq_nonneg (r (n+1) u),(hL n u hu).1,
          mul_nonneg (sq_nonneg (r (n+1) u)) (hm (n+1) u hu).1]
    · have hp : 1 ≤ (2500:ℝ)^n := one_le_pow₀ (by norm_num)
      linarith [ih.2,(hr (n+1) u hu).2,hsq (n+1),(hL n u hu).2,hh (n+1)]

end Bounds

end SeparableChebyshev
