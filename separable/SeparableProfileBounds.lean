import SeparableWindows

open Set
noncomputable section
namespace SeparableChebyshev

theorem unit_sq_upper {a b t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (h : a ≤ b+t) : a^2 ≤ b^2+2*t := by
  by_cases hh : a ≤ b
  · linarith only [pow_le_pow_left₀ ha.1 hh 2,ht]
  · apply diff_sq_weights ha hb
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hh))]
    linarith

/-- One scaled window in (5), with either the cubic profile or its square. -/
theorem profile_joint {g : ℝ → ℝ} (hg : Profile g) {v : Model → ℝ} (hv : ∀ x ∈ Ball, v x ∈ Icc (0:ℝ) 1)
    (hvm : ∀ x ∈ Ball, ∀ y ∈ Ball, v (middle x y) ≤ (v x+v y)/2)
    {α a k : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1/1000) (ha : 4 ≤ a) (hk : 2+2*a ≤ k) :
    JointBound Ball (fun q u ↦ α * g q^2 * v u^2) a k where
  mid x hx y hy p hp q hq := by
    let G := (g p+g q)/2
    let V := (v x+v y)/2
    let M := (p+q)/2
    let D := (p-q)^2
    have hD : 0 ≤ D := sq_nonneg _
    have hM : M ∈ Icc (0:ℝ) 1 := (meanParam ⟨p,hp⟩ ⟨q,hq⟩).property
    have hG : G ∈ Icc (0:ℝ) 1 := (meanParam ⟨_,hg.unit _ hp⟩ ⟨_,hg.unit _ hq⟩).property
    have hV : V ∈ Icc (0:ℝ) 1 := (meanParam ⟨_,hv _ hx⟩ ⟨_,hv _ hy⟩).property
    have hgs : (g M)^2 ≤ G^2+24*D := by
      linarith only [unit_sq_upper (hg.unit _ hM) hG (show 0 ≤ 12*D by positivity) (hg.mid p hp q hq)]
    have hvs : (v (middle x y))^2 ≤ V^2 := pow_le_pow_left₀ (hv _ (ball_middle hx hy)).1 (hvm _ hx _ hy) 2
    have hprod := product_gap_scalar hG.1 (le_refl G) (hg.lip p hp q hq) (v x) (v y)
    rw [mul_pow,sq_abs] at hprod
    change G^2*V^2 ≤ (g p^2*v x^2+g q^2*v y^2)/2+(3*(12^2*D)/4)*V^2 at hprod
    have hgV : g M^2 * v (middle x y)^2 ≤ G^2*V^2 + 24*D := by
      nlinarith only [mul_le_mul_of_nonneg_left hvs (sq_nonneg (g M)),
        mul_le_mul_of_nonneg_right hgs (sq_nonneg V),mul_le_mul_of_nonneg_left (square_le_one hV) hD]
    have hpiece : g M^2 * v (middle x y)^2 ≤ (g p^2*v x^2+g q^2*v y^2)/2+132*D := by
      linarith only [hgV,hprod,show D*V^2 ≤ D by simpa only [mul_one] using mul_le_mul_of_nonneg_left (square_le_one hV) hD]
    have hscaled := mul_le_mul_of_nonneg_left hpiece hα
    have hsmall : 132*α*D ≤ a*D/4 := by
      have h : 132*α ≤ a/4 := by linarith
      linarith only [mul_le_mul_of_nonneg_right h hD]
    dsimp only [D,M] at hscaled hsmall
    nlinarith only [hscaled,hsmall]
  lip x hx p hp q hq := by
    let D := |p-q|
    have hD : 0 ≤ D := abs_nonneg _
    have h1 : |g p^2-g q^2| ≤ 24*D := by linarith only [abs_sq_sub_unit (hg.unit _ hp) (hg.unit _ hq), hg.lip p hp q hq]
    have hv2 := square_le_one (hv x hx)
    have h2 : |α*g p^2*v x^2-α*g q^2*v x^2| ≤ 2*D := by
      rw [show α*g p^2*v x^2-α*g q^2*v x^2 = (α*v x^2)*(g p^2-g q^2) by ring,
        abs_mul,abs_of_nonneg (mul_nonneg hα (sq_nonneg _))]
      have hαv : α*v x^2 ≤ 1/1000 := (mul_le_of_le_one_right hα hv2).trans hα'
      nlinarith only [mul_le_mul hαv h1 (abs_nonneg _) (by norm_num : (0:ℝ)≤1/1000),hD]
    have ha0 : 0 ≤ a := by linarith
    have h3 : |a*p^2-a*q^2| ≤ a*(2*D) := by
      rw [← mul_sub,abs_mul,abs_of_nonneg ha0]
      exact mul_le_mul_of_nonneg_left (abs_sq_sub_unit hp hq) ha0
    rw [show α*g p^2*v x^2+a*p^2-(α*g q^2*v x^2+a*q^2) =
      (α*g p^2*v x^2-α*g q^2*v x^2)+(a*p^2-a*q^2) by ring]
    apply (abs_add_le ..).trans
    nlinarith only [h2,h3,mul_le_mul_of_nonneg_right hk hD]

/-- A maximum of corrected jointly convex functions retains the same constants. -/
theorem joint_of_max {ι : Type*} {f : ι → ℝ → Model → ℝ} {F : ℝ → Model → ℝ} {a k : ℝ}
    (hs : ∀ i, JointBound Ball (f i) a k)
    (hm : ∀ p ∈ Icc (0:ℝ) 1, ∀ x ∈ Ball, ∃ i, F p x = f i p x)
    (hb : ∀ i, ∀ p ∈ Icc (0:ℝ) 1, ∀ x ∈ Ball, f i p x ≤ F p x) : JointBound Ball F a k where
  mid x hx y hy p hp q hq := by
    obtain ⟨i,hi⟩ := hm _ (meanParam ⟨p,hp⟩ ⟨q,hq⟩).property _ (ball_middle hx hy)
    change F ((p+q)/2) (middle x y) = f i ((p+q)/2) (middle x y) at hi
    rw [hi]
    linarith only [(hs i).mid x hx y hy p hp q hq,hb i p hp x hx,hb i q hq y hy]
  lip x hx p hp q hq := by
    obtain ⟨i,hi⟩ := hm p hp x hx
    obtain ⟨j,hj⟩ := hm q hq x hx
    apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp ((hs j).lip x hx p hp q hq)).1,hj,hb j p hp x hx]
    · linarith only [(abs_le.mp ((hs i).lip x hx p hp q hq)).2,hi,hb i q hq x hx]

end SeparableChebyshev
