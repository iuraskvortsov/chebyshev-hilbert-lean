import SeparableProfileBounds
import SeparableSelectors

open Set
noncomputable section
namespace SeparableChebyshev

def testGauge (j k : ℕ) := gauge (windowSeq k).stage (axis (j+1) (windowSeq k).s) (windowSeq k).ε

theorem piece_row (j k : ℕ) : JointBound Ball (fun q u ↦ (selectors j q).term k u) 4 10 := by
  change JointBound Ball (fun q u ↦ amplitude k*((windowSeq k).arch q^3)^2*testGauge j k u^2) 4 10
  exact profile_joint (arch_profile _ 3 (by decide))
    (fun x hx ↦ (selectors j 0).test_unit k hx)
    (fun x _ y _ ↦ gauge_mid _ _ _ x y) (amplitude_pos k).le (amplitude_bounds k).2.2.2
    (by norm_num) (by norm_num)

theorem piece_square_row (j k : ℕ) : JointBound Ball (fun q u ↦ ((selectors j q).term k u)^2) 16 36 := by
  let v := testGauge j k
  have hv (x : Model) (hx : x ∈ Ball) : v x ∈ Icc (0:ℝ) 1 := (selectors j 0).test_unit k hx
  have hm (x y : Model) : v (middle x y) ≤ (v x+v y)/2 := gauge_mid _ _ _ x y
  have hs (x : Model) (hx : x ∈ Ball) : v x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,square_le_one (hv x hx)⟩
  have ha : amplitude k^2 ≤ 1/1000 := by
    have h := amplitude_bounds k |>.2.2.2
    nlinarith only [h,mul_le_mul h h (amplitude_pos k).le (by norm_num : (0:ℝ)≤1/1000)]
  have h := profile_joint (arch_profile (windowSeq k) 6 (by decide)) hs
    (fun x hx y hy ↦ square_middle_le (hv _ (ball_middle hx hy)).1 (hm x y)) (sq_nonneg _) ha
    (by norm_num : (4:ℝ)≤16) (by norm_num : (2:ℝ)+2*16≤36)
  convert h using 1
  funext q u
  change (amplitude k*((windowSeq k).arch q^3)^2*v u^2)^2 = _
  ring

theorem select_row (j : ℕ) : JointBound Ball (select j) 4 10 := by
  apply joint_of_max (piece_row j)
  · intro p _ x hx
    obtain ⟨k,hk⟩ := (selectors j p).attains hx
    exact ⟨k,hk.symm⟩
  · exact fun k p _ x hx ↦ (selectors j p).le_value k hx

theorem select_square_row (j : ℕ) : JointBound Ball (fun p u ↦ (select j p u)^2) 16 36 := by
  apply joint_of_max (piece_square_row j)
  · intro p _ x hx
    obtain ⟨k,hk⟩ := (selectors j p).attains hx
    exact ⟨k,congrArg (fun t : ℝ ↦ t^2) hk.symm⟩
  · exact fun k p _ x hx ↦ pow_le_pow_left₀ ((selectors j p).term_nn k x) ((selectors j p).le_value k hx) 2

end SeparableChebyshev
