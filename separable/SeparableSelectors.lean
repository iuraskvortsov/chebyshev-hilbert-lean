import SeparableGaugeFamily
import SeparableWindows

open Set Filter
open scoped InnerProductSpace Topology ENNReal
noncomputable section
namespace SeparableChebyshev

/-- The positive scalar multiplying the unnormalised cubic window. -/
def amplitude (k : ℕ) : ℝ := min (cutoff k) (min (cutoff (windowSeq k).stage) (windowSeq k).a) / 1000

theorem amplitude_pos (k : ℕ) : 0 < amplitude k :=
  div_pos (lt_min (cutoff_pos _) (lt_min (cutoff_pos _) (windowSeq k).a_pos)) (by norm_num)

theorem amplitude_bounds (k : ℕ) : amplitude k ≤ cutoff k ∧ amplitude k ≤ cutoff (windowSeq k).stage ∧
    amplitude k ≤ (windowSeq k).a ∧ amplitude k ≤ 1/1000 := by
  let w := windowSeq k
  let t := min (cutoff k) (min (cutoff w.stage) w.a)
  have h1 : t ≤ cutoff k := min_le_left _ _
  have h2 : t ≤ cutoff w.stage := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : t ≤ w.a := (min_le_right _ _).trans (min_le_right _ _)
  have h0 : 0 ≤ t := le_min (cutoff_pos _).le (le_min (cutoff_pos _).le w.a_pos.le)
  change t/1000 ≤ cutoff k ∧ t/1000 ≤ cutoff w.stage ∧ t/1000 ≤ w.a ∧ t/1000 ≤ 1/1000
  refine ⟨by linarith,by linarith,by linarith,by linarith [cutoff_le_half k]⟩

def windowWeight (k : ℕ) (q : ℝ) := amplitude k * (((windowSeq k).arch q)^3)^2

theorem windowWeight_le (k : ℕ) (q : ℝ) : windowWeight k q ≤ amplitude k :=
  mul_le_of_le_one_right (amplitude_pos k).le (pow_le_one₀ (pow_nonneg ((windowSeq k).arch_unit q).1 3)
    (pow_le_one₀ ((windowSeq k).arch_unit q).1 ((windowSeq k).arch_unit q).2))

theorem windowWeight_pos (k : ℕ) (q : ℝ) :
    0 < windowWeight k q ↔ ((windowSeq k).a:ℝ) < q ∧ q < (windowSeq k).d := by
  rw [← Window.arch_pos]
  refine ⟨fun h ↦ lt_of_le_of_ne ((windowSeq k).arch_unit q).1 ?_,fun h ↦ mul_pos (amplitude_pos k) (by positivity)⟩
  rintro he
  simp [windowWeight,← he] at h

def selectors (j : ℕ) (q : ℝ) : GaugeFamily where
  stage k := (windowSeq k).stage
  vector k := axis (j+1) (windowSeq k).s
  error k := (windowSeq k).ε
  weight k := windowWeight k q
  unit k := axis_norm _ ⟨(windowSeq k).s_mem.1,(windowSeq k).s_mem.2.le⟩
  error_nn k := (windowSeq k).err_mem.1.le
  weight_nn k := mul_nonneg (amplitude_pos k).le (sq_nonneg _)
  weight_index k := (windowWeight_le k q).trans (amplitude_bounds k).1
  weight_stage k := (windowWeight_le k q).trans (amplitude_bounds k).2.1

def select (j : ℕ) (q : ℝ) := (selectors j q).value

theorem select_le (j : ℕ) {q : ℝ} (hq : 0 ≤ q) {u : Model} (hu : u ∈ Ball) : select j q u ≤ q := by
  obtain ⟨k,hk⟩ := (selectors j q).attains hu
  change (selectors j q).value u ≤ q
  rw [← hk]
  apply ((selectors j q).term_le_weight k hu).trans
  change windowWeight k q ≤ q
  by_cases h : 0 < windowWeight k q
  · exact ((windowWeight_le ..).trans (amplitude_bounds k).2.2.1).trans (windowWeight_pos k q |>.mp h).1.le
  · exact (le_of_not_gt h).trans hq

theorem axis_same_norm_sub (j : ℕ) (p q : ℝ) :
    ‖axis (j+1) p-axis (j+1) q‖ = ‖direction p-direction q‖ := by
  simp only [axis,← lp.single_sub,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]

theorem axes_orthogonal {i j : ℕ} (h : i ≠ j) (p q : ℝ) : ⟪axis i p,axis j q⟫_ℝ = 0 := by
  cases j with
  | zero => rw [show axis 0 q = lp.single 2 0 (1:ℝ) from rfl,lp.inner_single_right,axis_other _ _ h,inner_zero_left]
  | succ j => rw [show axis (j+1) q = lp.single 2 (j+1) (direction q) from rfl,lp.inner_single_right,axis_other _ _ h,inner_zero_left]

theorem window_dot_close (j : ℕ) (w : Window) {q : ℝ} (hq : q ∈ Icc (w.a:ℝ) w.d)
    {u : Model} (hu : u ∈ Ball) :
    |⟪u,axis (j+1) q⟫_ℝ-⟪u,axis (j+1) w.s⟫_ℝ| ≤ w.ε := by
  rw [← inner_sub_right]
  calc
    _ ≤ ‖u‖*‖axis (j+1) q-axis (j+1) w.s‖ := abs_real_inner_le_norm _ _
    _ ≤ 1*‖axis (j+1) q-axis (j+1) w.s‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ ≤ _ := by rw [one_mul,axis_same_norm_sub]; exact (w.close _ hq).le

theorem select_pos (j : ℕ) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) {u : Model} (hu : u ∈ Ball) :
    0 < select j q u ↔ 1 < ‖u‖^2+(margin (axis (j+1) q) 0 u)^2 := by
  rw [select,GaugeFamily.positive_iff _ hu]
  constructor
  · rintro ⟨k,hw,ht⟩
    let w := windowSeq k
    have hwin := (windowWeight_pos k q).mp hw
    have hd := window_dot_close j w ⟨hwin.1.le,hwin.2.le⟩ hu
    have hm : margin (axis (j+1) w.s) w.ε u ≤ margin (axis (j+1) q) 0 u := by
      apply max_le_max_right
      linarith only [(abs_le.mp hd).2]
    change 0 < max (‖projection w.stage u‖^2+(margin (axis (j+1) w.s) w.ε u)^2-1) 0 at ht
    have h := (lt_max_iff.mp ht).resolve_right (lt_irrefl _)
    nlinarith only [h,pow_le_pow_left₀ (show 0 ≤ margin (axis (j+1) w.s) w.ε u from le_max_right _ _) hm 2,
      pow_le_pow_left₀ (norm_nonneg _) (projection_contraction w.stage u) 2]
  · intro h
    let t := -⟪u,axis (j+1) q⟫_ℝ
    have ht : Tendsto (fun k ↦ max (t-2*cutoff k) 0) atTop (𝓝 (margin (axis (j+1) q) 0 u)) := by
      simpa only [mul_zero,margin,t] using
        ((tendsto_const_nhds (x := t)).sub (cutoff_tendsto.const_mul 2)).max (tendsto_const_nhds (x := (0:ℝ)))
    have hl := ((projection_tendsto u).norm.pow 2).add (ht.pow 2)
    obtain ⟨N,hN⟩ := (hl.eventually_const_lt h).exists
    change 1 < ‖projection N u‖^2+(max (t-2*cutoff N) 0)^2 at hN
    obtain ⟨w,hw,ha,hd,hε⟩ := exists_window hq (cutoff_pos N) N
    obtain ⟨k,hk⟩ := windowSeq_onto w
    refine ⟨k,(windowWeight_pos k q).mpr (hk ▸ ⟨ha,hd⟩),?_⟩
    have hdot := window_dot_close j w ⟨ha.le,hd.le⟩ hu
    have hm : max (t-2*cutoff N) 0 ≤ margin (axis (j+1) w.s) w.ε u := by
      apply max_le_max_right
      dsimp only [t]
      linarith only [(abs_le.mp hdot).1,hε]
    change 0 < max (‖projection (windowSeq k).stage u‖^2+(margin (axis (j+1) (windowSeq k).s) (windowSeq k).ε u)^2-1) 0
    rw [hk,hw]
    apply lt_max_of_lt_left
    nlinarith only [hN,pow_le_pow_left₀ (le_max_right _ 0) hm 2]

end SeparableChebyshev
