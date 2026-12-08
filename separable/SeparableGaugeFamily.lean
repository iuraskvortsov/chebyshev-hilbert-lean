import SeparableSelectorsBase

open Set Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace SeparableChebyshev

structure GaugeFamily where
  stage : ℕ → ℕ
  vector : ℕ → Model
  error : ℕ → ℝ
  weight : ℕ → ℝ
  unit : ∀ k, ‖vector k‖ = 1
  error_nn : ∀ k, 0 ≤ error k
  weight_nn : ∀ k, 0 ≤ weight k
  weight_index : ∀ k, weight k ≤ cutoff k
  weight_stage : ∀ k, weight k ≤ cutoff (stage k)

namespace GaugeFamily
variable (S : GaugeFamily)

def test (k : ℕ) := gauge (S.stage k) (S.vector k) (S.error k)
def term (k : ℕ) (u : Model) := S.weight k * (S.test k u)^2
def value (u : Model) := ⨆ k, S.term k u

theorem test_unit (k : ℕ) {u : Model} (hu : u ∈ Ball) : S.test k u ∈ Icc (0:ℝ) 1 :=
  gauge_unit _ (S.unit k) (S.error_nn k) hu

theorem term_nn (k : ℕ) (u : Model) : 0 ≤ S.term k u := mul_nonneg (S.weight_nn k) (sq_nonneg _)

theorem term_le_weight (k : ℕ) {u : Model} (hu : u ∈ Ball) : S.term k u ≤ S.weight k :=
  mul_le_of_le_one_right (S.weight_nn k) (square_le_one (S.test_unit k hu))

theorem term_le_half (k : ℕ) {u : Model} (hu : u ∈ Ball) : S.term k u ≤ 1/2 :=
  ((S.term_le_weight k hu).trans (S.weight_index k)).trans (cutoff_le_half _)

theorem le_value (k : ℕ) {u : Model} (hu : u ∈ Ball) : S.term k u ≤ S.value u :=
  sup_term (fun i ↦ S.term_le_half i hu) k

theorem value_half {u : Model} (hu : u ∈ Ball) : S.value u ∈ Icc (0:ℝ) (1/2) :=
  ⟨(S.term_nn 0 u).trans (S.le_value 0 hu),ciSup_le fun i ↦ S.term_le_half i hu⟩

theorem attains {u : Model} (hu : u ∈ Ball) : ∃ k, S.term k u = S.value u := by
  rcases (S.value_half hu).1.eq_or_lt with h | h
  · exact ⟨0,le_antisymm (S.le_value 0 hu) (h ▸ S.term_nn 0 u)⟩
  · exact attained_of_cutoff (fun k ↦ (S.term_le_weight k hu).trans (S.weight_index k)) h

theorem positive_iff {u : Model} (hu : u ∈ Ball) :
    0 < S.value u ↔ ∃ k, 0 < S.weight k ∧ 0 < S.test k u := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := S.attains hu
    rw [← hk] at h
    change 0 < S.weight k * (S.test k u)^2 at h
    exact ⟨k,pos_of_mul_pos_left h (sq_nonneg _),
      lt_of_le_of_ne (S.test_unit k hu).1 (by rintro he; rw [← he] at h; simp at h)⟩
  · rintro ⟨k,hw,hv⟩
    exact (mul_pos hw (sq_pos_of_pos hv)).trans_le (S.le_value k hu)

theorem mid : MidConvexOn Ball S.value := by
  intro x hx y hy
  obtain ⟨k,hk⟩ := S.attains (ball_middle hx hy)
  have h := square_middle_le (S.test_unit k (ball_middle hx hy)).1
    (gauge_mid (S.stage k) (S.vector k) (S.error k) x y)
  change (S.test k (middle x y))^2 ≤ ((S.test k x)^2+(S.test k y)^2)/2 at h
  have hh := mul_le_mul_of_nonneg_left h (S.weight_nn k)
  have hx' := S.le_value k hx
  have hy' := S.le_value k hy
  simp only [term] at hk hx' hy'
  unfold gap
  linarith

theorem square_mid : MidConvexOn Ball (fun u ↦ (S.value u)^2) := by
  intro x hx y hy
  have h := S.mid x hx y hy
  unfold gap at h ⊢
  linarith only [square_middle_le (S.value_half (ball_middle hx hy)).1 (by linarith : S.value (middle x y) ≤ (S.value x+S.value y)/2)]

theorem lip {x y : Model} (hx : x ∈ Ball) (hy : y ∈ Ball) : |S.value x-S.value y| ≤ 8*‖x-y‖ := by
  apply sup_abs_sub (fun k ↦ S.term_le_half k hx) (fun k ↦ S.term_le_half k hy)
  intro k
  rw [term,term,← mul_sub,abs_mul,abs_of_nonneg (S.weight_nn k)]
  have h := abs_sq_sub_unit (S.test_unit k hx) (S.test_unit k hy)
  have hb := gauge_lip (S.stage k) (S.unit k) (S.error_nn k) hx hy
  change |S.test k x-S.test k y| ≤ _ at hb
  have hw : S.weight k ≤ 1 := by linarith [(S.weight_index k).trans (cutoff_le_half _)]
  calc _ ≤ 1*|(S.test k x)^2-(S.test k y)^2| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
       _ ≤ _ := by linarith

theorem invariant {x : Model} (hx : x ∈ Ball) {j : ℕ} {q h : ℝ}
    (hy : x+h • axis (j+1) q ∈ Ball) (hp : 0 < S.value x) (hq : q ≤ S.value x)
    (ho : ∀ k, ⟪axis (j+1) q,S.vector k⟫_ℝ = 0) :
    S.value (x+h • axis (j+1) q) = S.value x := by
  apply sup_invariant (fun k ↦ S.term_le_weight k hx) (fun k ↦ S.term_le_weight k hy) S.weight_index hp hq
  intro k hk
  have hz := projection_axis_zero (S.stage k) j (hk.trans (S.weight_stage k))
  simp [term,test,gauge,margin,map_add,map_smul,hz,inner_add_left,real_inner_smul_left,ho k]

theorem at_zero {x y : Model} (hx : x ∈ Ball) (hy : y ∈ Ball) (hz : S.value x = 0) :
    S.value y ≤ 16*‖y-x‖^2 := by
  obtain ⟨k,hk⟩ := S.attains hy
  rw [← hk,term]
  by_cases hw : S.weight k = 0
  · rw [hw,zero_mul]; positivity
  have h0 := S.le_value k hx
  rw [hz,term] at h0
  have hv : S.test k x = 0 := by
    have h := nonpos_of_mul_nonpos_right h0 (lt_of_le_of_ne (S.weight_nn k) (Ne.symm hw))
    exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  have hd := gauge_lip (S.stage k) (S.unit k) (S.error_nn k) hy hx
  change |S.test k y-S.test k x| ≤ 4*‖y-x‖ at hd
  rw [hv,sub_zero,abs_of_nonneg (S.test_unit k hy).1] at hd
  have hs := sq_le_sq' (by linarith [(S.test_unit k hy).1,norm_nonneg (y-x)] : -(4*‖y-x‖) ≤ S.test k y) hd
  have hw' : S.weight k ≤ 1 := by linarith [(S.weight_index k).trans (cutoff_le_half _)]
  nlinarith only [hs,mul_le_mul_of_nonneg_right hw' (sq_nonneg (S.test k y))]

end GaugeFamily

def rootFamily : GaugeFamily where
  stage := id
  vector _ := axis 0 1
  error _ := 0
  weight := cutoff
  unit _ := axis_norm 0 (by norm_num [mem_Ioc])
  error_nn _ := le_rfl
  weight_nn k := (cutoff_pos k).le
  weight_index _ := le_rfl
  weight_stage _ := le_rfl

def root := rootFamily.value

theorem root_pos {u : Model} (hu : u ∈ Ball) :
    0 < root u ↔ 1 < ‖u‖^2+(margin (axis 0 1) 0 u)^2 := by
  rw [root,rootFamily.positive_iff hu]
  constructor
  · rintro ⟨k,_,hk⟩
    change 0 < max (‖projection k u‖^2+margin (axis 0 1) 0 u^2-1) 0 at hk
    have h := (lt_max_iff.mp hk).resolve_right (lt_irrefl _)
    nlinarith only [h,pow_le_pow_left₀ (norm_nonneg _) (projection_contraction k u) 2]
  · intro h
    have hh := ((projection_tendsto u).norm.pow 2).add_const ((margin (axis 0 1) 0 u)^2)
    obtain ⟨k,hk⟩ := (hh.eventually_const_lt h).exists
    refine ⟨k,cutoff_pos k,lt_max_of_lt_left ?_⟩
    change 1 < ‖projection k u‖^2+margin (axis 0 1) 0 u^2 at hk
    change 0 < ‖projection k u‖^2+margin (axis 0 1) 0 u^2-1
    linarith

end SeparableChebyshev
