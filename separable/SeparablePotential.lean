import SeparableDirections
import SeparableSelectionBounds

open Set
open scoped InnerProductSpace
noncomputable section
namespace SeparableChebyshev

def mass (i : ℕ) (u : Model) := ‖u i‖^2
def loss (j : ℕ) (q : ℝ) (u : Model) := energy q (u (j+1))
abbrev C := majorant r loss mass
def F := potential C

theorem mass_unit (i : ℕ) {u : Model} (hu : u ∈ Ball) : mass i u ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,square_le_one ⟨norm_nonneg _,(coordinate_norm_le i u).trans hu⟩⟩

theorem loss_bound (j : ℕ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) {u : Model} (hu : u ∈ Ball) :
    loss j q u ∈ Icc (0:ℝ) 3 := by
  refine ⟨energy_nonneg _ _,?_⟩
  have h := energy_le hq (u (j+1))
  have h' := (mass_unit (j+1) hu).2
  change ‖(u (j+1) : Block)‖^2 ≤ 1 at h'
  exact h.trans (by linarith)

theorem C_bound {u : Model} (hu : u ∈ Ball) (i : ℕ) : C i u ∈ Icc (0:ℝ) (100*2500^i) :=
  majorant_bounds (fun n _ hn ↦ r_unit n hn) (fun n _ hu ↦ loss_bound n (r_unit _ hu) hu)
    (fun n _ hu ↦ mass_unit n hu) hu i

theorem C_summable {u : Model} (hu : u ∈ Ball) : Summable (fun i ↦ coefficient i * C i u) :=
  summable_potential_of_bounds (C_bound hu)

theorem C_controls (i : ℕ) : Controls Ball (C i) (r i) :=
  majorant_controls (fun _ hx _ hy ↦ ball_middle hx hy) (fun n _ hu ↦ r_unit n hu)
    rootFamily.mid rootFamily.square_mid select_row select_square_row
    (fun j ↦ energy_jointBound.pullback (coordinate (j+1)).toLinearMap
      (fun u hu ↦ (coordinate_norm_le _ u).trans hu))
    (fun j ↦ normCost_jointBound.pullback (coordinate j).toLinearMap
      (fun u hu ↦ (coordinate_norm_le _ u).trans hu)) i

theorem F_mid : MidConvexOn Ball F :=
  potential_midConvex (fun _ hx _ hy ↦ ball_middle hx hy) (fun _ hu ↦ C_summable hu)
    (fun i ↦ (C_controls i).nonnegative)

theorem F_nonneg {u : Model} (hu : u ∈ Ball) : 0 ≤ F u :=
  potential_nonneg (fun i ↦ (C_bound hu i).1)

theorem C_zero (u : Model) : C 0 u = 12*(r 0 u+(r 0 u)^2)+(r 0 u)^2*mass 0 u := rfl
theorem C_succ (i : ℕ) (u : Model) :
    C (i+1) u = 12*(200*C i u+r (i+1) u+(r (i+1) u)^2+loss i (r i u) u)+(r (i+1) u)^2*mass (i+1) u := rfl

theorem pair_continuous {f : ℝ → Model → ℝ}
    (hp : ∀ x ∈ Ball, ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, |f p x-f q x| ≤ 32*|p-q|)
    (hu : ∀ p ∈ Icc (0:ℝ) 1, ∀ x ∈ Ball, ∀ y ∈ Ball, |f p x-f p y| ≤ 32*‖x-y‖) :
    ContinuousOn (fun t : ℝ × Model ↦ f t.1 t.2) (Icc (0:ℝ) 1 ×ˢ Ball) := by
  apply (LipschitzOnWith.of_dist_le_mul (K := 64) ?_).continuousOn
  rintro ⟨p,x⟩ ⟨hp',hx⟩ ⟨q,y⟩ ⟨hq,hy⟩
  rw [Prod.dist_eq]
  change dist (f p x) (f q y) ≤ (64:ℝ)*max (dist p q) (dist x y)
  apply (dist_triangle (f p x) (f q x) (f q y)).trans
  simp only [Real.dist_eq,dist_eq_norm x y]
  linarith only [hp x hx p hp' q hq,hu q hq x hx y hy,
    le_max_left |p-q| ‖x-y‖,le_max_right |p-q| ‖x-y‖]

theorem select_continuous (j : ℕ) :
    ContinuousOn (fun t : ℝ × Model ↦ select j t.1 t.2) (Icc (0:ℝ) 1 ×ˢ Ball) := by
  apply pair_continuous
  · intro x hx p hp q hq
    have h := (select_row j).lip x hx p hp q hq
    have hs := abs_sq_sub_unit hp hq
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp hs).1,(abs_le.mp hs).2,abs_nonneg (p-q)]
  · intro p _ x hx y hy
    linarith only [(show |select j p x-select j p y| ≤ 8*‖x-y‖ from (selectors j p).lip hx hy),norm_nonneg (x-y)]

theorem loss_continuous (j : ℕ) :
    ContinuousOn (fun t : ℝ × Model ↦ loss j t.1 t.2) (Icc (0:ℝ) 1 ×ˢ Ball) := by
  apply pair_continuous
  · intro x hx p hp q hq
    have h := energy_lip_parameter hp hq (z := x (j+1)) ((coordinate_norm_le _ x).trans hx)
    change |energy p (x (j+1))-energy q (x (j+1))| ≤ _
    linarith only [h,abs_nonneg (p-q)]
  · intro p hp x hx y hy
    have h := energy_lip_block hp (x := x (j+1)) (y := y (j+1)) ((coordinate_norm_le _ x).trans hx) ((coordinate_norm_le _ y).trans hy)
    have hc := coordinate_norm_le (j+1) (x-y)
    change ‖(x (j+1) : Block)-y (j+1)‖ ≤ ‖x-y‖ at hc
    change |energy p (x (j+1))-energy p (y (j+1))| ≤ _
    linarith only [h,hc,norm_nonneg (x-y)]

theorem substitute_continuous {f : ℝ → Model → ℝ} {s : Model → ℝ}
    (hf : ContinuousOn (fun t : ℝ × Model ↦ f t.1 t.2) (Icc (0:ℝ) 1 ×ˢ Ball))
    (hs : ContinuousOn s Ball) (hm : ∀ x ∈ Ball, s x ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun u : Model ↦ f (s u) u) Ball := by
  let P := fun u : Model ↦ (s u,u)
  have hP : ContinuousOn P Ball := hs.prodMk (show ContinuousOn (fun u : Model ↦ u) Ball from continuousOn_id)
  have hmaps : MapsTo P Ball (Icc (0:ℝ) 1 ×ˢ Ball) := fun u hu ↦ ⟨hm u hu,hu⟩
  exact hf.comp hP hmaps

theorem r_continuous (i : ℕ) : ContinuousOn (r i) Ball := by
  induction i with
  | zero =>
    apply (LipschitzOnWith.of_dist_le_mul (K := 8) ?_).continuousOn
    intro x hx y hy
    simpa only [Real.dist_eq,dist_eq_norm] using rootFamily.lip hx hy
  | succ j ih =>
    change ContinuousOn (fun u : Model ↦ select j (r j u) u) Ball
    exact substitute_continuous (f := select j) (s := r j) (select_continuous j) ih (fun _ hu ↦ r_unit j hu)

theorem C_continuous (i : ℕ) : ContinuousOn (C i) Ball := by
  have hm (j : ℕ) : ContinuousOn (mass j) Ball := ((coordinate j).continuous.norm.pow 2).continuousOn
  induction i with
  | zero =>
    change ContinuousOn (fun u : Model ↦ 12*(r 0 u+(r 0 u)^2)+(r 0 u)^2*mass 0 u) Ball
    exact (continuousOn_const.mul ((r_continuous 0).add ((r_continuous 0).pow 2))).add
      (((r_continuous 0).pow 2).mul (hm 0))
  | succ j ih =>
    change ContinuousOn (fun u : Model ↦ 12*(200*C j u+r (j+1) u+(r (j+1) u)^2+loss j (r j u) u)+(r (j+1) u)^2*mass (j+1) u) Ball
    have hl : ContinuousOn (fun u : Model ↦ loss j (r j u) u) Ball :=
      substitute_continuous (f := loss j) (s := r j) (loss_continuous j) (r_continuous j) (fun _ hu ↦ r_unit j hu)
    have h := r_continuous (j+1)
    exact (continuousOn_const.mul ((((continuousOn_const.mul ih).add h).add (h.pow 2)).add hl)).add
      ((h.pow 2).mul (hm _))

theorem F_continuous : ContinuousOn F Ball :=
  potential_continuous (fun _ hu ↦ C_bound hu) C_continuous

end SeparableChebyshev
