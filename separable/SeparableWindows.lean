import SeparableSelectorsBase

open Set Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace SeparableChebyshev

structure Window where
  a : ℚ
  d : ℚ
  s : ℚ
  ε : ℚ
  stage : ℕ
  a_pos : (0:ℝ) < a
  ad : (a:ℝ) < d
  d_lt : (d:ℝ) < 1
  s_mem : (s:ℝ) ∈ Ioo 0 1
  err_mem : (ε:ℝ) ∈ Ioo 0 1
  close : ∀ t ∈ Icc (a:ℝ) d, ‖direction t-direction s‖ < ε

instance : Countable Window := by
  apply Function.Injective.countable (f := fun w : Window ↦ (w.a,w.d,w.s,w.ε,w.stage))
  rintro ⟨a,d,s,ε,n,_,_,_,_,_,_⟩ ⟨a',d',s',ε',n',_,_,_,_,_,_⟩ h
  change (a,d,s,ε,n) = (a',d',s',ε',n') at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem exists_window {q η : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hη : 0 < η) (N : ℕ) :
    ∃ w : Window, w.stage = N ∧ (w.a:ℝ) < q ∧ q < w.d ∧ (w.ε:ℝ) < η := by
  obtain ⟨ε,hε,hε'⟩ := exists_rat_btwn (lt_min hη zero_lt_one)
  have he1 := hε'.trans_le (min_le_right _ _)
  have heη := hε'.trans_le (min_le_left _ _)
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousWithinAt_iff.mp
    (direction_continuous q ⟨hq.1,hq.2.le⟩) ((ε:ℝ)/2) (by linarith)
  obtain ⟨a,ha,haq⟩ := exists_rat_btwn (max_lt hq.1 (show q-δ < q by linarith))
  obtain ⟨d,hqd,hd⟩ := exists_rat_btwn (lt_min hq.2 (show q < q+δ by linarith))
  obtain ⟨s,has,hsd⟩ := exists_rat_btwn (haq.trans hqd)
  have ha0 := (le_max_left _ _).trans_lt ha
  have hd1 := hd.trans_le (min_le_left _ _)
  have hnear (t : ℝ) (ht : t ∈ Icc (a:ℝ) d) : dist (direction t) (direction q) < (ε:ℝ)/2 := by
    apply hclose ⟨ha0.trans_le ht.1,ht.2.trans hd1.le⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,(le_max_right _ _).trans_lt ha,hd.trans_le (min_le_right _ _)]
  refine ⟨⟨a,d,s,ε,N,ha0,haq.trans hqd,hd1,⟨ha0.trans has,hsd.trans hd1⟩,⟨hε,he1⟩,?_⟩,
    rfl,haq,hqd,heη⟩
  intro t ht
  rw [← dist_eq_norm]
  calc
    _ ≤ dist (direction t) (direction q)+dist (direction s) (direction q) :=
      dist_triangle_right _ _ _
    _ < _ := by linarith [hnear t ht,hnear s ⟨has.le,hsd.le⟩]

instance : Nonempty Window := by
  obtain ⟨w,_⟩ := exists_window (q := 1/2) (by norm_num [mem_Ioo]) (by norm_num : (0:ℝ)<1) 0
  exact ⟨w⟩

def windowSeq : ℕ → Window := Classical.choose (exists_surjective_nat Window)
theorem windowSeq_onto : Function.Surjective windowSeq := Classical.choose_spec (exists_surjective_nat Window)

namespace Window
variable (w : Window)

/-- Before normalization the cubic bump is the cube of this truncated parabola. -/
def arch (q : ℝ) := max ((q-w.a)*(w.d-q)) 0

theorem arch_pos {q : ℝ} : 0 < w.arch q ↔ (w.a:ℝ) < q ∧ q < w.d := by
  simp only [arch,lt_max_iff,lt_self_iff_false,or_false,mul_pos_iff]
  constructor
  · rintro (⟨h,k⟩ | ⟨h,k⟩)
    · exact ⟨by linarith,by linarith⟩
    · linarith [w.ad]
  · rintro ⟨h,k⟩
    exact Or.inl ⟨by linarith,by linarith⟩

theorem arch_unit (q : ℝ) : w.arch q ∈ Icc (0:ℝ) 1 := by
  refine ⟨le_max_right _ _,max_le ?_ zero_le_one⟩
  have h : (w.d:ℝ)-w.a ∈ Icc (0:ℝ) 1 := ⟨by linarith [w.ad],by linarith [w.a_pos,w.d_lt]⟩
  nlinarith only [square_le_one h,sq_nonneg (2*q-w.d-w.a)]

theorem arch_mid (p q : ℝ) : w.arch ((p+q)/2) ≤ (w.arch p+w.arch q)/2+(p-q)^2/4 := by
  unfold arch
  apply max_le
  · nlinarith only [le_max_left ((p-w.a)*(w.d-p)) 0,le_max_left ((q-w.a)*(w.d-q)) 0]
  · linarith only [le_max_right ((p-w.a)*(w.d-p)) 0,le_max_right ((q-w.a)*(w.d-q)) 0,sq_nonneg (p-q)]

theorem arch_lip {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    |w.arch p-w.arch q| ≤ 2*|p-q| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [show (p-w.a)*(w.d-p)-(q-w.a)*(w.d-q)=(w.d+w.a-(p+q))*(p-q) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith [w.a_pos,w.ad,w.d_lt,hp.1,hp.2,hq.1,hq.2]

end Window

theorem unit_pow_lip {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |a^n-b^n| ≤ (n:ℝ)*|a-b| := by
  have h := abs_pow_sub_pow_le a b n
  rw [abs_of_nonneg ha.1,abs_of_nonneg hb.1] at h
  calc _ ≤ _ := h
       _ ≤ |a-b| * n := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (ha.1.trans (le_max_left _ _)) (max_le ha.2 hb.2))
       _ = _ := mul_comm _ _

structure Profile (g : ℝ → ℝ) : Prop where
  unit : ∀ p ∈ Icc (0:ℝ) 1, g p ∈ Icc (0:ℝ) 1
  lip : ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, |g p-g q| ≤ 12*|p-q|
  mid : ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, g ((p+q)/2) ≤ (g p+g q)/2+12*(p-q)^2

theorem arch_profile (w : Window) (n : ℕ) (hn : n ≤ 6) : Profile (fun t ↦ w.arch t ^ n) where
  unit p _ := ⟨pow_nonneg (w.arch_unit p).1 _,pow_le_one₀ (w.arch_unit p).1 (w.arch_unit p).2⟩
  lip p hp q hq := by
    have h := unit_pow_lip (w.arch_unit p) (w.arch_unit q) n
    have h6 : (n:ℝ) ≤ 6 := by exact_mod_cast hn
    nlinarith only [h,mul_le_mul h6 (w.arch_lip hp hq) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 6)]
  mid p hp q hq := by
    let a := w.arch ((p+q)/2)
    let m := (w.arch p+w.arch q)/2
    have hm : m ∈ Icc (0:ℝ) 1 := (meanParam ⟨_,w.arch_unit p⟩ ⟨_,w.arch_unit q⟩).property
    have hp2 := (convexOn_pow (𝕜 := ℝ) n).2 (x := w.arch p) (y := w.arch q)
      (w.arch_unit p).1 (w.arch_unit q).1 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at hp2
    have hc : m^n ≤ (w.arch p^n+w.arch q^n)/2 := by
      rw [show m=(1/2:ℝ)*w.arch p+(1/2:ℝ)*w.arch q by dsimp [m]; ring]
      linarith only [hp2]
    change a^n ≤ _
    by_cases ham : a ≤ m
    · linarith only [pow_le_pow_left₀ (w.arch_unit _).1 ham n,hc,sq_nonneg (p-q)]
    · have h := unit_pow_lip (w.arch_unit ((p+q)/2)) hm n
      change |a^n-m^n| ≤ (n:ℝ)*|a-m| at h
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ham))] at h
      have hd : a-m ≤ (p-q)^2/4 := by dsimp [a,m]; linarith only [w.arch_mid p q]
      have h6 : (n:ℝ) ≤ 6 := by exact_mod_cast hn
      nlinarith only [hc,(le_abs_self _).trans h,
        mul_le_mul h6 hd (sub_nonneg.mpr (le_of_not_ge ham)) (by norm_num : (0:ℝ) ≤ 6),sq_nonneg (p-q)]

end SeparableChebyshev
