import Specification

open scoped InnerProductSpace
noncomputable section
namespace ChebyshevCandidate.Breakers
open ChebyshevCandidate

private theorem sq_zero : sqV (0:Ambient) = 0 := by
  apply Subtype.ext; funext i
  change ((0:ℝ)^2) = 0
  norm_num

private theorem wt_zero : weight (0:Ambient) = 0 := by
  apply Subtype.ext; funext i
  change (max (-(0:ℝ)) 0)^2 = 0
  norm_num

private theorem energy_axis (c : Index → Ambient) (i : Index) :
    energy c (axis i 1) = ‖c i‖^2 := by
  classical
  have hneg : negV (axis i 1) = 0 := by
    apply Subtype.ext; funext j
    change max (-(axis i 1 j)) 0 = (0:ℝ)
    by_cases h : j=i
    · subst j; simp
    · rw [axis_other h]; norm_num
  unfold energy weight
  rw [hneg,sq_zero]
  simp only [norm_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_add]
  unfold charge
  rw [tsum_eq_single i]
  · simp [term]
  · intro j hj
    simp [term,axis_other hj]

private theorem radial_lower (c : Index → Ambient) {z : Ambient}
    (hz : z ∈ HalfspaceUnion (energy c)) : 1 ≤ ‖z‖ := by
  obtain ⟨n,hn,h⟩ := hz
  have hi := real_inner_le_norm z n
  rw [hn,mul_one] at hi
  linarith [energy_nonneg c n]

private theorem nearest_axis (c : Index → Ambient) {i : Index} (hi : c i=0) :
    IsNearest (HalfspaceUnion (energy c)) 0 (axis i 1) := by
  constructor
  · refine ⟨axis i 1,by simp,?_⟩
    rw [energy_axis,hi,real_inner_self_eq_norm_sq,axis_norm]
    norm_num
  · intro z hz
    simpa using radial_lower c hz

private def root : Index := label (weight (0:Ambient))
private theorem anchor_root : anchor root = 0 := (anchor_at (0:Ambient) (by simp)).trans wt_zero
private def other : Index := (root.1,root.2+1)
private theorem other_ne : other ≠ root := by
  intro h
  have he : root.2+1 = root.2 := congrArg Prod.snd h
  linarith

def duplicate (i : Index) : Ambient := if i=other then 0 else anchor i

/-- Two distinct members are nearest to the same original center after adding a zero anchor. -/
theorem duplication_loses_uniqueness :
    ¬ ∃! y : Ambient, IsNearest (HalfspaceUnion (energy duplicate)) 0 y := by
  rintro ⟨y,_,uniq⟩
  have h0 : duplicate root=0 := by simp [duplicate,Ne.symm other_ne,anchor_root]
  have h1 : duplicate other=0 := by simp [duplicate]
  have he := (uniq _ (nearest_axis duplicate h0)).trans (uniq _ (nearest_axis duplicate h1)).symm
  have hc := congrArg (fun u : Ambient ↦ u root) he
  simp [axis_other (Ne.symm other_ne)] at hc

def removed (i : Index) : Ambient := if i=root then -axis i 1 else anchor i

private theorem removed_norm (i : Index) : ‖removed i‖ ≤ 1 := by
  by_cases h : i=root
  · simp [removed,h]
  · simpa [removed,h] using anchor_norm i

private theorem removed_ne (i : Index) : removed i ≠ 0 := by
  by_cases h : i=root
  · subst i
    intro he
    have hh := congrArg (fun u : Ambient ↦ u root) he
    change removed root root = 0 at hh
    simp [removed] at hh
  · intro he
    apply h
    apply anchor_unique (0:Ambient)
    simpa [removed,h,wt_zero] using he.symm

private theorem removed_price_pos {u : Ambient} (hu : ‖u‖=1) : 0 < energy removed u := by
  by_contra! h
  have hcharge := charge_nonneg removed (posV u) (weight u)
  have hn : negV u = 0 := norm_eq_zero.mp (by
    unfold energy at h
    nlinarith [sq_nonneg ‖negV u‖,norm_nonneg (negV u)])
  have hw : weight u=0 := (congrArg sqV hn).trans sq_zero
  have hc : charge removed (posV u) (weight u) ≤ 0 := by
    unfold energy at h
    linarith [sq_nonneg ‖negV u‖]
  have hz : u=0 := by
    apply Subtype.ext; funext i
    change u i = (0:ℝ)
    have ht : term removed (posV u) (weight u) i ≤ charge removed (posV u) (weight u) :=
      (sum_term _ removed_norm _ _).le_tsum i (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have ht0 := ht.trans hc
    simp only [term,hw,zero_sub,norm_neg] at ht0
    have hp0 : (posV u i)^2 ≤ 0 := nonpos_of_mul_nonpos_left ht0 (sq_pos_of_pos (norm_pos_iff.mpr (removed_ne i)))
    have hni : negV u i=0 := congrArg (fun a : Ambient ↦ a i) hn
    have hs : u i=posV u i-negV u i := scalar_split _
    nlinarith
  simp [hz] at hu

private theorem removed_radius {z : Ambient} (hz : z ∈ HalfspaceUnion (energy removed)) : 1 < ‖z‖ := by
  obtain ⟨n,hn,h⟩ := hz
  have hi := real_inner_le_norm z n
  rw [hn,mul_one] at hi
  linarith [removed_price_pos hn]

private theorem short_member {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
    ∃ z ∈ HalfspaceUnion (energy removed), ‖z‖=1+t^4 := by
  classical
  let u : Ambient := axis root (-t)
  let k := label (weight u)
  have hwt : weight u = axis root (t^2) := by
    apply Subtype.ext; funext j
    change (max (-(axis root (-t) j)) 0)^2 = axis root (t^2) j
    by_cases h : j=root
    · subst j; simp [max_eq_left ht.le]
    · rw [axis_other h,axis_other h]; norm_num
  have hk : k ≠ root := by
    intro h
    have eqw := label_injective h
    change weight u = weight (0:Ambient) at eqw
    rw [hwt,wt_zero] at eqw
    have eqc := congrArg (fun a : Ambient ↦ a root) eqw
    change axis root (t^2) root = 0 at eqc
    rw [axis_same] at eqc
    nlinarith [sq_pos_of_pos ht]
  have hu : ‖u‖≤1 := by simpa [u,abs_of_pos ht] using ht1
  have hc : removed k=axis root (t^2) := by
    rw [removed,if_neg hk]
    exact (anchor_at u hu).trans hwt
  have hf : energy removed (axis k 1)=t^4 := by
    rw [energy_axis,hc,axis_norm,abs_of_nonneg (sq_nonneg t)]; ring
  let z : Ambient := (1+t^4) • axis k 1
  refine ⟨z,⟨axis k 1,by simp,?_⟩,?_⟩
  · change 1+energy removed (axis k 1) ≤ ⟪(1+t^4) • axis k 1,axis k 1⟫_ℝ
    rw [hf,real_inner_smul_left,real_inner_self_eq_norm_sq,axis_norm]
    norm_num
  · simp [z,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 1+t^4 by positivity)]

/-- Deleting the unique zero anchor keeps radii arbitrarily close to one but loses attainment. -/
theorem removal_loses_existence :
    ¬ ∃ y : Ambient, IsNearest (HalfspaceUnion (energy removed)) 0 y := by
  rintro ⟨y,hy,hm⟩
  have h := removed_radius hy
  let t := min (1/2:ℝ) ((‖y‖-1)/2)
  have ht : 0<t := lt_min (by norm_num) (by linarith)
  have ht1 : t≤1 := le_trans (min_le_left _ _) (by norm_num)
  have hty : t≤(‖y‖-1)/2 := min_le_right _ _
  have hpow : t^4 ≤ t := by
    calc t^4 ≤ t^1 := pow_le_pow_of_le_one ht.le ht1 (by decide : 1≤4)
         _ = t := pow_one t
  obtain ⟨z,hz,hzn⟩ := short_member ht ht1
  have cmp := hm z hz
  simp only [sub_zero,ge_iff_le] at cmp
  linarith

#print axioms duplication_loses_uniqueness
#print axioms removal_loses_existence
end ChebyshevCandidate.Breakers
