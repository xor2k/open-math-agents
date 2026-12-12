import OMAStatements.S_mo_465890
import Mathlib

open OMA.S_mo_465890 Finset
noncomputable section
namespace Subdivision
variable {P Q : Type*} [Fintype P] [PartialOrder P] [Fintype Q] [PartialOrder Q]

lemma greatest (p : P → Prop) (h : ∃ x, p x)
    (ht : ∀ x y, p x → p y → x ≤ y ∨ y ≤ x) :
    ∃ x, p x ∧ ∀ y, p y → y ≤ x := by
  classical
  obtain ⟨x, hx, hm⟩ := Finset.exists_maximal
    (s := univ.filter p) (by simpa [Finset.filter_nonempty_iff] using h)
  have hp := (mem_filter.mp hx).2
  exact ⟨x, hp, fun y hy => (ht y x hy hp).elim id (hm (by simp [hy]))⟩

lemma topPoint (v : GeoReal P) :
    ∃ x, 0 < v.val x ∧ ∀ y, 0 < v.val y → y ≤ x := by
  apply greatest _ _ v.property.2.2
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero (v.property.2.1.trans_ne one_ne_zero)
  exact ⟨x, lt_of_le_of_ne (v.property.1 x) (Ne.symm hx)⟩

lemma compactGeo : CompactSpace (GeoReal P) := by
  have hc : IsClosed (GeoReal P) := by
    unfold GeoReal
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_le continuous_const
      (continuous_apply x)) (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
        (isClosed_iInter fun x => isClosed_iInter fun y => ?_))
    by_cases h : x ≤ y ∨ y ≤ x
    · simp [h]
    · simp only [h, imp_false, not_lt, imp_iff_not_or, Set.ofPred_or]
      exact (isClosed_le (continuous_apply x) continuous_const).union
        (isClosed_le (continuous_apply y) continuous_const)
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (0 : P → ℝ)) (b := 1)).of_isClosed_subset hc
  intro v hv
  refine ⟨hv.1, fun x => ?_⟩
  exact (single_le_sum (f := v) (fun i _ => hv.1 i) (mem_univ x)).trans_eq hv.2.1

section Bary
variable [DecidableEq P] [DecidableLE P]

def mix (w : DerivedPoset P → ℝ) (x : P) :=
  ∑ c, if x ∈ c.val then w c / c.val.card else 0

omit [Fintype P] [DecidableEq P] [DecidableLE P] in
lemma sizePos (c : DerivedPoset P) : (0 : ℝ) < c.val.card :=
  Nat.cast_pos.mpr (card_pos.mpr c.property.1)

lemma mass (w : DerivedPoset P → ℝ) : ∑ x, mix w x = ∑ c, w c := by
  unfold mix
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_ite_mem univ c.val (fun _ => w c / c.val.card)]
  simp [mul_div_cancel₀, (sizePos c).ne']

lemma present {w : DerivedPoset P → ℝ} (hn : ∀ c, 0 ≤ w c) (x : P) :
    0 < mix w x ↔ ∃ c, 0 < w c ∧ x ∈ c.val := by
  unfold mix
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    split at hc
    · rename_i hx
      exact ⟨c, lt_of_le_of_ne (hn c) (by intro he; simp [← he] at hc), hx⟩
    · contradiction
  · rintro ⟨c, hc, hx⟩
    exact sum_pos' (fun d _ => by split <;> simp [div_nonneg (hn d) (sizePos d).le])
      ⟨c, mem_univ _, by rw [if_pos hx]; exact div_pos hc (sizePos c)⟩

def bary (v : GeoReal (DerivedPoset P)) : GeoReal P := by
  refine ⟨mix v.val, fun x => sum_nonneg fun c _ => ?_,
    (mass _).trans v.property.2.1, ?_⟩
  · split
    · exact div_nonneg (v.property.1 c) (sizePos c).le
    · exact le_rfl
  · intro x y hx hy
    obtain ⟨c, hc, hxc⟩ := (present v.property.1 x).mp hx
    obtain ⟨d, hd, hyd⟩ := (present v.property.1 y).mp hy
    rcases v.property.2.2 c d hc hd with h | h
    · exact d.property.2 x (h hxc) y hyd
    · exact c.property.2 x hxc y (h hyd)

lemma grow {v w : GeoReal (DerivedPoset P)} (he : bary v = bary w)
    (c : DerivedPoset P) (hc : w.val c < v.val c) :
    ∃ d, v.val d < w.val d ∧ c ≤ d := by
  have cover (x : P) (hx : x ∈ c.val) : ∃ d, v.val d < w.val d ∧ x ∈ d.val := by
    by_contra! h
    have eq : mix w.val x = mix v.val x := congrArg (fun z : GeoReal P => z.val x) he.symm
    apply (ne_of_lt _ ) eq
    unfold mix
    apply sum_lt_sum
    · intro d _
      split
      · rename_i hd
        exact div_le_div_of_nonneg_right (le_of_not_gt (fun e => h d e hd)) (sizePos d).le
      · exact le_rfl
    · exact ⟨c, mem_univ _, by simp only [if_pos hx]; exact div_lt_div_of_pos_right hc (sizePos c)⟩
  obtain ⟨x, hx⟩ := c.property.1
  obtain ⟨d, hd, _⟩ := cover x hx
  obtain ⟨e, he', hm⟩ := greatest (fun i => v.val i < w.val i) ⟨d, hd⟩
    (fun i j hi hj => w.property.2.2 i j ((v.property.1 i).trans_lt hi)
      ((v.property.1 j).trans_lt hj))
  refine ⟨e, he', show c.val ⊆ e.val from ?_⟩
  intro y hy
  obtain ⟨i, hi, hyi⟩ := cover y hy
  exact hm i hi hyi

lemma baryInj : Function.Injective (bary (P := P)) := by
  intro v w he
  by_contra h
  have hn : (univ.filter fun c => v.val c ≠ w.val c).Nonempty := by
    simp only [filter_nonempty_iff, mem_univ, true_and]
    exact Function.ne_iff.mp (fun e => h (Subtype.ext e))
  obtain ⟨c, hc, hm⟩ := exists_maximal hn
  rcases lt_or_gt_of_ne (mem_filter.mp hc).2 with hl | hl
  · obtain ⟨d, hd, hcd⟩ := grow he.symm c hl
    have := le_antisymm hcd (hm (mem_filter.mpr ⟨mem_univ _, hd.ne'⟩) hcd)
    subst d
    exact hl.not_ge hd.le
  · obtain ⟨d, hd, hcd⟩ := grow he c hl
    have := le_antisymm hcd (hm (mem_filter.mpr ⟨mem_univ _, hd.ne⟩) hcd)
    subst d
    exact hl.not_ge hd.le

lemma decompose (s : Finset P) (v : P → ℝ)
    (hs : ∀ x, x ∈ s ↔ 0 < v x) (hn : ∀ x, 0 ≤ v x)
    (ht : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) :
    ∃ w : DerivedPoset P → ℝ, (∀ c, 0 ≤ w c) ∧
      (∀ c d, 0 < w c → 0 < w d → c ≤ d ∨ d ≤ c) ∧ mix w = v := by
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := s.exists_min_image v h
      let c : DerivedPoset P := ⟨s, h, ht⟩
      let u := fun x => v x - if x ∈ s then v a else 0
      have hu (x) : 0 ≤ u x := by
        unfold u
        split
        · exact sub_nonneg.mpr (hmin x ‹_›)
        · simpa using hn x
      let t := s.filter fun x => 0 < u x
      have hts : t ⊂ s := by
        refine ⟨filter_subset _ _, fun e => ?_⟩
        have := (mem_filter.mp (e ha)).2
        simp [u, ha] at this
      have ht' (x) : x ∈ t ↔ 0 < u x := by
        rw [mem_filter]
        refine and_iff_right_of_imp fun hx => ?_
        by_contra e
        exact (not_lt.mpr (le_of_not_gt (mt (hs x).mpr e))) (by simpa [u, e] using hx)
      obtain ⟨w, hw, hwc, hwv⟩ := ih t hts u ht' hu
        (fun x hx y hy => ht x (hts.1 hx) y (hts.1 hy))
      let b := v a * c.val.card
      let z := fun d => w d + if d = c then b else 0
      have hz (d) (hd : 0 < z d) : d = c ∨ 0 < w d := by
        by_cases e : d = c
        · exact Or.inl e
        · exact Or.inr (by simpa [z, e] using hd)
      have sub (d) (hd : 0 < w d) : d ≤ c := by
        change d.val ⊆ s
        intro x hx
        apply hts.1
        rw [ht', ← hwv]
        exact (present hw x).mpr ⟨d, hd, hx⟩
      refine ⟨z, fun d => add_nonneg (hw d) ?_, ?_, ?_⟩
      · split
        · exact mul_nonneg ((hs a).mp ha).le (sizePos c).le
        · exact le_rfl
      · intro d e hd he
        rcases hz d hd with rfl | hd' <;> rcases hz e he with rfl | he'
        · exact Or.inl le_rfl
        · exact Or.inr (sub _ he')
        · exact Or.inl (sub _ hd')
        · exact hwc _ _ hd' he'
      · funext x
        have eq : mix z x = mix w x + (if x ∈ s then v a else 0) := by
          unfold mix z
          simp only [add_div, ite_add_zero, sum_add_distrib]
          congr 1
          rw [sum_eq_single c]
          · simp [b, show c.val = s from rfl, Nat.ne_of_gt (card_pos.mpr h)]
          · intro d _ hd
            simp [hd]
          · simp
        rw [eq, hwv]
        exact sub_add_cancel _ _
    · refine ⟨fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
      funext x
      have hx : v x ≤ 0 := le_of_not_gt (fun e => h ⟨x, (hs x).mpr e⟩)
      simp [mix, le_antisymm hx (hn x)]

lemma barySurj : Function.Surjective (bary (P := P)) := by
  intro v
  obtain ⟨w, hn, ht, he⟩ := decompose (univ.filter fun x => 0 < v.val x) v.val
    (by simp) v.property.1 (fun x hx y hy => v.property.2.2 x y
      (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have hw : ∑ c, w c = 1 := by rw [← mass, he, v.property.2.1]
  exact ⟨⟨w, hn, hw, ht⟩, Subtype.ext he⟩

omit [DecidableEq P] [DecidableLE P] in
lemma baryExists : ∃ π : DerivedPoset P → P, IsBarycentricMap π := by
  have H (c : DerivedPoset P) : ∃ x ∈ c.val, ∀ y ∈ c.val, y ≤ x :=
    greatest (· ∈ c.val) c.property.1 (fun x y hx hy => c.property.2 x hx y hy)
  choose π h using H
  exact ⟨π, h⟩

lemma barySub (π : DerivedPoset P → P) (hp : IsBarycentricMap π) :
    IsSubdivisionMap π := by
  let e := Equiv.ofBijective (bary (P := P)) ⟨baryInj, barySurj⟩
  have hc : Continuous e := by
    change Continuous (bary (P := P))
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    unfold mix
    apply continuous_finsetSum
    intro c _
    by_cases h : x ∈ c.val
    · simp only [if_pos h]
      exact ((continuous_apply c).comp continuous_subtype_val).div_const _
    · simp only [if_neg h]
      exact continuous_const
  let : CompactSpace (GeoReal (DerivedPoset P)) := compactGeo
  refine ⟨fun c d h => (hp d).2 _ (h (hp c).1), hc.homeoOfEquivCompactToT2, ?_⟩
  intro q v
  change _ ↔ ∀ x, 0 < mix v.val x → x ≤ q
  constructor
  · intro h x hx
    obtain ⟨c, hc', hm⟩ := (present v.property.1 x).mp hx
    exact ((hp c).2 x hm).trans (h c hc')
  · intro h c hc'
    exact h _ ((present v.property.1 _).mpr ⟨c, hc', (hp c).1⟩)
end Bary

section Restrict
variable (p : P → Prop) [DecidablePred p]

omit [PartialOrder P] in
lemma total (v : P → ℝ) (hv : ∀ x, ¬p x → v x = 0) :
    ∑ x : Subtype p, v x.val = ∑ x, v x := by
  rw [← sum_subtype (univ.filter p) (by simp) v]
  exact sum_subset (filter_subset _ _) fun x _ hx => hv x (by simpa using hx)

def extendV (v : GeoReal (Subtype p)) : GeoReal P := by
  let w := fun x => if h : p x then v.val ⟨x, h⟩ else 0
  refine ⟨w, fun x => ?_, ?_, ?_⟩
  · unfold w
    split
    · exact v.property.1 _
    · exact le_rfl
  · rw [← total p w (by intro x hx; simp [w, hx])]
    simpa [w, Subtype.property] using v.property.2.1
  · intro x y hx hy
    unfold w at hx hy
    split at hx <;> split at hy <;> try exact False.elim (lt_irrefl _ (by assumption))
    exact v.property.2.2 _ _ hx hy

lemma extVal (v : GeoReal (Subtype p)) (x : Subtype p) :
    (extendV p v).val x.val = v.val x := by
  simp [extendV, x.property]

lemma inExt (v : GeoReal (Subtype p)) :
    ∀ x, 0 < (extendV p v).val x → p x := by
  intro x hx
  by_contra hn
  simp [extendV, hn] at hx

lemma extContinuous : Continuous (extendV p) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  by_cases h : p x
  · simp only [dif_pos h]
    exact (continuous_apply _).comp continuous_subtype_val
  · simp only [dif_neg h]
    exact continuous_const

lemma extInj : Function.Injective (extendV p) := by
  intro v w h
  apply Subtype.ext
  funext x
  rw [← extVal p v x, ← extVal p w x, h]

def cut (v : GeoReal P) (h : ∀ x, 0 < v.val x → p x) : GeoReal (Subtype p) := by
  refine ⟨fun x => v.val x.val, fun x => v.property.1 _, ?_,
    fun x y => v.property.2.2 x.val y.val⟩
  rw [total p v.val, v.property.2.1]
  exact fun x hx => le_antisymm (le_of_not_gt (mt (h x) hx)) (v.property.1 _)

lemma extCut (v : GeoReal P) (h : ∀ x, 0 < v.val x → p x) :
    extendV p (cut p v h) = v := by
  apply Subtype.ext
  funext x
  by_cases hx : p x
  · simp [extendV, cut, hx]
  · simp [extendV, hx, le_antisymm (le_of_not_gt (mt (h x) hx)) (v.property.1 _)]

lemma extTest (v : GeoReal (Subtype p)) (r : P → Prop) :
    (∀ x, 0 < (extendV p v).val x → r x) ↔ ∀ x : Subtype p, 0 < v.val x → r x.val := by
  constructor
  · intro h x hx
    exact h _ (by rw [extVal]; exact hx)
  · intro h x hx
    have hp := inExt p v x hx
    exact h ⟨x, hp⟩ (by rw [← extVal]; exact hx)
end Restrict

lemma restrictSub (f : P → Q) (U : Set Q) [DecidablePred (· ∈ U)]
    (hm : Monotone f) (h : GeoReal P ≃ₜ GeoReal Q)
    (hh : IsSubdivisionHomeo f h) (hr : RespectsSubcomplex f U h) :
    IsSubdivisionMap (PullbackMap f U) := by
  let p := fun x => f x ∈ U
  let q := fun y => y ∈ U
  let g : GeoReal (Subtype p) → GeoReal (Subtype q) :=
    fun v => cut q (h (extendV p v)) ((hr _).mp (inExt p v))
  have hg (v) : extendV q (g v) = h (extendV p v) := extCut _ _ _
  have hi : Function.Injective g := by
    intro v w he
    apply extInj p
    apply h.injective
    rw [← hg, ← hg, he]
  have hs : Function.Surjective g := by
    intro w
    have hw : ∀ x, 0 < (h.symm (extendV q w)).val x → p x := by
      apply (hr _).mpr
      rw [h.apply_symm_apply]
      exact inExt q w
    refine ⟨cut p _ hw, extInj q ?_⟩
    rw [hg, extCut, h.apply_symm_apply]
  let e := Equiv.ofBijective g ⟨hi, hs⟩
  have hc : Continuous e := by
    change Continuous g
    apply Continuous.subtype_mk
    apply continuous_pi
    intro y
    exact (continuous_apply y.val).comp (continuous_subtype_val.comp
      (h.continuous.comp (extContinuous p)))
  let : CompactSpace (GeoReal (Subtype p)) := compactGeo
  refine ⟨fun _ _ hle => hm hle, hc.homeoOfEquivCompactToT2, ?_⟩
  intro y v
  have H := hh y.val (extendV p v)
  rw [← hg, extTest, extTest] at H
  exact H

lemma idealRespects {f : P → Q} {U : Set Q} {h : GeoReal P ≃ₜ GeoReal Q}
    (hm : Monotone f) (hh : IsSubdivisionHomeo f h) (hi : IsOrderIdeal U) :
    RespectsSubcomplex f U h := by
  intro v
  obtain ⟨x, hx, hmax⟩ := topPoint v
  obtain ⟨y, hy, hmax'⟩ := topPoint (h v)
  constructor
  · intro H z hz
    exact hi ((hh (f x) v).mp (fun i hi => hm (hmax i hi)) z hz) (H x hx)
  · intro H z hz
    exact hi ((hh y v).mpr hmax' z hz) (H y hy)

def transport (e : P ≃o Q) (v : GeoReal P) : GeoReal Q :=
  ⟨fun y => v.val (e.symm y), fun _ => v.property.1 _,
    (Equiv.sum_comp e.symm.toEquiv v.val).trans v.property.2.1,
    fun x y hx hy => by
      simpa using v.property.2.2 (e.symm x) (e.symm y) hx hy⟩

lemma transportCont (e : P ≃o Q) : Continuous (transport e) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro y
  exact (continuous_apply (e.symm y)).comp continuous_subtype_val

lemma isoSub (e : P ≃o Q) : IsSubdivisionMap e := by
  let h : GeoReal P ≃ₜ GeoReal Q :=
    { toFun := transport e
      invFun := transport e.symm
      left_inv := by intro v; ext; simp [transport]
      right_inv := by intro v; ext; simp [transport]
      continuous_toFun := transportCont _
      continuous_invFun := transportCont _ }
  refine ⟨e.monotone, h, ?_⟩
  intro q v
  change _ ↔ ∀ y, 0 < v.val (e.symm y) → y ≤ q
  exact ⟨fun H y hy => by simpa using H (e.symm y) hy,
    fun H x hx => H (e x) (by simpa)⟩

def vertex [DecidableEq P] (x : P) : GeoReal P := by
  refine ⟨fun y => if y = x then 1 else 0, by intro y; dsimp only; split <;> norm_num,
    by simp, ?_⟩
  intro y z hy hz
  dsimp only at hy hz
  split at hy <;> split at hz <;> simp_all

lemma subSingleton {f : P → Q} (hf : IsSubdivisionMap f) (ht : Subsingleton Q) :
    Subsingleton P := by
  classical
  obtain ⟨_, h, _⟩ := hf
  have uniq (v : GeoReal Q) (x : Q) : v.val x = 1 := by
    rw [← v.property.2.1, sum_eq_single x]
    · intro y _ hne
      exact False.elim (hne (ht.elim y x))
    · simp
  constructor
  intro x y
  have he : vertex x = vertex y :=
    h.injective (Subtype.ext (funext fun z => (uniq _ z).trans (uniq _ z).symm))
  by_contra hn
  have := congrArg (fun v : GeoReal P => v.val x) he
  simp [vertex, hn] at this

abbrev Faces := {s : Finset (Fin 2) // s.Nonempty}
def apex : Faces := ⟨univ, univ_nonempty⟩
def base : Faces := ⟨{0}, singleton_nonempty _⟩
abbrev tips : Set Faces := {q | q.val = univ}

lemma bad (π : DerivedPoset Faces → Faces) (hp : IsBarycentricMap π) :
    ¬ IsOrderIdeal tips ∧ ¬ IsSubdivisionMap (PullbackMap π tips) := by
  have le : base ≤ apex := subset_univ _
  have ne : base ≠ apex := by decide
  constructor
  · intro hi
    exact ne (Subtype.ext (hi le (show apex ∈ tips from rfl)))
  · intro h
    let c : DerivedPoset Faces := ⟨{apex}, by decide⟩
    let d : DerivedPoset Faces := ⟨{base, apex}, by decide⟩
    have H (s : DerivedPoset Faces) (hs : apex ∈ s.val) : π s ∈ tips :=
      le_antisymm (subset_univ _) ((hp s).2 apex hs)
    have ht : Subsingleton (Subtype (· ∈ tips)) :=
      ⟨fun x y => Subtype.ext (Subtype.ext
        ((show x.val.val = univ from x.property).trans
          (show y.val.val = univ from y.property).symm))⟩
    have he := (subSingleton h ht).elim ⟨c, H c (by simp [c])⟩ ⟨d, H d (by simp [d])⟩
    have he' : c = d := congrArg Subtype.val he
    have hb : base ∈ c.val := he'.symm ▸ (show base ∈ d.val by simp [d])
    exact ne (mem_singleton.mp hb)
end Subdivision

open Subdivision

theorem OMA.solution : type_of% @OMA.S_mo_465890.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _ _ _ _
    exact ⟨baryExists, barySub⟩
  · intro P Q _ _ _ _ _ _ f U _ hf hi
    obtain ⟨hm, h, hh⟩ := hf
    exact restrictSub f U hm h hh (idealRespects hm hh hi)
  · intro P Q _ _ _ _ _ _ f U _ hm
    refine ⟨restrictSub f U hm, ?_⟩
    rintro ⟨e, he⟩
    rw [← funext he]
    exact isoSub e
  · obtain ⟨π, hp⟩ := baryExists (P := Faces)
    exact ⟨π, hp, barySub π hp, bad π hp⟩
