import OMAStatements.S_mo_196244
import Mathlib

namespace OMA.P_mo_196244

open CategoryTheory Opposite TopologicalSpace

universe u

/-- Four points: a lies in every nonempty open set, c and d see a, and x sees everything. -/
inductive Pt : Type u
  | a | c | d | x
  deriving DecidableEq

open Pt

instance topPt : TopologicalSpace Pt.{u} where
  IsOpen S := (x ∈ S → S = Set.univ) ∧ (c ∈ S → a ∈ S) ∧ (d ∈ S → a ∈ S)
  isOpen_univ := by simp
  isOpen_inter S T hS hT := by
    refine ⟨fun h => ?_, fun h => ⟨hS.2.1 h.1, hT.2.1 h.2⟩, fun h => ⟨hS.2.2 h.1, hT.2.2 h.2⟩⟩
    rw [hS.1 h.1, hT.1 h.2, Set.univ_inter]
  isOpen_sUnion F hF := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨S, hSF, hxS⟩ := Set.mem_sUnion.1 h
      exact Set.eq_univ_of_univ_subset ((hF S hSF).1 hxS ▸ Set.subset_sUnion_of_mem hSF)
    · obtain ⟨S, hSF, hS⟩ := Set.mem_sUnion.1 h
      exact Set.mem_sUnion.2 ⟨S, hSF, (hF S hSF).2.1 hS⟩
    · obtain ⟨S, hSF, hS⟩ := Set.mem_sUnion.1 h
      exact Set.mem_sUnion.2 ⟨S, hSF, (hF S hSF).2.2 hS⟩

/-- The space. -/
abbrev XX : TopCat.{u} := TopCat.of Pt.{u}

/-- Every nonempty open set contains a. -/
lemma a_mem (U : Opens XX.{u}) (p : Pt.{u}) (hp : p ∈ U) : (a : Pt.{u}) ∈ U := by
  have hU : IsOpen (U : Set Pt.{u}) := U.2
  obtain ⟨h1, h2, h3⟩ := hU
  cases p with
  | a => exact hp
  | c => exact h2 hp
  | d => exact h3 hp
  | x => have := h1 hp; show a ∈ (U : Set Pt.{u}); rw [this]; trivial

/-- An open set containing x is everything. -/
lemma eq_top_of_x (U : Opens XX.{u}) (hx : (x : Pt.{u}) ∈ U) : U = ⊤ := by
  have hU : IsOpen (U : Set Pt.{u}) := U.2
  ext p
  simp [hU.1 hx]

/-- Locally constant integers: the constant functions on an open set. -/
def Rsub (U : Opens XX.{u}) : Subring (U → ULift.{u} ℤ) where
  carrier := {f | ∀ p q, f p = f q}
  mul_mem' := by
    intro f g hf hg p q
    simp only [Pi.mul_apply, hf p q, hg p q]
  one_mem' := by intro p q; rfl
  add_mem' := by
    intro f g hf hg p q
    simp only [Pi.add_apply, hf p q, hg p q]
  zero_mem' := by intro p q; rfl
  neg_mem' := by
    intro f hf p q
    simp only [Pi.neg_apply, hf p q]

/-- The module sections: integer functions vanishing at a, and constant if x is present. -/
def Fsub (U : Opens XX.{u}) : AddSubgroup (U → ULift.{u} ℤ) where
  carrier := {f | (∀ p : U, p.1 = a → f p = 0) ∧ ((x : Pt.{u}) ∈ U → ∀ p q, f p = f q ∨ p.1 = a ∨ q.1 = a)}
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun p hp => by simp [hf1 p hp, hg1 p hp], fun hx p q => ?_⟩
    rcases hf2 hx p q with h | h | h
    · rcases hg2 hx p q with h' | h' | h'
      · left; simp [h, h']
      · right; left; exact h'
      · right; right; exact h'
    · right; left; exact h
    · right; right; exact h
  zero_mem' := by
    exact ⟨fun p _ => rfl, fun _ p q => Or.inl rfl⟩
  neg_mem' := by
    rintro f ⟨hf1, hf2⟩
    refine ⟨fun p hp => by simp [hf1 p hp], fun hx p q => ?_⟩
    rcases hf2 hx p q with h | h | h
    · left; simp [h]
    · right; left; exact h
    · right; right; exact h

/-- Restriction of constant functions. -/
def resR {U V : Opens XX.{u}} (h : V ≤ U) : Rsub U →+* Rsub V where
  toFun f := ⟨fun p => f.1 ⟨p.1, h p.2⟩, fun _ _ => f.2 _ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction of module sections. -/
def resF {U V : Opens XX.{u}} (h : V ≤ U) : Fsub U →+ Fsub V where
  toFun f := ⟨fun p => f.1 ⟨p.1, h p.2⟩, by
    obtain ⟨hf1, hf2⟩ := f.2
    exact ⟨fun p hp => hf1 _ hp, fun hx p q => hf2 (h hx) _ _⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The structure sheaf: locally constant integers. -/
def RR : XX.{u}.Presheaf CommRingCat.{u} where
  obj U := CommRingCat.of (Rsub U.unop)
  map i := CommRingCat.ofHom (resR i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The module sheaf. -/
def FF : XX.{u}.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (Fsub U.unop)
  map i := AddCommGrpCat.ofHom (resF i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The action. -/
def smulF (U : Opens XX.{u}) (r : Rsub U) (f : Fsub U) : Fsub U :=
  ⟨fun p => r.1 p * f.1 p, by
    obtain ⟨hf1, hf2⟩ := f.2
    refine ⟨fun p hp => by simp [hf1 p hp], fun hx p q => ?_⟩
    rcases hf2 hx p q with h | h | h
    · left; simp [h, r.2 p q]
    · right; left; exact h
    · right; right; exact h⟩

instance modF (U : Opens XX.{u}) : Module (RR.obj (op U)) (FF.obj (op U)) where
  smul := smulF U
  one_smul f := Subtype.ext (funext fun p => one_mul (f.1 p))
  mul_smul r s f := Subtype.ext (funext fun p => mul_assoc (r.1 p) (s.1 p) (f.1 p))
  smul_zero r := Subtype.ext (funext fun p => mul_zero (r.1 p))
  smul_add r f g := Subtype.ext (funext fun p => mul_add (r.1 p) (f.1 p) (g.1 p))
  add_smul r s f := Subtype.ext (funext fun p => add_mul (r.1 p) (s.1 p) (f.1 p))
  zero_smul f := Subtype.ext (funext fun p => zero_mul (f.1 p))

lemma RR_isSheaf : RR.{u}.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  change ∀ i, Rsub (U i) at sf
  have hc : ∀ i j (p : Pt.{u}) (hi : p ∈ U i) (hj : p ∈ U j),
      (sf i).1 ⟨p, hi⟩ = (sf j).1 ⟨p, hj⟩ := by
    intro i j p hi hj
    exact congrArg (fun g : Rsub (U i ⊓ U j) => g.1 ⟨p, hi, hj⟩) (hsf i j)
  let g : ↥(iSup U) → ULift.{u} ℤ := fun p =>
    (sf (Opens.mem_iSup.1 p.2).choose).1 ⟨p.1, (Opens.mem_iSup.1 p.2).choose_spec⟩
  have hg : ∀ (p : ↥(iSup U)) i (hi : p.1 ∈ U i), g p = (sf i).1 ⟨p.1, hi⟩ :=
    fun p i hi => hc _ _ _ _ _
  have hgc : g ∈ Rsub (iSup U) := by
    intro p q
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 p.2
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 q.2
    rw [hg p i hi, hg q j hj, (sf i).2 ⟨p.1, hi⟩ ⟨a, a_mem _ _ hi⟩,
      (sf j).2 ⟨q.1, hj⟩ ⟨a, a_mem _ _ hj⟩]
    exact hc _ _ _ _ _
  refine ⟨(⟨g, hgc⟩ : Rsub (iSup U)), ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext p
    exact hg ⟨p.1, (Opens.leSupr U i).le p.2⟩ i p.2
  · intro t ht
    change Rsub (iSup U) at t
    apply Subtype.ext
    funext p
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 p.2
    have := congrArg (fun f : Rsub (U i) => f.1 ⟨p.1, hi⟩) (ht i)
    refine this.trans (hg p i hi).symm

lemma FF_isSheaf : FF.{u}.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  change ∀ i, Fsub (U i) at sf
  have hc : ∀ i j (p : Pt.{u}) (hi : p ∈ U i) (hj : p ∈ U j),
      (sf i).1 ⟨p, hi⟩ = (sf j).1 ⟨p, hj⟩ := by
    intro i j p hi hj
    exact congrArg (fun g : Fsub (U i ⊓ U j) => g.1 ⟨p, hi, hj⟩) (hsf i j)
  let g : ↥(iSup U) → ULift.{u} ℤ := fun p =>
    (sf (Opens.mem_iSup.1 p.2).choose).1 ⟨p.1, (Opens.mem_iSup.1 p.2).choose_spec⟩
  have hg : ∀ (p : ↥(iSup U)) i (hi : p.1 ∈ U i), g p = (sf i).1 ⟨p.1, hi⟩ :=
    fun p i hi => hc _ _ _ _ _
  have hgc : g ∈ Fsub (iSup U) := by
    refine ⟨fun p hp => ?_, fun hx p q => ?_⟩
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 p.2
      rw [hg p i hi]
      exact (sf i).2.1 ⟨p.1, hi⟩ hp
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
      have htop := eq_top_of_x _ hi
      have hp : p.1 ∈ U i := by rw [htop]; trivial
      have hq : q.1 ∈ U i := by rw [htop]; trivial
      rw [hg p i hp, hg q i hq]
      exact (sf i).2.2 hi ⟨p.1, hp⟩ ⟨q.1, hq⟩
  refine ⟨(⟨g, hgc⟩ : Fsub (iSup U)), ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext p
    exact hg ⟨p.1, (Opens.leSupr U i).le p.2⟩ i p.2
  · intro t ht
    change Fsub (iSup U) at t
    apply Subtype.ext
    funext p
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 p.2
    have := congrArg (fun f : Fsub (U i) => f.1 ⟨p.1, hi⟩) (ht i)
    refine this.trans (hg p i hi).symm

/-- The open set of a and one more point other than x. -/
def Wo (y : Pt.{u}) (hy : y ≠ x) : Opens XX.{u} :=
  ⟨{p | p = a ∨ p = y}, by
    refine ⟨fun h => ?_, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    rcases h with h | h
    · cases h
    · exact absurd h.symm hy⟩

/-- The open set without x. -/
def V0 : Opens XX.{u} :=
  ⟨{p | p ≠ x}, by
    refine ⟨fun h => absurd rfl h, fun _ => by simp, fun _ => by simp⟩⟩

/-- The generator on the whole space. -/
def f0 : Fsub (⊤ : Opens XX.{u}) :=
  ⟨fun p => if p.1 = a then 0 else 1, by
    refine ⟨fun p hp => by simp [hp], fun _ p q => ?_⟩
    by_cases hp : p.1 = a
    · right; left; exact hp
    · by_cases hq : q.1 = a
      · right; right; exact hq
      · left; simp [hp, hq]⟩

/-- The section on V0 that is one at c and zero at d. -/
def t0 : Fsub (V0 : Opens XX.{u}) :=
  ⟨fun p => if p.1 = c then 1 else 0, by
    refine ⟨fun p hp => by simp [hp], fun hx => absurd rfl hx⟩⟩

/-- Local generation by the single section f0. -/
lemma gen_local (V : Opens XX.{u}) (t : Fsub V) (y : Pt.{u}) (hy : y ∈ V) :
    ∃ W : Opens XX.{u}, ∃ k : W ≤ V, y ∈ W ∧
      ∃ r : Rsub W, resF k t = smulF W r (resF (k.trans le_top) f0) := by
  by_cases hx : y = Pt.x
  · subst hx
    refine ⟨V, le_rfl, hy, ⟨fun _ => t.1 ⟨Pt.x, hy⟩, fun _ _ => rfl⟩, ?_⟩
    apply Subtype.ext
    funext p
    change t.1 ⟨p.1, _⟩ = t.1 ⟨Pt.x, hy⟩ * (if p.1 = Pt.a then 0 else 1)
    by_cases hp : p.1 = Pt.a
    · rw [if_pos hp, mul_zero]
      exact t.2.1 ⟨p.1, _⟩ hp
    · rw [if_neg hp, mul_one]
      rcases t.2.2 hy ⟨p.1, p.2⟩ ⟨Pt.x, hy⟩ with h' | h' | h'
      · exact h'
      · exact absurd h' hp
      · cases h'
  · have hk : Wo y hx ≤ V := by
      intro p hp
      rcases hp with hp | hp
      · rw [hp]; exact a_mem V y hy
      · rw [hp]; exact hy
    refine ⟨Wo y hx, hk, Or.inr rfl, ⟨fun _ => t.1 ⟨y, hy⟩, fun _ _ => rfl⟩, ?_⟩
    apply Subtype.ext
    funext p
    change t.1 ⟨p.1, _⟩ = t.1 ⟨y, hy⟩ * (if p.1 = Pt.a then 0 else 1)
    by_cases hp : p.1 = Pt.a
    · rw [if_pos hp, mul_zero]
      exact t.2.1 ⟨p.1, _⟩ hp
    · rw [if_neg hp, mul_one]
      have hpy : p.1 = y := by
        rcases p.2 with h' | h'
        · exact absurd h' hp
        · exact h'
      have : (⟨p.1, hk p.2⟩ : V) = ⟨y, hy⟩ := Subtype.ext hpy
      rw [this]

end OMA.P_mo_196244

open CategoryTheory Opposite TopologicalSpace OMA.P_mo_196244 in
theorem OMA.solution : type_of% @OMA.S_mo_196244.main := by
  intro h
  have hc := @h XX RR FF (fun U => modF U) RR_isSheaf FF_isSheaf
    (fun U V hVU r t => rfl) ?_
  · obtain ⟨U, hxU, n, s, hs⟩ := hc Pt.x
    have hU : U = ⊤ := eq_top_of_x U hxU
    have hV : V0 ≤ U := by rw [hU]; exact le_top
    obtain ⟨r, hr⟩ := hs V0 hV t0
    have hcV : (Pt.c : Pt) ∈ V0 := by show ¬ (Pt.c = Pt.x); exact fun h => by cases h
    have hdV : (Pt.d : Pt) ∈ V0 := by show ¬ (Pt.d = Pt.x); exact fun h => by cases h
    let ev : (p : V0) → ((FF.obj (op V0)) →+ ULift ℤ) := fun p =>
      (Pi.evalAddMonoidHom (fun _ => ULift ℤ) p).comp (Fsub V0).subtype
    have e1 := congrArg (ev ⟨Pt.c, hcV⟩) hr
    have e2 := congrArg (ev ⟨Pt.d, hdV⟩) hr
    rw [map_sum] at e1 e2
    have key : ∀ i, ev ⟨Pt.c, hcV⟩ (r i • (ConcreteCategory.hom (FF.map (homOfLE hV).op)) (s i)) =
        ev ⟨Pt.d, hdV⟩ (r i • (ConcreteCategory.hom (FF.map (homOfLE hV).op)) (s i)) := by
      intro i
      change (r i).1 ⟨Pt.c, hcV⟩ * (s i).1 ⟨Pt.c, hV hcV⟩ = (r i).1 ⟨Pt.d, hdV⟩ * (s i).1 ⟨Pt.d, hV hdV⟩
      rw [(r i).2 ⟨Pt.c, hcV⟩ ⟨Pt.d, hdV⟩]
      rcases (s i).2.2 hxU ⟨Pt.c, hV hcV⟩ ⟨Pt.d, hV hdV⟩ with h' | h' | h'
      · rw [h']
      · cases h'
      · cases h'
    rw [Finset.sum_congr rfl (fun i _ => key i), ← e2] at e1
    have h1 : ev ⟨Pt.c, hcV⟩ t0 = 1 := rfl
    have h2 : ev ⟨Pt.d, hdV⟩ t0 = 0 := rfl
    rw [h1, h2] at e1
    exact one_ne_zero e1
  · intro y
    refine ⟨⊤, trivial, 1, fun _ => f0, ?_⟩
    intro V hV t y' hy'
    obtain ⟨W, k, hyW, r, hr⟩ := gen_local V t y' hy'
    refine ⟨W, k, hyW, fun _ => r, ?_⟩
    rw [Fin.sum_univ_one]
    exact hr
