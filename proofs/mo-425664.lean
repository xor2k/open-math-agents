import OMAStatements.S_mo_425664
import Mathlib

open OMA.S_mo_425664

namespace ConfigProof

variable (J : IntervalData) (X : PointedType) (k : Nat)

lemma exactRel {p q : J.I × X.carrier}
    (h : Quot.mk (SuspRel J X) p = Quot.mk (SuspRel J X) q) :
    SuspRel J X p q := by
  let s : Setoid (J.I × X.carrier) :=
    { r := SuspRel J X
      iseqv := by
        constructor
        · intro a
          exact Or.inl rfl
        · intro a b hab
          exact hab.imp Eq.symm And.symm
        · intro a b c hab hbc
          rcases hab with rfl | hab
          · exact hbc
          rcases hbc with rfl | hbc
          · exact Or.inr hab
          exact Or.inr ⟨hab.1, hbc.2⟩ }
  exact @Quotient.exact _ s p q h

lemma collapse (p : J.I × (ConfStar X k).carrier)
    (h : IsSuspBase J (ConfStar X k) p) :
    suspDiagRaw J X k p = fun _ => suspPt J X := by
  funext i
  apply Quot.sound
  refine Or.inr ⟨?_, Or.inl rfl⟩
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (congrArg (fun x : (ConfStar X k).carrier => x.val i) h))

lemma valid (p : J.I × (ConfStar X k).carrier) :
    IsConfStarTuple (ReducedSusp J X) k (suspDiagRaw J X k p) := by
  by_cases h : IsSuspBase J (ConfStar X k) p
  · rw [collapse J X k p h]
    exact Or.inr fun _ => rfl
  rcases p.2.property with inj | base
  · left
    intro i j e
    apply inj
    rcases exactRel J X e with eq | ⟨hi, hj⟩
    · exact congrArg Prod.snd eq
    · have aux : ∀ x : X.carrier, IsSuspBase J X (p.1, x) → x = X.pt := by
        intro x hx
        exact (hx.resolve_left fun a => h (.inl a)).resolve_left fun b => h (.inr (.inl b))
      exact (aux _ hi).trans (aux _ hj).symm
  · exact False.elim (h (.inr (.inr (Subtype.ext (funext base)))))

def glue : PointedMap (ReducedSusp J (ConfStar X k)) (ConfStar (ReducedSusp J X) k) where
  toFun := Quot.lift (fun p => ⟨suspDiagRaw J X k p, valid J X k p⟩) (by
    intro p q h
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    exact Subtype.ext ((collapse J X k p hp).trans (collapse J X k q hq).symm))
  map_pt := Subtype.ext (collapse J X k (J.i0, (ConfStar X k).pt) (.inl rfl))

def single (x : X.carrier) : (ConfStar X 1).carrier :=
  ⟨fun _ => x, Or.inl fun i j _ => Subsingleton.elim i j⟩

lemma oneIso (B : PointedType) (f : X.carrier → B.carrier) (g : B.carrier → X.carrier)
    (hf : f X.pt = B.pt) (hg : g B.pt = X.pt)
    (l : ∀ x, g (f x) = x) (r : ∀ y, f (g y) = y) :
    PointedIso (ConfStar X 1) B := by
  refine ⟨⟨fun x => f (x.val 0), hf⟩, ⟨fun y => single X (g y), ?_⟩, ?_, r⟩
  · rw [hg]
    rfl
  · intro x
    apply Subtype.ext
    funext i
    change g (f (x.val 0)) = x.val i
    rw [l, Subsingleton.elim i (0 : Fin 1)]

def pair {A : Type} (a b : A) (i : Fin 2) := if i = 0 then a else b

lemma pairValid (a b : X.carrier) (h : a ≠ b) :
    IsConfStarTuple X 2 (pair a b) := by
  left
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h e).elim | exact (h e.symm).elim

def point (t : Fin 4) : SuspCarrier I4 S0 := Quot.mk (SuspRel I4 S0) (t, true)

lemma timeEq (t : I4.I) (x : S0.carrier) (u : Fin 4)
    (hu : u ≠ 0 ∧ u ≠ 3)
    (h : Quot.mk (SuspRel I4 S0) (t, x) = point u) : t = u := by
  rcases exactRel I4 S0 h with eq | ⟨_, hb⟩
  · exact congrArg Prod.fst eq
  · rcases hb with h0 | h3 | hf
    · exact (hu.1 h0).elim
    · exact (hu.2 h3).elim
    · exact Bool.noConfusion hf

end ConfigProof

open ConfigProof

theorem OMA.solution : type_of% @OMA.S_mo_425664.main := by
  refine ⟨fun J X k => ⟨glue J X k, fun _ _ => rfl⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro J X k
    exact ⟨⟨fun n => ConfStar (iterSusp J n X) k,
      fun n => glue J (iterSusp J n X) k⟩, fun _ => rfl⟩
  · intro X
    exact oneIso X X id id rfl rfl (fun _ => rfl) (fun _ => rfl)
  · intro Y
    let f : Y → ClassicalConf Y 1 := fun y =>
      ⟨fun _ => y, fun i j _ => Subsingleton.elim i j⟩
    let g : ClassicalConf Y 1 → Y := fun x => x.val 0
    refine oneIso _ _ (Option.map f) (Option.map g) rfl rfl ?_ ?_
    · intro x
      cases x <;> rfl
    · intro y
      cases y with
      | none => rfl
      | some x =>
        change some (f (g x)) = some x
        apply congrArg some
        apply Subtype.ext
        funext i
        rw [Subsingleton.elim i (0 : Fin 1)]
  · let X := withDisjointPt Unit
    refine ⟨⟨pair (some ()) none, pairValid X _ _ (by intro h; cases h)⟩, ?_⟩
    intro h
    have e : some () = none := congrArg (fun x : (ConfStar X 2).carrier => x.val 0) h
    cases e
  · intro x
    exact (by decide : (0 : Fin 2) ≠ 1) (x.property 0 1 (Subsingleton.elim _ _))
  · have ne : point 1 ≠ point 2 := fun h =>
      (by decide : (1 : Fin 4) ≠ 2) (timeEq (1 : Fin 4) true 2 (by decide) h)
    let y : (ConfStar (ReducedSusp I4 S0) 2).carrier :=
      ⟨pair (point 1) (point 2), pairValid _ _ _ ne⟩
    refine ⟨glue I4 S0 2, y, fun _ _ => rfl, ?_⟩
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨t, xs⟩ h
    have e (i : Fin 2) := congrArg
      (fun x : (ConfStar (ReducedSusp I4 S0) 2).carrier => x.val i) h
    have a := timeEq t (xs.val 0) 1 (by decide) (e 0)
    have b := timeEq t (xs.val 1) 2 (by decide) (e 1)
    exact (by decide : (1 : Fin 4) ≠ 2) (a.symm.trans b)
