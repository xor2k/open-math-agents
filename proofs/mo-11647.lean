import OMAStatements.S_mo_11647
import Mathlib

open OMA.S_mo_11647

namespace OMA.P11647

def bigDisj {V : Type} (l : List (Formula V)) : Formula V :=
  l.foldr Formula.disj Formula.falsum

lemma bigDisj_holds {V : Type} (a : V → ℕ) (l : List (Formula V)) :
    (bigDisj l).Holds a ↔ ∃ f ∈ l, f.Holds a := by
  induction l with
  | nil => simp [bigDisj, Formula.Holds]
  | cons f l ih =>
    simp only [bigDisj, List.foldr_cons] at ih ⊢
    simp only [Formula.Holds, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨g, hg, h⟩)
      · exact ⟨f, Or.inl rfl, h⟩
      · exact ⟨g, Or.inr hg, h⟩
    · rintro ⟨g, hg | hg, h⟩
      · subst hg; exact Or.inl h
      · exact Or.inr ⟨g, hg, h⟩

def pt {V : Type} (v : V) (a : ℕ) : Formula V :=
  .conj (.neg (.ltNum v a)) (.ltNum v (a + 1))

lemma pt_holds {V : Type} (v : V) (a : ℕ) (f : V → ℕ) :
    (pt v a).Holds f ↔ f v = a := by
  simp only [pt, Formula.Holds]
  omega

end OMA.P11647

open OMA.P11647 in
theorem OMA.solution : type_of% @OMA.S_mo_11647.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro A
    refine ⟨bigDisj (A.toList.map (fun a => pt () a)), fun x => ?_⟩
    rw [bigDisj_holds]
    simp [pt_holds, one, eq_comm]
  · intro E
    refine ⟨bigDisj (E.toList.map (fun e => .conj (pt false e.1) (pt true e.2))), fun x y => ?_⟩
    rw [bigDisj_holds]
    simp [pt_holds, two, Formula.Holds, Prod.ext_iff, eq_comm]
  · intro n R
    refine ⟨.ltNum () n,
      bigDisj ((Finset.univ.filter (fun e : Fin n × Fin n => R e.1 e.2)).toList.map
        (fun e => .conj (pt false e.1.val) (pt true e.2.val))), ?_, fun i j => ?_⟩
    · intro x
      simp [Formula.Holds, one]
    · rw [bigDisj_holds]
      simp [pt_holds, two, Formula.Holds]
      constructor
      · rintro ⟨a, b, hab, h1, h2⟩
        have e1 : i = a := Fin.ext h1
        have e2 : j = b := Fin.ext h2
        subst e1; subst e2; exact hab
      · intro h
        exact ⟨i, j, h, rfl, rfl⟩
