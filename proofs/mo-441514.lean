import OMAStatements.S_mo_441514
import Mathlib

namespace OMA.helper441514
open OMA.S_mo_441514

abbrev P0 : Signature := ⟨Bool, fun _ => Unit⟩

lemma obj_ext {X : Type} (a b : P0.Obj X) (h : a.1 = b.1) (h2 : a.2 () = b.2 ()) : a = b := by
  rcases a with ⟨s, f⟩
  rcases b with ⟨t, g⟩
  simp only at h h2
  subst h
  have : f = g := funext fun u => h2
  subst this
  rfl

def M0 : PolyMonad P0 where
  pure x := ⟨true, fun _ => x⟩
  bind a f := ⟨a.1 && (f (a.2 ())).1, (f (a.2 ())).2⟩
  pure_bind x f := obj_ext _ _ (by simp) rfl
  bind_pure a := obj_ext _ _ (by simp) rfl
  bind_assoc a f g := obj_ext _ _ (by simp [Bool.and_assoc]) rfl
  bind_map a f := by
    rcases a with ⟨s, g⟩
    exact obj_ext _ _ (by simp [Signature.map]; intro _; rfl) rfl

def beta0 (X : Type) (v : P0.Obj X) : Term P0 X :=
  Term.node v.1 (fun _ => Term.node true (fun _ => Term.leaf (v.2 ())))

lemma quine : HasQuine M0 := by
  refine ⟨beta0, ?_, ?_, ⟨Unit, ⟨true, fun _ => ()⟩, ?_⟩⟩
  · intro X Y f v
    rcases v with ⟨s, g⟩
    rfl
  · intro X v
    rcases v with ⟨s, g⟩
    refine obj_ext _ _ ?_ rfl
    simp [beta0, Term.interpret, M0]
  · intro h
    have h2 := eq_of_heq (Term.node.inj h).2
    have h3 := congrFun h2 ()
    cases h3

lemma three_distinct (Q : Signature) (s : Q.Shape) (i0 : Q.Pos s) :
    ∃ a b c : Term Q Unit, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨Term.leaf (), Term.node s (fun _ => Term.leaf ()),
    Term.node s (fun _ => Term.node s (fun _ => Term.leaf ())), ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    have := congrFun (eq_of_heq (Term.node.inj h).2) i0
    cases this

lemma not_free : ¬ IsFree M0 := by
  rintro ⟨Q, e, -, -⟩
  have hpos : ∀ s : Q.Shape, Nonempty (Q.Pos s) := by
    intro s
    by_contra hne
    have hne' : IsEmpty (Q.Pos s) := not_nonempty_iff.mp hne
    let t : Term Q Empty := Term.node s (fun i => (hne'.false i).elim)
    exact (((e Empty).symm t).2 ()).elim
  have hsh : Nonempty Q.Shape := by
    by_contra hno
    have hno' : IsEmpty Q.Shape := not_nonempty_iff.mp hno
    have key : ∀ t : Term Q Unit, t = Term.leaf () := by
      intro t
      cases t with
      | leaf x => rfl
      | node s f => exact (hno'.false s).elim
    have h1 := key (e Unit ⟨true, fun _ => ()⟩)
    have h2 := key (e Unit ⟨false, fun _ => ()⟩)
    have := (e Unit).injective (h1.trans h2.symm)
    have := congrArg Sigma.fst this
    simp at this
  obtain ⟨s⟩ := hsh
  obtain ⟨i0⟩ := hpos s
  obtain ⟨t1, t2, t3, h12, h13, h23⟩ := three_distinct Q s i0
  have inj : Function.Injective (fun a : P0.Obj Unit => a.1) := by
    intro a b h
    exact obj_ext a b h rfl
  have g12 : ((e Unit).symm t1).1 ≠ ((e Unit).symm t2).1 := fun h =>
    h12 ((e Unit).symm.injective (inj h))
  have g13 : ((e Unit).symm t1).1 ≠ ((e Unit).symm t3).1 := fun h =>
    h13 ((e Unit).symm.injective (inj h))
  have g23 : ((e Unit).symm t2).1 ≠ ((e Unit).symm t3).1 := fun h =>
    h23 ((e Unit).symm.injective (inj h))
  have : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  rcases this ((e Unit).symm t1).1 ((e Unit).symm t2).1 ((e Unit).symm t3).1 with h | h | h
  exacts [g12 h, g13 h, g23 h]

end OMA.helper441514

open OMA.helper441514 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441514.main) := by
  intro h
  exact not_free (h P0 M0 quine)
