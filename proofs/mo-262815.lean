import OMAStatements.S_mo_262815
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_262815

theorem grp_eq {G : Type*} [AddCommGroup G] {a b c d : G} (h : a - b = 0)
    (k : c - d = a - b ∨ c - d = -(a - b)) : c = d := by
  rw [← sub_eq_zero]
  rcases k with k | k <;> rw [k, h]; simp

theorem diffIff (S : Window) (z : Raw S) : differential S z = 0 ↔
    (S.b₁ z.1 + S.e z.2 = S.b₀ z.1 ∧ S.a₀ z.2 = S.a₁ z.2) := by
  simp only [differential, Prod.ext_iff, AddMonoidHom.sub_apply, Prod.fst_zero, Prod.snd_zero,
    sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [← sub_eq_zero] at h1
    exact grp_eq h1 (Or.inr (by abel))
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [← sub_eq_zero] at h1
    exact grp_eq h1 (Or.inr (by abel))

theorem forget_cyc {S : Window} (x : Descent S) : differential S (forgetData x) = 0 :=
  (diffIff S _).2 ⟨x.iso.target, x.coherence⟩

def descEquiv (S : Window) : Descent S ≃ Cycles S where
  toFun x := ⟨forgetData x, forget_cyc x⟩
  invFun z := ⟨z.1.1, ⟨z.1.2, ((diffIff S _).1 z.2).1⟩, ((diffIff S _).1 z.2).2⟩
  left_inv x := by
    rcases x with ⟨o, ⟨l, t⟩, c⟩
    rfl
  right_inv z := rfl

theorem changeIff (T : Window) (x y : Raw T) :
    Nonempty (Change T x y) ↔ ∃ t, y - x = boundary T t := by
  constructor
  · rintro ⟨c⟩
    refine ⟨(c.obj, c.iso.label), ?_⟩
    have H1 := c.iso.target
    have H2 := c.commutes
    simp only [boundary, AddMonoidHom.sub_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
    rw [← sub_eq_zero] at H1 H2
    exact ⟨grp_eq H1 (Or.inr (by abel)), grp_eq H2 (Or.inr (by abel))⟩
  · rintro ⟨t, ht⟩
    simp only [boundary, AddMonoidHom.sub_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at ht
    obtain ⟨H1, H2⟩ := ht
    rw [← sub_eq_zero] at H1 H2
    exact ⟨⟨t.1, ⟨t.2, grp_eq H1 (Or.inr (by abel))⟩, grp_eq H2 (Or.inr (by abel))⟩⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_262815 in
theorem OMA.solution : type_of% @OMA.S_mo_262815.main := by
  refine ⟨fun T => ⟨?_, ?_, changeIff T⟩, ?_⟩
  · intro t
    have sB := T.squareB t.1
    have sA := T.squareA t.2
    have nat := T.naturality t.2
    simp only [differential, boundary, AddMonoidHom.sub_apply, map_add, map_sub,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at sB sA nat ⊢
    refine ⟨?_, sA⟩
    rw [← sub_eq_zero] at nat
    have := congrArg₂ (· + ·) sB nat
    simp only [add_zero] at this
    refine Eq.trans ?_ this
    abel
  · intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact forget_cyc x
    · intro h
      exact ⟨(descEquiv T).symm ⟨z, h⟩, rfl⟩
  · intro J T r
    let φ : (Σ i, Descent (T i)) ≃ (Σ i, Cycles (T i)) :=
      Equiv.sigmaCongrRight (fun i => descEquiv (T i))
    refine ⟨Quot.congr φ ?_, ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩
      simp only [descRel, cohomRel, changeIff]
      rfl
    · intro i x
      exact ⟨forget_cyc x, rfl⟩
