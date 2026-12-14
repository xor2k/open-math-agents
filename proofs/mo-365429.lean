import OMAStatements.S_mo_365429
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Ext
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Module.End

open OMA.S_mo_365429

namespace WhiteheadProof

private theorem lifting (A : Type) [AddCommGroup A] (h : IsWhitehead A)
    (n : ℕ) (hn : 0 < n) (f : A →+ ZMod n) :
    ∃ g : A →+ ℤ, ∀ a : A, (g a : ZMod n) = f a := by
  let E : AddSubgroup (A × ℤ) :=
    { carrier := {x | (x.2 : ZMod n) = f x.1}
      zero_mem' := by change ((0 : ℤ) : ZMod n) = f 0; simp
      add_mem' := by
        intro x y hx hy
        change ((x.2 + y.2 : ℤ) : ZMod n) = f (x.1 + y.1)
        rw [Int.cast_add, map_add, show (x.2 : ZMod n) = f x.1 from hx,
          show (y.2 : ZMod n) = f y.1 from hy]
      neg_mem' := by
        intro x hx
        change ((-x.2 : ℤ) : ZMod n) = f (-x.1)
        rw [Int.cast_neg, map_neg, show (x.2 : ZMod n) = f x.1 from hx] }
  let p : E →+ A := (AddMonoidHom.fst A ℤ).comp E.subtype
  let i : ℤ →+ E :=
    { toFun := fun z => ⟨(0, (n : ℤ) * z), by
        change (((n : ℤ) * z : ℤ) : ZMod n) = f 0
        simp [ZMod.natCast_self]⟩
      map_zero' := by apply Subtype.ext; change (0, (n : ℤ) * 0) = (0 : A × ℤ); simp
      map_add' := by
        intro x y
        apply Subtype.ext
        change (0, (n : ℤ) * (x + y)) = ((0 + 0 : A), (n : ℤ) * x + (n : ℤ) * y)
        simp [mul_add] }
  have hi : Function.Injective i := by
    intro x y he
    exact mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
      (show (n : ℤ) * x = (n : ℤ) * y from congrArg (fun e : E => e.val.2) he)
  have hp : Function.Surjective p := by
    intro a
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (f a)
    exact ⟨⟨(a, z), hz⟩, rfl⟩
  have he : i.range = p.ker := by
    ext e
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro he
      change e.val.1 = 0 at he
      have hz : (e.val.2 : ZMod n) = f e.val.1 := e.property
      rw [he, map_zero] at hz
      obtain ⟨z, hzne⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      exact ⟨z, Subtype.ext (Prod.ext he.symm hzne.symm)⟩
  obtain ⟨s, hs⟩ := h E i p hi hp he
  refine ⟨((AddMonoidHom.snd A ℤ).comp E.subtype).comp s, fun a => ?_⟩
  have ha : (s a).val.1 = a := DFunLike.congr_fun hs a
  exact (show ((s a).val.2 : ZMod n) = f (s a).val.1 from (s a).property).trans
    (congrArg f ha)

end WhiteheadProof

theorem OMA.solution : type_of% @OMA.S_mo_365429.main := by
  refine ⟨?_, WhiteheadProof.lifting, ?_⟩
  · intro I E _ i p _ hp _
    choose x hx using fun j : I => hp (Finsupp.single j 1)
    refine ⟨Finsupp.liftAddHom (fun j => (smulAddHom ℤ E).flip (x j)), ?_⟩
    apply Finsupp.addHom_ext
    intro j z
    rw [AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply_single]
    change p (z • x j) = Finsupp.single j z
    rw [map_zsmul, hx, Finsupp.smul_single, zsmul_eq_mul, mul_one, Int.cast_id]
  · intro n hn
    constructor
    · intro h
      obtain ⟨g, hg⟩ := WhiteheadProof.lifting _ h n hn (AddMonoidHom.id _)
      have hz : (n : ℤ) * g 1 = 0 := by
        rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]
      have hzero := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn.ne')
      apply ZMod.one_eq_zero_iff.mp
      exact (hg 1).symm.trans (by rw [hzero, Int.cast_zero])
    · rintro rfl E _ i p _ _ _
      exact ⟨0, by ext a; exact Subsingleton.elim _ _⟩
