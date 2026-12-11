import OMAStatements.S_mo_313823
import Mathlib.Data.Fintype.Fin

namespace OMA.Mo313823Helper

open OMA.S_mo_313823

private theorem act_of_false {n : ℕ} (P : Fin (n+1) → Bool) (z : Points P) :
    act P (FreeGroup.of false) z = rotate P z := by
  rw [act, FreeGroup.lift_apply_of]
  simp

private theorem act_of_true {n : ℕ} (P : Fin (n+1) → Bool) (z : Points P) :
    act P (FreeGroup.of true) z = togglePerm P z := by
  rw [act, FreeGroup.lift_apply_of]
  simp

theorem reach {n : ℕ} (P : Fin (n+1) → Bool) :
    ∀ x : Points P, ∃ w : FreeGroup Bool, act P w (Sum.inl 0) = x := by
  have hl : ∀ i : Fin (n+1), ∃ w : FreeGroup Bool, act P w (Sum.inl 0) = Sum.inl i := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨1, by rw [map_one, Equiv.Perm.one_apply]⟩
    | succ i ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨FreeGroup.of false * w, ?_⟩
      have key : finRotate (n+1) i.castSucc = i.succ := by
        rw [finRotate_succ_apply, Fin.coeSucc_eq_succ]
      rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, hw, act_of_false,
        rotate, Equiv.sumCongr_apply, Sum.map_inl, key]
  rintro (i | ⟨i, h⟩)
  · exact hl i
  · obtain ⟨w, hw⟩ := hl i
    refine ⟨FreeGroup.of true * w, ?_⟩
    rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, hw, act_of_true]
    change toggle P (Sum.inl i) = Sum.inr ⟨i, h⟩
    simp [toggle, h]

end OMA.Mo313823Helper

theorem OMA.solution : type_of% @OMA.S_mo_313823.main := by
  intro n P
  refine ⟨fun x y => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := OMA.Mo313823Helper.reach P x
    obtain ⟨v, hv⟩ := OMA.Mo313823Helper.reach P y
    refine ⟨v * u⁻¹, ?_⟩
    rw [← hu, ← hv, map_mul, map_inv, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  · rw [Nat.card_eq_fintype_card]
    dsimp only [OMA.S_mo_313823.Points]
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype]
