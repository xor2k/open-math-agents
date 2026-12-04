import OMAStatements.S_mo_438565
open OMA.S_mo_438565

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438565.main) := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let m₀ : {I : Ideal (ZMod 3) // I.IsMaximal} := ⟨⊥, inferInstance⟩
  let : Unique {I : Ideal (ZMod 3) // I.IsMaximal} :=
    { default := m₀
      uniq := fun m => Subtype.ext (m.val.eq_bot_or_top.resolve_right m.property.ne_top) }
  let e : ((ZMod 3) ⧸ (⊥ : Ideal (ZMod 3))) ≃ₐ[ZMod 3] ZMod 3 :=
    AlgEquiv.quotientBot (ZMod 3) (ZMod 3)
  have hr : Module.finrank (ZMod 3) ((ZMod 3) ⧸ (⊥ : Ideal (ZMod 3))) = 1 :=
    e.toLinearEquiv.finrank_eq.trans (Module.finrank_self _)
  have hc : Nat.card ((ZMod 3) ⧸ (⊥ : Ideal (ZMod 3))) = 3 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hs := h 3 (ZMod 3) (-1)
  have hprod (f : {I : Ideal (ZMod 3) // I.IsMaximal} → ℝ) :
      ∏' m, f m = f m₀ := by
    classical
    let := Fintype.ofSubsingleton m₀
    rw [tprod_fintype]
    simpa using congrArg f (Subsingleton.elim default m₀)
  rw [hprod, hprod] at hs
  change (1 - (3 : ℝ) ^ (-(-1 : ℝ) *
    Module.finrank (ZMod 3) ((ZMod 3) ⧸ (⊥ : Ideal (ZMod 3))))) =
    (1 - (Nat.card ((ZMod 3) ⧸ (⊥ : Ideal (ZMod 3))) : ℝ) ^ (-(-1 : ℝ)))⁻¹ at hs
  rw [hr, hc] at hs
  norm_num [Real.rpow_one] at hs
