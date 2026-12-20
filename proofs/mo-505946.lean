import OMAStatements.S_mo_505946

open FirstOrder FirstOrder.Language OMA.S_mo_505946
open OMA.S_mo_505946.Program

namespace OMA_Helpers

variable {L : Language.{0,0}} {α M : Type} {n : ℕ} [Nonempty M] [L.Structure M]

theorem nand_spec (p q : Program L α n) (v : α → M) (xs : Fin n → M) :
    (nand p q).expand.Realize v xs ↔ ¬ (p.expand.Realize v xs ∧ q.expand.Realize v xs) := by
  simp [nand, expand, BoundedFormula.realize_liftAt_one_self, Fin.snoc_comp_castSucc]

theorem neg_spec (p : Program L α n) (v : α → M) (xs : Fin n → M) :
    p.neg.expand.Realize v xs ↔ ¬ p.expand.Realize v xs := by
  simp [Program.neg, nand_spec]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_505946.main := by
  intro L
  refine ⟨?_, ?_, ?_⟩
  · intro α n φ M _ _ v xs
    induction φ with
    | falsum =>
      simp [compile, contradiction, expand, BoundedFormula.Realize,
        BoundedFormula.realize_inf]
    | equal => rfl
    | rel => rfl
    | imp p q hp hq =>
      rw [compile, nand_spec, neg_spec, hp, hq, BoundedFormula.realize_imp]
      tauto
    | all p hp =>
      simp [compile, expand, neg_spec, hp]
  · intro α n p h
    let inst : L.Structure Unit := { funMap := fun _ _ => (), RelMap := fun _ _ => True }
    refine ⟨Unit, inferInstance, inferInstance, fun _ => (), fun _ => (), ?_⟩
    induction p with
    | eqn => exact Subsingleton.elim _ _
    | atom => exact True.intro
    | weaken p ih =>
      rw [expand, BoundedFormula.realize_liftAt_one_self]
      exact ih h
    | gate => exact False.elim h
  · rintro M _ code ⟨U, h⟩
    let D : L.Formula Unit := (U.relabel (fun _ : Bool => ())).not
    have hd := h D (code D)
    simp only [ite_self] at hd
    apply iff_not_self
    exact hd.trans (by
      unfold D
      rw [Formula.realize_not, Formula.realize_relabel]
      rfl)
