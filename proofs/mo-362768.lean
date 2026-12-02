import OMAStatements.S_mo_362768
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Sign

private abbrev Involutions (G : Type*) [Group G] :=
  {x : G // x * x = 1 ∧ x ≠ 1}

private def involutionEquiv {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    Involutions G ≃ Involutions K :=
  e.toEquiv.subtypeEquiv fun x => by
    change x * x = 1 ∧ x ≠ 1 ↔ e x * e x = 1 ∧ e x ≠ 1
    simp only [← map_mul, ← e.map_one, ne_eq, e.injective.eq_iff]

private def involutionAction (G : Type*) [Group G] :
    MulAut G →* Equiv.Perm (Involutions G) where
  toFun := involutionEquiv
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

private def swap02 : Involutions (Equiv.Perm (Fin 3)) :=
  ⟨Equiv.swap 0 2, by decide⟩

private def swap12 : Involutions (Equiv.Perm (Fin 3)) :=
  ⟨Equiv.swap 1 2, by decide⟩

-- Conjugation by (0 1) fixes that transposition and exchanges the other two.
private lemma conjugation_swap01 :
    involutionAction _ (MulAut.conj (Equiv.swap (0 : Fin 3) 1)) = Equiv.swap swap02 swap12 := by
  refine Equiv.ext ?_
  decide

theorem OMA.solution : type_of% @OMA.S_mo_362768.main := by
  intro H _
  refine ⟨fun e => ?_⟩
  let ρ : H →* Equiv.Perm (Involutions (Equiv.Perm (Fin 3))) :=
    (involutionEquiv e).permCongrHom.toMonoidHom.comp
      ((involutionAction _).comp MulAut.conjNormal)
  let χ := Equiv.Perm.sign.comp ρ
  have hker : commutator H ≤ χ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  let t := e.symm (Equiv.swap (0 : Fin 3) 1)
  have ht : ρ (t : H) = involutionAction _ (MulAut.conj (Equiv.swap (0 : Fin 3) 1)) := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change e (MulAut.conjNormal (t : H) (e.symm x.val)) =
      MulAut.conj (Equiv.swap (0 : Fin 3) 1) x.val
    rw [MulAut.conjNormal_val]
    simp [MulAut.conj_apply, t]
  have h := MonoidHom.mem_ker.mp (hker t.property)
  change Equiv.Perm.sign (ρ (t : H)) = 1 at h
  have hne : swap02 ≠ swap12 := by decide
  rw [ht, conjugation_swap01, Equiv.Perm.sign_swap hne] at h
  exact (by decide : (-1 : ℤˣ) ≠ 1) h
