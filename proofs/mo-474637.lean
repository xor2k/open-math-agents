import OMAStatements.S_mo_474637

section

local instance : FirstOrder.Language.empty.Structure Unit := FirstOrder.Language.emptyStructure

namespace OMA.P_mo_474637

open FirstOrder OMA.S_mo_474637

private def preservesFalse : BoolOpFam := fun _ => {f | f (fun _ => false) = false}

private def selfDual : BoolOpFam := fun _ => {f | ∀ x, f (fun i => !(x i)) = !(f x)}

private theorem preservesFalse_isClone : IsClone preservesFalse := by
  constructor
  · intro n i
    rfl
  · intro m n f hf g hg
    change f (fun _ => false) = false at hf
    change ∀ i, g i (fun _ => false) = false at hg
    change f (fun i => g i (fun _ => false)) = false
    simpa only [hg] using hf

private theorem selfDual_isClone : IsClone selfDual := by
  constructor
  · intro n i x
    rfl
  · intro m n f hf g hg x
    change ∀ y, f (fun i => !(y i)) = !(f y) at hf
    change ∀ i y, g i (fun j => !(y j)) = !(g i y) at hg
    change f (fun i => g i (fun j => !(x j))) = !(f (fun i => g i x))
    simpa only [hg] using hf (fun i => g i x)

private def truthFormula (C : BoolOpFam) (k : ℕ) : FOLCloneFormula Language.empty Unit C k :=
  .eq (.var (Sum.inl ())) (.var (Sum.inl ()))

private theorem definable_of_unary_false {C : BoolOpFam} {f : (Fin 1 → Bool) → Bool}
    (hf : f ∈ C 1) (hfalse : f (fun _ => true) = false)
    (k : ℕ) (S : Set (Fin k → Unit)) : IsFOLCloneDefinable Language.empty Unit C S := by
  let v₀ : Fin k → Unit := fun _ => ()
  have hmem (v : Fin k → Unit) : v ∈ S ↔ v₀ ∈ S := by
    rw [Subsingleton.elim v v₀]
  by_cases hs : v₀ ∈ S
  · refine ⟨truthFormula C k, fun v => ?_⟩
    simp [truthFormula, evalFOLClone, hmem v, hs]
  · refine ⟨.conn f hf (fun _ => truthFormula C k), fun v => ?_⟩
    simp [truthFormula, evalFOLClone, hmem v, hs, hfalse]

private theorem preservesFalse_definable (k : ℕ) (S : Set (Fin k → Unit)) :
    IsFOLCloneDefinable Language.empty Unit preservesFalse S :=
  definable_of_unary_false (f := fun _ => false) rfl rfl k S

private theorem selfDual_definable (k : ℕ) (S : Set (Fin k → Unit)) :
    IsFOLCloneDefinable Language.empty Unit selfDual S :=
  definable_of_unary_false (C := selfDual) (f := fun x => !(x 0)) (fun _ => rfl) rfl k S

private theorem meet_eval_true {k : ℕ}
    (φ : FOLCloneFormula Language.empty Unit (cloneMeet selfDual preservesFalse) k)
    (v : Fin k → Unit) : evalFOLClone φ v = true := by
  induction φ with
  | eq _ _ => simp only [evalFOLClone, decide_eq_true_eq]
  | rel R _ => exact R.elim
  | conn f hf _ ih =>
    change f ∈ selfDual _ ∩ preservesFalse _ at hf
    have hfalse : f (fun _ => false) = false := hf.2
    have hdual : f (fun _ => true) = !(f (fun _ => false)) := hf.1 (fun _ => false)
    simpa [evalFOLClone, ih, hfalse] using hdual
  | all _ ih => simp [evalFOLClone, ih]
  | ex _ ih => simp [evalFOLClone, ih]

end OMA.P_mo_474637

open FirstOrder OMA.S_mo_474637 OMA.P_mo_474637 in
/-- On a singleton in the empty language, the false-preserving clone and the self-dual clone
each define every relation. Every formula using only their common operations is true. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474637.main) := by
  intro h
  have hequi : EquiExpressive Language.empty Unit preservesFalse selfDual := fun k S =>
    ⟨fun _ => selfDual_definable k S, fun _ => preservesFalse_definable k S⟩
  have hmeet := (h Language.empty Unit preservesFalse selfDual preservesFalse preservesFalse
    preservesFalse_isClone selfDual_isClone preservesFalse_isClone preservesFalse_isClone
    hequi (fun _ _ => Iff.rfl)).1
  have hdef : IsFOLCloneDefinable Language.empty Unit
      (cloneMeet preservesFalse preservesFalse) (∅ : Set (Fin 1 → Unit)) :=
    definable_of_unary_false (C := cloneMeet preservesFalse preservesFalse)
      (f := fun _ => false) ⟨rfl, rfl⟩ rfl 1 ∅
  obtain ⟨φ, hφ⟩ := (hmeet 1 ∅).mp hdef
  exact (hφ (fun _ => ())).mpr (meet_eval_true φ _)

end
