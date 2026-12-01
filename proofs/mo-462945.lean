import OMAStatements.S_mo_462945

open OMA.S_mo_462945

universe u v

section

variable {S : Type v} {arity : S → ℕ} {n : ℕ}
    {valid : Model.{u, v} arity n → Prop}

/-- A homomorphism carries evaluation to evaluation at the image of the argument. -/
private theorem eval_natural (A : Free valid 1) (t : A.model.carrier)
    {X Y : Model.{u, v} arity n} (hX : valid X) (hY : valid Y)
    (φ : Hom X Y) (x : X.carrier) :
    φ.map (eval A t X hX x) = eval A t Y hY (φ.map x) := by
  let ψ := A.lift X hX (fun _ => x)
  let composite : Hom A.model Y :=
    { map := fun z => φ.map (ψ.map z)
      op := by
        intro s z
        rw [ψ.op, φ.op]
      input := by
        intro i z
        rw [ψ.input, φ.input] }
  have heq : composite = A.lift Y hY (fun _ => φ.map x) := by
    apply A.lift_unique
    intro j
    exact congrArg φ.map (A.lift_gen X hX (fun _ => x) j)
  exact congrArg (fun f : Hom A.model Y => f.map t) heq

private theorem eval_gen (A : Free valid 1) (t : A.model.carrier) :
    eval A t A.model A.isValid (A.gen 0) = t := by
  let identity : Hom A.model A.model :=
    { map := id
      op := fun _ _ => rfl
      input := fun _ _ => rfl }
  have heq : identity = A.lift A.model A.isValid (fun _ => A.gen 0) := by
    apply A.lift_unique
    intro j
    exact congrArg A.gen (Subsingleton.elim j 0)
  exact congrArg (fun f : Hom A.model A.model => f.map t) heq.symm

/-- Naturality at the lift of a single generator recovers the operation at any argument. -/
private theorem apply_eq_eval (A : Free valid 1) (η : Operation valid)
    (t : A.model.carrier) (ht : η.apply A.model A.isValid (A.gen 0) = t)
    (X : Model.{u, v} arity n) (hX : valid X) (x : X.carrier) :
    η.apply X hX x = eval A t X hX x := by
  have h := η.natural A.model X A.isValid hX (A.lift X hX (fun _ => x)) (A.gen 0)
  rw [ht, A.lift_gen] at h
  exact h.symm

private theorem operation_eq {η θ : Operation valid} (h : η.apply = θ.apply) : η = θ := by
  cases η
  cases θ
  cases h
  rfl

end

theorem OMA.solution : type_of% @OMA.S_mo_462945.main := by
  intro S arity n valid F t
  constructor
  · intro h
    let η : Operation valid :=
      { apply := eval (F 1) t
        preserves := by
          intro X hX s x
          let A := F (arity s)
          let φ := A.lift X hX x
          have hgen (j : Fin (arity s)) : φ.map (A.gen j) = x j :=
            A.lift_gen X hX x j
          have hop : φ.map (A.model.op s A.gen) = X.op s x := by
            rw [φ.op, funext hgen]
          calc
            eval (F 1) t X hX (X.op s x) =
                φ.map (eval (F 1) t A.model A.isValid (A.model.op s A.gen)) := by
              rw [eval_natural (F 1) t A.isValid hX φ, hop]
            _ = φ.map (A.model.op s (fun j => eval (F 1) t A.model A.isValid (A.gen j))) :=
              congrArg φ.map (h s)
            _ = X.op s (fun j => eval (F 1) t X hX (x j)) := by
              rw [φ.op]
              apply congrArg (X.op s)
              funext j
              rw [eval_natural (F 1) t A.isValid hX φ, hgen]
        natural := fun _ _ hX hY φ x => eval_natural (F 1) t hX hY φ x }
    refine ⟨η, eval_gen (F 1) t, ?_⟩
    intro θ hθ
    apply operation_eq
    funext X hX x
    exact apply_eq_eval (F 1) θ t hθ X hX x
  · rintro ⟨η, hη, _⟩ s
    let A := F (arity s)
    change eval (F 1) t A.model A.isValid (A.model.op s A.gen) =
      A.model.op s (fun j => eval (F 1) t A.model A.isValid (A.gen j))
    simp only [← apply_eq_eval (F 1) η t hη]
    exact η.preserves A.model A.isValid s A.gen
