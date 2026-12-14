import OMAStatements.S_mo_308510

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_308510.main := by
  classical
  intro C _ _ X Y
  constructor
  intro f g
  by_contra h
  let I := Σ Z : C, X ⟶ Z
  let D : I → C := fun _ => Y
  let p (s : Set I) (i : I) : X ⟶ D i := if i ∈ s then f else g
  let F : Set I → I := fun s => ⟨∏ᶜ D, Pi.lift (f := D) (p s)⟩
  apply Function.cantor_injective F
  intro s t e
  have he : Pi.lift (f := D) (p s) = Pi.lift (f := D) (p t) :=
    eq_of_heq (Sigma.mk.inj e).2
  ext i
  have hi := congrArg (fun k : X ⟶ ∏ᶜ D => k ≫ Pi.π D i) he
  rw [Pi.lift_π, Pi.lift_π] at hi
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [p, hs, ht, h, Ne.symm h] at hi ⊢
