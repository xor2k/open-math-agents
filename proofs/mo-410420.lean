import OMAStatements.S_mo_410420
open OMA.S_mo_410420

theorem OMA.solution : type_of% @OMA.S_mo_410420.main := by
  intro Γ A B C
  refine ⟨{
    toFun := fun d γ x y => d ⟨⟨γ, x⟩, y⟩
    invFun := fun f p => f p.1.1 p.1.2 p.2
    left_inv := ?_
    right_inv := ?_
  }, ?_, ?_⟩
  · intro d
    funext p
    rcases p with ⟨⟨γ, x⟩, y⟩
    rfl
  · intro f
    rfl
  · intros
    rfl
  · intro d
    refine ⟨fun Δ σ c δ => d ⟨⟨σ δ, (c δ).1⟩, (c δ).2⟩, ?_, ?_⟩
    · intro Δ σ a b δ
      rfl
    · intro elim h
      funext Δ σ c δ
      exact h Δ σ (fun i => (c i).1) (fun i => (c i).2) δ
