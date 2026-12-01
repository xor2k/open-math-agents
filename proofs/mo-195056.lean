import OMAStatements.S_mo_195056

open OMA.S_mo_195056

-- As Alex Degtyarev observes on MathOverflow, the hypothesis allows α = 0.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195056.main) := by
  intro h
  have : PathConnectedSpace Unit :=
    ⟨⟨()⟩, fun x y => by rw [Subsingleton.elim x y]⟩
  let α : Cochain Unit 1 := 0
  let β : Cochain Unit (1 + 0) := fun _ => 1
  have hcup : cup α β = 0 := by
    funext s
    simp [cup, α]
  obtain ⟨γ, hγ⟩ := h Unit 0 α β hcup
  let s : Simplex Unit (1 + 0) := ContinuousMap.const _ ()
  have heval := congrFun hγ s
  simp [cup, α, β] at heval
