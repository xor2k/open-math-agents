import OMAStatements.S_mo_404383
open OMA.S_mo_404383

theorem OMA.solution : type_of% @OMA.S_mo_404383.main := by
  let fbang : Fin 3 → Fin 3 := fun x => if x = 2 then 1 else 0
  let ffor : Fin 3 → Fin 3 := fun y => if y = 0 then 1 else 2
  refine ⟨id, id, fbang, ffor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rfl
  · intro x y
    fin_cases x <;> fin_cases y <;> decide
  · intro x y
    rfl
  · rfl
  · intro x
    fin_cases x <;> decide
  · intro h
    have h' := h 2 0
    exact (by decide : ¬ (id ((2 : Fin 3) ⇨ ffor 0) ≤ (fbang 2 ⇨ 0))) h'
  · intro h
    have h' := h 1 0
    exact (by decide : ¬ ((id (1 : Fin 3) ⇨ ffor 0) ≤ ffor (1 ⇨ 0))) h'
  · intro h
    have h' := h 2 1
    exact (by decide : ¬ ((1 : Fin 3) ⊓ fbang 2 ≤ fbang (id 1 ⊓ 2))) h'
