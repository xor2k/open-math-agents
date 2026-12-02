import OMAStatements.S_mo_366376

open OMA.S_mo_366376 (row)

private def middle : LowerSet (Fin 2) := LowerSet.Iic (0 : Fin 2)

private theorem zero_mem_middle : (0 : Fin 2) ∈ middle := by
  change (0 : Fin 2) ≤ 0
  exact le_rfl

private theorem row_bot : row (⊥ : LowerSet (Fin 2)) = middle := by
  unfold row
  have h : {x : Fin 2 | Minimal (fun y => y ∉ (⊥ : LowerSet (Fin 2))) x} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact le_antisymm (hx.2 (by simp) (Fin.zero_le x)) (Fin.zero_le x)
    · rintro rfl
      exact ⟨by simp, fun _ _ _ => Fin.zero_le _⟩
  rw [h, lowerClosure_singleton, middle]

private theorem row_middle : row middle = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨1, ⟨?_, ?_⟩, Fin.le_last x⟩
  · change ¬ (1 : Fin 2) ≤ 0
    decide
  · intro y hy _
    fin_cases y
    · exact (hy zero_mem_middle).elim
    · exact le_rfl

private theorem row_top : row (⊤ : LowerSet (Fin 2)) = ⊥ := by
  unfold row
  have h : {x : Fin 2 | Minimal (fun y => y ∉ (⊤ : LowerSet (Fin 2))) x} = ∅ := by
    ext x
    simp [Minimal]
  rw [h, lowerClosure_empty]

theorem OMA.solution : type_of% @OMA.S_mo_366376.main := by
  have bot_top : S_mo_366376.star (⊥ : LowerSet (Fin 2)) ⊤ = middle := by
    simp [S_mo_366376.star, row_bot]
  constructor
  · intro assoc
    have h := assoc ⊥ ⊤ ⊤
    rw [bot_top] at h
    have h' : (⊤ : LowerSet (Fin 2)) = ⊥ := by
      simpa [S_mo_366376.star, row_middle, row_top] using h
    have hmem : (0 : Fin 2) ∈ (⊤ : LowerSet (Fin 2)) := by simp
    simp [h'] at hmem
  · rintro ⟨e, he⟩
    have hzero : (0 : Fin 2) ∉ e := by
      intro hmem
      have h : e ⊓ middle = ⊥ := by
        simpa [S_mo_366376.star, row_bot] using he ⊥
      have hmem' : (0 : Fin 2) ∈ e ⊓ middle := ⟨hmem, zero_mem_middle⟩
      simp [h] at hmem'
    have h : e = ⊥ := by
      apply bot_unique
      intro x hx
      exact (hzero (e.lower (Fin.zero_le x) hx)).elim
    have h' : middle = (⊤ : LowerSet (Fin 2)) := by
      simpa only [h, bot_top] using he ⊤
    have hmem : (1 : Fin 2) ∈ middle := h' ▸ (show (1 : Fin 2) ∈ (⊤ : LowerSet (Fin 2)) by simp)
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) hmem
