import OMAStatements.S_mo_195664

open OMA.S_mo_195664

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195664.main) := by
  classical
  intro h
  let u : Vec 1 := fun _ => 1
  have hu : simplex u := by
    constructor
    · intro i
      exact zero_lt_one
    · simp [u]
  have hS : ∀ x ∈ ({u} : Finset (Vec 1)), simplex x := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hu
  obtain ⟨T, r, hcard, hcell, _⟩ := h 1 (by decide) {u} hS u (by simp) 2 (by decide)
  have hsub : T ⊆ {u} := by
    intro w hw
    apply Finset.mem_singleton.mpr
    have hsum : ∑ i, w i = 1 := (hcell w hw).1.2
    have hzero : w 0 = 1 := by simpa only [Fin.sum_univ_one] using hsum
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hzero
  have hle := Finset.card_le_card hsub
  simp [hcard] at hle
