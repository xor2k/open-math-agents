import OMAStatements.S_mo_97949

open OMA.S_mo_97949

lemma mo97949_adj_iff {A : Type} (u v : Fin 2 → A) :
    adj u v ↔ u 1 = v 0 := by
  constructor
  · rintro ⟨t, _, hu, hv, _⟩
    exact hu.symm.trans hv
  · intro h
    let t : Fin 3 → A := fun i =>
      if i = 0 then u 0 else if i = 1 then u 1 else v 1
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · simp [t]
    · simp [t, h10]
    · simpa [t, h10] using h
    · simp [t, h20, h21]

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  let w : Fin 2 → A := fun i => if i = 0 then u 1 else v 0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · apply (mo97949_adj_iff u w).2
    simp [w]
  · apply (mo97949_adj_iff w v).2
    simp [w, h10]
  · rintro z ⟨huz, hzv⟩
    have hz0 := (mo97949_adj_iff u z).1 huz
    have hz1 := (mo97949_adj_iff z v).1 hzv
    funext i
    fin_cases i
    · simpa [w] using hz0.symm
    · simpa [w, h10] using hz1
