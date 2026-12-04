import OMAStatements.S_mo_497922
open OMA.S_mo_497922

theorem OMA.solution : type_of% @OMA.S_mo_497922.main := by
  refine ⟨(1, 0), (1, 2), ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [primitive]
  · norm_num [primitive]
  · norm_num [det]
  · norm_num [det]
  intro a ha
  rcases ha with ⟨⟨hna, hx, hy⟩, hane, hext⟩
  norm_num at hx hy
  have h13 : a 1 = a 3 := by linarith
  have h02 : a 0 = a 2 := by linarith
  let b : Edges := fun i => if i = 0 ∨ i = 2 then a i else 0
  let c : Edges := fun i => if i = 0 ∨ i = 2 then 0 else a i
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have hb : nef (1, 0) (1, 2) b := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [b]
      split_ifs
      · exact hna i
      · exact le_rfl
    · norm_num [b, h02, h12, h30, h32]
    · norm_num [b, h12, h30, h32]
  have hc : nef (1, 0) (1, 2) c := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [c]
      split_ifs
      · exact le_rfl
      · exact hna i
    · norm_num [c, h13, h12, h30, h32]
    · norm_num [c, h13, h12, h30, h32]
  have hsum : b + c = a := by
    funext i
    change b i + c i = a i
    dsimp [b, c]
    split_ifs <;> simp
  obtain ⟨t, _, ht⟩ := hext b c hb hc hsum
  have ht0 : a 0 = t * a 0 := by
    simpa [b, Pi.smul_apply, smul_eq_mul] using congrFun ht (0 : Fin 4)
  have ht1 : 0 = t * a 1 := by
    simpa [b, Pi.smul_apply, smul_eq_mul] using congrFun ht (1 : Fin 4)
  have hnonzero (h0 : a 0 = 0) (h1 : a 1 = 0) : False := by
    apply hane
    funext i
    change a i = 0
    fin_cases i <;>
      first | exact h0 | exact h1 | exact h02.symm.trans h0 | exact h13.symm.trans h1
  by_cases htzero : t = 0
  · have h0 : a 0 = 0 := by simpa [htzero] using ht0
    have h1 : 0 < a 1 := lt_of_le_of_ne (hna 1) (fun h => hnonzero h0 h.symm)
    exact Or.inl ⟨h0, h02.symm.trans h0, h1, h13 ▸ h1⟩
  · have h1 : a 1 = 0 := (mul_eq_zero.mp ht1.symm).resolve_left htzero
    have h0 : 0 < a 0 := lt_of_le_of_ne (hna 0) (fun h => hnonzero h.symm h1)
    exact Or.inr ⟨h1, h13.symm.trans h1, h0, h02 ▸ h0⟩
