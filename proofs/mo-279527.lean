import OMAStatements.S_mo_279527

open OMA.S_mo_279527 (pileWeight)

/-- Start with one coin in each pile, then add each remaining coin to a lightest pile. -/
theorem OMA.solution : type_of% @OMA.S_mo_279527.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro w hw
    refine ⟨id, fun a b => ⟨b, rfl, ?_⟩⟩
    have hWeight (p : Fin 4) : pileWeight w id p = w p := by
      simp [pileWeight]
    simpa [hWeight] using hw a
  | succ n _ ih =>
    intro w hw
    let v : Fin n → ℝ := fun i => w i.succ
    obtain ⟨f, hf⟩ := ih v (fun i => hw i.succ)
    obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ (pileWeight v f)
      Finset.univ_nonempty
    let g : Fin (n + 1) → Fin 4 := Fin.cons p f
    have hWeight (b : Fin 4) :
        pileWeight w g b = (if p = b then w 0 else 0) + pileWeight v f b := by
      simp [pileWeight, Fin.sum_univ_succ, g, v]
    have hIncrease (a : Fin 4) : pileWeight v f a ≤ pileWeight w g a := by
      rw [hWeight]
      apply le_add_of_nonneg_left
      split
      · exact hw 0
      · exact le_rfl
    refine ⟨g, fun a b => ?_⟩
    by_cases hb : p = b
    · subst b
      refine ⟨0, by simp [g], ?_⟩
      rw [hWeight p, if_pos rfl, add_sub_cancel_left]
      exact (hp a (Finset.mem_univ a)).trans (hIncrease a)
    · obtain ⟨c, hc, hle⟩ := hf a b
      refine ⟨c.succ, by simpa [g] using hc, ?_⟩
      rw [hWeight b, if_neg hb, zero_add]
      exact hle.trans (hIncrease a)
