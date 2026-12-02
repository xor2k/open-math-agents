import OMAStatements.S_arxiv_2308_02649
import Mathlib

open OMA.S_arxiv_2308_02649

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i hi
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  set a : Fin (2 * n) := σ i
  set b : Fin (2 * n) := σ (Fin.rev i)
  have ha_ne_rev : a ≠ Fin.rev a := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_rev] at hval
    omega
  have ha_ne_b : a ≠ b := by
    intro h
    have h1 : i = Fin.rev i := σ.injective h
    have hval := congrArg Fin.val h1
    simp only [Fin.val_rev] at hval
    omega
  have hb : b = Fin.rev a := by
    by_contra hne
    let lam : Fin (2 * n) → ℤ := fun x =>
      if x = a then 1 else if x = Fin.rev a then -1 else 0
    have hlam : lam ∈ X0 n := by
      refine ⟨0, fun j _ => ?_⟩
      dsimp [lam]
      by_cases hj1 : j = a
      · subst hj1
        simp [ha_ne_rev.symm]
      · by_cases hj2 : j = Fin.rev a
        · subst hj2
          simp [hj1]
        · have hrev1 : Fin.rev j ≠ a := fun h => hj2 (by rw [← h, Fin.rev_rev])
          have hrev2 : Fin.rev j ≠ Fin.rev a := fun h => hj1 (Fin.rev_injective h)
          simp [hj1, hj2, hrev1, hrev2]
    obtain ⟨w, hw⟩ := hσ lam hlam
    have hwi : lam a + lam b = w := hw i hi
    have hlam_i : lam a + lam b = 1 := by
      dsimp [lam]
      simp [ha_ne_b.symm, hne]
    obtain ⟨k, hk⟩ := σ.surjective (Fin.rev a)
    have hki : k ≠ i := fun h => ha_ne_rev (by
      calc a = σ i := rfl
        _ = σ k := by rw [h]
        _ = Fin.rev a := hk)
    have hk_rev_i : k ≠ Fin.rev i := fun h => hne (by dsimp only [b]; rw [← h, hk])
    let j : Fin (2 * n) := if (k : ℕ) < n then k else Fin.rev k
    have hj_lt : (j : ℕ) < n := by
      dsimp [j]
      split_ifs with hkn
      · exact hkn
      · simp only [Fin.val_rev]; omega
    have hji : j ≠ i := by
      dsimp [j]
      split_ifs
      · exact hki
      · intro h
        apply hk_rev_i
        rw [← h, Fin.rev_rev]
    have hrev_j_ne_i : Fin.rev j ≠ i := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_rev] at hval
      omega
    have hwj : lam (σ j) + lam (σ (Fin.rev j)) = w := hw j hj_lt
    have h_one_is_rev : σ j = Fin.rev a ∨ σ (Fin.rev j) = Fin.rev a := by
      dsimp [j]
      split_ifs
      · exact Or.inl hk
      · exact Or.inr (by rw [Fin.rev_rev]; exact hk)
    have hj_ne_a : σ j ≠ a := fun h => hji (σ.injective h)
    have hrevj_ne_a : σ (Fin.rev j) ≠ a := fun h => hrev_j_ne_i (σ.injective h)
    have hlam_j : lam (σ j) + lam (σ (Fin.rev j)) = -1 := by
      dsimp [lam]
      rcases h_one_is_rev with h1 | h2
      · have h_other : σ (Fin.rev j) ≠ Fin.rev a := by
          intro h
          have : j = Fin.rev j := σ.injective (h1.trans h.symm)
          have hval := congrArg Fin.val this
          simp only [Fin.val_rev] at hval
          omega
        simp [hrevj_ne_a, h1, h_other, ha_ne_rev.symm]
      · have h_other : σ j ≠ Fin.rev a := by
          intro h
          have : j = Fin.rev j := σ.injective (h.trans h2.symm)
          have hval := congrArg Fin.val this
          simp only [Fin.val_rev] at hval
          omega
        simp [hj_ne_a, h2, h_other, ha_ne_rev.symm]
    omega
  have hval := congrArg Fin.val hb
  simp only [Fin.val_rev] at hval
  omega
