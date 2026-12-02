import OMAStatements.S_mo_429378

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_429378.main := by
  intro ε hε
  classical
  let δ : ℝ := ε / 27
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbound := triangleRemovalBound_pos hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / triangleRemovalBound δ)
  refine ⟨max 1 K, ?_⟩
  intro n hn A hAn hA hfree
  let m := 6 * n + 3
  obtain ⟨G, _, hGcard, hGlinear⟩ :=
    ruzsaSzemerediNumber_spec (α := Fin m)
  have hAroth : A.card ≤ rothNumberNat n := hfree.le_addRothNumber hAn
  have hlower : (2 * n + 1) * A.card ≤ (G.cliqueFinset 3).card := by
    rw [hGcard]
    exact (Nat.mul_le_mul_left _ hAroth).trans (rothNumberNat_le_ruzsaSzemerediNumberNat n)
  have hlower' : (2 * (n : ℝ) + 1) * A.card ≤ (G.cliqueFinset 3).card := by
    exact_mod_cast hlower
  have hn1 : 1 ≤ n := (le_max_left 1 K).trans hn
  have hm : (m : ℝ) = 3 * (2 * (n : ℝ) + 1) := by
    dsimp [m]
    push_cast
    ring
  have hm9 : (m : ℝ) ≤ 9 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hmpos : (0 : ℝ) < m := by dsimp [m]; positivity
  have hfar : G.FarFromTriangleFree δ := by
    apply hGlinear.edgeDisjointTriangles.farFromTriangleFree
    simp only [Fintype.card_fin, Nat.cast_pow]
    calc
      δ * (m : ℝ) ^ 2 ≤ δ * (m * (9 * n)) := by
        rw [sq]
        gcongr
      _ = (2 * (n : ℝ) + 1) * (ε * n) := by rw [hm]; dsimp [δ]; ring
      _ ≤ (2 * (n : ℝ) + 1) * A.card :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ (G.cliqueFinset 3).card := hlower'
  have htri := hfar.le_card_cliqueFinset
  rw [Fintype.card_fin] at htri
  have hupper : (G.cliqueFinset 3).card ≤ m ^ 2 := by
    have hedge : G.edgeFinset.card ≤ m ^ 2 :=
      card_edgeFinset_le_card_choose_two.trans (by simpa using Nat.choose_le_pow m 2)
    rw [hGlinear.card_edgeFinset] at hedge
    omega
  have hupper' : ((G.cliqueFinset 3).card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hupper
  have hKm : K ≤ m := ((le_max_right 1 K).trans hn).trans (by dsimp [m]; omega)
  have hlarge : 1 < triangleRemovalBound δ * (m : ℝ) := by
    rw [mul_comm, ← div_lt_iff₀ hbound]
    exact hK.trans_le (by exact_mod_cast hKm)
  have hcontr := mul_lt_mul_of_pos_right hlarge (sq_pos_of_pos hmpos)
  nlinarith only [htri, hupper', hcontr]
