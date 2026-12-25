import OMAStatements.S_mo_289509

open OMA.S_mo_289509

theorem OMA.solution : type_of% @OMA.S_mo_289509.main := by
  intro t n0 c c1 c2 p n k s ns A _ y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dvd_zero _
  · exact dvd_zero _
  · intro a b ha hb
    refine ⟨dvd_add ha hb, dvd_neg.mpr ha, ?_⟩
    rcases ha with ⟨ya, hya⟩
    rcases hb with ⟨yb, hyb⟩
    refine ⟨a.1 * yb + ya * b.1 + t * ya * (c : ℤ) * yb, ?_⟩
    simp only [qmul, hya, hyb]
    ring
  · constructor
    · intro hdiv a ha
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hdiv) ha
    · intro hsub
      have h : inOrder c1 (0, (c2 : ℤ)) := hsub (0, (c2 : ℤ)) (dvd_refl _)
      exact Int.natCast_dvd_natCast.mp h
  · intro a
    simp only [inOrder, Int.natCast_dvd]
    exact ⟨fun ⟨h1, h2⟩ => Nat.lcm_dvd h1 h2,
      fun h => ⟨dvd_trans (Nat.dvd_lcm_left _ _) h, dvd_trans (Nat.dvd_lcm_right _ _) h⟩⟩
  · intro B
    let M : ℕ := p * ∏ j : Fin s, ns j
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max B (M + 1))
    refine ⟨q, hq_prime, le_trans (le_max_left _ _) hq_ge, ?_⟩
    intro hp hns hdiv
    have hM_pos : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero hp)
      (Finset.prod_pos (fun j _ => Nat.pos_of_ne_zero (hns j)))
    have hle : q ≤ M := Nat.le_of_dvd hM_pos hdiv
    have hgt : M + 1 ≤ q := le_trans (le_max_right _ _) hq_ge
    omega
  · intro hkn ⟨z, hz⟩
    refine ⟨(p ^ (n - k) : ℕ) • z, ?_⟩
    rw [hz, ← mul_smul, ← pow_add, Nat.add_sub_cancel' hkn]
