import OMAStatements.S_mo_223156

namespace OMA.S_mo_223156

private theorem squares : S 2 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  let m := n / 2
  by_cases h : n % 2 = 0
  · refine ⟨m + 1, m, 1, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_⟩
    calc
      n = 2 * m := by dsimp [m]; omega
      _ = _ := by ring
  · refine ⟨m + 3, m + 2, 2, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_⟩
    calc
      n = 2 * m + 1 := by dsimp [m]; omega
      _ = _ := by ring

-- Check the signed powers on one complete set of representatives,
-- then check sums of three residues from the resulting list.
private theorem avoids_of_residues {k M : ℕ} {bad : List ℤ} (residues : List ℤ)
    (hM : 0 < M)
    (hp : ∀ i : Fin M, (i.val : ℤ) ^ k % (M : ℤ) ∈ residues ∧
      (-((i.val : ℤ) ^ k)) % (M : ℤ) ∈ residues)
    (hs : ∀ x ∈ residues, ∀ y ∈ residues, ∀ z ∈ residues,
      (x + y + z) % (M : ℤ) ∉ bad) :
    Avoids k M bad := by
  have signed_mem (x a : ℤ) (ha : a = 1 ∨ a = -1) :
      (a * x ^ k) % (M : ℤ) ∈ residues := by
    have hpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
    have hnonneg := Int.emod_nonneg x hpos.ne'
    have hlt := Int.emod_lt_of_pos x hpos
    let i : Fin M := ⟨(x % (M : ℤ)).toNat, by omega⟩
    have hi : (i.val : ℤ) = x % (M : ℤ) := Int.toNat_of_nonneg hnonneg
    have hmod : Int.ModEq (M : ℤ) x (i.val : ℤ) := by
      rw [hi]
      exact (Int.mod_modEq x (M : ℤ)).symm
    rw [((hmod.pow k).mul_left a).eq]
    rcases ha with rfl | rfl
    · simpa only [one_mul] using (hp i).1
    · simpa only [neg_one_mul] using (hp i).2
  rintro n ⟨x, y, z, a, b, c, ha, hb, hc, rfl⟩
  have hsum := ((Int.mod_modEq (a * x ^ k) (M : ℤ)).add
    (Int.mod_modEq (b * y ^ k) (M : ℤ))).add (Int.mod_modEq (c * z ^ k) (M : ℤ))
  rw [← hsum.eq]
  exact hs _ (signed_mem x a ha) _ (signed_mem y b hb) _ (signed_mem z c hc)

end OMA.S_mo_223156

theorem OMA.solution : type_of% @OMA.S_mo_223156.main := by
  open OMA.S_mo_223156 in
  refine ⟨squares, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoids_of_residues [0, 1, 8] (by decide) (by decide) (by decide)
  · exact avoids_of_residues [0, 1, 7] (by decide) (by decide) (by decide)
  · exact avoids_of_residues [0, 1, 10] (by decide) (by decide) (by decide)
  · exact avoids_of_residues [0, 1, 8] (by decide) (by decide) (by decide)
  · exact avoids_of_residues [0, 1, 12] (by decide) (by decide) (by decide)
  · exact avoids_of_residues [0, 1, 12, 17, 28] (by decide) (by decide) (by decide)
  · exact avoids_of_residues [0, 1, 6, 7, 36, 37, 42] (by decide) (by decide) (by decide)
  · exact avoids_of_residues [0, 1, 18, 19, 30, 31, 48] (by decide) (by decide) (by decide)
