import OMAStatements.S_mo_300436

open MvPolynomial OMA.S_mo_300436

-- Nicolaescu's MathOverflow answer computes the Euler class by splitting the
-- bundle into oriented planes. In the Pfaffian, each plane contributes its
-- upper entry because the first row vanishes outside its own block.
private lemma pf_first_block {k r n : ℕ} (hr : r < k) {l : List ℕ}
    (hl : ∀ b ∈ l, 2 * r + 2 ≤ b) :
    pf (torus k) (n + 1) (2 * r :: (2 * r + 1) :: l) =
      X ⟨r, hr⟩ * pf (torus k) n l := by
  simp only [pf, List.length_cons, Fin.sum_univ_succ]
  rw [Finset.sum_eq_zero]
  · have heven : (2 * r) / 2 = r := by omega
    have hodd : (2 * r + 1) / 2 = r := by omega
    have hlt : 2 * r < 2 * r + 1 := by omega
    simp [torus, heven, hodd, hr, hlt]
  · intro j _
    have hj : 2 * r + 2 ≤ l[j.val] := hl _ (List.get_mem l j)
    have hne : r ≠ l[j.val] / 2 := by omega
    simp [torus, hr, hne]

private lemma pf_consecutive_blocks (k n r : ℕ) (h : r + n ≤ k) :
    pf (torus k) n (List.range' (2 * r) (2 * n)) =
      ∏ i : Fin n, X ⟨r + i.val, by omega⟩ := by
  induction n generalizing r with
  | zero => simp [pf]
  | succ n ih =>
    have hlist : List.range' (2 * r) (2 * (n + 1)) =
        2 * r :: (2 * r + 1) :: List.range' (2 * (r + 1)) (2 * n) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        List.range'_succ, List.range'_succ]
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
    have hl : ∀ b ∈ List.range' (2 * (r + 1)) (2 * n), 2 * r + 2 ≤ b := by
      intro b hb
      have hb' := (List.mem_range'_1.mp hb).1
      omega
    rw [hlist, pf_first_block (by omega) hl, ih (r + 1) (by omega), Fin.prod_univ_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_300436.main := by
  intro k
  simpa [eulerClassPolynomial, List.range_eq_range'] using
    pf_consecutive_blocks k k 0 (by omega)
