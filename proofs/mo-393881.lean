import OMAStatements.S_mo_393881

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_393881.main := by
  intro n l D _ f hf hne m hm
  let F := ∑ i, f i ^ (2 * m)
  have heval (a : Fin (n + 1) → ℚ) :
      eval a F = 0 ↔ ∀ i, eval a (f i) = 0 := by
    have hpos : 2 * m ≠ 0 := by omega
    have hn (i : Fin l) : 0 ≤ eval a (f i) ^ (2 * m) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    simp only [F, map_sum, map_pow]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)]
    simp [pow_eq_zero_iff hpos]
  refine ⟨F, ?_, ?_, fun a => and_congr_right fun _ => heval a⟩
  · obtain ⟨i, hi⟩ := hne
    intro hF
    apply hi
    apply MvPolynomial.funext
    intro a
    rw [map_zero]
    exact (heval a).mp (by rw [hF, map_zero]) i
  · rw [Nat.mul_comm (2 * m) D]
    exact IsHomogeneous.sum _ _ _ fun i _ => (hf i).pow (2 * m)
