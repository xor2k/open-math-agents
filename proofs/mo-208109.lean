import OMAStatements.S_mo_208109

open Matrix OMA.S_mo_208109 Unitary

private theorem sum_eigenvalues_sq_eq_sum_entries_sq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i)^2 = ∑ i, ∑ j, (A i j)^2 := by
  let B : Matrix (Fin n) (Fin n) ℝ := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  let U := hA.eigenvectorUnitary
  have htrace : trace (A ^ 2) = trace (B ^ 2) := calc
    trace (A ^ 2) = trace (conjStarAlgAut ℝ _ U (B ^ 2)) := by
      rw [map_pow, ← hA.spectral_theorem]
    _ = trace (B ^ 2) := by
      rw [conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  calc
    ∑ i, (hA.eigenvalues i)^2 = trace (B ^ 2) := by
      simp [B, diagonal_pow, trace_diagonal, RCLike.ofReal_real_eq_id]
    _ = trace (A ^ 2) := htrace.symm
    _ = ∑ i, ∑ j, (A i j)^2 := by
      have hsymm := isHermitian_iff_isSymm.mp hA
      simp only [pow_two, trace, diag_apply, mul_apply]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by rw [hsymm.apply j i]

theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  have hD : (D x).IsHermitian := by
    apply IsHermitian.ext
    intro i j
    simpa [D] using dist_comm (x j) (x i)
  have hH : (H x).IsHermitian := by
    apply IsHermitian.ext
    intro i j
    simp only [H, of_apply, star_trivial, dist_comm (x j) (x i)]
  refine ⟨hD, hH, ?_⟩
  dsimp only
  rw [sum_eigenvalues_sq_eq_sum_entries_sq hD, sum_eigenvalues_sq_eq_sum_entries_sq hH]
  change (∑ i, ∑ j, H x i j) = _ ∧ _ ≤ (∑ i, ∑ j, H x i j)^2 ∧
    (∑ i, ∑ j, H x i j)^2 ≤ _
  refine ⟨rfl, ?_⟩
  let f : Fin n × Fin n → ℝ := fun p => H x p.1 p.2
  constructor
  · simpa only [Fintype.sum_prod_type, f] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := f)
        (fun p _ => sq_nonneg (dist (x p.1) (x p.2))))
  · simpa [Fintype.sum_prod_type, f, pow_two] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n × Fin n => (1 : ℝ)) f)
