import OMAStatements.S_arxiv_2502_16227

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main := by
  intro n _ _ E _ _ y _ _ _ hE b
  let Φ : ZMod n → ℂ := fun j => (y j : ℂ)
  have h1 : ∑ j, Φ j * ZMod.dft b j = ∑ k, b k * ZMod.dft Φ k := by
    simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm k j]
    ring
  have h2 : ∑ k, b k * ZMod.dft Φ k = ∑ k, ZMod.dft Φ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [b]
    split_ifs with hk
    · simp [Φ, hE k hk]
    · ring
  have h3 : ∑ k, ZMod.dft Φ k = (n : ℂ) * Φ 0 := by
    rw [← ZMod.dft_apply_zero (ZMod.dft Φ), ZMod.dft_dft]
    simp [smul_eq_mul]
  exact (h1.trans (h2.trans h3)).symm
