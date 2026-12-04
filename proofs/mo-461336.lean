import OMAStatements.S_mo_461336

open OMA.S_mo_461336

theorem OMA.solution : type_of% @OMA.S_mo_461336.main := by
  intro n hn
  let a : ℝ := (n : ℝ)⁻¹
  let p : Fin n → Fin n → ℝ := fun i j => if i = j then a else 0
  let q : Fin n → Fin n → ℝ := fun _ _ => a * a
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : 1 < (n : ℝ) := by
    exact_mod_cast (show 1 < n by omega)
  have ha : 0 < a := inv_pos.mpr (by linarith)
  have hna : (n : ℝ) * a = 1 := mul_inv_cancel₀ hn0
  have hpr (i : Fin n) : row p i = a := by
    simp [row, p]
  have hpc (j : Fin n) : col p j = a := by
    simp [col, p]
  have hqs : (∑ _ : Fin n, a * a) = a := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, hna, one_mul]
  have hqr (i : Fin n) : row q i = a := hqs
  have hqc (j : Fin n) : col q j = a := hqs
  have hs : (∑ _ : Fin n, a) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using hna
  have hprob (δ : ℝ) : probable p δ = probable q δ := by
    simp only [probable, hpc, hqc]
  have hdiv : a / (a * a) = (n : ℝ) := by
    dsimp [a]
    field_simp <;> ring
  have hpterm (i j : Fin n) :
      p i j * Real.log (p i j / (row p i * col p j)) =
        if i = j then a * Real.log (n : ℝ) else 0 := by
    rw [hpr, hpc]
    by_cases hij : i = j
    · simp only [p, if_pos hij, hdiv]
    · simp [p, hij]
  have hpinfo : mutualInfo p = Real.log (n : ℝ) := by
    unfold mutualInfo
    simp_rw [hpterm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, hna, one_mul]
  have hqinfo : mutualInfo q = 0 := by
    simp [mutualInfo, hqr, hqc, q, div_self (mul_ne_zero ha.ne' ha.ne')]
  refine ⟨p, q, ?_, ?_, ?_, fun i => ⟨hpr i, hqr i⟩,
    fun j => ⟨hpc j, hqc j⟩, hprob, ?_, hpinfo, hqinfo, ?_⟩
  · intro i j
    constructor
    · by_cases hij : i = j <;> simp [p, hij, ha.le]
    · exact mul_nonneg ha.le ha.le
  · change (∑ i, row p i) = 1
    simpa only [hpr] using hs
  · change (∑ i, row q i) = 1
    simpa only [hqr] using hs
  · intro δ ε
    rw [hprob δ]
  · rw [hpinfo, hqinfo]
    exact (Real.log_pos hn1).ne'
