import OMAStatements.S_arxiv_1810_10402

open OMA.S_arxiv_1810_10402

private theorem tracePotential_rotate {R : Type*} [CommRing R] {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) R) :
    tracePotential A B C = tracePotential B C A := by
  simp only [tracePotential, mul_sub, Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle B C A, Matrix.trace_mul_cycle A C B]

private theorem tracePotential_constant {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) ℂ) :
    tracePotential (constantMatrix A) (constantMatrix B) (constantMatrix C) =
      Polynomial.C (tracePotential A B C) := by
  simp only [tracePotential, constantMatrix, ← map_mul, ← map_sub]
  exact (AddMonoidHom.map_trace Polynomial.C _).symm

private theorem coeff_tracePotential {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (tracePotential (constantMatrix A + (Polynomial.X : Polynomial ℂ) • constantMatrix D)
      (constantMatrix B) (constantMatrix C)).coeff 1 = tracePotential D B C := by
  have h :
      tracePotential (constantMatrix A + (Polynomial.X : Polynomial ℂ) • constantMatrix D)
        (constantMatrix B) (constantMatrix C) =
      tracePotential (constantMatrix A) (constantMatrix B) (constantMatrix C) +
        Polynomial.X * tracePotential (constantMatrix D) (constantMatrix B) (constantMatrix C) := by
    simp only [tracePotential, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
  rw [h, tracePotential_constant, tracePotential_constant]
  simp

private theorem commute_iff_tracePotential {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    Commute U V ↔ ∀ D : Matrix (Fin n) (Fin n) ℂ, tracePotential D U V = 0 := by
  change U * V = V * U ↔ _
  rw [Matrix.ext_iff_trace_mul_left]
  simp only [tracePotential, mul_sub, Matrix.trace_sub, sub_eq_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_10402.main := by
  intro n A B C
  have critical_iff : IsCritical A B C ↔ ∀ D : Matrix (Fin n) (Fin n) ℂ,
      tracePotential D B C = 0 ∧ tracePotential D C A = 0 ∧ tracePotential D A B = 0 := by
    unfold IsCritical
    apply forall_congr'
    intro D
    dsimp only
    let d := (Polynomial.X : Polynomial ℂ) • constantMatrix D
    rw [tracePotential_rotate (constantMatrix A) (constantMatrix B + d) (constantMatrix C),
      ← tracePotential_rotate (constantMatrix C + d) (constantMatrix A) (constantMatrix B)]
    simp only [d, coeff_tracePotential]
  rw [critical_iff, show Commute A C ↔ Commute C A from ⟨Commute.symm, Commute.symm⟩]
  simp only [commute_iff_tracePotential]
  exact ⟨fun h => ⟨fun D => (h D).2.2, fun D => (h D).1, fun D => (h D).2.1⟩,
    fun ⟨hAB, hBC, hCA⟩ D => ⟨hBC D, hCA D, hAB D⟩⟩
