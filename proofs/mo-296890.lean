import OMAStatements.S_mo_296890
import Mathlib.Tactic

namespace PfaffianProof

variable {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]

def pf (A : Matrix (Fin 4) (Fin 4) F) : F :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

set_option maxHeartbeats 8000000 in
lemma skew (A : Matrix (Fin 4) (Fin 4) F) (h : A.transpose = -A) :
    A.det = (pf A)^2 ∧ ∀ Q : Matrix (Fin 4) (Fin 4) F,
      pf (Q.transpose * A * Q) = Q.det * pf A := by
  have e (i j : Fin 4) : A j i = -A i j := congrArg (fun M => M i j) h
  have d (i : Fin 4) : A i i = 0 := by linarith [e i i]
  constructor
  · rw [Matrix.det_succ_row_zero (n := 3)]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, pf,
      d, e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3]
    ring!
  · intro Q
    rw [Matrix.det_succ_row_zero (n := 3)]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, pf,
      Matrix.mul_apply, d, e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3]
    ring!

end PfaffianProof

theorem OMA.solution : type_of% @OMA.S_mo_296890.main := by
  intro F _ _ _
  refine ⟨PfaffianProof.skew, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b r s ha hb
    dsimp only
    refine ⟨by ring, ?_⟩
    rintro rfl
    have hs := sq_nonneg s
    refine ⟨by linarith, ⟨?_, ?_⟩, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    · intro h
      exact ⟨by linarith, by linarith, sq_eq_zero_iff.mp (by linarith)⟩
    · rintro ⟨rfl, rfl, rfl⟩
      ring
    · constructor
      · intro h
        rcases le_total b a with hba | hab
        · rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
          exact ⟨sq_eq_zero_iff.mp (by linarith), Or.inr (by linarith)⟩
        · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
          exact ⟨sq_eq_zero_iff.mp (by linarith), Or.inl (by linarith)⟩
      · rintro ⟨rfl, rfl | rfl⟩
        · simp [abs_of_nonneg hb]
        · simp [abs_of_nonneg ha]
  · refine ⟨0, 0, 3, 6, le_rfl, le_rfl, by norm_num, by norm_num, ?_⟩
    norm_num
  · intro c hc
    exact ⟨c + 2, 0, 1, 0, by positivity, le_rfl, zero_lt_one, by ring⟩
  · intro n k c₁ c₂
    have h : 2 * (((n : F) - 1) * c₁ ^ 2 - 2 * (n : F) * c₂) =
        ∑ i, ∑ j, (k i - k j) ^ 2 := by
      dsimp [c₂, c₁]
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hn (i : Fin n) : 0 ≤ ∑ j, (k i - k j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨h, ?_, ?_⟩
    · have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)
      rw [← h] at hp
      linarith
    · have hz : (∑ i, ∑ j, (k i - k j) ^ 2) = 0 ↔ ∀ i j, k i = k j := by
        simp only [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i),
          Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
          Finset.mem_univ, forall_const, sq_eq_zero_iff, sub_eq_zero]
      rw [← hz, ← h]
      constructor <;> intro he <;> linarith
  · intros
    ring
  · exact ⟨4, 2, 2, by norm_num, by norm_num⟩
