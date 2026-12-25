import OMAStatements.S_mo_267728
import Mathlib

open OMA.S_mo_267728

theorem OMA.solution : type_of% @OMA.S_mo_267728.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d a hd
    have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    constructor
    · intro h
      have hmul : (a + 1) * (d : ℚ) = 0 := by linarith
      have := (mul_eq_zero.mp hmul).resolve_right hd_ne
      linarith
    · intro ha; rw [ha]; ring
  · intro d a hd
    have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    constructor
    · intro h
      field_simp [hd_ne]
      linarith
    · intro ha
      rw [ha]
      field_simp [hd_ne]
      ring
  · intro d hd
    dsimp only
    refine ⟨fun h1 => by rw [h1]; norm_num, fun h2 => by rw [h2]; norm_num, fun h3 => ?_⟩
    have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
    have hd_ge3 : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast h3
    constructor
    · have : (0 : ℚ) < 2 / (d : ℚ) := div_pos (by norm_num) hd_pos
      linarith
    · have : 2 / (d : ℚ) < 1 := by
        rw [div_lt_one hd_pos]
        linarith
      linarith
  · intro n d hn hd v
    cases n with
    | zero => omega
    | succ m =>
      have hsq_sum : ∑ i : Fin (m + 1), (v i) ^ 2 =
          (∑ i : Fin m, (v ⟨i.1, by omega⟩) ^ 2) + (v ⟨m, by omega⟩) ^ 2 := by
        exact Fin.sum_univ_castSucc (fun i : Fin (m + 1) => (v i) ^ 2)
      have hsq_sum2 : ∑ i : Fin (m + 1), (v i) ^ 2 =
          (v ⟨0, by omega⟩) ^ 2 + (∑ i : Fin m, (v ⟨i.1 + 1, by omega⟩) ^ 2) := by
        exact Fin.sum_univ_succ (fun i : Fin (m + 1) => (v i) ^ 2)
      have hdecomp : chainQuad (m + 1) d v =
          -((v ⟨0, by omega⟩) ^ 2 + (v ⟨m, by omega⟩) ^ 2 +
            (∑ i : Fin m, (v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩) ^ 2) +
            (d - 2) * ∑ i : Fin (m + 1), (v i) ^ 2) := by
        unfold chainQuad
        have hdiff : ∑ i : Fin m, (v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩) ^ 2 =
            (∑ i : Fin m, (v ⟨i.1, by omega⟩) ^ 2) -
            2 * (∑ i : Fin m, v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩) +
            (∑ i : Fin m, (v ⟨i.1 + 1, by omega⟩) ^ 2) := by
          have : ∀ i : Fin m, (v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩) ^ 2 =
              (v ⟨i.1, by omega⟩) ^ 2 - 2 * (v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩) +
              (v ⟨i.1 + 1, by omega⟩) ^ 2 := fun i => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hleft : (∑ i : Fin (m + 1), (-d) * (v i) ^ 2) = (-d) * ∑ i : Fin (m + 1), (v i) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
        rw [hleft, hdiff]
        have hcross_eq : (∑ i : Fin (m + 1 - 1), v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩) =
            ∑ i : Fin m, v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ := rfl
        rw [hcross_eq]
        have h1_eq : (∑ i : Fin m, (v ⟨i.1, by omega⟩) ^ 2) + (v ⟨m, by omega⟩) ^ 2 =
            ∑ i : Fin (m + 1), (v i) ^ 2 := hsq_sum.symm
        have h2_eq : (v ⟨0, by omega⟩) ^ 2 + (∑ i : Fin m, (v ⟨i.1 + 1, by omega⟩) ^ 2) =
            ∑ i : Fin (m + 1), (v i) ^ 2 := hsq_sum2.symm
        linarith
      have hnn_diff : 0 ≤ ∑ i : Fin m, (v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hnn_sq : 0 ≤ ∑ i : Fin (m + 1), (v i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hnn_extra : 0 ≤ (d - 2) * ∑ i : Fin (m + 1), (v i) ^ 2 :=
        mul_nonneg (by linarith) hnn_sq
      refine ⟨by rw [hdecomp]; linarith [sq_nonneg (v ⟨0, by omega⟩), sq_nonneg (v ⟨m, by omega⟩)], ?_⟩
      intro hzero
      rw [hdecomp] at hzero
      have h0 : (v ⟨0, by omega⟩) ^ 2 = 0 := by
        nlinarith [sq_nonneg (v ⟨0, by omega⟩), sq_nonneg (v ⟨m, by omega⟩)]
      have hstep0 : ∑ i : Fin m, (v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩) ^ 2 = 0 := by
        nlinarith [sq_nonneg (v ⟨0, by omega⟩), sq_nonneg (v ⟨m, by omega⟩)]
      have hstep : ∀ i : Fin m, v ⟨i.1, by omega⟩ = v ⟨i.1 + 1, by omega⟩ := by
        intro i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hstep0 i
          (Finset.mem_univ i)
        have hsub0 : v ⟨i.1, by omega⟩ - v ⟨i.1 + 1, by omega⟩ = 0 := sq_eq_zero_iff.mp hi
        linarith
      have hv0 : v ⟨0, by omega⟩ = 0 := sq_eq_zero_iff.mp h0
      have hall : ∀ k (hk : k ≤ m), v ⟨k, by omega⟩ = 0 := by
        intro k hk
        induction k with
        | zero => exact hv0
        | succ k ih =>
          rw [← hstep ⟨k, by omega⟩]
          exact ih (by omega)
      funext i
      exact hall i.1 (by omega)
