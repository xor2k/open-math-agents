import OMAStatements.S_mo_270169
import Mathlib

open OMA.S_mo_270169

theorem OMA.solution : type_of% @OMA.S_mo_270169.main := by
  have hcs : ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ),
      H.trace ^ 2 ≤ (n : ℝ) * frobSq n H := fun n H => by
    have hdiag_le : (∑ i : Fin n, (H i i) ^ 2) ≤ frobSq n H := by
      unfold frobSq
      exact Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := fun j : Fin n => (H i j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hdiag_cs : H.trace ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (H i i) ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (H i i - H j j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsub : ∀ i j : Fin n, (H i i - H j j) ^ 2 =
          (H i i) ^ 2 - 2 * (H i i * H j j) + (H j j) ^ 2 := fun i j => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hnn
      have h1 : (∑ i : Fin n, ∑ _j : Fin n, (H i i) ^ 2) = (n : ℝ) * ∑ i : Fin n, (H i i) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have h2 : (∑ _i : Fin n, ∑ j : Fin n, (H j j) ^ 2) = (n : ℝ) * ∑ j : Fin n, (H j j) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * (H i i * H j j)) = 2 * H.trace ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [Matrix.trace]; simp [Matrix.diag_apply]; ring
      linarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Frobenius-trace Cauchy-Schwarz and scalar-identity rigidity
    intro n H
    refine ⟨hcs n H, fun hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    constructor
    · intro heq
      set c : ℝ := H.trace / (n : ℝ)
      have hvar : frobSq n (H - c • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
        have hsum_eq : frobSq n (H - c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
            frobSq n H - 2 * c * H.trace + (n : ℝ) * c ^ 2 := by
          unfold frobSq
          have hrow : ∀ i : Fin n, (∑ j : Fin n, ((H - c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) ^ 2) =
              (∑ j : Fin n, (H i j) ^ 2) - 2 * c * H i i + c ^ 2 := fun i => by
            have hpt : ∀ j : Fin n, ((H - c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) ^ 2 =
                (H i j) ^ 2 + (if i = j then -2 * c * H i i + c ^ 2 else 0) := fun j => by
              by_cases hij : i = j
              · subst hij; simp; ring
              · simp [hij]
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
            ring
          simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Matrix.trace]; simp [Matrix.diag_apply]
        rw [hsum_eq]; dsimp only [c]; field_simp [hn_pos.ne']; linarith
      refine ⟨c, ?_⟩
      ext i j
      have hi := Finset.single_le_sum
        (f := fun i' : Fin n => ∑ j' : Fin n, ((H - c • (1 : Matrix (Fin n) (Fin n) ℝ)) i' j') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hj := Finset.single_le_sum
        (f := fun j' : Fin n => ((H - c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hsq0 : ((H - c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) ^ 2 = 0 :=
        le_antisymm (by unfold frobSq at hvar; linarith) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · rintro ⟨c, rfl⟩
      have htr : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = (n : ℝ) * c := by
        rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
      have hf : frobSq n (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = (n : ℝ) * c ^ 2 := by
        unfold frobSq
        have hrow : ∀ i : Fin n, (∑ j : Fin n, ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) ^ 2) = c ^ 2 :=
          fun i => by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [htr, hf]; ring
  · -- (2) Bakry-Émery CD(K, n) inequality
    intro n K H v ricV hn hric
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiv : H.trace ^ 2 / (n : ℝ) ≤ frobSq n H :=
      (div_le_iff₀ hn_pos).mpr (by linarith [hcs n H])
    linarith
  · -- (3) Curvature-dimension monotonicity CD(K, N) -> CD(K', N')
    intro K K' N N' Δu Γu Γ2u hK hN hNN' hΓ hcd
    have h1 : Δu ^ 2 / N' ≤ Δu ^ 2 / N :=
      div_le_div_of_nonneg_left (sq_nonneg Δu) hN hNN'
    have h2 : K' * Γu ≤ K * Γu := mul_le_mul_of_nonneg_right hK hΓ
    linarith
  · -- (4) Sharpness on Euclidean R^n with H = I_n
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hf : frobSq n 1 = (n : ℝ) := by
      unfold frobSq
      have hrow : ∀ i : Fin n, (∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2) = 1 :=
        fun i => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have htr : (1 : Matrix (Fin n) (Fin n) ℝ).trace = (n : ℝ) := by
      rw [Matrix.trace_one, Fintype.card_fin]
    exact ⟨by rw [hf, htr]; field_simp [hn_pos.ne'], hf⟩
  · -- (5) Sphere lower-bound instance CD((n-1)k, n)
    intro n k H v hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiv : H.trace ^ 2 / (n : ℝ) ≤ frobSq n H :=
      (div_le_iff₀ hn_pos).mpr (by linarith [hcs n H])
    linarith
