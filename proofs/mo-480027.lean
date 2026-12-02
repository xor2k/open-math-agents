import OMAStatements.S_mo_480027

open scoped BigOperators
open OMA.S_mo_480027

private theorem first_term : s 0 = 1 := by
  have hleast : IsLeast (Set.ofPred fun n : ℕ => 0 < n ∧ Squarefree n) 1 :=
    ⟨⟨by decide, squarefree_one⟩, fun _ hn => hn.1⟩
  simp [s, Nat.nth_zero, hleast.csInf_eq]

private theorem card_values_succ_le (R K : ℕ) :
    (values R (K + 1)).card ≤ (R + 1) ^ K := by
  classical
  let tailValue (b : Fin K → Fin (R + 1)) : ℝ :=
    Int.fract (∑ i : Fin K, (b i : ℕ) * s i.succ)
  have hsub : values R (K + 1) ⊆ Finset.univ.image tailValue := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨fun i => a i.succ, Finset.mem_univ _, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [tailValue, Fin.val_zero, first_term, mul_one]
    exact (Int.fract_intCast_add ((a 0 : ℕ) : ℤ)
      (∑ i : Fin K, (a i.succ : ℕ) * s i.succ)).symm.trans (by simp)
  calc
    (values R (K + 1)).card ≤ (Finset.univ.image tailValue).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin K → Fin (R + 1))).card := Finset.card_image_le
    _ = (R + 1) ^ K := by simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480027.main) := by
  rintro ⟨c, hc, N, h⟩
  let R := N + 1
  have hR : N ≤ R := Nat.le_succ N
  have hRpos : 0 < R := Nat.succ_pos N
  have hlower := h R R hR hR hRpos hRpos
  have hupper : ((values R (N + 1)).card : ℝ) ≤ ((R + 1 : ℕ) : ℝ) ^ N := by
    exact_mod_cast card_values_succ_le R N
  have hbase : (2 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ R + 1 by omega)
  have hcoef : 1 < c * ((R + 1 : ℕ) : ℝ) := by
    calc
      1 < c * 2 := by linarith
      _ ≤ c * ((R + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hbase (by linarith)
  change c * ((R + 1 : ℕ) : ℝ) ^ (N + 1) ≤ (values R (N + 1)).card at hlower
  rw [pow_succ', ← mul_assoc] at hlower
  have hpow : 0 < ((R + 1 : ℕ) : ℝ) ^ N := by positivity
  exact (not_lt_of_ge (hlower.trans hupper)) (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hcoef hpow)
