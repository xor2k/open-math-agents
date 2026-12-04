import OMAStatements.S_mo_379144

open OMA.S_mo_379144

lemma mo379144_sign_diag (n : ℤ) : sign ((-n) * n) = sign n := by
  simp [sign, Int.even_mul]

theorem OMA.solution : type_of% @OMA.S_mo_379144.main := by
  classical
  intro K _ S b w x
  dsimp only
  unfold cap braid weighted cup
  simp only [mo379144_sign_diag, ← mul_assoc, ← Int.cast_mul,
    ← Finset.sum_mul, ← Int.cast_sum]
  apply congrArg (fun z : ℤ => (z : K) * x)
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = ∑ n : ↥S, sign (n : ℤ) * w n * (b n : ℤ) := by
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = _ := Finset.sum_coe_sort S (fun n => sign n * w n * (b n : ℤ))
