import OMAStatements.S_mo_109287

/-!
Source: https://mathoverflow.net/questions/109287
Credit: @Kay0k1

Algebraic model for one decoration change over characteristic two. A square-zero correction H yields an involutive chain isomorphism for the perturbed differential D+HD+DH when HDH vanishes. No identification of geometric Floer data.
-/

theorem OMA.solution : type_of% @OMA.S_mo_109287.main := by
  intro R _ _ D H dd hh hdh E
  have two : (2 : R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
  have twice (x : R) : x+x = 0 := by rw [← two_mul, two, zero_mul]
  have inv : (1+H)*(1+H) = 1 := by
    rw [add_mul, one_mul, mul_add, mul_one, hh, add_zero, add_assoc, twice, add_zero]
  have eq : E = (1+H)*D*(1+H) := by
    dsimp [E]
    rw [add_mul, one_mul, mul_add, mul_one, add_mul, hdh, add_zero]
  refine ⟨inv, ?_, ?_⟩
  · rw [eq, mul_assoc ((1+H)*D), inv, mul_one]
  · rw [eq]
    calc
      _ = (1+H)*D*((1+H)*(1+H))*D*(1+H) := by simp only [mul_assoc]
      _ = 0 := by rw [inv, mul_one, mul_assoc (1+H) D D, dd, mul_zero, zero_mul]
