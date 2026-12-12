import OMAStatements.S_mo_420651

namespace OMA.S_mo_420651_sol

open OMA.S_mo_420651

private lemma cornerEmbed_one : cornerEmbed 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerEmbed]

private lemma cornerEmbed_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    cornerEmbed (A * B) = cornerEmbed A * cornerEmbed B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

private lemma cornerEmbed_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    cornerEmbed (star A) = star (cornerEmbed A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerEmbed]

private lemma cornerEmbed_injective : Function.Injective cornerEmbed := by
  intro A B h
  ext i j
  fin_cases i <;> fin_cases j
  · exact congr_arg (fun M => M 0 0) h
  · exact congr_arg (fun M => M 0 2) h
  · exact congr_arg (fun M => M 2 0) h
  · exact congr_arg (fun M => M 2 2) h

private def cornerUnitaryHom :
    Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin 3) ℂ where
  toFun U := ⟨cornerEmbed U.1, by
    rw [Matrix.mem_unitaryGroup_iff, ← cornerEmbed_star, ← cornerEmbed_mul,
      Matrix.mem_unitaryGroup_iff.mp U.property, cornerEmbed_one]⟩
  map_one' := Subtype.ext cornerEmbed_one
  map_mul' U V := Subtype.ext (cornerEmbed_mul U.1 V.1)

end OMA.S_mo_420651_sol

theorem OMA.solution : type_of% @OMA.S_mo_420651.main := by
  refine ⟨⟨OMA.S_mo_420651_sol.cornerUnitaryHom, fun _ => rfl, ?_⟩, ?_⟩
  · intro U V h
    exact Subtype.ext (OMA.S_mo_420651_sol.cornerEmbed_injective (congr_arg Subtype.val h))
  · intro H V W _ _ _ _ _ ρV ρW hirr T hT heq
    have hrange : LinearMap.range T = ⊥ ∨ LinearMap.range T = ⊤ := by
      apply hirr (LinearMap.range T)
      rintro h w ⟨v, rfl⟩
      exact ⟨ρV h v, heq h v⟩
    rcases hrange with hbot | htop
    · exact (hT (LinearMap.range_eq_bot.mp hbot)).elim
    · exact LinearMap.range_eq_top.mp htop
