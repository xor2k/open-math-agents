import OMAStatements.S_mo_237257

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_237257.main := by
  intro Ω _ μ n X c v hmem hindep hvar
  rw [variance_const_mul]
  have hsum : (fun ω => ∑ i : Fin n, X i ω) = ∑ i ∈ Finset.univ, X i := by
    ext ω
    simp
  rw [hsum, IndepFun.variance_sum (fun i _ => hmem i) (fun i _ j _ hij => hindep i j hij)]
  simp [hvar, mul_assoc]
