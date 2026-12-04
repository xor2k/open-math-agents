import OMAStatements.S_mo_368850
open OMA.S_mo_368850

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368850.main) := by
  rintro ⟨ψ, ε, hε, _, hψ, hval⟩
  let t : ℝ := ε / 2
  have ht : t ∈ Set.Ioo 0 ε := by
    constructor <;> dsimp [t] <;> linarith
  have hd : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht.1))
  have hden : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-t)) t := by
    simpa only [Pi.sub_def, Pi.neg_apply, id_eq, mul_neg, mul_one, zero_sub, neg_neg] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t).neg.exp
  have hquot : HasDerivAt (fun x : ℝ => x / (1 - Real.exp (-x)))
      ((1 - Real.exp (-t) - t * Real.exp (-t)) / (1 - Real.exp (-t)) ^ 2) t := by
    simpa only [Pi.div_def, id_eq, one_mul] using (hasDerivAt_id t).div hden hd.ne'
  have heq : ψ =ᶠ[nhds t] (fun x : ℝ => x / (1 - Real.exp (-x))) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact hval x hx
  have hsame := (hψ t ht).unique (hquot.congr_of_eventuallyEq heq)
  have hneg : integrand₁ 0 t =
      -((1 - Real.exp (-t) - t * Real.exp (-t)) / (1 - Real.exp (-t)) ^ 2) := by
    simp [integrand₁, Real.log_exp]
    field_simp [hd.ne']
    <;> ring
  have hmul : (1 + t) * Real.exp (-t) < 1 := by
    calc
      (1 + t) * Real.exp (-t) < Real.exp t * Real.exp (-t) :=
        mul_lt_mul_of_pos_right (by simpa only [add_comm 1 t] using Real.add_one_lt_exp ht.1.ne') (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos : 0 < (1 - Real.exp (-t) - t * Real.exp (-t)) / (1 - Real.exp (-t)) ^ 2 := by
    apply div_pos _ (pow_pos hd 2)
    linarith only [hmul]
  rw [hneg] at hsame
  linarith
