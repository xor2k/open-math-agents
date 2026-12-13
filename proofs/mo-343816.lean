import OMAStatements.S_mo_343816

namespace OMA.Sol_mo_343816

open OMA.S_mo_343816

private lemma solidCone_nonempty : solidCone.Nonempty := by
  refine ⟨(0, 0, 0), ?_⟩
  simp [solidCone]

private lemma solidCone_convex : Convex ℝ solidCone := by
  rintro ⟨x₁, y₁, z₁⟩ hp ⟨x₂, y₂, z₂⟩ hq a b ha hb hab
  simp only [solidCone, Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1), ?_⟩
  have hcs : x₁ * x₂ + y₁ * y₂ ≤
      Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (x₁ * y₂ - y₁ * x₂)])
  have htri : Real.sqrt ((a * x₁ + b * x₂) ^ 2 + (a * y₁ + b * y₂) ^ 2) ≤
      a * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + b * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq (a * Real.sqrt _) (b * Real.sqrt _), mul_pow a (Real.sqrt _),
      mul_pow b (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hcs (mul_nonneg ha hb)]
  linarith only [hab, htri, mul_le_mul_of_nonneg_left hp.2 ha,
    mul_le_mul_of_nonneg_left hq.2 hb]

private lemma solidCone_isCompact : IsCompact solidCone := by
  have hclosed : IsClosed solidCone := by
    have h1 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} :=
      isClosed_le continuous_const (continuous_snd.comp continuous_snd)
    have h2 : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ≤ 1 - Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)} :=
      isClosed_le (continuous_snd.comp continuous_snd)
        (continuous_const.sub (Real.continuous_sqrt.comp
          ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))))
    exact h1.inter h2
  have hbox : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine hbox.of_isClosed_subset hclosed ?_
  rintro ⟨x, y, z⟩ hp
  change 0 ≤ z ∧ z ≤ 1 - Real.sqrt (x ^ 2 + y ^ 2) at hp
  have hsq : x ^ 2 + y ^ 2 ≤ 1 := Real.sqrt_le_one.mp (by linarith)
  have hx : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).mp (by linarith [sq_nonneg y])
  have hy : |y| ≤ 1 := (sq_le_one_iff_abs_le_one y).mp (by linarith [sq_nonneg x])
  exact ⟨abs_le.mp hx, abs_le.mp hy, hp.1, hp.2.trans (sub_le_self _ (Real.sqrt_nonneg _))⟩

end OMA.Sol_mo_343816

theorem OMA.solution : type_of% @OMA.S_mo_343816.main :=
  ⟨OMA.Sol_mo_343816.solidCone_nonempty,
   OMA.Sol_mo_343816.solidCone_convex,
   OMA.Sol_mo_343816.solidCone_isCompact⟩
