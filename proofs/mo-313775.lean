import OMAStatements.S_mo_313775

open OMA.S_mo_313775 WeierstrassCurve

namespace GaussianHelper

lemma parts (z : ℂ) (hz : z ∈ K) :
    ∃ a b : ℚ, z.re = a ∧ z.im = b := by
  unfold K at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = Complex.I := hx
    exact ⟨0, 1, by simp⟩
  | algebraMap q => exact ⟨q, 0, by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨a,b,ha,hb⟩ := ih
    obtain ⟨c,d,hc,hd⟩ := jh
    exact ⟨a+c,b+d,by simp [ha,hb,hc,hd]⟩
  | inv x _ ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    exact ⟨a/(a*a+b*b),-b/(a*a+b*b),
      by simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply,ha,hb]⟩
  | mul x y _ _ ih jh =>
    obtain ⟨a,b,ha,hb⟩ := ih
    obtain ⟨c,d,hc,hd⟩ := jh
    exact ⟨a*c-b*d,a*d+b*c,by simp [ha,hb,hc,hd]⟩

lemma negY (x y : ℂ) : EC.negY x y = -y := by
  simp [Affine.negY, EC, E, baseChange, WeierstrassCurve.map]

lemma weber_le : weberField ≤ K := by
  refine sup_le le_rfl (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨x,y,⟨h,hh⟩,rfl⟩
  rw [two_smul, ← eq_neg_iff_add_eq_zero, Affine.Point.neg_some] at hh
  have he : y = EC.negY x y := (Affine.Point.some.inj hh).2
  rw [negY] at he
  have hy : y = 0 := by linear_combination he / 2
  have eq := (Affine.equation_iff ..).mp h.1
  norm_num [EC, E, baseChange, WeierstrassCurve.map, hy] at eq
  have hp : x * (x^2 - 2) = 0 := by linear_combination -eq
  rcases mul_eq_zero.mp hp with hx | hx
  · simp [hx]
  · rw [sub_eq_zero.mp hx]
    simpa using K.add_mem K.one_mem K.one_mem

end GaussianHelper

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313775.main) := by
  intro he
  let x : ℂ := ↑(Real.sqrt 2)
  have hx : x^2 = 2 := by
    unfold x
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h : EC.Nonsingular x 0 := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    norm_num [EC, E, baseChange, WeierstrassCurve.map, pow_succ x 2, hx]
    <;> ring
  have ht : affineTwoTorsion x 0 := by
    refine ⟨h, ?_⟩
    rw [two_smul, ← eq_neg_iff_add_eq_zero, Affine.Point.neg_some]
    simp [EC, E, baseChange, WeierstrassCurve.map]
  have hm : x ∈ torsionField :=
    (le_sup_right : _ ≤ torsionField) (IntermediateField.subset_adjoin _ _ ⟨x,0,ht,Or.inl rfl⟩)
  rw [he] at hm
  obtain ⟨a,_,ha,_⟩ := GaussianHelper.parts x (GaussianHelper.weber_le hm)
  exact irrational_sqrt_two ⟨a, ha.symm⟩
