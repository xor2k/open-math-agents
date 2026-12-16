import OMAStatements.S_mo_287850

namespace OMA.S_mo_287850

open Filter Topology

private lemma at_zero {R : Type*} [NormedCommRing R] (a : R) (f : ℕ → R) :
    defect a f 0 = a * f 0 := by
  simp [defect, rankOne]
  ring

private lemma at_other {R : Type*} [NormedCommRing R] (a : R) (f : ℕ → R)
    {n : ℕ} (hn : n ≠ 0) : defect a f n = f n := by
  simp [defect, rankOne, hn]

private lemma inj_defect {R : Type*} [NormedCommRing R] {a : R}
    (h : Function.Injective (a * ·)) : Function.Injective (defect a) := by
  intro f g e
  funext n
  by_cases hn : n = 0
  · subst n
    apply h
    simpa only [at_zero] using congrFun e 0
  · simpa only [at_other a _ hn] using congrFun e n

private lemma closed_mul {R : Type*} [NormedCommRing R] {a : R}
    (h : IsClosed (Set.range (defect a))) : IsClosed (Set.range (a * ·)) := by
  have he : (Function.const ℕ) ⁻¹' (Set.range (defect a)) = Set.range (a * ·) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f 0, ?_⟩
      simpa only [at_zero, Function.const_apply] using congrFun hf 0
    · rintro ⟨y, rfl⟩
      refine ⟨Function.update (Function.const ℕ (a * y)) 0 y, ?_⟩
      funext n
      by_cases hn : n = 0
      · subst n
        simp [at_zero]
      · simp [at_other a _ hn, hn]
  rw [← he]
  exact h.preimage (continuous_pi fun _ => continuous_id)

private lemma first_part (p : ℕ) [Fact p.Prime] :
    ∃ a : C(OnePoint ℕ, ℚ_[p]), Function.Injective (defect a) ∧
      ¬ IsClosed (Set.range (defect a)) := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hl : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  let g : C(OnePoint ℕ, ℚ_[p]) :=
    OnePoint.continuousMapMkNat (fun n => (p : ℚ_[p]) ^ n) 0
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hl)
  have hg : Function.Injective (g * ·) := by
    intro u v e
    apply DFunLike.coe_injective
    apply OnePoint.denseRange_coe.equalizer u.continuous v.continuous
    funext n
    exact mul_left_cancel₀ (pow_ne_zero n hp)
      (congrArg (fun f : C(OnePoint ℕ, ℚ_[p]) => f (n : OnePoint ℕ)) e)
  refine ⟨g * g, inj_defect ?_, ?_⟩
  · intro u v e
    change g * g * u = g * g * v at e
    rw [mul_assoc, mul_assoc] at e
    exact hg (hg e)
  intro hc
  let f (N : ℕ) : C(OnePoint ℕ, ℚ_[p]) :=
    OnePoint.continuousMapMkNat (fun n => if n < N then ((p : ℚ_[p]) ^ n)⁻¹ else 0) 0 (by
      apply tendsto_atTop_of_eventually_const (i₀ := N)
      intro n hn
      simp [not_lt.mpr hn])
  have ht : Tendsto (fun N => g * g * f N) atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hl)
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    cases x with
    | infty =>
      change ‖(0 : ℚ_[p]) * 0 * 0 - 0‖ ≤ _
      simp only [mul_zero, sub_zero, norm_zero]
      positivity
    | coe n =>
      change ‖(p : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ n *
        (if n < N then ((p : ℚ_[p]) ^ n)⁻¹ else 0) - (p : ℚ_[p]) ^ n‖ ≤ _
      split
      · rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hp), mul_one, sub_self, norm_zero]
        positivity
      · rename_i hn
        rw [mul_zero, zero_sub, norm_neg, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg _) hl.le (not_lt.mp hn)
  obtain ⟨u, hu⟩ := (closed_mul hc).mem_of_tendsto ht
    (Eventually.of_forall fun N => ⟨f N, rfl⟩)
  have he : g * u = 1 := by
    apply hg
    change g * (g * u) = g * 1
    rw [← mul_assoc, mul_one]
    exact hu
  have hz := congrArg (fun v : C(OnePoint ℕ, ℚ_[p]) => v OnePoint.infty) he
  change (0 : ℚ_[p]) * u OnePoint.infty = 1 at hz
  exact zero_ne_one ((zero_mul _).symm.trans hz)

private lemma second_part (p : ℕ) [Fact p.Prime] :
    ∃ a : ℤ_[p], Function.Injective (defect a) ∧ ¬ Function.Surjective (defect a) := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨(p : ℤ_[p]), inj_defect (mul_right_injective₀ hp), ?_⟩
  intro hs
  obtain ⟨f, hf⟩ := hs (Function.const ℕ (1 : ℤ_[p]))
  have h0 := congrFun hf 0
  rw [at_zero, Function.const_apply] at h0
  have hlt : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p, ← Padic.norm_p]
    exact Padic.norm_p_lt_one
  apply (lt_irrefl (1 : ℝ))
  calc
    (1 : ℝ) = ‖(1 : ℤ_[p])‖ := norm_one.symm
    _ = ‖(p : ℤ_[p]) * f 0‖ := by rw [h0]
    _ ≤ ‖(p : ℤ_[p])‖ * ‖f 0‖ := norm_mul_le _ _
    _ ≤ ‖(p : ℤ_[p])‖ * 1 :=
      mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
    _ < 1 := by rwa [mul_one]

end OMA.S_mo_287850

theorem OMA.solution : type_of% @OMA.S_mo_287850.main := by
  intro p _
  exact ⟨OMA.S_mo_287850.first_part p, OMA.S_mo_287850.second_part p⟩
