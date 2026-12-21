import OMAStatements.S_mo_511345
open OMA.S_mo_511345 Filter Topology Set
open scoped ContDiff

namespace OMA_Helpers

lemma flat (k : ℕ) : u ∈ m ^ k := by
  by_cases hk : k = 0
  · simp [hk]
  have h : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  let f : A := ⟨fun x => expNegInvGlue ((k : ℝ) * x),
    expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id)⟩
  have hf : f ∈ m := by
    change expNegInvGlue ((k : ℝ) * 0) = 0
    simp
  have he : f ^ k = u := by
    apply Subtype.ext
    rw [Subring.coe_pow]
    funext x
    change expNegInvGlue ((k : ℝ) * x) ^ k = expNegInvGlue x
    by_cases hx : x ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h.le hx),
        zero_pow hk, expNegInvGlue.zero_of_nonpos hx]
    have hx' := lt_of_not_ge hx
    simp only [expNegInvGlue, if_neg hx, if_neg (not_le.mpr (mul_pos h hx')),
      ← Real.exp_nat_mul]
    congr 1
    field_simp
  exact he ▸ Ideal.pow_mem_pow hf k

lemma line (F : ℝ → ℝ) (v : ℝ) (h : ∀ t : ℝ, 0 < t → F (v * t) = 0) :
    v ∈ velocities F := by
  refine ⟨fun t => v * t, (contDiff_const.mul contDiff_id).contDiffAt,
    mul_zero v, ?_, ?_⟩
  · simpa using (hasDerivAt_id' (0 : ℝ)).const_mul v
  · filter_upwards [self_mem_nhdsWithin] with t ht using h t ht

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_511345.main := by
  have hu : velocities u.val = Iic 0 := by
    ext v
    constructor
    · rintro ⟨γ, _, hz, hd, he⟩
      change v ≤ 0
      apply le_of_tendsto hd.tendsto_slope_zero_right
      filter_upwards [he, self_mem_nhdsWithin] with t ht hp
      simp only [zero_add, hz, sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hp))
        (expNegInvGlue.zero_iff_nonpos.mp ht)
    · intro hv
      exact OMA_Helpers.line _ v fun t ht =>
        expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hv ht.le)
  have hall : velocities (fun _ => 0) = univ :=
    eq_univ_of_forall fun v => OMA_Helpers.line _ v fun _ _ => rfl
  refine ⟨?_, expNegInvGlue.zero, ?_, hu, hall, ?_⟩
  · intro hn
    change ∀ᶠ x in 𝓝 (0 : ℝ), expNegInvGlue x = 0 at hn
    obtain ⟨x, hx, hp⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact (expNegInvGlue.pos_of_pos hp).ne' hx
  · intro k
    exact le_antisymm (sup_le (sup_le le_sup_left
      (Ideal.span_le.mpr (singleton_subset_iff.mpr
        (show u ∈ germZero ⊔ m ^ k from Ideal.mem_sup_right (OMA_Helpers.flat k))))) le_sup_right)
      (sup_le_sup_right le_sup_left _)
  · rw [hu, hall]
    intro he
    have h : (1 : ℝ) ∈ Iic (0 : ℝ) := he.symm ▸ mem_univ _
    exact not_le.mpr (zero_lt_one : (0 : ℝ) < 1) h
