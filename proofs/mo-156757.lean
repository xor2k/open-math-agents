import OMAStatements.S_mo_156757

namespace OMA.S_mo_156757.Helper

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X → E} {r : ℝ} {Z : Set X}

private lemma forward (hf : Continuous f) (hR : Realizes f r Z) :
    ∃ c : ℝ, 0 < c ∧ c < r ∧ ∃ h : X → E, Continuous h ∧
      (∀ x, h x = 0 ↔ x ∈ Z) ∧ ∀ x, c ≤ ‖f x‖ → h x = f x := by
  obtain ⟨g, hg, hgZ, b, hb, hbr, hgb⟩ := hR
  obtain ⟨c, hbc, hcr⟩ := exists_between hbr
  have hd := sub_pos.mpr hbc
  let t : X → ℝ := fun x => max 0 (min 1 ((c - ‖f x‖) / (c - b)))
  have ht : Continuous t :=
    continuous_const.max (continuous_const.min ((continuous_const.sub hf.norm).div_const _))
  let h : X → E := fun x => t x • (g x - f x) + f x
  refine ⟨c, hb.trans_lt hbc, hcr, h, (ht.smul (hg.sub hf)).add hf, ?_, ?_⟩
  · intro x
    rw [← hgZ x]
    by_cases hx : ‖f x‖ ≤ b
    · have hdiv : 1 ≤ (c - ‖f x‖) / (c - b) :=
        (one_le_div hd).mpr (by linarith)
      have ht1 : t x = 1 := by
        dsimp [t]
        rw [min_eq_left hdiv, max_eq_right zero_le_one]
      simp [h, ht1]
    · have hne : ∀ y : E, ‖y - f x‖ ≤ b → y ≠ 0 := by
        intro y hy he
        apply hx
        simpa [he] using hy
      have ht0 : 0 ≤ t x := le_max_left _ _
      have ht1 : t x ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hbound : ‖h x - f x‖ ≤ b := by
        dsimp [h]
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht0]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans (hgb x)
      exact iff_of_false (hne _ hbound) (hne _ (hgb x))
  · intro x hx
    have hdiv : (c - ‖f x‖) / (c - b) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd.le
    have ht0 : t x = 0 := max_eq_left (min_le_of_right_le hdiv)
    simp [h, ht0]

private lemma backward (hf : Continuous f) {c : ℝ} (hc : 0 < c) (hcr : c < r)
    {h : X → E} (hh : Continuous h) (hhZ : ∀ x, h x = 0 ↔ x ∈ Z)
    (hhf : ∀ x, c ≤ ‖f x‖ → h x = f x) : Realizes f r Z := by
  let ε := (r - c) / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  let t : X → ℝ := fun x => ε / (ε + ‖h x - f x‖)
  have hd : ∀ x, 0 < ε + ‖h x - f x‖ :=
    fun x => add_pos_of_pos_of_nonneg he (norm_nonneg _)
  have ht : Continuous t :=
    continuous_const.div (continuous_const.add (hh.sub hf).norm) (fun x => (hd x).ne')
  have ht0 : ∀ x, 0 < t x := fun x => div_pos he (hd x)
  refine ⟨fun x => t x • h x, ht.smul hh, ?_, ε + c, (add_pos he hc).le,
    by dsimp [ε]; linarith, ?_⟩
  · intro x
    rw [smul_eq_zero, or_iff_right (ht0 x).ne', hhZ]
  · intro x
    change ‖t x • h x - f x‖ ≤ ε + c
    by_cases hx : c ≤ ‖f x‖
    · have ht1 : t x = 1 := by
        dsimp [t]
        rw [hhf x hx, sub_self, norm_zero, add_zero, div_self he.ne']
      rw [ht1, one_smul, hhf x hx, sub_self, norm_zero]
      exact (add_pos he hc).le
    · have ht1 : t x ≤ 1 :=
        div_le_one_of_le₀ (le_add_of_nonneg_right (norm_nonneg _)) (hd x).le
      have hdiff : t x • h x - f x = t x • (h x - f x) - (1 - t x) • f x := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      rw [hdiff]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (ht0 x).le]
        dsimp [t]
        rw [div_mul_eq_mul_div, div_le_iff₀ (hd x)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he.le) he.le
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (ht0 x).le)).trans
          (not_le.mp hx).le

end OMA.S_mo_156757.Helper

theorem OMA.solution : type_of% @OMA.S_mo_156757.main := by
  intro X E _ _ _ f hf r _ Z
  refine ⟨OMA.S_mo_156757.Helper.forward hf, ?_⟩
  rintro ⟨c, hc, hcr, h, hh, hhZ, hhf⟩
  exact OMA.S_mo_156757.Helper.backward hf hc hcr hh hhZ hhf
