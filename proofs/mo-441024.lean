import OMAStatements.S_mo_441024

namespace OMA_Helpers
open OMA.S_mo_441024

lemma sq_smul {d : ℕ} (r : ℝ) (x : Fin d → ℝ) : sqNorm (r • x) = r ^ 2 * sqNorm x := by
  simp [sqNorm, Finset.mul_sum, mul_pow]

lemma sq_nonneg' {d : ℕ} (x : Fin d → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma sq_pos' {d : ℕ} (x : Fin d → ℝ) (h : x ≠ 0) : 0 < sqNorm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

lemma flow_val {k m : ℕ} (c t : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ)) :
    morseFunc c (morseFlow t p) =
      c - Real.exp (4 * t) * sqNorm p.1 + (Real.exp (4 * t))⁻¹ * sqNorm p.2 := by
  have h1 : Real.exp (2 * t) ^ 2 = Real.exp (4 * t) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Real.exp (-2 * t) ^ 2 = (Real.exp (4 * t))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  simp only [morseFunc, morseFlow, sq_smul, h1, h2]

lemma vec_zero {d : ℕ} {l : Filter ℝ} [l.NeBot] {e e' : ℝ → ℝ} (y : Fin d → ℝ)
    (h : ∀ t, e' t * e t = 1) (h' : Filter.Tendsto e' l (nhds 0))
    (hy : Filter.Tendsto (fun t => e t • y) l (nhds 0)) : y = 0 := by
  have h2 := h'.smul hy
  simp only [smul_smul, h, one_smul, smul_zero] at h2
  exact tendsto_nhds_unique tendsto_const_nhds h2

lemma exp_bot : Filter.Tendsto (fun t : ℝ => Real.exp (2 * t)) Filter.atBot (nhds 0) :=
  Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atBot (by norm_num))

lemma exp_top : Filter.Tendsto (fun t : ℝ => Real.exp (-2 * t)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))

section
variable {C : Type} [Fintype C] [DecidableEq C] {K : GradedComplex C} {f : C → ℝ}

lemma excl (h : IsDiscreteMorse K f) (α β γ : C) : ¬ (IsVStep K f α β ∧ IsVStep K f γ α) := by
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  obtain ⟨α', hne, h5, h6⟩ := K.diamond γ α β h3 h1
  have a1 : f γ < f α' := by
    by_contra hc; exact hne (h.1 γ α' α h5 (not_lt.mp hc) h3 h4)
  have a2 : f α' < f β := by
    by_contra hc; exact hne (h.2 β α' α h6 (not_lt.mp hc) h1 h2)
  linarith

lemma desc (h : IsDiscreteMorse K f) {α γ : C} (hs : IsVPathStep K f α γ) : f γ < f α := by
  obtain ⟨β, ⟨h1, h2⟩, h3, hne⟩ := hs
  by_contra hc; exact hne (h.2 β γ α h3 (by linarith) h1 h2)

lemma descT (h : IsDiscreteMorse K f) {α γ : C}
    (hs : Relation.TransGen (IsVPathStep K f) α γ) : f γ < f α := by
  induction hs with
  | single h1 => exact desc h h1
  | tail _ h1 ih => exact (desc h h1).trans ih

lemma partner_unique (h : IsDiscreteMorse K f) {α β β' : C}
    (h1 : IsVStep K f α β ∨ IsVStep K f β α) (h2 : IsVStep K f α β' ∨ IsVStep K f β' α) :
    β = β' := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact h.1 α β β' h1.1 h1.2 h2.1 h2.2
  · exact (excl h _ _ _ ⟨h1, h2⟩).elim
  · exact (excl h _ _ _ ⟨h2, h1⟩).elim
  · exact h.2 α β β' h1.1 h1.2 h2.1 h2.2

lemma partner_exists {α : C} (h : ¬ IsCritical K f α) :
    ∃ β, IsVStep K f α β ∨ IsVStep K f β α := by
  by_contra hc
  push Not at hc
  exact h ⟨fun β hβ => not_le.mp fun hl => (hc β).1 ⟨hβ, hl⟩,
    fun γ hγ => not_le.mp fun hl => (hc γ).2 ⟨hγ, hl⟩⟩

lemma not_crit {α β : C} (h : IsVStep K f α β ∨ IsVStep K f β α) : ¬ IsCritical K f β := by
  intro hc
  rcases h with h | h
  · exact absurd (hc.2 α h.1) (not_lt.mpr h.2)
  · exact absurd (hc.1 α h.1) (not_lt.mpr h.2)

lemma euler [DecidablePred (IsCritical K f)] (h : IsDiscreteMorse K f) :
    ∑ α ∈ Finset.univ.filter (fun x => IsCritical K f x), (-1 : ℤ) ^ K.dim α =
      ∑ α : C, (-1 : ℤ) ^ K.dim α := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => IsCritical K f x)]
  have key : ∀ a ∈ Finset.univ.filter (fun x => ¬ IsCritical K f x),
      ∃ β, IsVStep K f a β ∨ IsVStep K f β a := fun a ha =>
    partner_exists (Finset.mem_filter.mp ha).2
  have mem : ∀ a ha, (key a ha).choose ∈ Finset.univ.filter (fun x => ¬ IsCritical K f x) :=
    fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_crit (key a ha).choose_spec⟩
  have hz : ∑ α ∈ Finset.univ.filter (fun x => ¬ IsCritical K f x), (-1 : ℤ) ^ K.dim α = 0 := by
    refine Finset.sum_involution (fun a ha => (key a ha).choose) ?_ ?_ mem ?_
    · intro a ha
      rcases (key a ha).choose_spec with h1 | h1 <;> rw [K.face_dim _ _ h1.1] <;> ring
    · intro a ha _ he
      have h1 := (key a ha).choose_spec; rw [he] at h1
      have := K.face_dim a a (h1.elim (·.1) (·.1)); omega
    · intro a ha
      exact partner_unique h (key _ (mem a ha)).choose_spec (key a ha).choose_spec.symm
  rw [hz, add_zero]
end

lemma hit {k m : ℕ} (c ε a : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ))
    (hε : 0 < ε) (ha : ε < a) (hp : sqNorm p.1 = ε) :
    ∃! t : ℝ, 0 < t ∧ morseFunc c (morseFlow t p) = c - a := by
  have hY := sq_nonneg' p.2
  simp only [flow_val, hp]
  generalize sqNorm p.2 = Y at hY
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + 4 * ε * Y by positivity)
  have hs0 := Real.sqrt_nonneg (a ^ 2 + 4 * ε * Y)
  generalize Real.sqrt (a ^ 2 + 4 * ε * Y) = s at hs hs0
  have hsa : a ≤ s := by nlinarith [mul_nonneg hε.le hY]
  have hu : 1 < (a + s) / (2 * ε) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hu0 : 0 < (a + s) / (2 * ε) := by linarith
  refine ⟨Real.log ((a + s) / (2 * ε)) / 4, ⟨by have := Real.log_pos hu; positivity, ?_⟩, ?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.exp_log hu0]
    have : a + s ≠ 0 := by linarith
    field_simp; nlinarith
  · rintro t ⟨_, h⟩
    have hv : 0 < Real.exp (4 * t) := Real.exp_pos _
    have hq : ε * Real.exp (4 * t) ^ 2 - a * Real.exp (4 * t) - Y = 0 := by
      field_simp at h; nlinarith
    have : Real.exp (4 * t) = (a + s) / (2 * ε) := by
      rw [eq_div_iff (by positivity)]
      have h3 : (2 * ε * Real.exp (4 * t) - a - s) * (2 * ε * Real.exp (4 * t) - a + s) = 0 := by
        linear_combination 4 * ε * hq - hs
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linarith
      · have : 0 < ε * Real.exp (4 * t) := by positivity
        linarith
    rw [← this, Real.log_exp]; ring

lemma strict {k m : ℕ} (c t : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ)) (ht : 0 < t)
    (hp : p ≠ (0, 0)) : morseFunc c (morseFlow t p) < morseFunc c p := by
  rw [flow_val, morseFunc]
  have hu : 1 < Real.exp (4 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  have hv : (Real.exp (4 * t))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
  have hx := sq_nonneg' p.1
  have hy := sq_nonneg' p.2
  by_cases h1 : p.1 = 0
  · have := sq_pos' p.2 fun h2 => hp (Prod.ext h1 h2); nlinarith
  · have := sq_pos' p.1 h1; nlinarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_441024.main := by
  refine ⟨fun k m c => ⟨fun p => ?_, fun s t p => ?_, fun t p ht hp => OMA_Helpers.strict c t p ht hp⟩,
    fun k m p => ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun k m c ε a p h1 h2 h3 => OMA_Helpers.hit c ε a p h1 h2 h3,
    fun k m t p => ⟨(OMA.S_mo_441024.morseFlowDeriv k m t).hasFDerivAt, ?_⟩, ?_⟩
  · simp [OMA.S_mo_441024.morseFlow]
  · simp only [OMA.S_mo_441024.morseFlow, smul_smul, ← Real.exp_add, mul_add]
  · exact OMA_Helpers.vec_zero p.2 (fun t => by rw [← Real.exp_add]; simp) OMA_Helpers.exp_bot
      ((continuous_snd.tendsto _).comp h)
  · simpa [OMA.S_mo_441024.morseFlow, h] using
      (OMA_Helpers.exp_bot.smul_const p.1).prodMk_nhds (tendsto_const_nhds (x := (0 : Fin m → ℝ)))
  · exact OMA_Helpers.vec_zero p.1 (fun t => by rw [← Real.exp_add]; simp) OMA_Helpers.exp_top
      ((continuous_fst.tendsto _).comp h)
  · simpa [OMA.S_mo_441024.morseFlow, h] using
      (tendsto_const_nhds (x := (0 : Fin k → ℝ))).prodMk_nhds (OMA_Helpers.exp_top.smul_const p.2)
  · rw [Matrix.det_smul, Matrix.det_one, mul_one]; positivity
  · intro C _ _ K f _ h
    exact ⟨OMA_Helpers.excl h, fun α γ hs => OMA_Helpers.descT h hs,
      fun α hs => lt_irrefl _ (OMA_Helpers.descT h hs), OMA_Helpers.euler h⟩
