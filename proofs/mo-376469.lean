import OMAStatements.S_mo_376469

open OMA.S_mo_376469

lemma oma376469_hyperplane (v : ℂ × ℂ × ℂ × ℂ) (a b : ℂ)
    (h : a * v.2.2.1 + b * v.2.2.2 = 0) :
    orbit v ⊆ {w | a * w.2.2.1 + b * w.2.2.2 = 0} := by
  rintro w ⟨g, c, hc, rfl⟩
  change a * (c * v.2.2.1) + b * (c * v.2.2.2) = 0
  linear_combination c * h

lemma oma376469_not_open (v : ℂ × ℂ × ℂ × ℂ) (a b : ℂ)
    (hab : a ≠ 0 ∨ b ≠ 0) (hv : a * v.2.2.1 + b * v.2.2.2 = 0)
    (hsub : orbit v ⊆ {w | a * w.2.2.1 + b * w.2.2.2 = 0}) :
    ¬ IsOpen (orbit v) := by
  intro hopen
  obtain ⟨p, q, hpq⟩ : ∃ p q : ℂ, a * p + b * q ≠ 0 := by
    rcases hab with ha | hb
    · exact ⟨1, 0, by simpa using ha⟩
    · exact ⟨0, 1, by simpa using hb⟩
  let f : ℂ → ℂ × ℂ × ℂ × ℂ :=
    fun t => (v.1, v.2.1, v.2.2.1 + t * p, v.2.2.2 + t * q)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hmem : v ∈ orbit v := by
    refine ⟨1, 1, one_ne_zero, ?_⟩
    simp [act, Matrix.one_apply]
  have hzero : (0 : ℂ) ∈ f ⁻¹' orbit v := by
    change f 0 ∈ orbit v
    simpa [f] using hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hf) 0 hzero
  let t : ℂ := Complex.ofReal (ε / 2)
  have ht : t ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖Complex.ofReal (ε / 2)‖ < ε
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have htne : t ≠ 0 := by
    simpa [t] using (show ε / 2 ≠ 0 by linarith)
  have heq : a * (v.2.2.1 + t * p) + b * (v.2.2.2 + t * q) = 0 :=
    hsub (hball ht)
  have hprod : t * (a * p + b * q) = 0 := by
    linear_combination heq - hv
  exact (mul_ne_zero htne hpq) hprod

theorem OMA.solution : type_of% @OMA.S_mo_376469.main := by
  intro v _
  obtain ⟨a, b, hab, hv⟩ :
      ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a * v.2.2.1 + b * v.2.2.2 = 0 := by
    by_cases hz : v.2.2.1 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hz]⟩
    · exact ⟨v.2.2.2, -v.2.2.1, Or.inr (neg_ne_zero.mpr hz), by ring⟩
  have hsub := oma376469_hyperplane v a b hv
  exact ⟨⟨a, b, hab, hsub⟩, oma376469_not_open v a b hab hv hsub⟩
