import OMAStatements.S_mo_373344

open OMA.S_mo_373344

theorem OMA.solution : type_of% @OMA.S_mo_373344.main := by
  let H : ℝ → ℝ := fun p => p - Real.sin p
  let F : ℝ → Phase → Phase := fun t x => (x.1 + t * (1 - Real.cos x.2), x.2)
  have hH (p : ℝ) : deriv H p = 1 - Real.cos p :=
    ((hasDerivAt_id p).sub (Real.hasDerivAt_sin p)).deriv
  have hp (n : ℕ) :
      Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 ∧
        Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, Real.cos_add,
        ih.1, ih.2, Real.sin_two_pi, Real.cos_two_pi]
      norm_num
  have hncompact (K : Set ℝ)
      (hm : ∀ n : ℕ, (n : ℝ) * (2 * Real.pi) ∈ K) : ¬ IsCompact K := by
    intro hk
    obtain ⟨b, hb⟩ := hk.bddAbove
    have hpos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    obtain ⟨n, hn⟩ := exists_nat_gt (b / (2 * Real.pi))
    exact (not_lt_of_ge (hb (hm n))) ((div_lt_iff₀ hpos).mp hn)
  have hf (n : ℕ) (t : ℝ) :
      F t (0, (n : ℝ) * (2 * Real.pi)) = (0, (n : ℝ) * (2 * Real.pi)) := by
    simp [F, (hp n).2]
  have he (n : ℕ) : (0, (n : ℝ) * (2 * Real.pi)) ∈ ends F := by
    have hz : (0, (n : ℝ) * (2 * Real.pi)) ∈ fiber := rfl
    exact ⟨⟨_, hz, hf n 1⟩, hz⟩
  have ha (n : ℕ) :
      action H F (0, (n : ℝ) * (2 * Real.pi)) = -((n : ℝ) * (2 * Real.pi)) := by
    simp [action, hf n, H, (hp n).1, intervalIntegral.integral_const]
  refine ⟨H, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [H]
    fun_prop
  · dsimp [F]
    fun_prop
  · intro x
    simp [F]
  · intro s t x
    simp only [F, Prod.mk.injEq, and_true]
    ring
  · intro t x
    rw [show (F t x).2 = x.2 from rfl, hH]
    have h := (((hasDerivAt_id t).mul_const (1 - Real.cos x.2)).const_add x.1).prodMk
      (hasDerivAt_const t x.2)
    simpa [F] using h
  · intro hc
    apply hncompact (Prod.snd '' ends F) (fun n => ⟨_, he n, rfl⟩)
    exact hc.image continuous_snd
  · intro hc
    apply hncompact ((fun a : ℝ => -a) '' (action H F '' ends F))
    · intro n
      exact ⟨_, ⟨_, he n, rfl⟩, by simp only [ha n, neg_neg]⟩
    · exact hc.image continuous_neg
