import OMAStatements.S_mo_372602

open OMA.S_mo_372602

lemma mo372602_iterate (n : ℕ) (p : ℝ × ℝ) :
    ((fun q : ℝ × ℝ => (q.1 + (1 : ℝ), q.2))^[n]) p =
      (p.1 + (n : ℝ), p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [Nat.cast_succ, add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_372602.main := by
  refine ⟨fun p => p.2, fun t p => (p.1 + t, p.2),
    fun p => (p.1 + 1, p.2), rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    simp
  · intro s t p
    apply Prod.ext
    · change p.1 + t + s = p.1 + (s + t)
      ring
    · rfl
  · intro t
    exact (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  · intro t p
    refine ⟨(1, 0), ?_, ?_⟩
    · exact ((hasDerivAt_const t p.1).add (hasDerivAt_id t)).prodMk
        (hasDerivAt_const t p.2) |>.congr_deriv (by simp)
    · intro v
      change 1 * v.2 - 0 * v.1 =
        fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) (p.1 + t, p.2) v
      rw [ContinuousLinearMap.fderiv]
      simp
  · intro p n hn h
    rw [mo372602_iterate] at h
    have hx : p.1 + (n : ℝ) = p.1 := congrArg Prod.fst h
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    linarith
