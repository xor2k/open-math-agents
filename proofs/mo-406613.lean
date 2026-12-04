import OMAStatements.S_mo_406613

open OMA.S_mo_406613

lemma oma_spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> norm_num [spin]

lemma oma_abs_spin (b : Bool) : |spin b| = 1 := by
  cases b <;> norm_num [spin]

lemma oma_edge_ne {m n : ℕ} {e : Site m n × Site m n}
    (he : e ∈ edges m n) : e.1 ≠ e.2 := by
  intro h
  rcases e with ⟨u, v⟩
  have hh := (Finset.mem_filter.mp he).2
  change (u.1.val + 1 = v.1.val ∧ u.2 = v.2) ∨
    (u.1 = v.1 ∧ u.2.val + 1 = v.2.val) at hh
  change u = v at h
  subst v
  rcases hh with hh | hh
  · omega
  · omega

lemma oma_sum_edge {m n : ℕ} (u v : Site m n) (huv : u ≠ v) (a : ℝ) :
    (∑ x : Site m n → Bool, a * spin (x u) * spin (x v)) = 0 := by
  classical
  let f : (Site m n → Bool) → (Site m n → Bool) :=
    fun x i => if i = u then !x i else x i
  have hf : Function.Involutive f := by
    intro x
    funext i
    by_cases h : i = u <;> simp [f, h]
  let g : (Site m n → Bool) → ℝ := fun x => a * spin (x u) * spin (x v)
  have hg (x : Site m n → Bool) : g (f x) = -g x := by
    simp [g, f, Ne.symm huv, oma_spin_not]
  have hs : (∑ x, g (f x)) = ∑ x, g x :=
    Equiv.sum_comp hf.toPerm g
  simp only [hg, Finset.sum_neg_distrib] at hs
  change (∑ x, g x) = 0
  linarith

lemma oma_sum_score {m n : ℕ} (β : ℝ) (J : Site m n → Site m n → ℝ) :
    (∑ x : Site m n → Bool, score β J x) = 0 := by
  simp only [score, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := edges m n)]
  suffices hh : (∑ e ∈ edges m n, ∑ x : Site m n → Bool,
      J e.1 e.2 * spin (x e.1) * spin (x e.2)) = 0 by rw [hh, mul_zero]
  exact Finset.sum_eq_zero fun e he => oma_sum_edge e.1 e.2 (oma_edge_ne he) _

lemma oma_score_le {m n : ℕ} (β : ℝ) (J : Site m n → Site m n → ℝ)
    (x : Site m n → Bool) :
    score β J x ≤ |β| * ∑ e ∈ edges m n, |J e.1 e.2| := by
  calc
    score β J x ≤ |score β J x| := le_abs_self _
    _ = |β| * |∑ e ∈ edges m n, J e.1 e.2 * spin (x e.1) * spin (x e.2)| := by
      rw [score, abs_mul]
    _ ≤ |β| * ∑ e ∈ edges m n, |J e.1 e.2| := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [abs_mul, oma_abs_spin, mul_one] using
        (Finset.abs_sum_le_sum_abs
          (fun e : Site m n × Site m n => J e.1 e.2 * spin (x e.1) * spin (x e.2))
          (edges m n))

theorem OMA.solution : type_of% @OMA.S_mo_406613.main := by
  classical
  intro m n β J
  dsimp only
  let Z : ℝ := ∑ y : Site m n → Bool, Real.exp (score β J y)
  let N : ℕ := (m + 1) * (n + 1)
  let B : ℝ := |β| * ∑ e ∈ edges m n, |J e.1 e.2|
  have hZx (x : Site m n → Bool) : Real.exp (score β J x) ≤ Z := by
    exact Finset.single_le_sum (fun y _ => (Real.exp_pos (score β J y)).le)
      (Finset.mem_univ x)
  have hZ : 0 < Z := (Real.exp_pos _).trans_le (hZx fun _ => false)
  have hp (x : Site m n → Bool) : 0 < gibbs β J x :=
    div_pos (Real.exp_pos _) hZ
  have hp1 (x : Site m n → Bool) : gibbs β J x ≤ 1 :=
    (div_le_one hZ).2 (hZx x)
  have hpsum : (∑ x : Site m n → Bool, gibbs β J x) = 1 := by
    simp only [gibbs, ← Finset.sum_div]
    exact div_self hZ.ne'
  have hcard : Fintype.card (Site m n → Bool) = 2 ^ N := by
    simp [N, Fintype.card_prod]
  have hZlower : (2 : ℝ) ^ N ≤ Z := by
    calc
      (2 : ℝ) ^ N = ∑ x : Site m n → Bool, (1 + score β J x) := by
        simp [Finset.sum_add_distrib, oma_sum_score, hcard]
      _ ≤ Z := by
        apply Finset.sum_le_sum
        intro x _
        rw [add_comm]
        exact Real.add_one_le_exp _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogZ : (N : ℝ) * Real.log 2 ≤ Real.log Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hZlower
  apply max_le
  · apply neg_nonneg.mpr
    apply Finset.sum_nonpos
    intro x _
    exact mul_nonpos_of_nonneg_of_nonpos (hp x).le
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (hp x).le (hp1 x)) hlog2.le)
  · have hpoint (x : Site m n → Bool) :
        Real.log (gibbs β J x) / Real.log 2 ≤ B / Real.log 2 - N := by
      have hh : Real.log (gibbs β J x) = score β J x - Real.log Z := by
        change Real.log (Real.exp (score β J x) / Z) = _
        rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      rw [hh]
      apply (div_le_iff₀ hlog2).2
      have hb : (B / Real.log 2 - (N : ℝ)) * Real.log 2 =
          B - (N : ℝ) * Real.log 2 := by
        rw [sub_mul, div_mul_cancel₀ _ hlog2.ne']
      rw [hb]
      exact sub_le_sub (oma_score_le β J x) hlogZ
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Site m n → Bool)))
      (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hp x).le)
    rw [← Finset.sum_mul, hpsum, one_mul] at hs
    rw [← Nat.cast_mul]
    change (N : ℝ) - B / Real.log 2 ≤ _
    linarith
