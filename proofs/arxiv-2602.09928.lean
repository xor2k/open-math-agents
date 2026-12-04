import OMAStatements.S_arxiv_2602_09928
open OMA.S_arxiv_2602_09928

private lemma barrier_smooth {n m N : ℕ} {f : Phase n m → V n}
    {h : V n → ℝ} {β : ℝ} (hf : ContDiff ℝ (N : ℕ) f)
    (hh : ContDiff ℝ (N : ℕ) h) :
    ∀ i k : ℕ, i + k ≤ N → ContDiff ℝ (k : ℕ) (barrier f h β i) := by
  intro i
  induction i with
  | zero =>
    intro k hk
    exact (hh.of_le (by exact_mod_cast (show k ≤ N by omega))).comp contDiff_fst
  | succ i ih =>
    intro k hk
    have H := ih (k + 1) (by omega)
    have Hd : ContDiff ℝ (k : ℕ) (fderiv ℝ (barrier f h β i)) := by
      exact H.fderiv_right (by simp)
    have F : ContDiff ℝ (k : ℕ) f :=
      hf.of_le (by exact_mod_cast (show k ≤ N by omega))
    have FD : ContDiff ℝ (k : ℕ) (fun z => (f z, (0 : V m))) :=
      F.prodMk contDiff_const
    exact (Hd.clm_apply FD).add (contDiff_const.mul (ih k (by omega)))

private lemma nonneg_of_differential {u : ℝ → ℝ} {a : ℝ}
    (hu : ∀ t ∈ Set.Ici (0 : ℝ), ∃ d : ℝ,
      HasDerivWithinAt u d (Set.Ici 0) t ∧ 0 ≤ d + a * u t)
    (h0 : 0 ≤ u 0) : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ u t := by
  let v : ℝ → ℝ := fun t => Real.exp (a * t) * u t
  have hv (t) (ht : t ∈ Set.Ici (0 : ℝ)) :
      ∃ e : ℝ, HasDerivWithinAt v e (Set.Ici 0) t ∧ 0 ≤ e := by
    obtain ⟨d, hd, hpos⟩ := hu t ht
    refine ⟨Real.exp (a * t) * (d + a * u t), ?_, mul_nonneg (Real.exp_pos _).le hpos⟩
    have he : HasDerivAt (fun s : ℝ => Real.exp (a * s)) (Real.exp (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).exp
    have hp := he.hasDerivWithinAt.mul hd
    have hvfun : (fun s : ℝ => Real.exp (a * s)) * u = v := rfl
    rw [hvfun] at hp
    have hmul : Real.exp (a * t) * (d + a * u t) =
        Real.exp (a * t) * a * u t + Real.exp (a * t) * d := by ring
    rw [hmul]
    exact hp
  have hm : MonotoneOn v (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · intro t ht
      obtain ⟨e, he, _⟩ := hv t ht
      exact he.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨e, he, _⟩ := hv t (Set.mem_Ici.mpr (le_of_lt (show 0 < t from ht)))
      exact (he.hasDerivAt (Ici_mem_nhds (show 0 < t from ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨e, he, he0⟩ := hv t (Set.mem_Ici.mpr (le_of_lt (show 0 < t from ht)))
      rw [(he.hasDerivAt (Ici_mem_nhds (show 0 < t from ht))).deriv]
      exact he0
  intro t ht
  have h := hm (Set.mem_Ici.mpr le_rfl) ht ht
  have hv0 : v 0 = u 0 := by simp [v]
  rw [hv0] at h
  exact nonneg_of_mul_nonneg_right (h0.trans h) (Real.exp_pos _)

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_09928.main := by
  intro n m r hn hm hr f h Φ b w β α γ ε hβ hα hγ hε H Q sol hf hh hb hΦ hw hex hreg hvan hbreg hfeas hunique z hz hinit
  have hH (i : ℕ) (hi : i ≤ r) : Differentiable ℝ (H i) := by
    apply ContDiff.differentiable (n := 1) _ (by simp)
    exact barrier_smooth hf (hh.of_le (by exact_mod_cast (Nat.le_succ (r + 1)))) i 1 (by omega)
  have hB : Differentiable ℝ (fun y : Phase n m => b y.2) :=
    (hb.differentiable (by norm_num)).comp differentiable_snd
  have hbpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ b (z t).2 := by
    apply nonneg_of_differential (a := α) _ (hinit r le_rfl).1
    intro t ht
    obtain ⟨q, hq, hQ, _⟩ := hz t ht
    exact ⟨_, (hB (z t)).hasFDerivAt.comp_hasDerivWithinAt t hq, hQ.1⟩
  have hrpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ H r (z t) := by
    apply nonneg_of_differential (a := γ) _ (hinit r le_rfl).2
    intro t ht
    obtain ⟨q, hq, hQ, _⟩ := hz t ht
    exact ⟨_, (hH r le_rfl (z t)).hasFDerivAt.comp_hasDerivWithinAt t hq, hQ.2⟩
  have hlayer : ∀ t ∈ Set.Ici (0 : ℝ), z t ∈ layer b H r :=
    fun t ht => ⟨hbpos t ht, hrpos t ht⟩
  have hstep (i : ℕ) (hi : i < r)
      (hnext : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ H (i + 1) (z t)) :
      ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ H i (z t) := by
    apply nonneg_of_differential (a := β) _ (hinit i hi.le).2
    intro t ht
    obtain ⟨q, hq, _, _⟩ := hz t ht
    refine ⟨_, (hH i hi.le (z t)).hasFDerivAt.comp_hasDerivWithinAt t hq, ?_⟩
    have he : (f (z t), q) = (f (z t), (0 : V m)) + ((0 : V n), q) := by simp
    rw [he, map_add, hvan (z t) (hlayer t ht) i hi q, add_zero]
    exact hnext t ht
  have hall (j : ℕ) : ∀ i ≤ r, r - i ≤ j →
      ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ H i (z t) := by
    induction j with
    | zero =>
      intro i hi hj
      have hir : i = r := by omega
      subst i
      exact hrpos
    | succ j ih =>
      intro i hi hj
      by_cases hir : i = r
      · subst i
        exact hrpos
      · exact hstep i (by omega) (ih (i + 1) (by omega) (by omega))
  intro t ht i hi
  exact ⟨hbpos t ht, hall (r - i) i hi le_rfl t ht⟩
