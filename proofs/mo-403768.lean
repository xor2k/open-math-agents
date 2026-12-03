import OMAStatements.S_mo_403768

open scoped BigOperators ContDiff

section Helpers

private lemma segmentCurves_poly {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ (n : ℕ) {b : Set.Icc (0 : ℝ) 1 → V},
      b ∈ OMA.S_mo_403768.segmentCurves V n →
      ∃ c : ℕ → V, ∀ t : Set.Icc (0 : ℝ) 1,
        b t = ∑ j ∈ Finset.range (n + 1), (t.val ^ j) • c j
  | 0, b, hb => by
      rcases hb with ⟨v, rfl⟩
      refine ⟨fun j => if j = 0 then v else 0, fun t => ?_⟩
      simp
  | n + 1, b, hb => by
      rcases hb with ⟨l, hl, r, hr, rfl⟩
      rcases segmentCurves_poly n hl with ⟨cl, hcl⟩
      rcases segmentCurves_poly n hr with ⟨cr, hcr⟩
      refine ⟨fun j => if j = 0 then cl 0 else (if j ≤ n then cl j else 0) + cr (j - 1) - cl (j - 1),
        fun t => ?_⟩
      dsimp only
      rw [hcl t, hcr t]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [pow_zero, one_smul, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hsplit : ∑ j ∈ Finset.range (n + 1), t.val ^ (j + 1) •
          ((if j + 1 ≤ n then cl (j + 1) else 0) + cr j - cl j) =
          (∑ j ∈ Finset.range (n + 1), t.val ^ (j + 1) • (if j + 1 ≤ n then cl (j + 1) else 0)) +
          (∑ j ∈ Finset.range (n + 1), t.val ^ (j + 1) • cr j) -
          (∑ j ∈ Finset.range (n + 1), t.val ^ (j + 1) • cl j) := by
        simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hfirst : ∑ j ∈ Finset.range (n + 1), t.val ^ (j + 1) • (if j + 1 ≤ n then cl (j + 1) else 0) =
          ∑ j ∈ Finset.range n, t.val ^ (j + 1) • cl (j + 1) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.not_succ_le_self, ↓reduceIte, smul_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp [Nat.succ_le_of_lt hj]
      rw [hsplit, hfirst]
      have hl_split : ∑ j ∈ Finset.range (n + 1), t.val ^ j • cl j =
          (∑ j ∈ Finset.range n, t.val ^ (j + 1) • cl (j + 1)) + cl 0 := by
        rw [Finset.sum_range_succ']
        simp
      rw [sub_smul, one_smul, Finset.smul_sum, Finset.smul_sum]
      have hpow1 : ∑ j ∈ Finset.range (n + 1), t.val • (t.val ^ j • cl j) =
          ∑ j ∈ Finset.range (n + 1), t.val ^ (j + 1) • cl j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, pow_succ']
      have hpow2 : ∑ j ∈ Finset.range (n + 1), t.val • (t.val ^ j • cr j) =
          ∑ j ∈ Finset.range (n + 1), t.val ^ (j + 1) • cr j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, pow_succ']
      rw [hpow1, hpow2, hl_split]
      abel

private lemma iteratedDeriv_monomial_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : ℕ) : ∀ (j : ℕ) (v : Y),
      iteratedDeriv i (fun t : ℝ => t ^ j • v) 0 = if i = j then (Nat.factorial i : ℝ) • v else 0 := by
  induction i with
  | zero =>
      intro j v
      cases j with
      | zero => simp
      | succ k => simp
  | succ i ih =>
      intro j v
      rw [iteratedDeriv_succ']
      cases j with
      | zero =>
          have hderiv : deriv (fun t : ℝ => t ^ 0 • v) = 0 := by
            ext t
            simp [deriv_const']
          rw [hderiv]
          simp
      | succ k =>
          have hderiv : deriv (fun t : ℝ => t ^ (k + 1) • v) =
              fun t : ℝ => t ^ k • ((k + 1 : ℝ) • v) := by
            ext t
            have hd : HasDerivAt (fun s : ℝ => s ^ (k + 1) • v)
                (((k + 1 : ℕ) * t ^ k) • v) t := by
              simpa using (hasDerivAt_pow (k + 1) t).smul_const v
            rw [hd.deriv, Nat.cast_add, Nat.cast_one, mul_comm, smul_smul]
          rw [hderiv, ih k ((k + 1 : ℝ) • v)]
          split_ifs with h1 h2 h2
          · subst h1
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_smul, mul_comm]
          · exfalso; exact h2 (congrArg Nat.succ h1)
          · exfalso; exact h1 (Nat.succ.inj h2)
          · rfl

private lemma iteratedDeriv_poly_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c : ℕ → Y) (n i : ℕ) (hi : i ≤ n) :
    iteratedDeriv i (fun t : ℝ => ∑ j ∈ Finset.range (n + 1), t ^ j • c j) 0 =
      (Nat.factorial i : ℝ) • c i := by
  have hsum : iteratedDeriv i (fun t : ℝ => ∑ j ∈ Finset.range (n + 1), t ^ j • c j) 0 =
      ∑ j ∈ Finset.range (n + 1), iteratedDeriv i (fun t : ℝ => t ^ j • c j) 0 := by
    refine iteratedDeriv_fun_sum (fun j _ => ?_)
    exact (contDiff_id.pow j).smul contDiff_const |>.contDiffAt
  rw [hsum]
  simp_rw [iteratedDeriv_monomial_zero]
  rw [Finset.sum_ite_eq]
  simp [Nat.lt_succ_of_le hi]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_403768.main := by
  intro X Y _ _ _ _ n f hf hseg
  refine ⟨0, fun i => (Nat.factorial i : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0, fun y => ?_⟩
  let b : Set.Icc (0 : ℝ) 1 → X := fun t => (1 - t.val) • 0 + t.val • y
  have hb : b ∈ OMA.S_mo_403768.segmentCurves X 1 := by
    refine ⟨fun _ => 0, ⟨0, rfl⟩, fun _ => y, ⟨y, rfl⟩, rfl⟩
  rcases segmentCurves_poly n (hseg b hb) with ⟨c, hc⟩
  let L : ℝ →L[ℝ] X := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) y
  let g : ℝ → Y := f ∘ L
  let p : ℝ → Y := fun t => ∑ j ∈ Finset.range (n + 1), t ^ j • c j
  have hL_apply : ∀ t : ℝ, L t = t • y := fun t => by simp [L]
  have h_eqOn : Set.EqOn g p (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have h1 : g t = (f ∘ b) ⟨t, ht_icc⟩ := by
      simp [g, L, b]
    rw [h1, hc ⟨t, ht_icc⟩]
  have h_deriv_eq : ∀ i ≤ n, iteratedDeriv i g 0 = iteratedDeriv i p 0 := by
    intro i hi
    have h_eqOn_deriv : Set.EqOn (iteratedDeriv i g) (iteratedDeriv i p) (Set.Ioo (0 : ℝ) 1) := by
      intro t ht
      have hev : g =ᶠ[nhds t] p := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) h_eqOn
      exact hev.iteratedDeriv_eq i
    have hg_cont : Continuous (iteratedDeriv i g) :=
      (hf.comp L.contDiff).continuous_iteratedDeriv i (by exact_mod_cast hi)
    have hp_cont : Continuous (iteratedDeriv i p) := by
      refine ContDiff.continuous_iteratedDeriv i ?_ le_top
      exact ContDiff.sum fun j _ => (contDiff_id.pow j).smul contDiff_const
    have h0_mem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    exact h_eqOn_deriv.closure hg_cont hp_cont h0_mem
  have hc_eq : ∀ i ≤ n, c i = (Nat.factorial i : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0 (fun _ => y) := by
    intro i hi
    have h1 := h_deriv_eq i hi
    rw [iteratedDeriv_poly_zero c n i hi] at h1
    have h2 : iteratedDeriv i g 0 = iteratedFDeriv ℝ i f 0 (fun _ => y) := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      have hcomp := L.iteratedFDeriv_comp_right hf 0 (i := i) (by exact_mod_cast hi)
      change (iteratedFDeriv ℝ i (f ∘ ⇑L) 0) (fun _ => 1) = _
      rw [hcomp]
      simp [L]
    rw [h2] at h1
    have hfact : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    calc c i = (Nat.factorial i : ℝ)⁻¹ • ((Nat.factorial i : ℝ) • c i) := by rw [smul_smul, inv_mul_cancel₀ hfact, one_smul]
      _ = (Nat.factorial i : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0 (fun _ => y) := by rw [← h1]
  have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfy : f y = (f ∘ b) ⟨1, h1_icc⟩ := by simp [b]
  rw [hfy, hc ⟨1, h1_icc⟩]
  simp only [one_pow, one_smul, sub_zero, smul_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  exact hc_eq i hi
