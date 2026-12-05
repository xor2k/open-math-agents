import OMAStatements.S_mo_414524

open OMA.S_mo_414524
open Filter Topology

private noncomputable def mo414524Radius (m : Fin 2 → ℤ) : ℝ :=
  Real.sqrt (∑ i, (m i : ℝ) ^ 2)

private lemma mo414524Finite (R : ℝ) :
    {m : Fin 2 → ℤ | m ≠ 0 ∧ mo414524Radius m ≤ R}.Finite := by
  obtain ⟨k, hk⟩ := exists_nat_gt R
  apply (Set.finite_Icc (a := (fun _ : Fin 2 => -(k : ℤ))) (b := fun _ => (k : ℤ))).subset
  intro m hm
  change m ≠ 0 ∧ mo414524Radius m ≤ R at hm
  constructor
  all_goals
    intro i
    have hs : (m i : ℝ) ^ 2 ≤ ∑ j : Fin 2, (m j : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 2 => (m j : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have ha : |(m i : ℝ)| ≤ mo414524Radius m := by
      unfold mo414524Radius
      apply Real.le_sqrt_of_sq_le
      simpa only [sq_abs] using hs
    have hb : |(m i : ℝ)| ≤ (k : ℝ) :=
      ha.trans (hm.2.trans hk.le)
  · have hc := (abs_le.mp hb).1
    exact_mod_cast hc
  · have hc := (abs_le.mp hb).2
    exact_mod_cast hc

private def mo414524Box (k : ℕ) : Fin k × Fin k ↪ (Fin 2 → ℤ) where
  toFun p := ![(p.1.val : ℤ) + 1, (p.2.val : ℤ) + 1]
  inj' := by
    intro p q h
    have h₀ := congrFun h (0 : Fin 2)
    have h₁ := congrFun h (1 : Fin 2)
    change (p.1.val : ℤ) + 1 = (q.1.val : ℤ) + 1 at h₀
    change (p.2.val : ℤ) + 1 = (q.2.val : ℤ) + 1 at h₁
    apply Prod.ext
    · apply Fin.ext
      omega
    · apply Fin.ext
      omega

private lemma mo414524BoxMem {k : ℕ} (p : Fin k × Fin k) :
    mo414524Box k p ≠ 0 ∧ mo414524Radius (mo414524Box k p) ≤ 2 * (k : ℝ) := by
  constructor
  · intro h
    have h₀ := congrFun h (0 : Fin 2)
    change (p.1.val : ℤ) + 1 = 0 at h₀
    omega
  · have h₀ : (p.1.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast p.1.isLt
    have h₁ : (p.2.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast p.2.isLt
    have hn₀ : 0 ≤ (p.1.val : ℝ) + 1 := by positivity
    have hn₁ : 0 ≤ (p.2.val : ℝ) + 1 := by positivity
    unfold mo414524Radius
    rw [Real.sqrt_le_iff, Fin.sum_univ_two]
    constructor
    · positivity
    · change (((p.1.val : ℤ) + 1 : ℤ) : ℝ) ^ 2 +
          (((p.2.val : ℤ) + 1 : ℤ) : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2
      push_cast
      have hs₀ := pow_le_pow_left₀ hn₀ h₀ 2
      have hs₁ := pow_le_pow_left₀ hn₁ h₁ 2
      nlinarith

private lemma mo414524Lower {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 2 * (k : ℝ) ≤ R) :
    (k : ℝ) / 2 ≤ (S 2 0 1 R).re := by
  classical
  have hf := mo414524Finite R
  have hS : S 2 0 1 R = ((∑ m ∈ hf.toFinset, 1 / mo414524Radius m : ℝ) : ℂ) := by
    unfold S
    change
      (∑ᶠ m ∈ {m : Fin 2 → ℤ | m ≠ 0 ∧ mo414524Radius m ≤ R},
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (m i : ℝ) * (0 : Fin 2 → ℝ) i : ℝ) : ℂ)) /
          ((mo414524Radius m ^ (1 : ℝ) : ℝ) : ℂ)) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro m hm
    simp
  rw [hS, Complex.ofReal_re]
  let box : Finset (Fin 2 → ℤ) := Finset.univ.map (mo414524Box k)
  have hsub : box ⊆ hf.toFinset := by
    intro m hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hm
    rw [Set.Finite.mem_toFinset]
    exact ⟨(mo414524BoxMem p).1, (mo414524BoxMem p).2.trans hR⟩
  calc
    (k : ℝ) / 2 = (k : ℝ) * k * (1 / (2 * (k : ℝ))) := by
      have hk' : (k : ℝ) ≠ 0 := by positivity
      field_simp
    _ = ∑ m ∈ box, (1 : ℝ) / (2 * (k : ℝ)) := by
      simp [box, Fintype.card_prod, nsmul_eq_mul]
    _ ≤ ∑ m ∈ box, 1 / mo414524Radius m := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hm
      apply one_div_le_one_div_of_le
      · unfold mo414524Radius
        apply Real.sqrt_pos.2
        rw [Fin.sum_univ_two]
        have h₀ : 0 < ((mo414524Box k p 0 : ℤ) : ℝ) := by
          change 0 < (((p.1.val : ℤ) + 1 : ℤ) : ℝ)
          positivity
        exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h₀) (sq_nonneg _)
      · exact (mo414524BoxMem p).2
    _ ≤ ∑ m ∈ hf.toFinset, 1 / mo414524Radius m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun m _ _ => one_div_nonneg.mpr (Real.sqrt_nonneg _))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := by
  intro h
  obtain ⟨L, hL⟩ := (h 2 (by decide) 0 1 (by norm_num)).1 (by norm_num)
  have hre : Tendsto (fun R : ℝ => (S 2 0 1 R).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp hL
  have hupper : ∀ᶠ R : ℝ in atTop, (S 2 0 1 R).re < L.re + 1 :=
    (tendsto_order.1 hre).2 _ (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (2 * (L.re + 1)))
  have hkpos : 0 < k := by
    exact_mod_cast (le_max_left 0 (2 * (L.re + 1))).trans_lt hk
  have hklarge : L.re + 1 < (k : ℝ) / 2 := by
    have hh := (le_max_right 0 (2 * (L.re + 1))).trans_lt hk
    linarith
  obtain ⟨R, hu, hr⟩ :=
    (hupper.and (eventually_ge_atTop (2 * (k : ℝ)))).exists
  exact (not_lt_of_ge ((mo414524Lower hkpos hr).trans' hklarge.le)) hu
