import OMAStatements.S_mo_230125

open OMA.S_mo_230125
open MvPolynomial

noncomputable def OMA.ind {n : ℕ} (S : Finset (Fin n)) : Fin n →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

theorem OMA.ind_apply {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    OMA.ind S j = if j ∈ S then 1 else 0 := by
  classical
  simp [OMA.ind, Finsupp.single_apply]

theorem OMA.ind_support {n : ℕ} (S : Finset (Fin n)) : (OMA.ind S).support = S := by
  ext j
  simp [OMA.ind_apply]

theorem OMA.ind_sub {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    OMA.ind S - Finsupp.single i 1 = OMA.ind (S.erase i) := by
  ext j
  rw [Finsupp.tsub_apply, OMA.ind_apply, OMA.ind_apply, Finsupp.single_apply]
  by_cases h : j = i
  · subst h; simp
    split <;> rfl
  · have h' : ¬ i = j := fun e => h e.symm
    simp [h, h', Finset.mem_erase]

theorem OMA.coeff_cls_mul {n : ℕ} (c : Fin n → ℚ) (p : MvPolynomial (Fin n) ℚ) (S : Finset (Fin n)) :
    coeff (OMA.ind S) (cls c * p) = ∑ i ∈ S, c i * coeff (OMA.ind (S.erase i)) p := by
  classical
  simp only [cls, Finset.sum_mul, coeff_sum, mul_assoc, coeff_C_mul, coeff_X_mul', OMA.ind_support,
    OMA.ind_sub, mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem OMA.coeff_pow {n : ℕ} (c : Fin n → ℚ) :
    ∀ (k : ℕ) (S : Finset (Fin n)),
      coeff (OMA.ind S) (cls c ^ k) = if S.card = k then (k.factorial : ℚ) * ∏ i ∈ S, c i else 0 := by
  intro k
  induction k with
  | zero =>
    intro S
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp [OMA.ind]
    · have hne : OMA.ind S ≠ 0 := by
        intro e
        have := congrArg Finsupp.support e
        rw [OMA.ind_support, Finsupp.support_zero] at this
        exact h.ne_empty this
      rw [pow_zero, coeff_one, if_neg (Ne.symm hne), if_neg (by simpa using h.ne_empty)]
  | succ k ih =>
    intro S
    rw [pow_succ', OMA.coeff_cls_mul]
    by_cases h : S.card = k + 1
    · rw [if_pos h]
      have : ∀ i ∈ S, c i * coeff (OMA.ind (S.erase i)) (cls c ^ k)
          = (k.factorial : ℚ) * ∏ j ∈ S, c j := by
        intro i hi
        rw [ih, if_pos (by rw [Finset.card_erase_of_mem hi]; omega),
          ← Finset.mul_prod_erase S c hi]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, h, nsmul_eq_mul, Nat.factorial_succ]
      push_cast; ring
    · rw [if_neg h]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [ih, if_neg (by rw [Finset.card_erase_of_mem hi]; omega), mul_zero]

/-- Every exponent below the all ones exponent is an indicator. -/
theorem OMA.is_ind {n : ℕ} (u v : Fin n →₀ ℕ) (h : u + v = OMA.ind Finset.univ) :
    u = OMA.ind u.support ∧ v = OMA.ind (u.supportᶜ) := by
  have key : ∀ j, u j + v j = 1 := by
    intro j
    have := DFunLike.congr_fun h j
    simpa [OMA.ind_apply] using this
  constructor
  · ext j
    have := key j
    rw [OMA.ind_apply]
    by_cases hu : u j = 0
    · simp [hu]
    · have : u j = 1 := by omega
      simp [this]
  · ext j
    have := key j
    rw [OMA.ind_apply]
    by_cases hu : u j = 0
    · simp [hu]; omega
    · simp [hu]; omega

theorem OMA.num_eq {n : ℕ} (c a : Fin n → ℚ) (k : ℕ) :
    num c a k = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (OMA.ind (Finset.univ : Finset (Fin n))),
      coeff x.1 (cls c ^ k) * coeff x.2 (cls a ^ (n - k)) := by
  classical
  exact coeff_mul _ _ _

theorem OMA.nef {n : ℕ} (c a : Fin n → ℚ) (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, 0 < a i) (k : ℕ)
    (hk : k ≤ n) :
    0 ≤ num c a k ∧ (0 < num c a k ↔ k ≤ (Finset.univ.filter fun i => 0 < c i).card) := by
  classical
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (OMA.ind (Finset.univ : Finset (Fin n))),
      0 ≤ coeff x.1 (cls c ^ k) * coeff x.2 (cls a ^ (n - k)) := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨h1, h2⟩ := OMA.is_ind _ _ hx
    rw [h1, h2, OMA.coeff_pow, OMA.coeff_pow]
    refine mul_nonneg ?_ ?_
    · split
      · exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun i _ => hc i))
      · exact le_rfl
    · split
      · exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun i _ => (ha i).le))
      · exact le_rfl
  have hnn : 0 ≤ num c a k := by
    rw [OMA.num_eq]; exact Finset.sum_nonneg hterm
  refine ⟨hnn, ?_, ?_⟩
  · intro hpos
    rw [OMA.num_eq] at hpos
    obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨h1, _⟩ := OMA.is_ind _ _ hx
    have h3 := left_ne_zero_of_mul hxne
    rw [h1, OMA.coeff_pow] at h3
    split at h3
    · rename_i hcard
      rw [← hcard]
      refine Finset.card_le_card (fun i hi => ?_)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, lt_of_le_of_ne (hc i) (fun e => h3 ?_)⟩
      rw [Finset.prod_eq_zero hi e.symm, mul_zero]
    · exact absurd rfl h3
  · intro hle
    obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hle
    rw [OMA.num_eq]
    refine Finset.sum_pos' hterm ⟨(OMA.ind S, OMA.ind Sᶜ), ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact Finset.sum_add_sum_compl S _
    · rw [OMA.coeff_pow, OMA.coeff_pow, if_pos hScard,
        if_pos (by rw [Finset.card_compl, Fintype.card_fin, hScard])]
      refine mul_pos (mul_pos ?_ (Finset.prod_pos (fun i hi => ?_)))
        (mul_pos ?_ (Finset.prod_pos (fun i _ => ha i)))
      · exact_mod_cast Nat.factorial_pos k
      · exact (Finset.mem_filter.mp (hS hi)).2
      · exact_mod_cast Nat.factorial_pos (n - k)

theorem OMA.one {n : ℕ} (c a : Fin n → ℚ) :
    num c a 1 = ((n - 1).factorial : ℚ) * ∑ i, c i * ∏ j ∈ Finset.univ.erase i, a j := by
  have e : num c a 1 = coeff (OMA.ind Finset.univ) (cls c * cls a ^ (n - 1)) := by
    unfold num OMA.ind; rw [pow_one]
  rw [e, OMA.coeff_cls_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [OMA.coeff_pow, if_pos (by rw [Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_fin])]
  ring

theorem OMA.sign {n : ℕ} (c : Fin n → ℚ) (p : Fin n) (hp : 0 < c p) :
    ∃ b : Fin n → ℚ, (∀ i, 0 < b i) ∧ 0 < num c b 1 := by
  classical
  set M := ∑ i, |c i| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set ε := c p / (M + 1) with hε
  have hε0 : 0 < ε := div_pos hp (by linarith)
  let b : Fin n → ℚ := fun i => if i = p then ε else 1
  have hb : ∀ i, 0 < b i := fun i => by simp only [b]; split <;> linarith
  refine ⟨b, hb, ?_⟩
  rw [OMA.one]
  refine mul_pos (by exact_mod_cast Nat.factorial_pos _) ?_
  have h1 : ∏ j ∈ Finset.univ.erase p, b j = 1 :=
    Finset.prod_eq_one (fun j hj => by simp [b, (Finset.mem_erase.mp hj).1])
  have h2 : ∀ i ∈ Finset.univ.erase p, ∏ j ∈ Finset.univ.erase i, b j = ε := by
    intro i hi
    have hip := (Finset.mem_erase.mp hi).1
    rw [Finset.prod_eq_single p]
    · simp [b]
    · intro j _ hj; simp [b, hj]
    · intro h
      exact absurd (Finset.mem_erase.mpr ⟨hip.symm, Finset.mem_univ _⟩) h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), h1, mul_one,
    Finset.sum_congr rfl (fun i hi => by rw [h2 i hi]), ← Finset.sum_mul]
  have h3 : -M ≤ ∑ i ∈ Finset.univ.erase p, c i := by
    have a : |∑ i ∈ Finset.univ.erase p, c i| ≤ M :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => abs_nonneg _))
    exact (abs_le.mp a).1
  have h4 : ε * (M + 1) = c p := by rw [hε]; field_simp
  have h5 := mul_le_mul_of_nonneg_right h3 hε0.le
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_230125.main := by
  constructor
  · intro n c a hc ha k hk
    obtain ⟨h0, h1⟩ := OMA.nef c a hc ha k hk
    refine ⟨h1, ?_⟩
    rw [← not_le, ← h1, not_lt]
    exact ⟨fun h => h.le, fun h => le_antisymm h h0⟩
  · intro n c ⟨q, hq⟩ ⟨p, hp⟩
    obtain ⟨b, hb, hbpos⟩ := OMA.sign c p hp
    obtain ⟨a, ha, hapos⟩ := OMA.sign (fun i => -c i) q (by linarith)
    refine ⟨a, b, ha, hb, ?_, hbpos⟩
    rw [OMA.one] at hapos ⊢
    simp only [neg_mul, Finset.sum_neg_distrib, mul_neg] at hapos
    linarith
