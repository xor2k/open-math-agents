import OMAStatements.S_mo_307768

open OMA.S_mo_307768

private lemma norm_coeff_le_choose_mul_pow {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (P : Polynomial ℂ) (hPm : P.Monic) (hPd : P.natDegree = d)
    (hPr : ∀ z : ℂ, P.IsRoot z → ‖z‖ ≤ r) (k : ℕ) :
    ‖P.coeff k‖ ≤ (Nat.choose d k : ℝ) * r ^ (d - k) := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hprod : P = (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
    simpa [hPm.leadingCoeff] using hsplit.eq_prod_roots
  have hcard : P.roots.card = d := by
    rw [← hPd]
    exact hsplit.natDegree_eq_card_roots.symm
  rw [hprod]
  have hcoeff : ∀ (s : Multiset ℂ) (j : ℕ),
      (∀ a ∈ s, ‖a‖ ≤ r) →
      ‖((s.map fun a => Polynomial.X - Polynomial.C a).prod).coeff j‖ ≤
        (Nat.choose s.card j : ℝ) * r ^ (s.card - j) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro j _
      cases j with
      | zero => simp
      | succ j => simp [Polynomial.coeff_one]
    | @cons a s ih =>
      intro j hs
      have ha : ‖a‖ ≤ r := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ b ∈ s, ‖b‖ ≤ r := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      let R := (s.map fun b => Polynomial.X - Polynomial.C b).prod
      have hmul : (Polynomial.X - Polynomial.C a) * R = Polynomial.X * R - Polynomial.C a * R := by
        ring
      rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases j with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
        have ih0 := ih 0 hs'
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at ih0 ⊢
        calc
          ‖a‖ * ‖R.coeff 0‖ ≤ r * r ^ s.card :=
            mul_le_mul ha ih0 (norm_nonneg _) hr
          _ = r ^ (s.card + 1) := by rw [pow_succ']
      | succ j =>
        rw [Polynomial.coeff_X_mul]
        have ihj := ih j hs'
        have ihj1 := ih (j + 1) hs'
        have htri : ‖R.coeff j - a * R.coeff (j + 1)‖ ≤ ‖R.coeff j‖ + ‖a‖ * ‖R.coeff (j + 1)‖ := by
          calc
            ‖R.coeff j - a * R.coeff (j + 1)‖ ≤ ‖R.coeff j‖ + ‖a * R.coeff (j + 1)‖ :=
              norm_sub_le _ _
            _ = ‖R.coeff j‖ + ‖a‖ * ‖R.coeff (j + 1)‖ := by rw [norm_mul]
        have hstep : ‖a‖ * ‖R.coeff (j + 1)‖ ≤ (Nat.choose s.card (j + 1) : ℝ) * r ^ (s.card - j) := by
          by_cases hle : j + 1 ≤ s.card
          · have hsub : s.card - (j + 1) + 1 = s.card - j := by omega
            calc
              ‖a‖ * ‖R.coeff (j + 1)‖ ≤ r * ((Nat.choose s.card (j + 1) : ℝ) * r ^ (s.card - (j + 1))) :=
                mul_le_mul ha ihj1 (norm_nonneg _) hr
              _ = (Nat.choose s.card (j + 1) : ℝ) * (r ^ (s.card - (j + 1)) * r) := by ring
              _ = (Nat.choose s.card (j + 1) : ℝ) * r ^ (s.card - j) := by rw [← pow_succ, hsub]
          · have hch : Nat.choose s.card (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have h0 : R.coeff (j + 1) = 0 := by
              have hle' := ihj1
              rw [hch] at hle'
              simpa using hle'
            simp [hch, h0]
        calc
          ‖R.coeff j - a * R.coeff (j + 1)‖ ≤ ‖R.coeff j‖ + ‖a‖ * ‖R.coeff (j + 1)‖ := htri
          _ ≤ (Nat.choose s.card j : ℝ) * r ^ (s.card - j) +
              (Nat.choose s.card (j + 1) : ℝ) * r ^ (s.card - j) := add_le_add ihj hstep
          _ = ((Nat.choose s.card j + Nat.choose s.card (j + 1) : ℕ) : ℝ) * r ^ (s.card - j) := by
              push_cast; ring
          _ = (Nat.choose (s.card + 1) (j + 1) : ℝ) * r ^ ((s.card + 1) - (j + 1)) := by
              rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub]
  have hroots : ∀ a ∈ P.roots, ‖a‖ ≤ r := by
    intro a ha
    exact hPr a (Polynomial.isRoot_of_mem_roots ha)
  simpa [hcard] using hcoeff P.roots k hroots

theorem OMA.solution : type_of% @OMA.S_mo_307768.main := by
  intro d r hr P Q hPm hQm hPd hQd hPr hQr
  have hbound : ∀ (R : Polynomial ℤ), R.Monic → R.natDegree = d →
      (∀ z : ℂ, (R.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ r) →
      ∀ k : ℕ, |(R.coeff k : ℝ)| ≤ (Nat.choose d k : ℝ) * r ^ (d - k) := by
    intro R hRm hRd hRr k
    have hRmC : (R.map (Int.castRingHom ℂ)).Monic := hRm.map _
    have hRdC : (R.map (Int.castRingHom ℂ)).natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hRd]
    have h := norm_coeff_le_choose_mul_pow hr (R.map (Int.castRingHom ℂ)) hRmC hRdC hRr k
    rw [Polynomial.coeff_map, eq_intCast] at h
    simpa [Int.norm_cast_real] using h
  refine ⟨hbound P hPm hPd hPr, ?_⟩
  intro p hp hdiv
  ext k
  by_cases hk : k ≤ d
  · have hP := hbound P hPm hPd hPr k
    have hQ := hbound Q hQm hQd hQr k
    have hdiff : |(P.coeff k - Q.coeff k : ℝ)| < (p : ℝ) := by
      have htri : |(P.coeff k : ℝ) - (Q.coeff k : ℝ)| ≤ |(P.coeff k : ℝ)| + |(Q.coeff k : ℝ)| :=
        abs_sub _ _
      linarith [hp k hk]
    have hdv := hdiv k
    obtain ⟨m, hm⟩ := hdv
    have hm_abs : |(m : ℝ)| * (p : ℝ) < (p : ℝ) := by
      have hm_cast : (P.coeff k : ℝ) - (Q.coeff k : ℝ) = (p : ℝ) * (m : ℝ) := by
        exact_mod_cast hm
      rw [hm_cast, abs_mul, abs_of_nonneg (Nat.cast_nonneg p), mul_comm] at hdiff
      exact hdiff
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have : 0 ≤ 2 * (Nat.choose d k : ℝ) * r ^ (d - k) := by positivity
      linarith [hp k hk]
    have hm_lt : |(m : ℝ)| < 1 := by nlinarith
    have hm_zero : m = 0 := by
      have h1 : |m| < 1 := by exact_mod_cast hm_lt
      have h2 := abs_lt.mp h1
      omega
    have heq : P.coeff k - Q.coeff k = 0 := by rw [hm, hm_zero, mul_zero]
    linarith
  · have hP0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hQ0 : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hP0, hQ0]
