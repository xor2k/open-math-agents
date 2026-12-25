import OMAStatements.S_mo_350291

open OMA.S_mo_350291

private lemma prod_primes_div_sq (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (T₁ T₂ : Finset ℕ) (hT₁ : T₁ ⊆ S) (hT₂ : T₂ ⊆ S)
    (v : ℚ) (hv : v ≠ 0)
    (heq : (((∏ p ∈ T₂, p : ℕ) : ℚ) / ((∏ p ∈ T₁, p : ℕ) : ℚ)) = v ^ 2) :
    T₁ = T₂ := by
  have hp1_pos : (0 : ℕ) < ∏ p ∈ T₁, p := Finset.prod_pos (fun p hp => (hS p (hT₁ hp)).pos)
  have hp2_pos : (0 : ℕ) < ∏ p ∈ T₂, p := Finset.prod_pos (fun p hp => (hS p (hT₂ hp)).pos)
  have h1ne : ((∏ p ∈ T₁, p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hp1_pos.ne'
  have h2ne : ((∏ p ∈ T₂, p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hp2_pos.ne'
  have hpad : ∀ (T : Finset ℕ) (_ : T ⊆ S) (p : ℕ), Nat.Prime p →
      padicValNat p (∏ q ∈ T, q) = if p ∈ T then 1 else 0 := by
    intro T hT p hp
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q U hqU ih =>
      have hqS := hT (Finset.mem_insert_self q U)
      have hUS : U ⊆ S := Finset.Subset.trans (Finset.subset_insert q U) hT
      have hqne : q ≠ 0 := (hS q hqS).ne_zero
      have hUne : ∏ r ∈ U, r ≠ 0 := (Finset.prod_pos (fun r hr => (hS r (hUS hr)).pos)).ne'
      rw [Finset.prod_insert hqU, padicValNat.mul hqne hUne, ih hUS]
      by_cases hqp : p = q
      · subst hqp
        simp [hqU]
      · have hnd : ¬ p ∣ q := fun hdvd =>
          hqp ((Nat.prime_dvd_prime_iff_eq hp (hS q hqS)).mp hdvd)
        simp [hqp, padicValNat.eq_zero_of_not_dvd hnd]
  ext p
  constructor <;> intro hp
  · have hpr := hS p (hT₁ hp)
    haveI : Fact (Nat.Prime p) := ⟨hpr⟩
    have hv_eq := congrArg (padicValRat p) heq
    rw [padicValRat.div h2ne h1ne, padicValRat.of_nat, padicValRat.of_nat,
        padicValRat.pow, hpad T₁ hT₁ p hpr, hpad T₂ hT₂ p hpr, if_pos hp] at hv_eq
    by_contra hnot
    rw [if_neg hnot] at hv_eq
    omega
  · have hpr := hS p (hT₂ hp)
    haveI : Fact (Nat.Prime p) := ⟨hpr⟩
    have hv_eq := congrArg (padicValRat p) heq
    rw [padicValRat.div h2ne h1ne, padicValRat.of_nat, padicValRat.of_nat,
        padicValRat.pow, hpad T₁ hT₁ p hpr, hpad T₂ hT₂ p hpr, if_pos hp] at hv_eq
    by_contra hnot
    rw [if_neg hnot] at hv_eq
    omega

theorem OMA.solution : type_of% @OMA.S_mo_350291.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B u hu
    have hdisc : disc (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * disc A B := by
      unfold disc; ring
    refine ⟨hdisc, ?_⟩
    unfold jInv
    rw [hdisc]
    by_cases hd : disc A B = 0
    · simp [hd]
    · have hu12 : u ^ 12 ≠ 0 := pow_ne_zero 12 hu
      field_simp
  · intro A B d hd
    have hdisc : disc (d ^ 2 * A) (d ^ 3 * B) = d ^ 6 * disc A B := by
      unfold disc; ring
    refine ⟨hdisc, ?_⟩
    unfold jInv
    rw [hdisc]
    by_cases hdz : disc A B = 0
    · simp [hdz]
    · have hd6 : d ^ 6 ≠ 0 := pow_ne_zero 6 hd
      field_simp
  · intro A B d₁ d₂ hA hB hd₁ hd₂
    constructor
    · rintro ⟨u, hu, hAeq, hBeq⟩
      have hu4 : (d₂ / d₁) ^ 2 = u ^ 4 := by
        have h1 : d₂ ^ 2 = u ^ 4 * d₁ ^ 2 := by
          have : d₂ ^ 2 * A = u ^ 4 * d₁ ^ 2 * A := by linarith
          exact mul_right_cancel₀ hA this
        field_simp
        linarith
      have hu6 : (d₂ / d₁) ^ 3 = u ^ 6 := by
        have h1 : d₂ ^ 3 = u ^ 6 * d₁ ^ 3 := by
          have : d₂ ^ 3 * B = u ^ 6 * d₁ ^ 3 * B := by linarith
          exact mul_right_cancel₀ hB this
        field_simp
        linarith
      refine ⟨u, hu, ?_⟩
      have hdq : (d₂ / d₁) * (d₂ / d₁) ^ 2 = (d₂ / d₁) ^ 3 := by ring
      rw [hu4, hu6] at hdq
      have hu4ne : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
      have hmul : (d₂ / d₁) * u ^ 4 = u ^ 2 * u ^ 4 := by linarith
      exact mul_right_cancel₀ hu4ne hmul
    · rintro ⟨v, hv, hdiv⟩
      have hd2 : d₂ = v ^ 2 * d₁ := by field_simp at hdiv; linarith
      refine ⟨v, hv, ?_, ?_⟩ <;> rw [hd2] <;> ring
  · intro A B S hA hB hS T₁ hT₁ T₂ hT₂ hiso
    rw [Finset.mem_powerset] at hT₁ hT₂
    have h1ne : ((∏ p ∈ T₁, p : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos (fun p hp => (hS p (hT₁ hp)).pos)).ne'
    have h2ne : ((∏ p ∈ T₂, p : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos (fun p hp => (hS p (hT₂ hp)).pos)).ne'
    rcases hiso with ⟨u, hu, hAeq, hBeq⟩
    have h1 : ((∏ p ∈ T₂, p : ℕ) : ℚ) ^ 2 = u ^ 4 * ((∏ p ∈ T₁, p : ℕ) : ℚ) ^ 2 := by
      exact mul_right_cancel₀ hA (by linarith)
    have h2 : ((∏ p ∈ T₂, p : ℕ) : ℚ) ^ 3 = u ^ 6 * ((∏ p ∈ T₁, p : ℕ) : ℚ) ^ 3 := by
      exact mul_right_cancel₀ hB (by linarith)
    have hu4 : (((∏ p ∈ T₂, p : ℕ) : ℚ) / ((∏ p ∈ T₁, p : ℕ) : ℚ)) ^ 2 = u ^ 4 := by
      field_simp; linarith
    have hu6 : (((∏ p ∈ T₂, p : ℕ) : ℚ) / ((∏ p ∈ T₁, p : ℕ) : ℚ)) ^ 3 = u ^ 6 := by
      field_simp; linarith
    have hdq : (((∏ p ∈ T₂, p : ℕ) : ℚ) / ((∏ p ∈ T₁, p : ℕ) : ℚ)) * u ^ 4 = u ^ 2 * u ^ 4 := by
      calc _ = (((∏ p ∈ T₂, p : ℕ) : ℚ) / ((∏ p ∈ T₁, p : ℕ) : ℚ)) *
              (((∏ p ∈ T₂, p : ℕ) : ℚ) / ((∏ p ∈ T₁, p : ℕ) : ℚ)) ^ 2 := by rw [hu4]
        _ = (((∏ p ∈ T₂, p : ℕ) : ℚ) / ((∏ p ∈ T₁, p : ℕ) : ℚ)) ^ 3 := by ring
        _ = u ^ 6 := hu6
        _ = u ^ 2 * u ^ 4 := by ring
    have heq : ((∏ p ∈ T₂, p : ℕ) : ℚ) / ((∏ p ∈ T₁, p : ℕ) : ℚ) = u ^ 2 :=
      mul_right_cancel₀ (pow_ne_zero 4 hu) hdq
    exact prod_primes_div_sq S hS T₁ T₂ hT₁ hT₂ u hu heq
