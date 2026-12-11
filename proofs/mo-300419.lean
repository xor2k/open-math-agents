import OMAStatements.S_mo_300419

namespace OMA.S_mo_300419_proof

open OMA.S_mo_300419

private lemma part1 (K V_W V_Z : Type*) [Field K] [AddCommGroup V_W] [AddCommGroup V_Z]
    (gStar : V_W →+ V_Z) (c : K) :
    (∀ x, cotangentBeta K gStar (cotangentAlpha gStar c x) = 0) ∧
    Function.Surjective (cotangentBeta K gStar) ∧
    (IsShortExactCotangent gStar c ↔ c ≠ 0) := by
  have hcomplex : ∀ x, cotangentBeta K gStar (cotangentAlpha gStar c x) = 0 := by
    intro x
    simp [cotangentBeta, cotangentAlpha]
  have hsurj : Function.Surjective (cotangentBeta K gStar) := by
    intro v
    exact ⟨((0, v), 0), by simp [cotangentBeta]⟩
  refine ⟨hcomplex, hsurj, ?_⟩
  constructor
  · intro h hc
    have heq : cotangentAlpha gStar c (0, 0) = cotangentAlpha gStar c (1, 0) := by
      simp [cotangentAlpha, hc]
    exact zero_ne_one (congrArg Prod.fst (h.1 heq))
  · intro hc
    refine ⟨?_, hsurj, ?_⟩
    · intro x y hxy
      have h1 : c * x.1 = c * y.1 := congrArg (fun p => p.1.1) hxy
      have h2 : -x.2 = -y.2 := congrArg Prod.snd hxy
      exact Prod.ext (mul_left_cancel₀ hc h1) (neg_inj.mp h2)
    · intro y
      constructor
      · intro hy
        refine ⟨(c⁻¹ * y.1.1, -y.2), ?_⟩
        have hy' : y.1.2 = -gStar y.2 := eq_neg_of_add_eq_zero_left hy
        ext
        · simp [cotangentAlpha, mul_inv_cancel_left₀ hc]
        · simp [cotangentAlpha, hy']
        · simp [cotangentAlpha]
      · rintro ⟨x, rfl⟩
        exact hcomplex x

private lemma part2 (K : Type*) [Field K] (u : Polynomial K) (hu : u.eval 0 ≠ 0) :
    conormalDerivCoeff u 1 = u.eval 0 ∧
    (∀ e : ℕ, 2 ≤ e → conormalDerivCoeff u e = 0) ∧
    (∀ e : ℕ, 1 ≤ e → (conormalDerivCoeff u e ≠ 0 ↔ e = 1)) := by
  have h1 : conormalDerivCoeff u 1 = u.eval 0 := by
    simp [conormalDerivCoeff]
  have h2 : ∀ e : ℕ, 2 ≤ e → conormalDerivCoeff u e = 0 := by
    intro e he
    rcases Nat.exists_eq_add_of_le' he with ⟨k, rfl⟩
    simp [conormalDerivCoeff, Polynomial.derivative_mul]
  refine ⟨h1, h2, ?_⟩
  intro e he
  constructor
  · intro hne
    by_contra he1
    have he2 : 2 ≤ e := by omega
    exact hne (h2 e he2)
  · rintro rfl
    rwa [h1]

private lemma part3 (K : Type*) [Field K] (u : Polynomial K) (e : ℕ) (he : 1 ≤ e) :
    Polynomial.X * Polynomial.derivative (u * Polynomial.X ^ e) =
      logDerivNumer u e * Polynomial.X ^ e ∧
    (u.eval 0 ≠ 0 → logResidueAtZero u e = (e : K)) := by
  constructor
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      Nat.add_sub_cancel, logDerivNumer]
    simp only [pow_succ]
    ring
  · intro hu
    simp [logResidueAtZero, logDerivNumer, mul_div_cancel_right₀ _ hu]

private lemma tame_eq_one_iff (n : ℕ) (a : ℤ) :
    tameResidueMod n a = tameResidueMod n 1 ↔ (n : ℤ) ∣ (a - 1) := by
  unfold tameResidueMod
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma part4 :
    (∀ (n : ℕ) (e : ℕ) (m : ℤ),
      tameResidueMod n ((e : ℤ) * m) = (e : ZMod n) * tameResidueMod n m) ∧
    (∀ (n : ℕ) (m : ℤ), tameResidueMod n ((1 : ℤ) * m) = tameResidueMod n m) ∧
    (∀ (n e : ℕ), 1 ≤ e →
      (tameResidueMod n (e : ℤ) = tameResidueMod n 1 ↔ (n : ℤ) ∣ ((e : ℤ) - 1))) ∧
    (∀ (n : ℕ), 2 ≤ n → tameResidueMod n 2 ≠ tameResidueMod n 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n e m
    simp [tameResidueMod]
  · intro n m
    simp
  · intro n e _
    exact tame_eq_one_iff n e
  · intro n hn h
    have hd : (n : ℤ) ∣ ((2 : ℤ) - 1) := (tame_eq_one_iff n 2).mp h
    have h1 : (n : ℤ) ∣ 1 := by
      norm_num at hd
      exact hd
    have hnat : n ∣ 1 := Int.natCast_dvd_natCast.mp h1
    have hn1 : n = 1 := Nat.dvd_one.mp hnat
    omega

end OMA.S_mo_300419_proof

theorem OMA.solution : type_of% @OMA.S_mo_300419.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_300419_proof.part1
  · exact OMA.S_mo_300419_proof.part2
  · exact OMA.S_mo_300419_proof.part3
  · exact OMA.S_mo_300419_proof.part4
