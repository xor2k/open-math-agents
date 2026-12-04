import OMAStatements.S_mo_460424

/-!
Proof of the Weber modular function product identity `f(τ) f₁(τ) f₂(τ) = √2` for `Im(τ) > 0`.
Rewriting all four `ModularForm.eta` factors in terms of `w = exp(π i τ)` reduces the claim
to matching the exponential prefactors and splitting `∏' n, (1 - z^(n+1))` into odd and even
powers of `z`.
-/

namespace OMA.P_mo_460424

private lemma multipliable_one_sub_odd_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Multipliable (fun k : ℕ => 1 - z ^ (2 * k + 1)) := by
  have hsum : Summable (fun k : ℕ => ‖-(z ^ (2 * k + 1))‖) := by
    have hgeom : Summable (fun k : ℕ => ‖z‖ * (‖z‖ ^ 2) ^ k) :=
      (summable_geometric_of_lt_one (sq_nonneg _)
        (by nlinarith [norm_nonneg z])).mul_left ‖z‖
    refine hgeom.congr (fun k => ?_)
    rw [norm_neg, norm_pow, pow_add, pow_one, pow_mul]
    ring
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hsum

private lemma tprod_one_sub_pow_split {z : ℂ} (hz : ‖z‖ < 1) :
    (∏' n : ℕ, (1 - z ^ (n + 1))) =
      (∏' k : ℕ, (1 - z ^ (2 * k + 1))) * (∏' k : ℕ, (1 - (z ^ 2) ^ (k + 1))) := by
  have he : Multipliable (fun k : ℕ => 1 - z ^ (2 * k + 1)) :=
    multipliable_one_sub_odd_pow hz
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  have ho_eq : (fun k : ℕ => 1 - z ^ (2 * k + 1 + 1)) = (fun k : ℕ => 1 - (z ^ 2) ^ (k + 1)) := by
    ext k
    congr 1
    rw [← pow_mul]
    ring_nf
  have ho : Multipliable (fun k : ℕ => 1 - z ^ (2 * k + 1 + 1)) := by
    rw [ho_eq]
    exact ModularForm.multipliable_one_sub_pow hz2
  have hsplit := (tprod_even_mul_odd (f := fun n : ℕ => 1 - z ^ (n + 1)) he ho).symm
  simpa [ho_eq] using hsplit

private lemma tprod_weber_identity {w : ℂ} (hw : ‖w‖ < 1) :
    (∏' n : ℕ, (1 - (-w) ^ (n + 1))) * (∏' n : ℕ, (1 - w ^ (n + 1))) *
        (∏' n : ℕ, (1 - (w ^ 4) ^ (n + 1))) =
      (∏' n : ℕ, (1 - (w ^ 2) ^ (n + 1))) ^ 3 := by
  have hnw : ‖-w‖ < 1 := by simpa using hw
  have hw2 : ‖w ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg w]
  have hodd :
      (∏' k : ℕ, (1 - (-w) ^ (2 * k + 1))) * (∏' k : ℕ, (1 - w ^ (2 * k + 1))) =
        ∏' k : ℕ, (1 - (w ^ 2) ^ (2 * k + 1)) := by
    rw [← (multipliable_one_sub_odd_pow hnw).tprod_mul (multipliable_one_sub_odd_pow hw)]
    congr 1
    ext k
    have hneg : (-w) ^ (2 * k + 1) = -(w ^ (2 * k + 1)) := Odd.neg_pow ⟨k, rfl⟩ w
    rw [hneg]
    calc
      (1 - -(w ^ (2 * k + 1))) * (1 - w ^ (2 * k + 1))
          = 1 - (w ^ (2 * k + 1)) ^ 2 := by ring
      _ = 1 - (w ^ 2) ^ (2 * k + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h4 : (w ^ 2) ^ 2 = w ^ 4 := by ring
  have hn2 : (-w) ^ 2 = w ^ 2 := by ring
  have s1 := tprod_one_sub_pow_split hnw
  rw [hn2] at s1
  have s2 := tprod_one_sub_pow_split hw
  have s3 := tprod_one_sub_pow_split hw2
  rw [h4] at s3
  calc
    (∏' n : ℕ, (1 - (-w) ^ (n + 1))) * (∏' n : ℕ, (1 - w ^ (n + 1))) *
        (∏' n : ℕ, (1 - (w ^ 4) ^ (n + 1)))
        = ((∏' k : ℕ, (1 - (-w) ^ (2 * k + 1))) * (∏' k : ℕ, (1 - (w ^ 2) ^ (k + 1)))) *
            ((∏' k : ℕ, (1 - w ^ (2 * k + 1))) * (∏' k : ℕ, (1 - (w ^ 2) ^ (k + 1)))) *
            (∏' n : ℕ, (1 - (w ^ 4) ^ (n + 1))) := by rw [s1, s2]
    _ = ((∏' k : ℕ, (1 - (-w) ^ (2 * k + 1))) * (∏' k : ℕ, (1 - w ^ (2 * k + 1)))) *
            (∏' n : ℕ, (1 - (w ^ 4) ^ (n + 1))) *
            (∏' k : ℕ, (1 - (w ^ 2) ^ (k + 1))) ^ 2 := by ring
    _ = ((∏' k : ℕ, (1 - (w ^ 2) ^ (2 * k + 1))) *
            (∏' n : ℕ, (1 - (w ^ 4) ^ (n + 1)))) *
          (∏' k : ℕ, (1 - (w ^ 2) ^ (k + 1))) ^ 2 := by rw [hodd]
    _ = (∏' n : ℕ, (1 - (w ^ 2) ^ (n + 1))) *
          (∏' k : ℕ, (1 - (w ^ 2) ^ (k + 1))) ^ 2 := by rw [← s3]
    _ = (∏' n : ℕ, (1 - (w ^ 2) ^ (n + 1))) ^ 3 := by ring

end OMA.P_mo_460424

theorem OMA.solution : type_of% @OMA.S_mo_460424.main := by
  intro τ hτ
  have hη : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  let w : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  have hw : ‖w‖ < 1 := by
    dsimp [w]
    rw [Complex.norm_exp]
    have hre : (Real.pi * Complex.I * τ).re = -(Real.pi * τ.im) := by
      simp [mul_assoc]
    rw [hre, Real.exp_lt_one_iff]
    linarith [mul_pos Real.pi_pos hτ]
  have h_pref :
      Complex.exp (-(Real.pi * Complex.I) / 24) *
        Function.Periodic.qParam 24 ((τ + 1) / 2) *
        Function.Periodic.qParam 24 (τ / 2) *
        Function.Periodic.qParam 24 (2 * τ) =
      Function.Periodic.qParam 24 τ ^ 3 := by
    simp only [Function.Periodic.qParam, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq1 : ∀ n : ℕ, ModularForm.eta_q n ((τ + 1) / 2) = (-w) ^ (n + 1) := by
    intro n
    rw [ModularForm.eta_q_eq_pow]
    congr 1
    have hexp : 2 * ↑Real.pi * Complex.I * ((τ + 1) / 2) = Real.pi * Complex.I * τ + Real.pi * Complex.I := by
      ring
    rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
    dsimp [w]
    ring
  have hq2 : ∀ n : ℕ, ModularForm.eta_q n (τ / 2) = w ^ (n + 1) := by
    intro n
    rw [ModularForm.eta_q_eq_pow]
    congr 1
    dsimp [w]
    congr 1
    ring
  have hq3 : ∀ n : ℕ, ModularForm.eta_q n (2 * τ) = (w ^ 4) ^ (n + 1) := by
    intro n
    rw [ModularForm.eta_q_eq_pow]
    congr 1
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq0 : ∀ n : ℕ, ModularForm.eta_q n τ = (w ^ 2) ^ (n + 1) := by
    intro n
    rw [ModularForm.eta_q_eq_pow]
    congr 1
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h_eta :
      Complex.exp (-(Real.pi * Complex.I) / 24) * ModularForm.eta ((τ + 1) / 2) *
          ModularForm.eta (τ / 2) * ModularForm.eta (2 * τ) =
        ModularForm.eta τ ^ 3 := by
    simp only [ModularForm.eta, hq1, hq2, hq3, hq0]
    calc
      Complex.exp (-(Real.pi * Complex.I) / 24) *
          (Function.Periodic.qParam 24 ((τ + 1) / 2) * ∏' n : ℕ, (1 - (-w) ^ (n + 1))) *
          (Function.Periodic.qParam 24 (τ / 2) * ∏' n : ℕ, (1 - w ^ (n + 1))) *
          (Function.Periodic.qParam 24 (2 * τ) * ∏' n : ℕ, (1 - (w ^ 4) ^ (n + 1)))
          = (Complex.exp (-(Real.pi * Complex.I) / 24) *
              Function.Periodic.qParam 24 ((τ + 1) / 2) *
              Function.Periodic.qParam 24 (τ / 2) *
              Function.Periodic.qParam 24 (2 * τ)) *
            ((∏' n : ℕ, (1 - (-w) ^ (n + 1))) * (∏' n : ℕ, (1 - w ^ (n + 1))) *
              (∏' n : ℕ, (1 - (w ^ 4) ^ (n + 1)))) := by ring
      _ = Function.Periodic.qParam 24 τ ^ 3 * (∏' n : ℕ, (1 - (w ^ 2) ^ (n + 1))) ^ 3 := by
            rw [h_pref, OMA.P_mo_460424.tprod_weber_identity hw]
      _ = (Function.Periodic.qParam 24 τ * ∏' n : ℕ, (1 - (w ^ 2) ^ (n + 1))) ^ 3 := by ring
  unfold OMA.S_mo_460424.weberF OMA.S_mo_460424.weberF1 OMA.S_mo_460424.weberF2
  calc
    Complex.exp (-(Real.pi * Complex.I) / 24) * ModularForm.eta ((τ + 1) / 2) / ModularForm.eta τ *
        (ModularForm.eta (τ / 2) / ModularForm.eta τ) *
        ((Real.sqrt 2 : ℂ) * ModularForm.eta (2 * τ) / ModularForm.eta τ)
        = (Real.sqrt 2 : ℂ) *
            (Complex.exp (-(Real.pi * Complex.I) / 24) * ModularForm.eta ((τ + 1) / 2) *
              ModularForm.eta (τ / 2) * ModularForm.eta (2 * τ)) /
            ModularForm.eta τ ^ 3 := by ring
    _ = (Real.sqrt 2 : ℂ) * ModularForm.eta τ ^ 3 / ModularForm.eta τ ^ 3 := by rw [h_eta]
    _ = (Real.sqrt 2 : ℂ) := mul_div_cancel_right₀ _ (pow_ne_zero 3 hη)
