import OMAStatements.S_mo_125606
open OMA.S_mo_125606

lemma mo125606_perm_cross {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ j, σ j ≤ i ∧ i ≤ j := by
  classical
  by_contra! h
  have hs : (Finset.Iic i).image σ.symm ⊆ Finset.Iio i := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    apply Finset.mem_Iio.mpr
    apply h
    simpa using Finset.mem_Iic.mp hk
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ σ.symm.injective, Fin.card_Iic, Fin.card_Iio] at hc
  omega

lemma mo125606_v_ne_zero {n : ℕ} (a : Fin n → ℕ) (ha : StrictMono a) : V a ≠ 0 := by
  unfold V
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  apply ha.injective
  change (a i : ℚ) = (a j : ℚ) at h
  exact_mod_cast h

theorem OMA.solution : type_of% @OMA.S_mo_125606.main := by
  constructor
  · intro n a b ha hb
    constructor
    · rintro ⟨i, hi⟩
      unfold binomSchur
      suffices hz : (B a b).det = 0 by rw [hz, zero_div]
      rw [Matrix.det_apply]
      apply Finset.sum_eq_zero
      intro σ _
      obtain ⟨j, hj₁, hj₂⟩ := mo125606_perm_cross σ i
      have hlt : a (σ j) < b j :=
        lt_of_le_of_lt (ha.monotone hj₁) (lt_of_lt_of_le hi (hb.monotone hj₂))
      have hz : B a b (σ j) j = 0 := by
        change (((a (σ j)).choose (b j) : ℕ) : ℚ) = 0
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
      have hpz : (∏ k, B a b (σ k) k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hz
      rw [hpz, smul_zero]
    · have hmat :
          (Matrix.of fun i j => ((a i).descFactorial (b j) : ℚ)) =
            B a b * Matrix.diagonal (fun j => ((b j).factorial : ℚ)) := by
        ext i j
        rw [Matrix.mul_diagonal]
        change (((a i).descFactorial (b j) : ℕ) : ℚ) =
          ((a i).choose (b j) : ℚ) * ((b j).factorial : ℚ)
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
      have hp : (∏ j, ((b j).factorial : ℚ)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j _
        exact_mod_cast Nat.factorial_ne_zero (b j)
      rw [binomSchur, shifted, hmat, Matrix.det_mul, Matrix.det_diagonal]
      apply (eq_mul_inv_iff_mul_eq₀ hp).mpr
      simp only [div_eq_mul_inv]
      ring
  · intro n a b ha hb
    have hv : V a ≠ 0 := mo125606_v_ne_zero a ha
    have hm : V (a ∘ Fin.succ) ≠ 0 :=
      mo125606_v_ne_zero _ (ha.comp Fin.strictMono_succ)
    unfold binomSchur
    conv_lhs => rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (-1 : ℚ) ^ j.val * ((a 0).choose (b j) : ℚ) *
        (B (a ∘ Fin.succ) (b ∘ j.succAbove)).det / V a =
      (V (a ∘ Fin.succ) / V a) *
        ((-1 : ℚ) ^ j.val * ((a 0).choose (b j) : ℚ) *
          ((B (a ∘ Fin.succ) (b ∘ j.succAbove)).det / V (a ∘ Fin.succ)))
    field_simp [hv, hm] <;> ring
