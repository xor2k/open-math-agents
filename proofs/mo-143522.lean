import OMAStatements.S_mo_143522
open OMA.S_mo_143522

lemma exp_zpow_143522 (t : ℂ) (k : ℤ) :
    Complex.exp ((k : ℂ) * t) = Complex.exp t ^ k := by
  exact Complex.exp_int_mul t k

lemma natAbs_pow_143522 (z : ℂ) (k : ℤ) :
    z ^ k = 1 ↔ z ^ k.natAbs = 1 := by
  cases k with
  | ofNat m => simp
  | negSucc m =>
    change z ^ (-(↑(m + 1) : ℤ)) = 1 ↔ z ^ (m + 1) = 1
    rw [zpow_neg, zpow_natCast, inv_eq_one]

theorem OMA.solution : type_of% @OMA.S_mo_143522.main := by
  constructor
  · intro n q hq
    classical
    let d : ℕ := ∏ i : Fin n, (q i).den
    have hd : 0 < d := by
      exact Finset.prod_pos fun i _ => (q i).pos
    have hden (i : Fin n) : (q i).den ∣ d := by
      exact Finset.dvd_prod_of_mem (fun j : Fin n => (q j).den) (Finset.mem_univ i)
    choose b hb using hden
    let a : Fin n → ℤ := fun i => (b i : ℤ) * (q i).num
    have ha (i : Fin n) : (a i : ℝ) = (d : ℝ) * (q i : ℝ) := by
      have hdi : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).pos.ne'
      have hi := congrArg (fun m : ℕ => (m : ℝ)) (hb i)
      push_cast at hi
      simp only [a, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
      rw [hi]
      field_simp
    have han (i : Fin n) : a i ≠ 0 := by
      intro hi
      have hh := ha i
      rw [hi, Int.cast_zero] at hh
      exact (mul_ne_zero (by exact_mod_cast hd.ne') (by exact_mod_cast hq i)) hh.symm
    have hac (i : Fin n) : (a i : ℂ) = (d : ℂ) * ((q i : ℝ) : ℂ) := by
      exact_mod_cast ha i
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    refine ⟨d, a, hd, fun i => ⟨ha i, han i⟩, ?_, ?_, ?_⟩
    · intro x y
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨Complex.exp (t / (d : ℂ)), Complex.exp_ne_zero _, fun i => ?_⟩
        rw [← exp_zpow_143522, hac, ht i]
        congr 2
        field_simp
      · rintro ⟨z, hz, h⟩
        refine ⟨(d : ℂ) * Complex.log z, fun i => ?_⟩
        have he : Complex.exp ((a i : ℂ) * Complex.log z) = z ^ a i := by
          rw [exp_zpow_143522, Complex.exp_log hz]
        rw [h i, ← he, hac]
        ring_nf
    · intro j x hx
      have hj : (a j : ℂ) ≠ 0 := by exact_mod_cast han j
      let t := Complex.log ((x j)⁻¹) / (a j : ℂ)
      let z := Complex.exp t
      have hz : z ^ a j = (x j)⁻¹ := by
        dsimp [z]
        rw [← exp_zpow_143522]
        have ht : (a j : ℂ) * t = Complex.log ((x j)⁻¹) := by
          dsimp [t]
          field_simp
        rw [ht, Complex.exp_log (inv_ne_zero hx)]
      refine ⟨⟨fun i => z ^ a i * x i, ?_⟩, z, Complex.exp_ne_zero _, fun _ => rfl⟩
      simp [hz, hx]
    · intro j x y
      constructor
      · rintro ⟨z, hz, h⟩
        refine ⟨z, (natAbs_pow_143522 z (a j)).mp ?_, h⟩
        simpa [x.property, y.property] using (h j).symm
      · rintro ⟨z, hz, h⟩
        refine ⟨z, ?_, h⟩
        intro he
        have hn : (a j).natAbs ≠ 0 := by simpa using han j
        simp [he, zero_pow hn] at hz
  · intro n w
    constructor
    · intro h
      have he : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = Complex.exp 0 := by
        rw [Complex.exp_zero, Complex.exp_two_pi_mul_I]
      have hwi (i : Fin n) : ∃ k : ℤ, w i = (k : ℝ) := by
        have hi := h _ _ he i
        rw [mul_zero, Complex.exp_zero, Complex.exp_eq_one_iff] at hi
        obtain ⟨k, hk⟩ := hi
        refine ⟨k, ?_⟩
        have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
        have hk' : (w i : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          rw [hk]
        exact_mod_cast mul_right_cancel₀ hn hk'
      choose a ha using hwi
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩ s t h i
      simp only [ha, Complex.ofReal_intCast, exp_zpow_143522, h]
