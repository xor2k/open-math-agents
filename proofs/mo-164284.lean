import OMAStatements.S_mo_164284
open OMA.S_mo_164284
open Filter Topology MeasureTheory

noncomputable def mo164284K (n : ℕ) (x y : Torus) : ℂ :=
  fourier (n : ℤ) x * fourier (-(n : ℤ)) y

def mo164284P (n : ℕ) (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  if k = (n : ℤ) then a k else 0

lemma mo164284_smooth (k : ℤ) :
    ContDiff ℝ ⊤ (fun x : ℝ => fourier k (x : Torus)) := by
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff :
      ContDiff ℝ ⊤ (fun x : ℝ => (x : ℂ))))

lemma mo164284_op (n : ℕ) (u : Torus → ℂ) (x : Torus) :
    kernelOp (mo164284K n) u x = fourier (n : ℤ) x * fourierCoeff u n := by
  simp only [kernelOp, mo164284K, mul_assoc, integral_const_mul, fourierCoeff,
    smul_eq_mul]

lemma mo164284_coeff (n : ℕ) (c : ℂ) (k : ℤ) :
    fourierCoeff (fun x : Torus => fourier (n : ℤ) x * c) k =
      if k = (n : ℤ) then c else 0 := by
  have h : fourierCoeff (fourier (T := (1 : ℝ)) (n : ℤ)) k =
      if k = (n : ℤ) then 1 else 0 := by
    rw [fourierCoeff_fourier]
    by_cases hk : k = (n : ℤ)
    · subst k
      simp
    · rw [Pi.single_eq_of_ne hk, if_neg hk]
  simp only [fourierCoeff, smul_eq_mul, ← mul_assoc, integral_mul_const] at h ⊢
  rw [h]
  split <;> simp

lemma mo164284_energy (s : ℝ) (n : ℕ) (a : ℤ → ℂ) :
    energy s (mo164284P n a) = Pi.single (n : ℤ) (energy s a n) := by
  funext k
  by_cases h : k = (n : ℤ)
  · subst k
    simp [energy, mo164284P]
  · rw [Pi.single_eq_of_ne h]
    simp [energy, mo164284P, if_neg h]

theorem OMA.solution : type_of% @OMA.S_mo_164284.main := by
  refine ⟨mo164284K, mo164284P, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ((mo164284_smooth n).comp contDiff_fst).mul
      ((mo164284_smooth (-(n : ℤ))).comp contDiff_snd)
  · intro n u
    funext k
    rw [show kernelOp (mo164284K n) u =
      (fun x => fourier (n : ℤ) x * fourierCoeff u n) from funext (mo164284_op n u),
      mo164284_coeff]
    by_cases h : k = (n : ℤ)
    · subst k
      simp [mo164284P]
    · simp [mo164284P, if_neg h]
  · intro n s a ha
    unfold Sobolev at *
    unfold normSq
    rw [mo164284_energy]
    refine ⟨?_, ?_⟩
    · exact (hasSum_pi_single _ _).summable
    · rw [tsum_pi_single]
      exact ha.le_tsum (n : ℤ) (fun k _ => by
        unfold energy
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
  · intro s a ha
    simp only [normSq, mo164284_energy, tsum_pi_single]
    have hs : Summable (fun n : ℕ => energy s a (n : ℤ)) :=
      ha.comp_injective (Nat.cast_injective (R := ℤ))
    exact hs.tendsto_atTop_zero
  · have h (n : ℕ) : mo164284K n 0 0 = 1 := by simp [mo164284K]
    simp only [h]
    intro ht
    have := tendsto_nhds_unique ht (tendsto_const_nhds (x := (1 : ℂ)))
    norm_num at this
