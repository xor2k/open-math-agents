import OMAStatements.S_mo_434363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434363.main := by
  constructor
  · intro ω₁ ω₂ hω₁ hτ
    have hli : ∀ x y : ℝ, (x : ℂ) * ω₁ + (y : ℂ) * ω₂ = 0 → x = 0 ∧ y = 0 := by
      intro x y h
      have hd : (x : ℂ) + (y : ℂ) * (ω₂ / ω₁) = 0 := by
        have := congrArg (· / ω₁) h
        field_simp [hω₁] at this ⊢
        linear_combination this
      have him := congrArg Complex.im hd
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero, zero_add, Complex.zero_im] at him
      have hy : y = 0 := (mul_eq_zero.mp him).resolve_right hτ.ne'
      subst hy
      have hre := congrArg Complex.re hd
      simp at hre
      exact ⟨hre, rfl⟩
    refine ⟨hli, fun γ ↦ ?_⟩
    dsimp only
    have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
      have := γ.2; rwa [Matrix.det_fin_two] at this
    have hdetC : (γ.1 0 0 : ℂ) * (γ.1 1 1 : ℂ) - (γ.1 0 1 : ℂ) * (γ.1 1 0 : ℂ) = 1 := by
      exact_mod_cast hdet
    have hω₁' : (γ.1 1 0 : ℂ) * ω₂ + (γ.1 1 1 : ℂ) * ω₁ ≠ 0 := by
      intro h0
      have ⟨hc, hd⟩ := hli (γ.1 1 1 : ℝ) (γ.1 1 0 : ℝ) (by push_cast; linear_combination h0)
      have hc' : γ.1 1 1 = 0 := by exact_mod_cast hc
      have hd' : γ.1 1 0 = 0 := by exact_mod_cast hd
      rw [hc', hd'] at hdet; norm_num at hdet
    refine ⟨hω₁', ?_, ?_⟩
    · have hdenom : (γ.1 1 0 : ℂ) * (ω₂ / ω₁) + (γ.1 1 1 : ℂ) ≠ 0 := by
        intro h0; apply hω₁'
        have := congrArg (· * ω₁) h0
        field_simp [hω₁] at this ⊢
        linear_combination this
      have hratio : ((γ.1 0 0 : ℂ) * ω₂ + (γ.1 0 1 : ℂ) * ω₁) /
          ((γ.1 1 0 : ℂ) * ω₂ + (γ.1 1 1 : ℂ) * ω₁) =
          ((γ.1 0 0 : ℂ) * (ω₂ / ω₁) + (γ.1 0 1 : ℂ)) /
          ((γ.1 1 0 : ℂ) * (ω₂ / ω₁) + (γ.1 1 1 : ℂ)) := by
        field_simp [hω₁, hω₁', hdenom]
      rw [hratio, Complex.div_im]
      set τ := ω₂ / ω₁
      have hns : 0 < Complex.normSq ((γ.1 1 0 : ℂ) * τ + (γ.1 1 1 : ℂ)) :=
        Complex.normSq_pos.mpr hdenom
      have hdetR : (γ.1 0 0 : ℝ) * (γ.1 1 1 : ℝ) - (γ.1 0 1 : ℝ) * (γ.1 1 0 : ℝ) = 1 := by
        exact_mod_cast hdet
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
      have hsub : ((γ.1 0 0 : ℝ) * τ.im) * ((γ.1 1 0 : ℝ) * τ.re + (γ.1 1 1 : ℝ)) -
          ((γ.1 0 0 : ℝ) * τ.re + (γ.1 0 1 : ℝ)) * ((γ.1 1 0 : ℝ) * τ.im) = τ.im := by
        linear_combination τ.im * hdetR
      have hlhs : ((γ.1 0 0 : ℝ) * τ.im) * ((γ.1 1 0 : ℝ) * τ.re + (γ.1 1 1 : ℝ)) / Complex.normSq ((γ.1 1 0 : ℂ) * τ + (γ.1 1 1 : ℂ)) -
          ((γ.1 0 0 : ℝ) * τ.re + (γ.1 0 1 : ℝ)) * ((γ.1 1 0 : ℝ) * τ.im) / Complex.normSq ((γ.1 1 0 : ℂ) * τ + (γ.1 1 1 : ℂ)) =
          τ.im / Complex.normSq ((γ.1 1 0 : ℂ) * τ + (γ.1 1 1 : ℂ)) := by rw [← sub_div, hsub]
      have hrew : ((γ.1 0 0 : ℝ) * τ.im) * ((γ.1 1 0 : ℝ) * τ.re + (γ.1 1 1 : ℝ)) - ((γ.1 0 0 : ℝ) * τ.re + (γ.1 0 1 : ℝ)) * ((γ.1 1 0 : ℝ) * τ.im) = τ.im := hsub
      simp only [← sub_div, hrew]
      exact div_pos hτ hns
    · intro m n
      refine ⟨m * γ.1 0 0 - n * γ.1 0 1, n * γ.1 1 1 - m * γ.1 1 0, ?_⟩
      push_cast
      linear_combination -((m : ℂ) * ω₁ + (n : ℂ) * ω₂) * hdetC
  · intro a b c d z w hdet hz hw
    have hdetC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
    constructor
    · rw [div_sub_div _ _ hz hw]
      congr 1
      linear_combination (z - w) * hdetC
    · have hnum : HasDerivAt (fun u : ℂ ↦ (a : ℂ) * u + (b : ℂ)) (a : ℂ) z := by
        simpa using (hasDerivAt_id z |>.const_mul (a : ℂ)).add_const (b : ℂ)
      have hden : HasDerivAt (fun u : ℂ ↦ (c : ℂ) * u + (d : ℂ)) (c : ℂ) z := by
        simpa using (hasDerivAt_id z |>.const_mul (c : ℂ)).add_const (d : ℂ)
      have hdiv := hnum.div hden hz
      have hval : ((a : ℂ) * ((c : ℂ) * z + (d : ℂ)) - ((a : ℂ) * z + (b : ℂ)) * (c : ℂ)) /
          ((c : ℂ) * z + (d : ℂ)) ^ 2 = (((c : ℂ) * z + (d : ℂ)) ^ 2)⁻¹ := by
        rw [show (a : ℂ) * ((c : ℂ) * z + (d : ℂ)) - ((a : ℂ) * z + (b : ℂ)) * (c : ℂ) = 1 by
          linear_combination hdetC, one_div]
      rwa [hval] at hdiv
