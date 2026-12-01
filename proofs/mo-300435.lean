import OMAStatements.S_mo_300435

open IntermediateField OMA.S_mo_300435

private theorem exists_rootAt {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w ^ n = 1) :
    ∃ j < n, w = rootAt n j := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨j, hj, hjw⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one hw
  refine ⟨j, hj, ?_⟩
  rw [← hjw, ← Complex.exp_nat_mul, rootAt]
  congr 1
  ring

private theorem re_sum_rootAt (n k j : ℕ) (a : ℕ → ℚ) :
    (∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * rootAt n j ^ i).re = cosineSum n k j a := by
  rw [Complex.re_sum, cosineSum]
  apply Finset.sum_congr rfl
  intro i _
  have harg :
      (i : ℂ) * (2 * Real.pi * Complex.I * (j / (n : ℂ))) =
        ((2 * Real.pi * (j : ℝ) * i / n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [rootAt, ← Complex.exp_nat_mul, harg, Complex.mul_re, Complex.ratCast_re,
    Complex.ratCast_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

theorem OMA.solution : type_of% @OMA.S_mo_300435.main := by
  intro n k hn _ ζ hζ a σ α hα
  let F := ℚ⟮ζ⟯
  let g : F := generator ζ
  let p (w : F) : F := ∑ i ∈ Finset.Icc 1 k, (a i : F) * w ^ i
  have hp (w : F) : σ (p w) = p (σ w) := by
    simp only [p, map_sum, map_mul, map_ratCast, map_pow]
  have hp_coe (w : F) : F.val (p w) = ∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * (w : ℂ) ^ i := by
    simp only [p, map_sum, map_mul, map_ratCast, map_pow, coe_val]
  have hg : g ^ n = 1 := by
    apply F.val.injective
    change F.val (g ^ n) = F.val 1
    rw [map_pow, map_one]
    exact hζ
  have hσg : (σ g : ℂ) ^ n = 1 := by
    change (F.val.comp σ.toAlgHom) g ^ n = 1
    rw [← map_pow, hg, map_one]
  -- On the unit circle, conjugation of the evaluation replaces its argument by its inverse.
  have real_iff (w : F) (hw : (w : ℂ) ^ n = 1) :
      (F.val (p w)).im = 0 ↔ p w⁻¹ = p w := by
    have hconj : starRingEnd ℂ (F.val (p w)) = F.val (p w⁻¹) := by
      rw [hp_coe, hp_coe]
      simp only [map_sum, map_mul, map_ratCast, map_pow, IntermediateField.coe_inv,
        ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hw hn.ne')]
    rw [← Complex.conj_eq_iff_im, hconj]
    exact F.val.injective.eq_iff
  have hfixed : p g⁻¹ = p g := (real_iff g hζ).mp hα
  have hfixed' : p (σ g)⁻¹ = p (σ g) := by
    simpa only [hp, map_inv₀] using congrArg σ hfixed
  obtain ⟨j, hj, hroot⟩ := exists_rootAt hn hζ
  obtain ⟨j', hj', hroot'⟩ := exists_rootAt hn hσg
  have hαimage : σ α = p (σ g) := hp g
  refine ⟨?_, j, hj, j', hj', hroot, hroot', ?_, ?_⟩
  · rw [hαimage]
    exact (real_iff (σ g) hσg).mpr hfixed'
  · change (F.val (p g)).re = cosineSum n k j a
    rw [hp_coe, show (g : ℂ) = ζ from rfl, hroot]
    exact re_sum_rootAt n k j a
  · rw [hαimage]
    change (F.val (p (σ g))).re = cosineSum n k j' a
    rw [hp_coe, hroot']
    exact re_sum_rootAt n k j' a
