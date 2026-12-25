import OMAStatements.S_mo_333000

open OMA.S_mo_333000
open CongruenceSubgroup

namespace OMA.P_mo_333000

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

lemma det_eq (g : SL) :
    g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.2

lemma smul_eq (g : SL) (z : UpperHalfPlane) :
    (↑(g • z) : ℂ) =
      ((g.1 0 0 : ℂ) * z + (g.1 0 1 : ℂ)) /
        ((g.1 1 0 : ℂ) * z + (g.1 1 1 : ℂ)) := by
  simpa using UpperHalfPlane.coe_specialLinearGroup_apply g z

lemma denom_ne (g : SL) (z : UpperHalfPlane) :
    (g.1 1 0 : ℂ) * z + (g.1 1 1 : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [Complex.mul_im] at him
  have hc : g.1 1 0 = 0 := by
    rcases him with hc | hz
    · exact_mod_cast hc
    · exact (z.im_ne_zero hz).elim
  have hb : (g.1 1 1 : ℂ) = 0 := by simpa [hc] using h
  have hb' : g.1 1 1 = 0 := by exact_mod_cast hb
  simpa [hc, hb'] using det_eq g

def raised (g : SL) (d : ℕ) (q : ℤ) (hq : g.1 1 0 = (d : ℤ) * q) : SL :=
  ⟨!![g.1 0 0, (d : ℤ) * g.1 0 1; q, g.1 1 1], by
    rw [Matrix.det_fin_two_of]
    have h := det_eq g
    rw [hq] at h
    linear_combination h⟩

lemma raised_smul (g : SL) (d : ℕ) (hd : 0 < d) (q : ℤ)
    (hq : g.1 1 0 = (d : ℤ) * q) (z : UpperHalfPlane) :
    scaleUpper d hd (g • z) = raised g d q hq • scaleUpper d hd z := by
  apply UpperHalfPlane.ext
  change (d : ℂ) * (↑(g • z) : ℂ) = ↑(raised g d q hq • scaleUpper d hd z)
  rw [smul_eq, smul_eq]
  change (d : ℂ) * _ = ((g.1 0 0 : ℂ) * ((d : ℂ) * z) +
    (((d : ℤ) * g.1 0 1 : ℤ) : ℂ)) / ((q : ℂ) * ((d : ℂ) * z) + (g.1 1 1 : ℂ))
  push_cast
  rw [hq]
  push_cast
  rw [← mul_div_assoc]
  congr 1 <;> ring

lemma raised_factor (g : SL) (d : ℕ) (hd : 0 < d) (q : ℤ)
    (hq : g.1 1 0 = (d : ℤ) * q) (z : UpperHalfPlane) :
    (g.1 1 0 : ℂ) * z + (g.1 1 1 : ℂ) =
      ((raised g d q hq).1 1 0 : ℂ) * (scaleUpper d hd z : ℂ) +
        ((raised g d q hq).1 1 1 : ℂ) := by
  change (g.1 1 0 : ℂ) * z + (g.1 1 1 : ℂ) =
    (q : ℂ) * ((d : ℂ) * z) + (g.1 1 1 : ℂ)
  rw [hq]
  push_cast
  ring

lemma reduce_one {M N : ℕ} (hm : (M : ℤ) ∣ (N : ℤ)) {a : ℤ}
    (ha : (a : ZMod N) = 1) : (a : ZMod M) = 1 := by
  have hh : ((a - 1 : ℤ) : ZMod N) = 0 := by simp [ha]
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) M).mpr
    (hm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) N).mp hh))
  exact sub_eq_zero.mp (by simpa using hz)

lemma neg_mem (N : ℕ) : (-1 : SL) ∈ Gamma0 N := by
  simp [Gamma0_mem, Matrix.SpecialLinearGroup.coe_neg, Matrix.one_apply]

end OMA.P_mo_333000

open OMA.P_mo_333000

theorem OMA.solution : type_of% @OMA.S_mo_333000.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g z
    have h (a b : ℂ) : HasDerivAt (fun w : ℂ => a * w + b) a (z : ℂ) := by
      simpa using (((hasDerivAt_id (z : ℂ)).const_mul a).add_const b)
    have hh := (h (g.1 0 0) (g.1 0 1)).div (h (g.1 1 0) (g.1 1 1)) (denom_ne g z)
    have hdet : (g.1 0 0 : ℂ) * (g.1 1 1 : ℂ) -
        (g.1 0 1 : ℂ) * (g.1 1 0 : ℂ) = 1 := by exact_mod_cast det_eq g
    have hn : (g.1 0 0 : ℂ) * ((g.1 1 0 : ℂ) * z + (g.1 1 1 : ℂ)) -
        ((g.1 0 0 : ℂ) * z + (g.1 0 1 : ℂ)) * (g.1 1 0 : ℂ) = 1 := by
      linear_combination hdet
    rw [hn, one_div] at hh
    exact hh
  · intro k f g z hc hz hf hmod hdiff
    let w : ℂ := (g.1 1 0 : ℂ) * z + (g.1 1 1 : ℂ)
    have hw : w ≠ 0 := denom_ne g z
    change f (g • z) = w ^ k * f z at hmod
    change f (g • z) * (w ^ (2 : ℕ))⁻¹ = f z at hdiff
    rw [hmod, mul_right_comm] at hdiff
    have he : w ^ k * (w ^ (2 : ℕ))⁻¹ = 1 :=
      mul_right_cancel₀ hf (by simpa only [one_mul] using hdiff)
    have he' : w ^ k = w ^ (2 : ℤ) := by
      simpa using (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 2 hw)).mp he
    have hab : (1 : ℝ) ≤ |(g.1 1 0 : ℝ)| := by
      exact_mod_cast Int.one_le_abs hc
    have him : |w.im| = |(g.1 1 0 : ℝ)| * z.im := by
      simp [w, Complex.mul_im, abs_mul, abs_of_pos z.im_pos]
    have hn : 1 < ‖w‖ := (show 1 < |w.im| by rw [him]; nlinarith).trans_le
      (Complex.abs_im_le_norm w)
    apply zpow_right_injective₀ (show 0 < ‖w‖ by linarith) (ne_of_gt hn)
    simpa only [norm_zpow] using congrArg norm he'
  · intro p hp a b k hk
    constructor
    · intro h
      have he : (p : ℤ) ^ (k - 1) = (p : ℤ) := by
        simpa using congrArg (Polynomial.eval (0 : ℤ)) h
      rw [he] at h
      have h₁ := congrArg (fun P : Polynomial ℤ => P.coeff 1) (add_right_cancel h)
      have hab : a = b := by simpa [Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] using h₁
      have hpow : (p : ℤ) ^ (k - 1) = (p : ℤ) ^ (1 : ℕ) := by
        simpa using he
      have hpos : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp.one_lt
      have hh := pow_right_injective₀ (show (0 : ℤ) < p by omega) (ne_of_gt hpos) hpow
      exact ⟨hab, by omega⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · intro M d N hd hN k f
    have hMN : (M : ℤ) ∣ (N : ℤ) := by
      exact_mod_cast (dvd_trans (dvd_mul_right M d) hN)
    have transfer (g : SL) (hg : (g.1 1 0 : ZMod N) = 0) :
        ∃ q : ℤ, ∃ hq : g.1 1 0 = (d : ℤ) * q, (q : ZMod M) = 0 := by
      have hh : ((M : ℤ) * (d : ℤ)) ∣ g.1 1 0 := by
        exact dvd_trans (by exact_mod_cast hN)
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hg)
      obtain ⟨t, ht⟩ := hh
      exact ⟨(M : ℤ) * t, by rw [ht]; ring,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right _ _)⟩
    constructor
    · intro hf g hg z
      obtain ⟨q, hq, hqM⟩ := transfer g (Gamma0_mem.mp hg)
      simpa only [levelRaise, raised_smul g d hd q hq, raised_factor g d hd q hq z] using
        hf (raised g d q hq) (Gamma0_mem.mpr hqM) (scaleUpper d hd z)
    · intro hf g hg z
      obtain ⟨haa, hbb, hc⟩ := (Gamma1_mem N g).mp hg
      obtain ⟨q, hq, hqM⟩ := transfer g hc
      have hg' : raised g d q hq ∈ Gamma1 M :=
        (Gamma1_mem _ _).mpr ⟨reduce_one hMN haa, reduce_one hMN hbb, hqM⟩
      simpa only [levelRaise, raised_smul g d hd q hq, raised_factor g d hd q hq z] using
        hf _ hg' (scaleUpper d hd z)
  · intro d hd a s _
    let F : ℕ → ℂ := fun n => oldformCoeff d a n / (n : ℂ) ^ s
    have hi : Function.Injective (fun n : ℕ => d * n) := fun x y h =>
      Nat.eq_of_mul_eq_mul_left hd h
    have hs : Function.support F ⊆ Set.range (fun n : ℕ => d * n) := by
      intro n hn
      by_contra hn'
      have hnd : ¬ d ∣ n := fun ⟨m, hm⟩ => hn' ⟨m, hm.symm⟩
      exact hn (by simp [F, oldformCoeff, hnd])
    change ∑' n, F n = _
    rw [← hi.tsum_eq hs]
    simp only [F, oldformCoeff, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hd,
      Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  · intro N k hk f hf z
    have hfix : (-1 : SL) • z = z := by
      apply UpperHalfPlane.ext
      rw [smul_eq]
      simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.one_apply]
    have hh := hf (-1) (neg_mem N) z
    rw [hfix] at hh
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.one_apply, hk.neg_one_zpow] at hh
    linear_combination (1 / 2 : ℂ) * hh
  · intro N
    refine ⟨neg_mem N, ?_⟩
    rw [Gamma1_mem]
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.one_apply]
    have he : (-1 : ZMod N) = 1 ↔ (2 : ZMod N) = 0 := by
      rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two]
    rw [he, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two]
