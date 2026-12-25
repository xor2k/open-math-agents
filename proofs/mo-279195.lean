import OMAStatements.S_mo_279195
import Mathlib

open OMA.S_mo_279195

private lemma donSigma_cong {r : ℕ} (H K g : Matrix (Fin r) (Fin r) ℂ)
    (hH : IsUnit H.det) (hK : IsUnit K.det) (hg : IsUnit g.det) :
    donSigma r (g.conjTranspose * H * g) (g.conjTranspose * K * g) = donSigma r H K := by
  have hgH : IsUnit g.conjTranspose.det := by
    rw [Matrix.det_conjTranspose]; exact hg.star
  have htr : ∀ (A B : Matrix (Fin r) (Fin r) ℂ), IsUnit A.det →
      ((g.conjTranspose * A * g)⁻¹ * (g.conjTranspose * B * g)).trace = (A⁻¹ * B).trace :=
    fun A B hA => by
      have hinv : (g.conjTranspose * A * g)⁻¹ = g⁻¹ * A⁻¹ * g.conjTranspose⁻¹ := by
        rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
      rw [hinv]
      have hgi : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
      have hghi : g.conjTranspose⁻¹ * g.conjTranspose = 1 := Matrix.nonsing_inv_mul _ hgH
      calc (g⁻¹ * A⁻¹ * g.conjTranspose⁻¹ * (g.conjTranspose * B * g)).trace
          = (g⁻¹ * (A⁻¹ * (g.conjTranspose⁻¹ * g.conjTranspose) * B * g)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (g⁻¹ * (A⁻¹ * B * g)).trace := by rw [hghi, Matrix.mul_one]
        _ = (A⁻¹ * B * g * g⁻¹).trace := Matrix.trace_mul_comm _ _
        _ = (A⁻¹ * B).trace := by rw [Matrix.mul_assoc, hgi, Matrix.mul_one]
  unfold donSigma
  rw [htr H K hH, htr K H hK]

theorem OMA.solution : type_of% @OMA.S_mo_279195.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Symmetry and GL_r(C) congruence invariance
    intro r H K g hH hK hg
    exact ⟨by unfold donSigma; ring, donSigma_cong H K g hH hK hg⟩
  · -- (2) Nonnegativity and definiteness on positive diagonal Hermitian metrics
    intro r h k hh hk
    dsimp only
    let H : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => (h i : ℂ)
    let K : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => (k i : ℂ)
    have hHinv : H⁻¹ = Matrix.diagonal fun i => ((h i : ℝ) : ℂ)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; simp only [H, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (show (h i : ℂ) ≠ 0 by exact_mod_cast (hh i).ne')]
      · simp [hij]
    have hKinv : K⁻¹ = Matrix.diagonal fun i => ((k i : ℝ) : ℂ)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; simp only [K, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (show (k i : ℂ) ≠ 0 by exact_mod_cast (hk i).ne')]
      · simp [hij]
    have hsig : donSigma r H K = ∑ i : Fin r, (k i / h i + h i / k i - 2) := by
      unfold donSigma
      rw [hHinv, hKinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal, Matrix.trace_diagonal, Complex.re_sum, Complex.re_sum]
      have h1 : (∑ i : Fin r, (((h i : ℝ) : ℂ)⁻¹ * (k i : ℂ)).re) = ∑ i : Fin r, k i / h i :=
        Finset.sum_congr rfl fun i _ => by
          rw [show ((h i : ℝ) : ℂ)⁻¹ * (k i : ℂ) = ((k i / h i : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_re]
      have h2 : (∑ i : Fin r, (((k i : ℝ) : ℂ)⁻¹ * (h i : ℂ)).re) = ∑ i : Fin r, h i / k i :=
        Finset.sum_congr rfl fun i _ => by
          rw [show ((k i : ℝ) : ℂ)⁻¹ * (h i : ℂ) = ((h i / k i : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_re]
      rw [h1, h2]
      have hcard : (2 : ℝ) * (r : ℝ) = ∑ _i : Fin r, (2 : ℝ) := by simp [mul_comm]
      rw [hcard, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hterm_nn : ∀ i : Fin r, 0 ≤ k i / h i + h i / k i - 2 := fun i => by
      have hp : 0 < h i * k i := mul_pos (hh i) (hk i)
      have heq : k i / h i + h i / k i - 2 = (k i - h i) ^ 2 / (h i * k i) := by
        field_simp [(hh i).ne', (hk i).ne']; ring
      rw [heq]; positivity
    rw [hsig]
    refine ⟨Finset.sum_nonneg fun i _ => hterm_nn i, ?_⟩
    constructor
    · intro hz; funext i
      have hle := Finset.single_le_sum (f := fun j : Fin r => k j / h j + h j / k j - 2)
        (fun j _ => hterm_nn j) (Finset.mem_univ i)
      have hi0 : k i / h i + h i / k i - 2 = 0 := le_antisymm (by linarith) (hterm_nn i)
      have heq : (k i - h i) ^ 2 / (h i * k i) = 0 := by
        rw [← hi0]; field_simp [(hh i).ne', (hk i).ne']; ring
      have hsq0 : (k i - h i) ^ 2 = 0 :=
        (div_eq_zero_iff.mp heq).resolve_right (mul_pos (hh i) (hk i)).ne'
      linarith [sq_eq_zero_iff.mp hsq0]
    · intro hEq; subst hEq
      exact Finset.sum_eq_zero fun i _ => by field_simp [(hh i).ne']; ring
  · -- (3) Exact nonnegativity and definiteness on all 2x2 PD Hermitian matrices (via Cholesky!)
    intro H K hH hK
    have hpd_entries : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ), isPD2 M →
        0 < (M 0 0).re ∧ (M 0 0).im = 0 ∧ 0 < (M 1 1).re ∧ (M 1 1).im = 0 ∧
        M 1 0 = star (M 0 1) ∧ 0 < (M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1) := fun M hM => by
      have h00_p := hM.2 ![1, 0] (fun h => by have := congr_fun h 0; norm_num at this)
      have h11_p := hM.2 ![0, 1] (fun h => by have := congr_fun h 1; norm_num at this)
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h00_p h11_p
      have h00_h := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) hM.1
      have h11_h := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 1 1) hM.1
      have h10_h := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 1 0) hM.1
      simp only [Matrix.conjTranspose_apply] at h00_h h11_h h10_h
      have h00_im : (M 0 0).im = 0 := by
        have := congr_arg Complex.im h00_h; simp [Complex.conj_im] at this; linarith
      have h11_im : (M 1 1).im = 0 := by
        have := congr_arg Complex.im h11_h; simp [Complex.conj_im] at this; linarith
      let v : Fin 2 → ℂ := ![-M 0 1, M 0 0]
      have hv_ne : v ≠ 0 := fun h => by
        have := congr_fun h 1; simp [v] at this
        rw [this, Complex.zero_re] at h00_p; exact lt_irrefl 0 h00_p
      have hdet_p := hM.2 v hv_ne
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, v, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hdet_p
      have hM00 : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl h00_im
      have hM11 : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl h11_im
      rw [hM00, hM11, ← h10_h] at hdet_p
      simp only [Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg,
        Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im] at hdet_p
      have hdet_gt : 0 < (M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1) := by
        rw [Complex.normSq_apply]; nlinarith
      exact ⟨h00_p, h00_im, h11_p, h11_im, h10_h.symm, hdet_gt⟩
    obtain ⟨ha_p, ha_im, hc_p, hc_im, h10_H, hdetH_p⟩ := hpd_entries H hH
    set a : ℝ := (H 0 0).re
    set c : ℝ := (H 1 1).re
    set dH : ℝ := a * c - Complex.normSq (H 0 1)
    set r0 : ℝ := Real.sqrt a
    set r1 : ℝ := Real.sqrt (dH / a)
    have hr0_p : 0 < r0 := Real.sqrt_pos.mpr ha_p
    have hr1_p : 0 < r1 := Real.sqrt_pos.mpr (div_pos hdetH_p ha_p)
    let g : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(r0 : ℂ), H 0 1 / (r0 : ℂ)], ![0, (r1 : ℂ)]]
    have hg_det : g.det = ((r0 * r1 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two]; simp [g]
    have hg_unit : IsUnit g.det := by
      rw [hg_det]; exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast (mul_pos hr0_p hr1_p).ne'))
    have hH_chol : g.conjTranspose * g = H := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, g, h10_H]
      · exact Complex.ext (by simp [r0, Real.mul_self_sqrt ha_p.le, a]) (by simp [ha_im])
      · field_simp [show (r0 : ℂ) ≠ 0 by exact_mod_cast hr0_p.ne']
      · field_simp [show (r0 : ℂ) ≠ 0 by exact_mod_cast hr0_p.ne']
      · have hns : (starRingEnd ℂ) (H 0 1) / (r0 : ℂ) * (H 0 1 / (r0 : ℂ)) =
            ((Complex.normSq (H 0 1) / a : ℝ) : ℂ) := by
          have : (starRingEnd ℂ) (H 0 1) / (r0 : ℂ) * (H 0 1 / (r0 : ℂ)) =
              (H 0 1 * (starRingEnd ℂ) (H 0 1)) / ((r0 : ℂ) * (r0 : ℂ)) := by ring
          rw [this, Complex.mul_conj]
          have hr0s : (r0 : ℂ) * (r0 : ℂ) = (a : ℂ) := by exact_mod_cast Real.mul_self_sqrt ha_p.le
          rw [hr0s]; push_cast; rfl
        have hr1s : (r1 : ℂ) * (r1 : ℂ) = ((dH / a : ℝ) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (div_pos hdetH_p ha_p).le
        rw [hns, hr1s]
        have : Complex.normSq (H 0 1) / a + dH / a = c := by
          dsimp only [dH]; field_simp [ha_p.ne']; ring
        exact Complex.ext (by push_cast; exact_mod_cast this) (by simp [hc_im])
    let A : Matrix (Fin 2) (Fin 2) ℂ := g⁻¹.conjTranspose * K * g⁻¹
    have hgi_unit : IsUnit g⁻¹.det := by
      have : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg_unit
      have hdm := congr_arg Matrix.det this
      rw [Matrix.det_mul, Matrix.det_one] at hdm
      exact isUnit_iff_exists_inv.mpr ⟨g.det, hdm⟩
    have hA_pd : isPD2 A := by
      refine ⟨?_, fun v hv => ?_⟩
      · simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hK.1,
          Matrix.mul_assoc]
      · have hgv_ne : g⁻¹.mulVec v ≠ 0 := fun h0 => by
          have : v = 0 := by
            calc v = (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec v := (Matrix.one_mulVec v).symm
              _ = (g * g⁻¹).mulVec v := by rw [Matrix.mul_nonsing_inv g hg_unit]
              _ = g.mulVec (g⁻¹.mulVec v) := (Matrix.mulVec_mulVec v g g⁻¹).symm
              _ = 0 := by rw [h0, Matrix.mulVec_zero]
          exact hv this
        have heq : dotProduct (star v) (A.mulVec v) =
            dotProduct (star (g⁻¹.mulVec v)) (K.mulVec (g⁻¹.mulVec v)) := by
          calc dotProduct (star v) (A.mulVec v)
              = dotProduct (star v) (g⁻¹.conjTranspose.mulVec (K.mulVec (g⁻¹.mulVec v))) := by
                  simp only [A, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            _ = dotProduct (star (g⁻¹.mulVec v)) (K.mulVec (g⁻¹.mulVec v)) := by
                  rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        rw [heq]; exact hK.2 _ hgv_ne
    have hH_det_c : IsUnit H.det := by
      rw [← hH_chol, Matrix.det_mul, Matrix.det_conjTranspose]
      exact hg_unit.star.mul hg_unit
    have hK_det_c : IsUnit K.det := by
      obtain ⟨kp_p, kp_im, kq_p, kq_im, k10, kd⟩ := hpd_entries K hK
      have hdet_eq : K.det = (((K 0 0).re * (K 1 1).re - Complex.normSq (K 0 1) : ℝ) : ℂ) := by
        rw [Matrix.det_fin_two, k10,
          show K 0 0 = ((K 0 0).re : ℂ) from Complex.ext rfl kp_im,
          show K 1 1 = ((K 1 1).re : ℂ) from Complex.ext rfl kq_im,
          Complex.star_def, Complex.mul_conj]
        push_cast; rfl
      rw [hdet_eq]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast kd.ne')
    have hcong : donSigma 2 H K = donSigma 2 1 A := by
      have hg_inv_H : g⁻¹.conjTranspose * H * g⁻¹ = 1 := by
        rw [← hH_chol]
        have hgi : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg_unit
        have hgci : g⁻¹.conjTranspose * g.conjTranspose = 1 := by
          rw [← Matrix.conjTranspose_mul, hgi, Matrix.conjTranspose_one]
        calc g⁻¹.conjTranspose * (g.conjTranspose * g) * g⁻¹
            = (g⁻¹.conjTranspose * g.conjTranspose) * (g * g⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hgci, hgi, Matrix.one_mul]
      have := donSigma_cong H K g⁻¹ hH_det_c hK_det_c hgi_unit
      rw [hg_inv_H] at this
      exact this.symm
    obtain ⟨hp_p, hp_im, hs_p, hs_im, h10_A, hd_p⟩ := hpd_entries A hA_pd
    set p : ℝ := (A 0 0).re
    set s : ℝ := (A 1 1).re
    set d : ℝ := p * s - Complex.normSq (A 0 1)
    have hA_det : A.det = (d : ℂ) := by
      rw [Matrix.det_fin_two, h10_A,
        show A 0 0 = (p : ℂ) from Complex.ext rfl hp_im,
        show A 1 1 = (s : ℂ) from Complex.ext rfl hs_im,
        Complex.star_def, Complex.mul_conj]
      dsimp only [d]; push_cast; rfl
    have hA_inv : A⁻¹ = (d⁻¹ : ℂ) • Matrix.of ![![(s : ℂ), -A 0 1], ![-star (A 0 1), (p : ℂ)]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h10_A,
          show A 0 0 = (p : ℂ) from Complex.ext rfl hp_im,
          show A 1 1 = (s : ℂ) from Complex.ext rfl hs_im]
      · have : (p : ℂ) * (s : ℂ) - A 0 1 * (starRingEnd ℂ) (A 0 1) = (d : ℂ) := by
          rw [Complex.mul_conj]; dsimp only [d]; push_cast; rfl
        have hstep : (p : ℂ) * ((d : ℂ)⁻¹ * (s : ℂ)) + -(A 0 1 * ((d : ℂ)⁻¹ * (starRingEnd ℂ) (A 0 1))) =
            (d : ℂ)⁻¹ * ((p : ℂ) * (s : ℂ) - A 0 1 * (starRingEnd ℂ) (A 0 1)) := by ring
        calc _ = (d : ℂ)⁻¹ * ((p : ℂ) * (s : ℂ) - A 0 1 * (starRingEnd ℂ) (A 0 1)) := hstep
          _ = (d : ℂ)⁻¹ * (d : ℂ) := by rw [this]
          _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hd_p.ne')
      · ring
      · ring
      · have : (s : ℂ) * (p : ℂ) - (starRingEnd ℂ) (A 0 1) * A 0 1 = (d : ℂ) := by
          rw [mul_comm ((starRingEnd ℂ) (A 0 1)) (A 0 1), Complex.mul_conj]
          dsimp only [d]; push_cast; ring
        have hstep : -((starRingEnd ℂ) (A 0 1) * ((d : ℂ)⁻¹ * A 0 1)) + (s : ℂ) * ((d : ℂ)⁻¹ * (p : ℂ)) =
            (d : ℂ)⁻¹ * ((s : ℂ) * (p : ℂ) - (starRingEnd ℂ) (A 0 1) * A 0 1) := by ring
        calc _ = (d : ℂ)⁻¹ * ((s : ℂ) * (p : ℂ) - (starRingEnd ℂ) (A 0 1) * A 0 1) := hstep
          _ = (d : ℂ)⁻¹ * (d : ℂ) := by rw [this]
          _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hd_p.ne')
    have hsig_val : donSigma 2 1 A = (p + s) * (1 + d⁻¹) - 4 := by
      unfold donSigma
      have h1i : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 :=
        Matrix.inv_eq_right_inv (Matrix.one_mul 1)
      rw [h1i, Matrix.one_mul, Matrix.mul_one, hA_inv,
        Matrix.trace, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Nat.cast_ofNat]
      have hre_inv : (d : ℂ)⁻¹.re = d⁻¹ := by
        rw [← Complex.ofReal_inv, Complex.ofReal_re]
      have him_inv : (d : ℂ)⁻¹.im = 0 := by
        rw [← Complex.ofReal_inv, Complex.ofReal_im]
      rw [hre_inv, him_inv]; ring
    have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_p
    have hsd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_p.le
    have h4d_le : 4 * d ≤ (p + s) ^ 2 := by
      dsimp only [d]; nlinarith [sq_nonneg (p - s), Complex.normSq_nonneg (A 0 1)]
    have h2sd_le : 2 * Real.sqrt d ≤ p + s := by nlinarith
    have h3_alg : 2 * Real.sqrt d * (1 + d⁻¹) - 4 = 2 * (Real.sqrt d - 1) ^ 2 / Real.sqrt d := by
      set u : ℝ := Real.sqrt d
      have hu : 0 < u := hsd_pos
      have hdu : d = u ^ 2 := hsd_sq.symm
      rw [hdu]; field_simp [hu.ne']; ring
    have hnn_A : 0 ≤ donSigma 2 1 A := by
      rw [hsig_val]
      have h1 : 2 * Real.sqrt d * (1 + d⁻¹) ≤ (p + s) * (1 + d⁻¹) :=
        mul_le_mul_of_nonneg_right h2sd_le (by positivity)
      have h2 : 0 ≤ 2 * (Real.sqrt d - 1) ^ 2 / Real.sqrt d := by positivity
      linarith
    rw [hcong]
    refine ⟨hnn_A, ?_⟩
    constructor
    · intro hz
      rw [hsig_val] at hz
      have h1 : 2 * Real.sqrt d * (1 + d⁻¹) ≤ (p + s) * (1 + d⁻¹) :=
        mul_le_mul_of_nonneg_right h2sd_le (by positivity)
      have h2 : 0 ≤ 2 * (Real.sqrt d - 1) ^ 2 / Real.sqrt d := by positivity
      have hsd1 : Real.sqrt d = 1 := by
        have : 2 * (Real.sqrt d - 1) ^ 2 / Real.sqrt d = 0 := by linarith
        have := (div_eq_zero_iff.mp this).resolve_right hsd_pos.ne'
        linarith [sq_eq_zero_iff.mp (by linarith : (Real.sqrt d - 1) ^ 2 = 0)]
      have hd1 : d = 1 := by rw [← hsd_sq, hsd1]; norm_num
      have ht2 : p + s = 2 := by rw [hd1] at hz; linarith
      have hsum_sq : (p - s) ^ 2 + 4 * Complex.normSq (A 0 1) = 0 := by
        have h0 : (p - s) ^ 2 + 4 * Complex.normSq (A 0 1) = (p + s) ^ 2 - 4 * d := by
          dsimp only [d]; ring
        rw [ht2, hd1] at h0; norm_num at h0; exact h0
      have hq0 : A 0 1 = 0 := Complex.normSq_eq_zero.mp (by
        linarith [sq_nonneg (p - s), Complex.normSq_nonneg (A 0 1)])
      have hps : p = s := by
        have hsq : (p - s) ^ 2 = 0 := by
          linarith [sq_nonneg (p - s), Complex.normSq_nonneg (A 0 1)]
        linarith [sq_eq_zero_iff.mp hsq]
      have hp1 : p = 1 := by linarith
      have hs1 : s = 1 := by linarith
      have hA1 : A = 1 := by
        ext i j; fin_cases i <;> fin_cases j
        · exact Complex.ext hp1 (by simp [hp_im])
        · simpa using hq0
        · simp [h10_A, hq0]
        · exact Complex.ext hs1 (by simp [hs_im])
      have hg_c : g.conjTranspose * g = H := hH_chol
      have hgc_i : g.conjTranspose * g⁻¹.conjTranspose = 1 := by
        rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul g hg_unit, Matrix.conjTranspose_one]
      have hgi : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg_unit
      calc H = g.conjTranspose * 1 * g := by rw [Matrix.mul_one, hg_c]
        _ = g.conjTranspose * A * g := by rw [hA1]
        _ = (g.conjTranspose * g⁻¹.conjTranspose) * K * (g⁻¹ * g) := by
              simp only [A, Matrix.mul_assoc]
        _ = K := by rw [hgc_i, hgi, Matrix.one_mul, Matrix.mul_one]
    · intro hEq; subst hEq
      have : g⁻¹.conjTranspose * H * g⁻¹ = 1 := by
        rw [← hH_chol]
        have hgi : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg_unit
        have hgci : g⁻¹.conjTranspose * g.conjTranspose = 1 := by
          rw [← Matrix.conjTranspose_mul, hgi, Matrix.conjTranspose_one]
        calc g⁻¹.conjTranspose * (g.conjTranspose * g) * g⁻¹
            = (g⁻¹.conjTranspose * g.conjTranspose) * (g * g⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hgci, hgi, Matrix.one_mul]
      rw [show A = 1 from this]
      unfold donSigma; simp [Matrix.trace_one]; norm_num
  · -- (4) Differential Grönwall exponential decay
    intro σ c hc hd
    have hdec : ∀ t : ℝ, 0 ≤ t → σ t ≤ σ 0 * Real.exp (-c * t) := fun t ht => by
      let φ : ℝ → ℝ := fun s => σ s * Real.exp (c * s)
      have hanti : AntitoneOn φ (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun s hs => by
            have h1 : DifferentiableAt ℝ σ s := (hd s hs).1
            have h2 : DifferentiableAt ℝ (fun τ => Real.exp (c * τ)) s := by fun_prop
            exact (h1.mul h2).continuousAt.continuousWithinAt)
          (fun s hs => by
            rw [interior_Ici] at hs
            have h1 : DifferentiableAt ℝ σ s := (hd s hs.le).1
            have h2 : DifferentiableAt ℝ (fun τ => Real.exp (c * τ)) s := by fun_prop
            exact (h1.mul h2).differentiableWithinAt)
          (fun s hs => by
            rw [interior_Ici] at hs
            have h1 := (hd s hs.le).1.hasDerivAt
            have h2 : HasDerivAt (fun τ : ℝ => Real.exp (c * τ)) (c * Real.exp (c * s)) s := by
              have hin : HasDerivAt (fun τ : ℝ => c * τ) c s := by
                simpa using (hasDerivAt_id' s).const_mul c
              have hr := hin.exp
              have hv : Real.exp (c * s) * c = c * Real.exp (c * s) := mul_comm _ _
              rwa [hv] at hr
            rw [(h1.fun_mul h2).deriv]
            have hle := (hd s hs.le).2
            nlinarith [Real.exp_pos (c * s)])
      have hle : φ t ≤ φ 0 := hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
      dsimp only [φ] at hle; simp only [mul_zero, Real.exp_zero, mul_one] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-c * t)).le
      rw [mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, mul_one] at hmul
      exact hmul
    refine ⟨hdec, fun hnn => ?_⟩
    have hup : Filter.Tendsto (fun t : ℝ => σ 0 * Real.exp (-c * t)) Filter.atTop (nhds 0) := by
      have hl := Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -c < 0) Filter.tendsto_id)
      have hm := hl.const_mul (σ 0)
      rwa [mul_zero] at hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono hnn)
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono hdec)
