import OMAStatements.S_mo_372439
import Mathlib

namespace OMA.P_mo_372439

open OMA.S_mo_372439

private lemma four_d_add_one (p : ℕ) (hp4 : p % 4 = 1) :
    4 * (((p : ℤ) - 1) / 4) + 1 = (p : ℤ) := by omega

private lemma omega1_sq (p : ℕ) (hp4 : p % 4 = 1) :
    ((1 + Real.sqrt p) / 2) ^ 2 = ((1 + Real.sqrt p) / 2) + ((((p : ℤ) - 1) / 4 : ℤ) : ℝ) := by
  have hs : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hd : (4 : ℝ) * ((((p : ℤ) - 1) / 4 : ℤ) : ℝ) + 1 = (p : ℝ) := by
    exact_mod_cast four_d_add_one p hp4
  linear_combination (1 / 4 : ℝ) * (hs - hd)

private lemma omega2_sq (p : ℕ) (hp4 : p % 4 = 1) :
    ((1 - Real.sqrt p) / 2) ^ 2 = ((1 - Real.sqrt p) / 2) + ((((p : ℤ) - 1) / 4 : ℤ) : ℝ) := by
  have hs : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hd : (4 : ℝ) * ((((p : ℤ) - 1) / 4 : ℤ) : ℝ) + 1 = (p : ℝ) := by
    exact_mod_cast four_d_add_one p hp4
  linear_combination (1 / 4 : ℝ) * (hs - hd)

private lemma emb1_add (p : ℕ) (x y : OF p) : emb1 p (x + y) = emb1 p x + emb1 p y := by
  unfold emb1; push_cast [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

private lemma emb2_add (p : ℕ) (x y : OF p) : emb2 p (x + y) = emb2 p x + emb2 p y := by
  unfold emb2; push_cast [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

private lemma emb1_sub (p : ℕ) (x y : OF p) : emb1 p (x - y) = emb1 p x - emb1 p y := by
  unfold emb1; push_cast [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]; ring

private lemma emb2_sub (p : ℕ) (x y : OF p) : emb2 p (x - y) = emb2 p x - emb2 p y := by
  unfold emb2; push_cast [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]; ring

private lemma emb1_neg (p : ℕ) (x : OF p) : emb1 p (-x) = -emb1 p x := by
  unfold emb1; push_cast [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring

private lemma emb2_neg (p : ℕ) (x : OF p) : emb2 p (-x) = -emb2 p x := by
  unfold emb2; push_cast [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring

private lemma emb1_one (p : ℕ) : emb1 p 1 = 1 := by
  unfold emb1
  have h1 : (1 : OF p).re = 1 := rfl
  have h2 : (1 : OF p).im = 0 := rfl
  simp [h1, h2]

private lemma emb2_one (p : ℕ) : emb2 p 1 = 1 := by
  unfold emb2
  have h1 : (1 : OF p).re = 1 := rfl
  have h2 : (1 : OF p).im = 0 := rfl
  simp [h1, h2]

private lemma emb1_mul (p : ℕ) (hp4 : p % 4 = 1) (x y : OF p) :
    emb1 p (x * y) = emb1 p x * emb1 p y := by
  unfold emb1
  have hre : (x * y).re = x.re * y.re + (((p : ℤ) - 1) / 4) * (x.im * y.im) := by
    simp [QuadraticAlgebra.re_mul]; ring
  have him : (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := by
    simp [QuadraticAlgebra.im_mul]
  rw [hre, him]; push_cast
  linear_combination -(x.im : ℝ) * (y.im : ℝ) * omega1_sq p hp4

private lemma emb2_mul (p : ℕ) (hp4 : p % 4 = 1) (x y : OF p) :
    emb2 p (x * y) = emb2 p x * emb2 p y := by
  unfold emb2
  have hre : (x * y).re = x.re * y.re + (((p : ℤ) - 1) / 4) * (x.im * y.im) := by
    simp [QuadraticAlgebra.re_mul]; ring
  have him : (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := by
    simp [QuadraticAlgebra.im_mul]
  rw [hre, him]; push_cast
  linear_combination -(x.im : ℝ) * (y.im : ℝ) * omega2_sq p hp4

private lemma emb1_galConj (p : ℕ) (x : OF p) : emb1 p (galConj x) = emb2 p x := by
  unfold emb1 emb2 galConj; push_cast; ring

private lemma emb2_galConj (p : ℕ) (x : OF p) : emb2 p (galConj x) = emb1 p x := by
  unfold emb1 emb2 galConj; push_cast; ring

private lemma emb1_emb2_eq_norm (p : ℕ) (hp4 : p % 4 = 1) (x : OF p) :
    emb1 p x * emb2 p x = (normOF x : ℝ) := by
  unfold emb1 emb2 normOF
  have hs : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hd : (4 : ℝ) * ((((p : ℤ) - 1) / 4 : ℤ) : ℝ) + 1 = (p : ℝ) := by
    exact_mod_cast four_d_add_one p hp4
  push_cast
  linear_combination -(1 / 4 : ℝ) * (x.im : ℝ) ^ 2 * (hs - hd)

private lemma emb1_sub_conj (p : ℕ) (x : OF p) :
    emb1 p (x - galConj x) = (x.im : ℝ) * Real.sqrt p := by
  rw [emb1_sub, emb1_galConj]; unfold emb1 emb2; ring

private lemma emb1_int_sqrt (p : ℕ) (a : ℤ) :
    emb1 p (⟨-a, 2 * a⟩ : OF p) = (a : ℝ) * Real.sqrt p := by
  unfold emb1; push_cast; ring

private lemma emb2_int_sqrt (p : ℕ) (a : ℤ) :
    emb2 p (⟨-a, 2 * a⟩ : OF p) = -(a : ℝ) * Real.sqrt p := by
  unfold emb2; push_cast; ring

private lemma emb1_zero_iff (p : ℕ) (hp : Nat.Prime p) (hp4 : p % 4 = 1) (x : OF p) :
    emb1 p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hnorm : (normOF x : ℝ) = 0 := by
      rw [← emb1_emb2_eq_norm p hp4 x, h, zero_mul]
    have hn0 : normOF x = 0 := by exact_mod_cast hnorm
    have hsq : (2 * x.re + x.im) ^ 2 = (p : ℤ) * x.im ^ 2 := by
      unfold normOF at hn0
      have hd := four_d_add_one p hp4
      linear_combination 4 * hn0 + x.im ^ 2 * hd
    have him0 : x.im = 0 := by
      by_contra hne
      have hdiv_r : Real.sqrt p = |((2 * x.re + x.im : ℤ) : ℝ) / (x.im : ℝ)| := by
        have hxi : (x.im : ℝ) ≠ 0 := by exact_mod_cast hne
        have hsq_r : (((2 * x.re + x.im : ℤ) : ℝ) / (x.im : ℝ)) ^ 2 = (p : ℝ) := by
          field_simp [hxi]; exact_mod_cast (by linarith [hsq] : (2 * x.re + x.im) ^ 2 = x.im ^ 2 * (p : ℤ))
        rw [← hsq_r, Real.sqrt_sq_eq_abs]
      have hpadic : padicValNat p ((2 * x.re + x.im).natAbs ^ 2) =
          padicValNat p (p * x.im.natAbs ^ 2) := by
        congr 1
        have h1 : (2 * x.re + x.im).natAbs ^ 2 = ((2 * x.re + x.im) ^ 2).natAbs := by
          rw [Int.natAbs_pow]
        have h2 : p * x.im.natAbs ^ 2 = ((p : ℤ) * x.im ^ 2).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
        rw [h1, h2, hsq]
      haveI : Fact (Nat.Prime p) := ⟨hp⟩
      have hna_ne : x.im.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
      have hnb_ne : (2 * x.re + x.im).natAbs ≠ 0 := by
        intro hz
        have : (p : ℤ) * x.im ^ 2 = 0 := by
          rw [← hsq, Int.natAbs_eq_zero.mp hz]; norm_num
        have := (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hp.ne_zero)
        exact hne (sq_eq_zero_iff.mp this)
      rw [padicValNat.pow _ 2, padicValNat.mul hp.ne_zero (pow_ne_zero 2 hna_ne),
          padicValNat_self, padicValNat.pow _ 2] at hpadic
      omega
    have hre0 : x.re = 0 := by
      rw [him0] at hsq; norm_num at hsq; exact hsq
    exact QuadraticAlgebra.ext hre0 him0
  · rintro rfl; unfold emb1; simp

private lemma emb1_of_gal_anti (p : ℕ) (x : OF p) (h : x + galConj x = 0) :
    emb1 p x = (x.im : ℝ) * Real.sqrt p / 2 ∧ x.re = -(x.im / 2) ∧ 2 ∣ x.im := by
  have hre := congrArg QuadraticAlgebra.re h
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_zero, galConj] at hre
  have h2 : 2 ∣ x.im := ⟨-x.re, by omega⟩
  have hre' : x.re = -(x.im / 2) := by omega
  refine ⟨?_, hre', h2⟩
  unfold emb1
  have hr : (2 : ℝ) * (x.re : ℝ) + (x.im : ℝ) = 0 := by exact_mod_cast (by omega : 2 * x.re + x.im = 0)
  linarith

private lemma hzMat_det (p : ℕ) (hp4 : p % 4 = 1) (a b : ℤ) (lam : OF p) :
    (hzMat p a b lam).det = ((normOF lam + a * b * (p : ℤ) : ℤ) : ℝ) := by
  rw [Matrix.det_fin_two]
  simp only [hzMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons]
  have hs : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hn := emb1_emb2_eq_norm p hp4 lam
  push_cast
  linear_combination (a : ℝ) * (b : ℝ) * hs + hn

private lemma hz_sl2_action (p : ℕ) (hp4 : p % 4 = 1) (a b : ℤ) (lam : OF p)
    (M : Matrix (Fin 2) (Fin 2) (OF p)) (hdet : M.det = 1) :
    ∃ (a' b' : ℤ) (lam' : OF p),
      (M.map (emb2 p)).transpose * hzMat p a b lam * (M.map (emb1 p)) = hzMat p a' b' lam' ∧
      normOF lam' + a' * b' * (p : ℤ) = normOF lam + a * b * (p : ℤ) ∧
      ∀ z₁ z₂ : ℂ,
        ((M.map (emb1 p)) 1 0 : ℂ) * z₁ + ((M.map (emb1 p)) 1 1 : ℂ) ≠ 0 →
        ((M.map (emb2 p)) 1 0 : ℂ) * z₂ + ((M.map (emb2 p)) 1 1 : ℂ) ≠ 0 →
        (hzEq p a b lam (mob (M.map (emb1 p)) z₁) (mob (M.map (emb2 p)) z₂) ↔
          hzEq p a' b' lam' z₁ z₂) := by
  set u := M 0 0; set v := M 0 1; set w := M 1 0; set t := M 1 1
  set w0 : OF p := galConj u * w * lam
  set w1 : OF p := galConj v * t * lam
  let a' : ℤ := a * normOF u + b * normOF w + w0.im
  let b' : ℤ := a * normOF v + b * normOF t + w1.im
  let lam' : OF p := ⟨-a, 2 * a⟩ * (galConj u * v) + ⟨-b, 2 * b⟩ * (galConj w * t) +
    galConj u * t * lam - galConj w * v * galConj lam
  have hmat : (M.map (emb2 p)).transpose * hzMat p a b lam * (M.map (emb1 p)) = hzMat p a' b' lam' := by
    apply Matrix.ext; intro i j
    have hu := emb1_emb2_eq_norm p hp4 u
    have hw := emb1_emb2_eq_norm p hp4 w
    have hv := emb1_emb2_eq_norm p hp4 v
    have ht := emb1_emb2_eq_norm p hp4 t
    have h0 : emb1 p (w0 - galConj w0) = (w0.im : ℝ) * Real.sqrt p := emb1_sub_conj p w0
    have h1 : emb1 p (w1 - galConj w1) = (w1.im : ℝ) * Real.sqrt p := emb1_sub_conj p w1
    rw [emb1_sub, emb1_galConj] at h0 h1
    have he1_w0 : emb1 p w0 = emb2 p u * emb1 p w * emb1 p lam := by
      simp only [w0, emb1_mul p hp4, emb1_galConj]
    have he2_w0 : emb2 p w0 = emb1 p u * emb2 p w * emb2 p lam := by
      simp only [w0, emb2_mul p hp4, emb2_galConj]
    have he1_w1 : emb1 p w1 = emb2 p v * emb1 p t * emb1 p lam := by
      simp only [w1, emb1_mul p hp4, emb1_galConj]
    have he2_w1 : emb2 p w1 = emb1 p v * emb2 p t * emb2 p lam := by
      simp only [w1, emb2_mul p hp4, emb2_galConj]
    rw [he1_w0, he2_w0] at h0
    rw [he1_w1, he2_w1] at h1
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, hzMat,
        Matrix.of_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        a', b', lam', emb1_add, emb1_sub, emb1_mul p hp4, emb1_galConj, emb1_int_sqrt,
        emb2_add, emb2_sub, emb2_mul p hp4, emb2_galConj, emb2_int_sqrt]
      push_cast
      first
      | linear_combination (a : ℝ) * Real.sqrt p * hu + (b : ℝ) * Real.sqrt p * hw + h0
      | linear_combination (a : ℝ) * Real.sqrt p * hv + (b : ℝ) * Real.sqrt p * ht + h1
      | ring
  have hdet1 : (M.map (emb1 p)).det = 1 := by
    rw [Matrix.det_fin_two]
    have hd : u * t - v * w = 1 := by simpa [Matrix.det_fin_two, u, v, w, t] using hdet
    simp only [Matrix.map_apply]
    change emb1 p u * emb1 p t - emb1 p v * emb1 p w = 1
    rw [← emb1_mul p hp4, ← emb1_mul p hp4, ← emb1_sub, hd, emb1_one]
  have hdet2 : (M.map (emb2 p)).det = 1 := by
    rw [Matrix.det_fin_two]
    have hd : u * t - v * w = 1 := by simpa [Matrix.det_fin_two, u, v, w, t] using hdet
    simp only [Matrix.map_apply]
    change emb2 p u * emb2 p t - emb2 p v * emb2 p w = 1
    rw [← emb2_mul p hp4, ← emb2_mul p hp4, ← emb2_sub, hd, emb2_one]
  have hinv : normOF lam' + a' * b' * (p : ℤ) = normOF lam + a * b * (p : ℤ) := by
    have hr : ((normOF lam' + a' * b' * (p : ℤ) : ℤ) : ℝ) =
        ((normOF lam + a * b * (p : ℤ) : ℤ) : ℝ) := by
      rw [← hzMat_det p hp4 a' b' lam', ← hzMat_det p hp4 a b lam, ← hmat,
          Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet2, hdet1, one_mul, mul_one]
    exact_mod_cast hr
  refine ⟨a', b', lam', hmat, hinv, fun z₁ z₂ hd1 hd2 => ?_⟩
  have hbilin : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℂ),
      (A 0 0 : ℂ) * x * y + (A 0 1 : ℂ) * y + (A 1 0 : ℂ) * x + (A 1 1 : ℂ) =
      ∑ i : Fin 2, ∑ j : Fin 2, (![y, 1] : Fin 2 → ℂ) i * (A i j : ℂ) * (![x, 1] : Fin 2 → ℂ) j := by
    intro A x y
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, one_mul, mul_one]
    ring
  have heq_form : ∀ (α β : ℤ) (μ : OF p) (x y : ℂ),
      hzEq p α β μ x y ↔
        (hzMat p α β μ 0 0 : ℂ) * x * y + (hzMat p α β μ 0 1 : ℂ) * y +
        (hzMat p α β μ 1 0 : ℂ) * x + (hzMat p α β μ 1 1 : ℂ) = 0 := by
    intro α β μ x y
    simp only [hzEq, hzMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_intCast]
    constructor <;> intro h <;> linear_combination h
  set d1 : ℂ := ((M.map (emb1 p)) 1 0 : ℂ) * z₁ + ((M.map (emb1 p)) 1 1 : ℂ)
  set d2 : ℂ := ((M.map (emb2 p)) 1 0 : ℂ) * z₂ + ((M.map (emb2 p)) 1 1 : ℂ)
  set n1 : ℂ := ((M.map (emb1 p)) 0 0 : ℂ) * z₁ + ((M.map (emb1 p)) 0 1 : ℂ)
  set n2 : ℂ := ((M.map (emb2 p)) 0 0 : ℂ) * z₂ + ((M.map (emb2 p)) 0 1 : ℂ)
  have hrel : d1 * d2 *
      ((hzMat p a b lam 0 0 : ℂ) * (n1 / d1) * (n2 / d2) +
       (hzMat p a b lam 0 1 : ℂ) * (n2 / d2) +
       (hzMat p a b lam 1 0 : ℂ) * (n1 / d1) +
       (hzMat p a b lam 1 1 : ℂ)) =
      (hzMat p a' b' lam' 0 0 : ℂ) * z₁ * z₂ +
      (hzMat p a' b' lam' 0 1 : ℂ) * z₂ +
      (hzMat p a' b' lam' 1 0 : ℂ) * z₁ +
      (hzMat p a' b' lam' 1 1 : ℂ) := by
    have hlhs : d1 * d2 *
        ((hzMat p a b lam 0 0 : ℂ) * (n1 / d1) * (n2 / d2) +
         (hzMat p a b lam 0 1 : ℂ) * (n2 / d2) +
         (hzMat p a b lam 1 0 : ℂ) * (n1 / d1) +
         (hzMat p a b lam 1 1 : ℂ)) =
        (hzMat p a b lam 0 0 : ℂ) * n1 * n2 +
        (hzMat p a b lam 0 1 : ℂ) * d1 * n2 +
        (hzMat p a b lam 1 0 : ℂ) * n1 * d2 +
        (hzMat p a b lam 1 1 : ℂ) * d1 * d2 := by
      field_simp [hd1, hd2]
    rw [hlhs, ← hmat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Complex.ofReal_add, Complex.ofReal_mul, n1, n2, d1, d2]
    ring
  rw [heq_form, heq_form]
  change ((hzMat p a b lam 0 0 : ℂ) * (n1 / d1) * (n2 / d2) +
       (hzMat p a b lam 0 1 : ℂ) * (n2 / d2) +
       (hzMat p a b lam 1 0 : ℂ) * (n1 / d1) +
       (hzMat p a b lam 1 1 : ℂ) = 0) ↔ _
  rw [← hrel, mul_eq_zero, or_iff_right (mul_ne_zero hd1 hd2)]

end OMA.P_mo_372439

open OMA.P_mo_372439 OMA.S_mo_372439 in
theorem OMA.solution : type_of% @OMA.S_mo_372439.main := by
  intro p hp hp4
  refine ⟨?_, fun a b lam => ⟨hzMat_det p hp4 a b lam, hz_sl2_action p hp4 a b lam⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨?_, ?_, ?_, ?_, ?_, emb1_mul p hp4 x y, emb2_mul p hp4 x y,
      emb1_galConj p x, emb1_emb2_eq_norm p hp4 x, emb1_sub_conj p x⟩
    · exact QuadraticAlgebra.ext (by simp [galConj]) (by simp [galConj])
    · exact QuadraticAlgebra.ext (by simp [galConj]; ring) (by simp [galConj]; ring)
    · exact QuadraticAlgebra.ext
        (by simp [galConj, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring)
        (by simp [galConj, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring)
    · exact QuadraticAlgebra.ext
        (by simp [galConj, normOF, QuadraticAlgebra.re_mul]; ring)
        (by simp [galConj, QuadraticAlgebra.im_mul]; ring)
    · simp only [normOF, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      have hd := four_d_add_one p hp4
      ring_nf
  · intro a b lam z₁ hz₁ hnz
    dsimp only
    set denom : ℂ := (a : ℂ) * (Real.sqrt p : ℂ) * z₁ + (emb1 p lam : ℂ)
    set z₂ : ℂ := ((emb2 p lam : ℂ) * z₁ - (b : ℂ) * (Real.sqrt p : ℂ)) / denom
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
    have hdenom_ne : denom ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [denom, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
        add_zero, sub_zero, Complex.zero_im] at him
      have ha0 : a = 0 := by
        have h1 : (a : ℝ) * Real.sqrt p = 0 :=
          (mul_eq_zero.mp him).resolve_right (ne_of_gt hz₁)
        have h2 : (a : ℝ) = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hsqrt_pos)
        exact_mod_cast h2
      subst ha0
      simp only [denom, Int.cast_zero, zero_mul, zero_add, Complex.ofReal_eq_zero] at h0
      have hlam0 : lam = 0 := (emb1_zero_iff p hp hp4 lam).mp h0
      exact hnz.elim (fun h => h rfl) (fun h => h hlam0)
    have hhz : hzEq p a b lam z₁ z₂ := by
      unfold hzEq
      rw [show (a : ℂ) * (Real.sqrt p : ℂ) * z₁ * z₂ + (emb1 p lam : ℂ) * z₂ = denom * z₂ by
        dsimp only [denom]; ring]
      dsimp only [z₂]
      rw [mul_div_cancel₀ _ hdenom_ne]
      ring
    have him_eq : z₂.im = ((normOF lam + a * b * (p : ℤ) : ℤ) : ℝ) * z₁.im / ‖denom‖ ^ 2 := by
      have hns_ne : ‖(a : ℂ) * (Real.sqrt p : ℂ) * z₁ + (emb1 p lam : ℂ)‖ ^ 2 ≠ 0 :=
        ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hdenom_ne))
      dsimp only [z₂]
      rw [Complex.div_im, Complex.normSq_eq_norm_sq]
      simp only [denom, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
      have hs : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      have hn : emb1 p lam * emb2 p lam = (normOF lam : ℝ) := emb1_emb2_eq_norm p hp4 lam
      rw [← sub_div]
      congr 1
      push_cast
      linear_combination z₁.im * (hn + (a : ℝ) * (b : ℝ) * hs)
    have hns_pos : 0 < ‖denom‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdenom_ne)
    refine ⟨hdenom_ne, hhz, him_eq, ?_⟩
    rw [him_eq, div_pos_iff_of_pos_right hns_pos, mul_pos_iff_of_pos_right hz₁]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  · refine ⟨by have h1 : (1 : OF p).re = 1 := rfl; have h2 : (1 : OF p).im = 0 := rfl; simp [normOF, h1, h2], fun z₁ z₂ => ?_⟩
    simp only [hzEq, Int.cast_zero, zero_mul, zero_add, add_zero, emb1_one, emb2_one,
      Complex.ofReal_one, one_mul, sub_eq_zero]
    exact eq_comm
  · intro a b lam
    have hcong : 4 * (normOF lam + a * b * 5) ≡ (2 * lam.re + lam.im) ^ 2 [ZMOD 5] := by
      have : 4 * (normOF lam + a * b * 5) - (2 * lam.re + lam.im) ^ 2 =
          5 * (4 * a * b - lam.im ^ 2) := by
        unfold normOF; norm_num; ring
      exact Int.modEq_iff_dvd.mpr ⟨-(4 * a * b - lam.im ^ 2), by linarith⟩
    have hsq : ∀ x : ℤ, (x ^ 2) % 5 = 0 ∨ (x ^ 2) % 5 = 1 ∨ (x ^ 2) % 5 = 4 := by
      intro x
      have hx : (x % 5) = 0 ∨ (x % 5) = 1 ∨ (x % 5) = 2 ∨ (x % 5) = 3 ∨ (x % 5) = 4 := by omega
      have hpe : (x ^ 2) % 5 = ((x % 5) ^ 2) % 5 := by rw [sq, sq, Int.mul_emod]
      rcases hx with h | h | h | h | h <;> (rw [hpe, h]; norm_num)
    have hmod : (4 * (normOF lam + a * b * 5)) % 5 = ((2 * lam.re + lam.im) ^ 2) % 5 := hcong
    rcases hsq (2 * lam.re + lam.im) with h | h | h <;> rw [h] at hmod <;> omega
  · exact ⟨⟨0, 0, ⟨1, 0⟩, by simp [normOF]⟩,
      ⟨0, 0, ⟨2, 0⟩, by simp [normOF]⟩,
      ⟨1, 1, ⟨0, 0⟩, by simp [normOF]⟩⟩
