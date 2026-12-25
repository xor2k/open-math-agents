import OMAStatements.S_arxiv_2104_07119

open OMA.S_arxiv_2104_07119

namespace OMA.P_arxiv_2104_07119

lemma d_nonneg (a b : ℝ) : 0 ≤ lorentzianDist1D a b :=
  Real.log_nonneg (by have := abs_nonneg (a - b); linarith)

lemma d_pos {a b : ℝ} (h : a ≠ b) : 0 < lorentzianDist1D a b :=
  Real.log_pos (by have := abs_pos.mpr (sub_ne_zero.mpr h); linarith)

lemma d_symm (a b : ℝ) : lorentzianDist1D a b = lorentzianDist1D b a := by
  unfold lorentzianDist1D
  rw [abs_sub_comm]

lemma d_triangle (a b c : ℝ) : lorentzianDist1D a c ≤
    lorentzianDist1D a b + lorentzianDist1D b c := by
  unfold lorentzianDist1D
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  nlinarith [abs_sub_le a b c, mul_nonneg (abs_nonneg (a - b)) (abs_nonneg (b - c))]

lemma ordered {a b c : ℝ} (ab : a < b) (bc : b < c) :
    lorentzianDist1D a c < lorentzianDist1D a b + lorentzianDist1D b c := by
  unfold lorentzianDist1D
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_lt_log (by positivity)
  rw [abs_of_neg (sub_neg.mpr ab), abs_of_neg (sub_neg.mpr bc),
    abs_of_neg (sub_neg.mpr (ab.trans bc))]
  nlinarith [mul_pos (sub_pos.mpr ab) (sub_pos.mpr bc)]

lemma metric_part (m : ℕ) (x y z : Fin m → ℝ) :
    0 ≤ lorentzianDist x y ∧ (lorentzianDist x y = 0 ↔ x = y) ∧
    lorentzianDist x y = lorentzianDist y x ∧
    lorentzianDist x z ≤ lorentzianDist x y + lorentzianDist y z := by
  change 0 ≤ ∑ k, lorentzianDist1D (x k) (y k) ∧ _
  refine ⟨Finset.sum_nonneg fun k _ => d_nonneg (x k) (y k), ?_, ?_, ?_⟩
  · change (∑ k, lorentzianDist1D (x k) (y k)) = 0 ↔ x = y
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => d_nonneg (x k) (y k))]
    constructor
    · intro h
      funext k
      by_contra hne
      exact (d_pos hne).ne' (h k (Finset.mem_univ k))
    · rintro rfl k _
      simp [lorentzianDist1D]
  · change (∑ k, lorentzianDist1D (x k) (y k)) = ∑ k, lorentzianDist1D (y k) (x k)
    exact Finset.sum_congr rfl fun k _ => d_symm _ _
  · change (∑ k, lorentzianDist1D (x k) (z k)) ≤
      (∑ k, lorentzianDist1D (x k) (y k)) + ∑ k, lorentzianDist1D (y k) (z k)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => d_triangle _ _ _

lemma euclid_part (N : ℕ) (hN : 0 < N) (x : Fin N → ℝ) (i j : Fin N) :
    classicalMDS (fun a b => (x a - x b) ^ 2) i j =
      (x i - sampleMean x) * (x j - sampleMean x) := by
  let s := ∑ k, x k
  let q := ∑ k, x k ^ 2
  have row (a : Fin N) :
      (∑ k, (x a - x k) ^ 2) = (N : ℝ) * x a ^ 2 - 2 * x a * s + q := by
    simp [s, q, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have col : (∑ k, (x k - x j) ^ 2) = (N : ℝ) * x j ^ 2 - 2 * x j * s + q := by
    convert row j using 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have total : (∑ a, ∑ k, (x a - x k) ^ 2) = (N : ℝ) * q - 2 * s * s + (N : ℝ) * q := by
    simp_rw [row, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      ← Finset.sum_mul]
    simp [s, q, mul_assoc]
  unfold classicalMDS sampleMean
  rw [row, col, total, Fintype.card_fin]
  change _ = (x i - s / N) * (x j - s / N)
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

lemma recover_dist {ι : Type*} [Fintype ι] (D : ι → ι → ℝ)
    (diag : ∀ i, D i i = 0) (symm : ∀ i j, D j i = D i j)
    (c : ℝ) (u : ι → ℝ) (h : ∀ i j, classicalMDS D i j = c * u i * u j) (i j : ι) :
    D i j = c * (u i - u j) ^ 2 := by
  linarith only [show D i j = classicalMDS D i i + classicalMDS D j j -
      classicalMDS D i j - classicalMDS D j i by
        unfold classicalMDS
        rw [diag, diag, symm j i]
        ring,
    show classicalMDS D i i + classicalMDS D j j -
      classicalMDS D i j - classicalMDS D j i = c * (u i - u j) ^ 2 by
        simp_rw [h]
        ring]

lemma rank_part (x : Fin 3 → ℝ) (h01 : x 0 < x 1) (h12 : x 1 < x 2) :
    ¬ ∃ (c : ℝ) (u : Fin 3 → ℝ), ∀ i j : Fin 3,
      classicalMDS (fun a b => (lorentzianDist1D (x a) (x b)) ^ 2) i j = c * u i * u j := by
  rintro ⟨c, u, h⟩
  let d := lorentzianDist1D (x 0) (x 2)
  let a := lorentzianDist1D (x 0) (x 1)
  let b := lorentzianDist1D (x 1) (x 2)
  have dist := recover_dist (fun i j => lorentzianDist1D (x i) (x j) ^ 2)
    (fun i => by simp [lorentzianDist1D]) (fun i j => by rw [d_symm (x j) (x i)]) c u h
  have hd : d ^ 2 = c * (u 0 - u 2) ^ 2 := dist 0 2
  have ha : a ^ 2 = c * (u 0 - u 1) ^ 2 := dist 0 1
  have hb : b ^ 2 = c * (u 1 - u 2) ^ 2 := dist 1 2
  have heq : ((d - a - b) * (d + a + b)) * ((d - a + b) * (d + a - b)) = 0 := by
    calc
      _ = (d ^ 2 - a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2 := by ring
      _ = 0 := by rw [hd, ha, hb]; ring
  have hda : a < d := by
    unfold a d lorentzianDist1D
    rw [abs_of_neg (sub_neg.mpr h01), abs_of_neg (sub_neg.mpr (h01.trans h12))]
    exact Real.log_lt_log (by linarith) (by linarith)
  have hdb : b < d := by
    unfold b d lorentzianDist1D
    rw [abs_of_neg (sub_neg.mpr h12), abs_of_neg (sub_neg.mpr (h01.trans h12))]
    exact Real.log_lt_log (by linarith) (by linarith)
  have ha0 : 0 ≤ a := d_nonneg _ _
  have hb0 : 0 ≤ b := d_nonneg _ _
  have hs : d < a + b := ordered h01 h12
  rcases mul_eq_zero.mp heq with hzero | hzero <;>
    rcases mul_eq_zero.mp hzero with hzero | hzero <;> linarith

lemma mode_exp (N p : ℕ) [NeZero N] (k : ZMod N) :
    ZMod.stdAddChar.mulShift (p : ZMod N) k =
      Complex.exp ((modeAngle N p k : ℂ) * Complex.I) := by
  rw [AddChar.mulShift_apply]
  have hc : (p : ZMod N) * k = ((p * k.val : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hc, ZMod.stdAddChar_coe]
  congr 1
  push_cast [modeAngle]
  ring

lemma shift {N : ℕ} [NeZero N] {β : Type*} [AddCommMonoid β]
    (g : ZMod N → β) (a : ZMod N) : (∑ k, g (a + k)) = ∑ k, g k :=
  Fintype.sum_bijective _ (AddGroup.addLeft_bijective a) _ _ fun _ => rfl

lemma circulant_part (N : ℕ) [NeZero N] (f : ZMod N → ℝ)
    (even : ∀ k, f (-k) = f k) (p : ℕ) (hp : 1 ≤ p) (hpN : p < N) (i : ZMod N) :
    (∑ j, classicalMDS (fun a b => f (a - b)) i j * cosMode N p j) =
      circulantMDSEigenvalue N p f * cosMode N p i ∧
    (∑ j, classicalMDS (fun a b => f (a - b)) i j * sinMode N p j) =
      circulantMDSEigenvalue N p f * sinMode N p i := by
  let χ : AddChar (ZMod N) ℂ := ZMod.stdAddChar.mulShift (p : ZMod N)
  have hre (k : ZMod N) : (χ k).re = cosMode N p k := by
    rw [mode_exp N p k, Complex.exp_ofReal_mul_I_re, cosMode]
  have him (k : ZMod N) : (χ k).im = sinMode N p k := by
    rw [mode_exp N p k, Complex.exp_ofReal_mul_I_im, sinMode]
  have hz : ∑ k, χ k = 0 := by
    apply AddChar.sum_eq_zero_of_ne_one
    apply ZMod.isPrimitive_stdAddChar N
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.not_le_of_lt hpN) (Nat.le_of_dvd (by omega) h)
  have diff (a : ZMod N) : (∑ k, f (a - k)) = ∑ k, f k := by
    simpa [even] using (shift (fun k => f (a - k)) a).symm
  have col (a : ZMod N) : (∑ k, f (k - a)) = ∑ k, f k := by
    simpa using (shift (fun k => f (k - a)) a).symm
  let s := ∑ k, f k
  have cent (j : ZMod N) : classicalMDS (fun a b => f (a - b)) i j =
      -(1 / 2 : ℝ) * (f (i - j) - s / N) := by
    unfold classicalMDS
    simp_rw [diff, col]
    simp only [ZMod.card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    change (-1 / 2 : ℝ) * (f (i - j) - s / N - s / N + (N * s) / (N : ℝ)^2) = _
    field_simp
    <;> ring
  let w := ∑ k, (f k : ℂ) * χ k
  have wi : w.im = 0 := by
    have negχ (k : ZMod N) : (χ (-k)).im = -(χ k).im := by
      change (ZMod.stdAddChar ((p : ZMod N) * -k)).im = _
      rw [mul_neg]
      rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv,
        Circle.coe_inv_eq_conj, Complex.conj_im]
      rfl
    change (∑ k, (f k : ℂ) * χ k).im = 0
    change Complex.imAddGroupHom (∑ k, (f k : ℂ) * χ k) = 0
    rw [map_sum]
    have he : (∑ k, Complex.imAddGroupHom ((f (-k) : ℂ) * χ (-k))) =
        ∑ k, Complex.imAddGroupHom ((f k : ℂ) * χ k) :=
      Fintype.sum_bijective _ (Equiv.neg (ZMod N)).bijective _ _ fun _ => rfl
    simp only [Complex.coe_imAddGroupHom, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, even, negχ, mul_neg, Finset.sum_neg_distrib] at he ⊢
    linarith
  have wr : w.re = ∑ k, f k * Real.cos (modeAngle N p k) := by
    change Complex.reAddGroupHom (∑ k, (f k : ℂ) * χ k) = _
    simp [map_sum, Complex.mul_re, hre, cosMode]
  have conv : (∑ j, (f (i - j) : ℂ) * χ j) = w * χ i := by
    rw [← shift (fun j => (f (i - j) : ℂ) * χ j) i]
    simp only [sub_add_cancel_left, even, χ.map_add_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have eqn : (∑ j, (classicalMDS (fun a b => f (a - b)) i j : ℂ) * χ j) =
      ((-(1 / 2 : ℝ) : ℂ) * w) * χ i := by
    simp_rw [cent, Complex.ofReal_mul, Complex.ofReal_sub, mul_assoc, ← Finset.mul_sum,
      sub_mul, Finset.sum_sub_distrib]
    rw [conv, ← Finset.mul_sum, hz, mul_zero, sub_zero, Complex.ofReal_neg]
  constructor
  · have h := congrArg Complex.reAddGroupHom eqn
    simpa [map_sum, Complex.mul_re, Complex.mul_im, wi, wr, hre, circulantMDSEigenvalue,
      ← Finset.mul_sum, mul_assoc] using h
  · have h := congrArg Complex.imAddGroupHom eqn
    simpa [map_sum, Complex.mul_re, Complex.mul_im, wi, wr, him, circulantMDSEigenvalue,
      ← Finset.mul_sum, mul_assoc] using h

end OMA.P_arxiv_2104_07119

open OMA.P_arxiv_2104_07119

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07119.main := by
  exact ⟨metric_part, fun _ _ _ => ordered, euclid_part, rank_part, circulant_part⟩
