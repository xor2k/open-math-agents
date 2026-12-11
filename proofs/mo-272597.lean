import OMAStatements.S_mo_272597
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OMA.S_mo_272597

open scoped BigOperators

private lemma bidegree_unique (a b : ℤ)
    (h : ∀ z : ℂ, z ≠ 0 → z ^ a * (starRingEnd ℂ z) ^ b = 1) :
    a = 0 ∧ b = 0 := by
  have h2 : (2 : ℂ) ^ (a + b) = 1 := by
    rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
    simpa only [map_ofNat] using h 2 (by norm_num)
  have hn := congrArg (fun z : ℂ => ‖z‖) h2
  have hn' : (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ (0 : ℤ) := by
    simpa only [norm_zpow, Complex.norm_ofNat, norm_one, zpow_zero] using hn
  have hab : a + b = 0 :=
    (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)) hn'
  have hb : b = -a := by omega
  have ha : a = 0 := by
    by_contra hne
    let t : ℝ := Real.pi / (2 * (a : ℝ))
    let u : ℂ := (t : ℂ) * Complex.I
    have hu : starRingEnd ℂ u = -u := by
      simp only [u, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have he := h (Complex.exp u) (Complex.exp_ne_zero u)
    rw [hb, ← Complex.exp_conj, hu, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
      ← Complex.exp_add] at he
    have harg : (a : ℂ) * u + ((-a : ℤ) : ℂ) * -u = (Real.pi : ℂ) * Complex.I := by
      have hac : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hne
      dsimp [u, t]
      push_cast
      field_simp [hac] <;> ring
    rw [harg, Complex.exp_pi_mul_I] at he
    norm_num at he
  exact ⟨ha, by omega⟩

private lemma scalar_entry {n : ℕ} (z : ℂ) (i j : Fin n) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ)) i j = if i = j then z else 0 := by
  simp [Matrix.smul_apply, Matrix.one_apply, mul_ite]

private lemma scalar_inv_entry {n : ℕ} (z : ℂ) (hz : z ≠ 0) (i j : Fin n) :
    (scalarGL n z hz).inv.transpose i j = if i = j then z⁻¹ else 0 := by
  change (z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) j i = _
  simpa only [eq_comm] using scalar_entry z⁻¹ j i

private lemma scalar_conj_entry {n : ℕ} (z : ℂ) (i j : Fin n) :
    conjMat (z • (1 : Matrix (Fin n) (Fin n) ℂ)) i j =
      if i = j then starRingEnd ℂ z else 0 := by
  change starRingEnd ℂ ((z • (1 : Matrix (Fin n) (Fin n) ℂ)) i j) = _
  rw [scalar_entry]
  split <;> simp_all

private lemma scalar_conj_inv_entry {n : ℕ} (z : ℂ) (hz : z ≠ 0) (i j : Fin n) :
    (conjMat (scalarGL n z hz).inv).transpose i j =
      if i = j then (starRingEnd ℂ z)⁻¹ else 0 := by
  change conjMat (z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) j i = _
  simpa only [eq_comm, map_inv₀] using scalar_conj_entry z⁻¹ j i

private lemma sum_diag_prod {n k : ℕ} (c : ℂ) (ip : Fin k → Fin n)
    (F : (Fin k → Fin n) → ℂ) :
    (∑ jp : Fin k → Fin n, (∏ a : Fin k, if ip a = jp a then c else 0) * F jp) =
      c ^ k * F ip := by
  classical
  have hprod (jp : Fin k → Fin n) :
      (∏ a : Fin k, if ip a = jp a then c else 0) = if jp = ip then c ^ k else 0 := by
    by_cases h : jp = ip
    · subst jp
      simp
    · rw [if_neg h]
      obtain ⟨a, ha⟩ : ∃ a : Fin k, ip a ≠ jp a := by
        by_contra! h'
        exact h (funext fun a => (h' a).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)
  simp_rw [hprod, ite_mul, zero_mul]
  simp

private lemma mixed_scalar {n p q r s : ℕ} (z : ℂ) (hz : z ≠ 0)
    (T : MixedTensor n p q r s) (ip : Fin p → Fin n) (iq : Fin q → Fin n)
    (ir : Fin r → Fin n) (is_ : Fin s → Fin n) :
    mixedAct (scalarGL n z hz) T ip iq ir is_ =
      z ^ ((p : ℤ) - q) * (starRingEnd ℂ z) ^ ((r : ℤ) - s) * T ip iq ir is_ := by
  have hmat (i j : Fin n) := scalar_entry z i j
  unfold mixedAct
  simp_rw [show (scalarGL n z hz).mat = z • (1 : Matrix (Fin n) (Fin n) ℂ) from rfl,
    hmat, scalar_inv_entry, scalar_conj_entry, scalar_conj_inv_entry]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_diag_prod]
  have hc : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).2 hz
  simp only [zpow_sub₀ hz, zpow_sub₀ hc, zpow_natCast, div_eq_mul_inv, inv_pow]
  ring

private lemma equiv_zero {n p q r s : ℕ}
    (act : GLMat n → (Fin n → ℂ) → (Fin n → ℂ)) (a b : ℤ)
    (hc : ∀ (z : ℂ) (hz : z ≠ 0) (v : Fin n → ℂ),
      act (scalarGL n z hz) v = fun i => (z ^ a * (starRingEnd ℂ z) ^ b) * v i)
    (hne : ¬ ((p : ℤ) - q = a ∧ (r : ℤ) - s = b))
    (f : (Fin n → ℂ) → MixedTensor n p q r s) (hf : IsEquivMap act f) :
    ∀ v ip iq ir is_, f v ip iq ir is_ = 0 := by
  intro v ip iq ir is_
  by_contra hfv
  have hchar (z : ℂ) (hz : z ≠ 0) :
      z ^ ((p : ℤ) - q - a) * (starRingEnd ℂ z) ^ ((r : ℤ) - s - b) = 1 := by
    have h := hf.2 (scalarGL n z hz) v ip iq ir is_
    rw [hc z hz v, hf.1, mixed_scalar] at h
    have he := mul_right_cancel₀ hfv h
    have hzc : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).2 hz
    rw [zpow_sub₀ hz, zpow_sub₀ hzc, div_mul_div_comm, ← he,
      div_self (mul_ne_zero (zpow_ne_zero _ hz) (zpow_ne_zero _ hzc))]
  obtain ⟨ha, hb⟩ := bidegree_unique _ _ hchar
  exact hne ⟨by omega, by omega⟩

private lemma cm_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    conjMat (A + B) = conjMat A + conjMat B :=
  Matrix.ext fun i j => map_add (starRingEnd ℂ) (A i j) (B i j)

private lemma cm_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    conjMat (A - B) = conjMat A - conjMat B :=
  Matrix.ext fun i j => map_sub (starRingEnd ℂ) (A i j) (B i j)

private lemma cm_bracket {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    conjMat (lieBracket A B) = lieBracket (conjMat A) (conjMat B) := by
  apply Matrix.ext
  intro i j
  simp only [lieBracket, conjMat, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
    map_sub, map_sum, map_mul]

private lemma bracket_expand {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    lieBracket (A + Complex.I • B) (C + Complex.I • D) =
      lieBracket A C - lieBracket B D +
        Complex.I • (lieBracket A D + lieBracket B C) := by
  simp only [lieBracket, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul, smul_sub, smul_add]
  abel

private lemma scalar_split (w x y : ℂ) :
    (w.re : ℂ) * x - (w.im : ℂ) * y +
      Complex.I * ((w.im : ℂ) * x + (w.re : ℂ) * y) =
    w * (x + Complex.I * y) := by
  conv_rhs => rw [← Complex.re_add_im w]
  linear_combination -(w.im : ℂ) * y * Complex.I_sq

private lemma split_linear {n : ℕ} (w : ℂ) (P : ComplexifiedGL n) :
    cpxSplit (cpxSmul w P) = (w • (cpxSplit P).1, w • (cpxSplit P).2) := by
  apply Prod.ext
  · apply Matrix.ext
    intro i j
    exact scalar_split w (P.1 i j) (P.2 i j)
  · apply Matrix.ext
    intro i j
    simpa only [cpxSplit, cpxSmul, conjMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_sub, map_mul, Complex.conj_ofReal] using
      scalar_split w (starRingEnd ℂ (P.1 i j)) (starRingEnd ℂ (P.2 i j))

private lemma conj_twice (x : ℂ) : starRingEnd ℂ (starRingEnd ℂ x) = x := star_star x

private lemma split_bijective (n : ℕ) : Function.Bijective (@cpxSplit n) := by
  let inv : ComplexifiedGL n → ComplexifiedGL n := fun Q =>
    ((1 / 2 : ℂ) • (Q.1 + conjMat Q.2), (-Complex.I / 2) • (Q.1 - conjMat Q.2))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro P
    apply Prod.ext <;> apply Matrix.ext <;> intro i j <;>
      simp only [inv, cpxSplit, conjMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_I, conj_twice]
    · ring
    · linear_combination -(P.2 i j) * Complex.I_sq
  · intro Q
    apply Prod.ext <;> apply Matrix.ext <;> intro i j <;>
      simp only [inv, cpxSplit, conjMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_sub, map_mul, map_div₀, map_neg, map_one,
        map_ofNat, Complex.conj_I, conj_twice]
    · linear_combination -((Q.1 i j - starRingEnd ℂ (Q.2 i j)) / 2) * Complex.I_sq
    · linear_combination ((starRingEnd ℂ (Q.1 i j) - Q.2 i j) / 2) * Complex.I_sq

private lemma collapse {n : ℕ} (g : GLMat n)
    (h : conjTransposeMat g.mat = g.inv) :
    (∀ v, conjAct g v = dualAct g v) ∧ (∀ v, conjDualAct g v = stdAct g v) := by
  constructor
  · intro v
    funext i
    simp [conjAct, dualAct, ← h, conjTransposeMat]
  · intro v
    funext i
    simp [conjDualAct, stdAct, ← h, conjTransposeMat, conjMat]

end OMA.S_mo_272597

open OMA.S_mo_272597 in
theorem OMA.solution : type_of% @OMA.S_mo_272597.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q s f hf
      refine equiv_zero conjAct 0 1 ?_ (by omega) f hf
      intro z hz v
      funext i
      simp only [conjAct, scalarGL, scalar_conj_entry, zpow_zero, one_mul, zpow_one]
      simp_rw [ite_mul, zero_mul]
      simp
    · intro p q r f hf
      refine equiv_zero conjDualAct 0 (-1) ?_ (by omega) f hf
      intro z hz v
      funext i
      simp only [conjDualAct, scalar_conj_inv_entry, zpow_zero, one_mul, zpow_neg_one]
      simp_rw [ite_mul, zero_mul]
      simp
    · intro p r s f hf
      refine equiv_zero dualAct (-1) 0 ?_ (by omega) f hf
      intro z hz v
      funext i
      simp only [dualAct, scalar_inv_entry, zpow_zero, mul_one, zpow_neg_one]
      simp_rw [ite_mul, zero_mul]
      simp
    · intro q r s f hf
      refine equiv_zero stdAct 1 0 ?_ (by omega) f hf
      intro z hz v
      funext i
      simp only [stdAct, scalarGL, scalar_entry, zpow_zero, mul_one, zpow_one]
      simp_rw [ite_mul, zero_mul]
      simp
  · refine ⟨bidegree_unique, ?_⟩
    intro n a b
    have ha : (a.toNat : ℤ) - ((-a).toNat : ℤ) = a := by omega
    have hb : (b.toNat : ℤ) - ((-b).toNat : ℤ) = b := by omega
    refine ⟨a.toNat, (-a).toNat, b.toNat, (-b).toNat, ha, hb, ?_⟩
    intro z hz T ip iq ir is_
    rw [mixed_scalar, ha, hb]
  · intro n
    refine ⟨split_linear, ?_, split_bijective n⟩
    intro P Q
    apply Prod.ext
    · exact (bracket_expand _ _ _ _).symm
    · simp only [cpxSplit, cpxBracket, cm_sub, cm_add, cm_bracket]
      exact (bracket_expand _ _ _ _).symm
  · intro n g
    refine ⟨collapse g, ?_⟩
    intro hr ht
    obtain ⟨hcd, hds⟩ := collapse g (by simpa only [conjTransposeMat, hr] using ht)
    have hcs (v : Fin n → ℂ) : conjAct g v = stdAct g v := by
      funext i
      unfold conjAct stdAct
      rw [hr]
    exact ⟨fun v => (hcd v).symm.trans (hcs v), hcs, hds⟩
