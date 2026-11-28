import Mathlib

open MeasureTheory Set
open scoped Interval

namespace BarbaScalar

private lemma denom_pos {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 + t * (x - 1) := by
  by_cases h : 1 ≤ x
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (le_of_not_ge h))]

private noncomputable def J (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t / (1 + t * (x - 1))

private lemma integrable_J {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ => t / (1 + t * (x - 1))) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num)]
  exact continuous_id.continuousOn.div (by fun_prop) (fun _ ht => (denom_pos hx ht).ne')

private lemma J_anti {x b : ℝ} (hx : 0 < x) (hxb : x ≤ b) : J b ≤ J x := by
  apply intervalIntegral.integral_mono_on (by norm_num) (integrable_J (hx.trans_le hxb))
    (integrable_J hx)
  intro t ht
  exact div_le_div_of_nonneg_left ht.1 (denom_pos hx ht)
    (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hxb)])

private lemma J_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ J x := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  exact div_nonneg ht.1 (denom_pos hx ht).le

private lemma log_with_J {x : ℝ} (hx : 0 < x) :
    Real.log x = (x - 1) - (x - 1) ^ 2 * J x := by
  have hi : IntervalIntegrable (fun t : ℝ => (x - 1) ^ 2 * (t / (1 + t * (x - 1))))
      volume 0 1 := (integrable_J hx).const_mul _
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun y : ℝ => y * (x - 1) - Real.log (1 + y * (x - 1)))
        ((x - 1) ^ 2 * (t / (1 + t * (x - 1)))) t := by
    rw [uIcc_of_le (by norm_num)] at ht
    have hz := (denom_pos hx ht).ne'
    have hl : HasDerivAt (fun y : ℝ => y * (x - 1)) (x - 1) t := by
      simpa using (hasDerivAt_id t).mul_const (x - 1)
    convert hl.sub ((hl.const_add 1).log hz) using 1 <;> try rfl
    change (x - 1) ^ 2 * (t / (1 + t * (x - 1))) = x - 1 - (x - 1) / (1 + t * (x - 1))
    set d := 1 + t * (x - 1)
    field_simp [show d ≠ 0 from hz]
    unfold d
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul] at hh
  change (x - 1) ^ 2 * J x = _ at hh
  simp only [one_mul, zero_mul, add_zero, Real.log_one, sub_self, sub_zero] at hh
  rw [show 1 + (x - 1) = x by ring] at hh
  linarith

lemma log_quadratic {x b : ℝ} (hx : 0 < x) (hxb : x ≤ b) :
    Real.log x ≤ (x - 1) - (x - 1) ^ 2 * J b := by
  rw [log_with_J hx]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (J_anti hx hxb) (sq_nonneg _)) _

lemma log_sum_bound {m : ℕ} (y : Fin m → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ i, 0 < y i) (hs : ∑ i, (y i - 1) = B - 1)
    (hq : (B - 1) ^ 2 ≤ ∑ i, (y i - 1) ^ 2) : ∑ i, Real.log (y i) ≤ Real.log B := by
  have hBp : 0 < B := by linarith
  by_cases h : ∃ i, B < y i
  · obtain ⟨i, hi⟩ := h
    have hiu : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    have hrest : ∑ j ∈ Finset.univ.erase i, Real.log (y j) ≤
        ∑ j ∈ Finset.univ.erase i, (y j - 1) :=
      Finset.sum_le_sum (fun j _ => Real.log_le_sub_one_of_pos (hy j))
    have hlogs := Real.log_le_sub_one_of_pos (div_pos (hy i) hBp)
    rw [Real.log_div (hy i).ne' hBp.ne'] at hlogs
    have hbig : y i / B - 1 ≤ y i - B := by
      have hh : y i / B ≤ y i - B + 1 := by
        apply (div_le_iff₀ hBp).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hi.le)]
      linarith
    rw [← Finset.sum_erase_add _ _ hiu] at hs ⊢
    linarith
  · push Not at h
    calc
      ∑ i, Real.log (y i) ≤ ∑ i, ((y i - 1) - (y i - 1)^2 * J B) :=
        Finset.sum_le_sum (fun i _ => log_quadratic (hy i) (h i))
      _ = B - 1 - (∑ i, (y i - 1)^2) * J B := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
      _ ≤ Real.log B := by
        rw [log_with_J hBp]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right hq (J_nonneg hBp)) _

theorem product_bound {m : ℕ} (hm : 0 < m) (a c : ℝ) (hc : 0 < c) (hca : c < a)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = (m : ℝ) * a)
    (hq : (m : ℝ) * (a^2 + ((m : ℝ) - 1)*c^2) ≤ ∑ i, v i ^ 2) :
    ∏ i, v i ≤ (a + ((m : ℝ) - 1)*c)*(a-c)^(m-1) := by
  let A := a - c
  let B := 1 + (m : ℝ) * c / A
  have hA : 0 < A := sub_pos.mpr hca
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hB : 1 ≤ B := by dsimp [B]; linarith [show 0 ≤ (m : ℝ) * c / A by positivity]
  have hBp : 0 < B := by linarith
  have hBA : B * A = a + ((m : ℝ) - 1)*c := by
    dsimp [B]
    field_simp [hA.ne']
    dsimp [A]
    ring
  suffices ∏ i, (v i / A) ≤ B by
    have hp : ∏ i, v i / A = (∏ i, v i) / A ^ m := by simp [Finset.prod_div_distrib]
    rw [hp, div_le_iff₀ (pow_pos hA _)] at this
    have hpow : A ^ m = A * A ^ (m - 1) := by
      calc
        A ^ m = A ^ ((m - 1) + 1) := congrArg (A ^ ·) (by omega)
        _ = _ := by rw [pow_succ, mul_comm]
    rw [hpow, ← mul_assoc, hBA] at this
    exact this
  by_cases hz : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    exact hBp.le
  · push Not at hz
    have hpos (i : Fin m) : 0 < v i / A := div_pos (lt_of_le_of_ne (hv i) (Ne.symm (hz i))) hA
    have hS : ∑ i, (v i / A - 1) = B - 1 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hs]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      dsimp [B]
      field_simp [hA.ne']
      dsimp [A]
      ring
    have hQ : (B-1)^2 ≤ ∑ i, (v i / A - 1)^2 := by
      have hexp : ∑ i, (v i - A)^2 = (∑ i, (v i)^2) - 2*A*((m : ℝ)*a) + (m : ℝ)*A^2 := by
        simp_rw [show ∀ x : ℝ, (x-A)^2 = (x^2 - (2*A)*x) + A^2 by intro x; ring]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
        simp
      have hnum : ((m : ℝ)*c)^2 ≤ ∑ i, (v i-A)^2 := by
        rw [hexp]
        dsimp [A]
        nlinarith only [hq]
      have hdiv : B-1 = (m : ℝ)*c/A := by dsimp [B]; ring
      rw [hdiv, div_pow]
      simp_rw [show ∀ x : ℝ, x / A - 1 = (x - A) / A by intro x; rw [sub_div, div_self hA.ne'], div_pow]
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hnum (sq_nonneg A)
    have hlog := log_sum_bound (fun i => v i / A) hB hpos hS hQ
    rw [← Real.log_prod (fun i _ => (hpos i).ne')] at hlog
    exact (Real.log_le_log_iff (Finset.prod_pos fun i _ => hpos i) hBp).mp hlog

end BarbaScalar


namespace OMA.S_wp_hadamard_s_maximal_determinant_problem

open Matrix

/-- An `n × n` `{1,-1}` matrix: every entry equals `1` or `-1`. -/
def IsPM1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

/-- An `n × n` `{0,1}` matrix: every entry equals `0` or `1`. -/
def IsZeroOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

/-- `D(n)`: the largest determinant of an `n × n` `{1,-1}` matrix. The determinant of such a
matrix is an integer, so the maximum is taken of its absolute value, as a natural number; the set
is finite (finitely many `{1,-1}` matrices), so this supremum is a maximum. -/
noncomputable def D (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ M : Matrix (Fin n) (Fin n) ℤ, IsPM1 M ∧ d = Int.natAbs M.det}

/-- The analogous maximum for `{0,1}` matrices of size `n` (the source's equivalent problem). -/
noncomputable def D01 (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ M : Matrix (Fin n) (Fin n) ℤ, IsZeroOne M ∧ d = Int.natAbs M.det}

lemma gram_diagonal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsPM1 M)
    (i : Fin n) : (M * M.transpose) i i = n := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  calc
    ∑ j : Fin n, M i j * M i j = ∑ _j : Fin n, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases hM i j with h | h <;> simp [h]
    _ = n := by simp

lemma gram_mod_two {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsPM1 M)
    (i j : Fin n) : ((M * M.transpose) i j : ZMod 2) = n := by
  have entry (a b : Fin n) : (M a b : ZMod 2) = 1 := by
    rcases hM a b with h | h
    · simp [h]
    · rw [h]
      decide
  rw [Matrix.mul_apply, Int.cast_sum]
  simp [entry, Matrix.transpose_apply]

lemma gram_square_ge_one_of_odd {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsPM1 M) (hn : n % 2 = 1) (i j : Fin n) :
    1 ≤ ((M * M.transpose) i j) ^ 2 := by
  have hmod := (ZMod.intCast_eq_intCast_iff' ((M * M.transpose) i j) (n : ℤ) 2).mp
    (by simpa using gram_mod_two hM i j)
  have hne : (M * M.transpose) i j ≠ 0 := by
    intro hz
    rw [hz] at hmod
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : (M * M.transpose) i j ≤ -1 := by omega
    nlinarith [sq_nonneg ((M * M.transpose) i j + 1)]
  · have hle : 1 ≤ (M * M.transpose) i j := by omega
    nlinarith [sq_nonneg ((M * M.transpose) i j - 1)]

lemma gram_mod_four {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsPM1 M)
    (i j : Fin n) :
    ((M * M.transpose) i j : ZMod 4) =
      (∑ k : Fin n, (M i k : ZMod 4)) + (∑ k : Fin n, (M j k : ZMod 4)) - n := by
  rw [Matrix.mul_apply, Int.cast_sum]
  simp only [Matrix.transpose_apply, Int.cast_mul]
  calc
    ∑ k : Fin n, (M i k : ZMod 4) * (M j k : ZMod 4) =
        ∑ k : Fin n, ((M i k : ZMod 4) + (M j k : ZMod 4) - 1) := by
      apply Finset.sum_congr rfl
      intro k _
      rcases hM i k with hi | hi <;> rcases hM j k with hj | hj <;>
        rw [hi, hj] <;> decide
    _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma gram_trace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsPM1 M) :
    (M * M.transpose).trace = (n : ℤ) ^ 2 := by
  simp [Matrix.trace, Matrix.diag, gram_diagonal hM, pow_two]

lemma gram_trace_square_lb {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsPM1 M) (hn : n % 2 = 1) :
    (n : ℤ) * ((n : ℤ) ^ 2 + n - 1) ≤ ((M * M.transpose) ^ 2).trace := by
  let G := M * M.transpose
  have hsym : G.transpose = G := by simp [G, Matrix.transpose_mul]
  rw [show M * M.transpose = G by rfl, show G ^ 2 = G * G by rw [pow_two], Matrix.trace]
  calc
    (n : ℤ) * ((n : ℤ) ^ 2 + n - 1) =
        ∑ _i : Fin n, ((n : ℤ) ^ 2 + n - 1) := by simp; ring
    _ ≤ ∑ i : Fin n, (G * G).diag i := by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : G i i = n := gram_diagonal hM i
      rw [hdiag, ← pow_two]
      have htail :
          ∑ j ∈ (Finset.univ.erase i), (1 : ℤ) ≤
            ∑ j ∈ (Finset.univ.erase i), G i j * G j i := by
        apply Finset.sum_le_sum
        intro j _
        have heq : G j i = G i j := congrFun (congrFun hsym i) j
        rw [heq, ← pow_two]
        exact gram_square_ge_one_of_odd hM hn i j
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at htail
      have hn0 : 0 < n := by omega
      omega

lemma trace_square_eq_sum_eigenvalue_squares {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (A ^ 2).trace = ∑ i, hA.eigenvalues i ^ 2 := by
  let U := hA.eigenvectorUnitary
  let E := Matrix.diagonal hA.eigenvalues
  have hdiag : A = Unitary.conjStarAlgAut ℝ _ U E := by
    simpa [U, E, Function.comp_def] using hA.spectral_theorem
  have hp : A ^ 2 = Unitary.conjStarAlgAut ℝ _ U (E ^ 2) :=
    (congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B ^ 2) hdiag).trans
      ((Unitary.conjStarAlgAut ℝ _ U).map_pow E 2).symm
  rw [hp, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul]
  simp [E, Matrix.diagonal_pow]

private lemma trace_cast_int_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.map (Int.castRingHom ℝ)).trace = (A.trace : ℝ) := by
  simp [Matrix.trace, Matrix.diag, Int.cast_sum]

lemma gram_eigenvalue_data {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsPM1 M) (hn : n % 2 = 1) :
    ∃ eigs : Fin n → ℝ, (∀ i, 0 ≤ eigs i) ∧
      (∑ i, eigs i) = (n : ℝ) ^ 2 ∧
      (n : ℝ) * ((n : ℝ) ^ 2 + n - 1) ≤ ∑ i, (eigs i) ^ 2 ∧
      (∏ i, eigs i) = (M.det : ℝ) ^ 2 := by
  let C := Int.castRingHom ℝ
  let G := (M * M.transpose).map C
  have hg : G = M.map C * (M.map C).conjTranspose := by
    rw [show G = (M * M.transpose).map C by rfl, Matrix.map_mul]
    congr 1
  have hp : G.PosSemidef := hg ▸ Matrix.posSemidef_self_mul_conjTranspose (M.map C)
  refine ⟨hp.1.eigenvalues, hp.eigenvalues_nonneg, ?_, ?_, ?_⟩
  · have hs : G.trace = (n : ℝ) ^ 2 := by
      rw [show G = (M * M.transpose).map C by rfl, trace_cast_int_matrix, gram_trace hM]
      push_cast
      rfl
    exact hp.1.trace_eq_sum_eigenvalues.symm.trans hs
  · rw [← trace_square_eq_sum_eigenvalue_squares hp.1]
    rw [show G ^ 2 = ((M * M.transpose) ^ 2).map C from (Matrix.map_pow _ C 2).symm,
      trace_cast_int_matrix]
    exact_mod_cast gram_trace_square_lb hM hn
  · have hd : G.det = ∏ i, hp.1.eigenvalues i := by simpa using hp.1.det_eq_prod_eigenvalues
    rw [← hd]
    change (C.mapMatrix (M * M.transpose)).det = _
    rw [← C.map_det, Matrix.det_mul, Matrix.det_transpose, map_mul, ← pow_two]
    rfl

lemma D_le_of_det_le {n : ℕ} {bound : ℝ} (hb : 0 ≤ bound)
    (h : ∀ M : Matrix (Fin n) (Fin n) ℤ, IsPM1 M → (M.det.natAbs : ℝ) ≤ bound) :
    (D n : ℝ) ≤ bound := by
  have hn : D n ≤ ⌊bound⌋₊ := by
    unfold D
    apply csSup_le
    · exact ⟨_, ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, rfl⟩⟩
    · rintro _ ⟨M, hM, rfl⟩
      exact Nat.le_floor (h M hM)
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le hb)

lemma barba_of_det_square {n : ℕ} (hn : 0 < n)
    (h : ∀ M : Matrix (Fin n) (Fin n) ℤ, IsPM1 M →
      (M.det : ℝ) ^ 2 ≤ (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) ^ (n - 1)) :
    (D n : ℝ) ≤ Real.sqrt ((2 : ℝ) * n - 1) *
      ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ (n : ℝ) - 1 := by linarith
  have hb : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
  let bound := Real.sqrt (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2)
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using (Nat.cast_sub hn : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - ((1 : ℕ) : ℝ))
  have hs : bound ^ 2 = (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) ^ (n - 1) := by
    unfold bound
    rw [mul_pow, Real.sq_sqrt hb]
    congr 1
    calc
      (((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2)) ^ (2 : ℕ) =
          ((n : ℝ) - 1) ^ ((((n : ℝ) - 1) / 2) * (2 : ℝ)) := by
        rw [Real.rpow_mul ha, Real.rpow_two]
      _ = ((n : ℝ) - 1) ^ ((n : ℝ) - 1) := by
        congr 1
        ring
      _ = ((n : ℝ) - 1) ^ (n - 1) := by rw [← hn1, Real.rpow_natCast]
  change (D n : ℝ) ≤ bound
  have hbnd : 0 ≤ bound := by dsimp [bound]; positivity
  apply D_le_of_det_le hbnd
  intro M hM
  apply (sq_le_sq₀ (by positivity) hbnd).mp
  rw [hs]
  have hcast : (M.det.natAbs : ℝ) = |(M.det : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hcast, sq_abs]
  exact h M hM

theorem barba_bound :
    ∀ n : ℕ, 0 < n → n % 2 = 1 →
      (D n : ℝ) ≤ Real.sqrt ((2 : ℝ) * n - 1) *
        ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) := by
  intro n hn ho
  apply barba_of_det_square hn
  intro M hM
  obtain ⟨eigs, hnonneg, hsum, hsq, hprod⟩ := gram_eigenvalue_data hM ho
  rw [← hprod]
  by_cases h : n = 1
  · subst n
    simp only [Fin.sum_univ_one, Nat.cast_one, one_pow] at hsum
    norm_num [Fin.prod_univ_one, hsum]
  have hn2 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hs : (∑ i, eigs i) = (n : ℝ) * n := by simpa only [pow_two] using hsum
  have hq : (n : ℝ) * ((n : ℝ)^2 + ((n : ℝ)-1)*1^2) ≤ ∑ i, eigs i ^ 2 := by
    convert hsq using 1; ring
  have hbound := BarbaScalar.product_bound hn (n : ℝ) 1 (by norm_num) hn2
    eigs hnonneg hs hq
  convert hbound using 1; ring

end OMA.S_wp_hadamard_s_maximal_determinant_problem
