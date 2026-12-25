import OMAStatements.S_mo_251769

namespace OMA.P_mo_251769


open OMA.S_mo_251769 Matrix

variable {F : Type} [Field F]

def adj0 (m : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 3) (Fin 3) F :=
  !![m 0 0 ^ 2, -2 * m 0 0 * m 0 1, -(m 0 1 ^ 2);
    -(m 0 0 * m 1 0), m 0 0 * m 1 1 + m 0 1 * m 1 0, m 0 1 * m 1 1;
    -(m 1 0 ^ 2), 2 * m 1 0 * m 1 1, m 1 1 ^ 2]

lemma Ad_eq (g : GL (Fin 2) F) : Ad g = (g.val.det)⁻¹ • adj0 g.val := rfl

lemma adj0_mul (m n : Matrix (Fin 2) (Fin 2) F) : adj0 (m * n) = adj0 m * adj0 n := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj0, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma adj0_one : adj0 (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj0]

lemma det_ne (g : GL (Fin 2) F) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

noncomputable def AdM : GL (Fin 2) F →* Matrix (Fin 3) (Fin 3) F where
  toFun g := Ad g
  map_one' := by
    rw [Ad_eq, Units.val_one, adj0_one, Matrix.det_one, inv_one, one_smul]
  map_mul' g h := by
    rw [Ad_eq, Ad_eq, Ad_eq, Units.val_mul, adj0_mul, Matrix.det_mul, mul_inv, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]

noncomputable def AdH : GL (Fin 2) F →* GL (Fin 3) F := AdM.toHomUnits

lemma AdH_val (g : GL (Fin 2) F) : (AdH g).val = Ad g := rfl

/-- An invertible matrix from its entries. -/
noncomputable def mk (p q r s : F) (h : p * s - q * r ≠ 0) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![p, q; r, s] (by rw [Matrix.det_fin_two_of]; exact h)

lemma mk_val (p q r s : F) (h : p * s - q * r ≠ 0) : (mk p q r s h).val = !![p, q; r, s] := rfl

noncomputable def U (a : F) : GL (Fin 2) F := mk 1 a 0 1 (by simp)
noncomputable def L (a : F) : GL (Fin 2) F := mk 1 0 a 1 (by simp)

lemma U_val (a : F) : (U a).val = !![1, a; 0, 1] := rfl
lemma L_val (a : F) : (L a).val = !![1, 0; a, 1] := rfl

lemma gen_aux (H : Subgroup (GL (Fin 2) F)) (hU : ∀ a, U a ∈ H) (hL : ∀ a, L a ∈ H) (g : GL (Fin 2) F)
    (hg : g.val.det = 1) (hr : g.val 1 0 ≠ 0) : g ∈ H := by
  have hd := hg
  rw [Matrix.det_fin_two] at hd
  have : g = U ((g.val 0 0 - 1) / g.val 1 0) * L (g.val 1 0) * U ((g.val 1 1 - 1) / g.val 1 0) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, U_val, U_val, L_val]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
      field_simp
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
      field_simp
      linear_combination (-1 : F) * hd
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
      field_simp
      ring
  rw [this]
  exact H.mul_mem (H.mul_mem (hU _) (hL _)) (hU _)

lemma gen (H : Subgroup (GL (Fin 2) F)) (hU : ∀ a, U a ∈ H) (hL : ∀ a, L a ∈ H) (g : GL (Fin 2) F)
    (hg : g.val.det = 1) : g ∈ H := by
  by_cases hr : g.val 1 0 = 0
  · have h1 : L 1 * g ∈ H := by
      apply gen_aux H hU hL
      · rw [Units.val_mul, Matrix.det_mul, hg, L_val, Matrix.det_fin_two_of]
        ring
      · have hp : g.val 0 0 ≠ 0 := by
          intro h0
          rw [Matrix.det_fin_two, hr, h0] at hg
          simp at hg
        have : (L 1 * g).val 1 0 = g.val 0 0 + g.val 1 0 := by
          rw [Units.val_mul, L_val]
          simp [Matrix.mul_apply, Fin.sum_univ_succ]
        rw [this, hr, add_zero]
        exact hp
    have h2 := H.mul_mem (H.inv_mem (hL 1)) h1
    rwa [inv_mul_cancel_left] at h2
  · exact gen_aux H hU hL g hg hr

lemma root_E (a : F) : rootOp (adE F) (adE2 F) a = Ad (U a) := by
  rw [Ad_eq, U_val, Matrix.det_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj0, rootOp, adE, adE2] <;> ring

lemma root_F (a : F) : rootOp (adF F) (adF2 F) a = Ad (L a) := by
  rw [Ad_eq, L_val, Matrix.det_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj0, rootOp, adF, adF2] <;> ring

lemma mem_ad (u : GL (Fin 3) F) : u ∈ steinbergAd F ↔ ∃ g : GL (Fin 2) F, g.val.det = 1 ∧ u.val = Ad g := by
  constructor
  · intro hu
    have hle : steinbergAd F ≤ (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)).ker.map AdH := by
      refine (Subgroup.closure_le _).2 ?_
      rintro w ⟨a, h | h⟩
      · refine ⟨U a, ?_, Units.ext ?_⟩
        · refine (MonoidHom.mem_ker).2 (Units.ext ?_)
          show (U a).val.det = 1
          rw [U_val, Matrix.det_fin_two_of]; ring
        · rw [AdH_val, h, root_E]
      · refine ⟨L a, ?_, Units.ext ?_⟩
        · refine (MonoidHom.mem_ker).2 (Units.ext ?_)
          show (L a).val.det = 1
          rw [L_val, Matrix.det_fin_two_of]; ring
        · rw [AdH_val, h, root_F]
    obtain ⟨g, hg, rfl⟩ := hle hu
    refine ⟨g, ?_, rfl⟩
    exact congrArg Units.val ((MonoidHom.mem_ker).1 hg)
  · rintro ⟨g, hg, hu⟩
    have : u = AdH g := Units.ext hu
    rw [this]
    refine gen ((steinbergAd F).comap AdH) (fun a => ?_) (fun a => ?_) g hg
    · exact Subgroup.subset_closure ⟨a, Or.inl (root_E a).symm⟩
    · exact Subgroup.subset_closure ⟨a, Or.inr (root_F a).symm⟩

lemma mem_sq (u : GL (Fin 3) F) (g : GL (Fin 2) F) (hu : u.val = Ad g) :
    u ∈ steinbergAd F ↔ IsSquare g.val.det := by
  rw [mem_ad]
  have hd := det_ne g
  constructor
  · rintro ⟨s, hs, h⟩
    rw [hu, Ad_eq, Ad_eq, hs, inv_one, one_smul] at h
    have h' : adj0 g.val = g.val.det • adj0 s.val := by
      rw [← h, smul_smul, mul_inv_cancel₀ hd, one_smul]
    have h00 : g.val 0 0 ^ 2 = g.val.det * s.val 0 0 ^ 2 := by
      have := congrFun (congrFun h' 0) 0
      simpa [adj0] using this
    have h20 : g.val 1 0 ^ 2 = g.val.det * s.val 1 0 ^ 2 := by
      have := congrFun (congrFun h' 2) 0
      simpa [adj0] using this
    by_cases h0 : s.val 0 0 = 0
    · have h1 : s.val 1 0 ≠ 0 := by
        intro h1
        rw [Matrix.det_fin_two, h0, h1] at hs
        simp at hs
      refine ⟨g.val 1 0 / s.val 1 0, ?_⟩
      rw [div_mul_div_comm, ← pow_two, ← pow_two, h20, mul_div_assoc, div_self (pow_ne_zero 2 h1), mul_one]
    · refine ⟨g.val 0 0 / s.val 0 0, ?_⟩
      rw [div_mul_div_comm, ← pow_two, ← pow_two, h00, mul_div_assoc, div_self (pow_ne_zero 2 h0), mul_one]
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hd (by rw [hc, mul_zero])
    have hci : c⁻¹ * c⁻¹ - 0 * 0 ≠ 0 := by
      rw [mul_zero, sub_zero]
      exact mul_ne_zero (inv_ne_zero hc0) (inv_ne_zero hc0)
    refine ⟨mk c⁻¹ 0 0 c⁻¹ hci * g, ?_, ?_⟩
    · rw [Units.val_mul, Matrix.det_mul, hc, mk_val, Matrix.det_fin_two_of]
      field_simp
      ring
    · have h1 : Ad (mk c⁻¹ 0 0 c⁻¹ hci) = 1 := by
        rw [Ad_eq, mk_val, Matrix.det_fin_two_of]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [adj0, hc0, pow_two] <;> field_simp
      have h2 : Ad (mk c⁻¹ 0 0 c⁻¹ hci * g) = Ad (mk c⁻¹ 0 0 c⁻¹ hci) * Ad g := map_mul AdM _ _
      rw [h2, h1, one_mul, hu]

lemma clear_den (A B C : Matrix (Fin 3) (Fin 3) F) (P : MvPolynomial (Fin 3 × Fin 3) F) :
    ∃ (N : ℕ) (q : Polynomial F), ∀ x : F, x ≠ 0 →
      q.eval x = x ^ N * MvPolynomial.eval (fun ij => A ij.1 ij.2 * x + B ij.1 ij.2 + C ij.1 ij.2 * x⁻¹) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, Polynomial.C a, fun x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N, f, hf⟩ := hp
    obtain ⟨M, g, hg⟩ := hq
    refine ⟨N + M, Polynomial.X ^ M * f + Polynomial.X ^ N * g, fun x hx => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, map_add, hf x hx, hg x hx]
    ring
  | mul_X p ij hp =>
    obtain ⟨N, f, hf⟩ := hp
    refine ⟨N + 1, f * (Polynomial.C (A ij.1 ij.2) * Polynomial.X ^ 2 + Polynomial.C (B ij.1 ij.2) * Polynomial.X +
      Polynomial.C (C ij.1 ij.2)), fun x hx => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, map_mul,
      MvPolynomial.eval_X, hf x hx]
    have hxi : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    generalize MvPolynomial.eval _ p = E
    linear_combination (-(x ^ N * E * C ij.1 ij.2)) * hxi

/-- The torus element with determinant x. -/
noncomputable def T (x : F) (hx : x ≠ 0) : GL (Fin 2) F := mk x 0 0 1 (by simpa using hx)

lemma Ad_mul_T (s : GL (Fin 2) F) (x : F) (hx : x ≠ 0) :
    (fun ij : Fin 3 × Fin 3 => Ad (s * T x hx) ij.1 ij.2) = fun ij =>
      (!![Ad s 0 0, 0, 0; Ad s 1 0, 0, 0; Ad s 2 0, 0, 0] : Matrix (Fin 3) (Fin 3) F) ij.1 ij.2 * x +
      (!![0, Ad s 0 1, 0; 0, Ad s 1 1, 0; 0, Ad s 2 1, 0] : Matrix (Fin 3) (Fin 3) F) ij.1 ij.2 +
      (!![0, 0, Ad s 0 2; 0, 0, Ad s 1 2; 0, 0, Ad s 2 2] : Matrix (Fin 3) (Fin 3) F) ij.1 ij.2 * x⁻¹ := by
  have h2 : Ad (s * T x hx) = Ad s * Ad (T x hx) := map_mul AdM _ _
  have h3 : Ad (T x hx) = !![x, 0, 0; 0, 1, 0; 0, 0, x⁻¹] := by
    rw [Ad_eq]
    show (Matrix.det !![x, 0; 0, 1])⁻¹ • adj0 !![x, 0; 0, 1] = _
    rw [Matrix.det_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj0, hx, pow_two]
  rw [h2, h3]
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma closure_mem [Infinite F] (g : GL (Fin 2) F) : InZariskiClosure (steinbergAd F) (Ad g) := by
  intro P hP
  have hd := det_ne g
  have hdi := inv_ne_zero hd
  let s : GL (Fin 2) F := g * T _ hdi
  have hs : s.val.det = 1 := by
    show (g.val * !![(g.val.det)⁻¹, 0; 0, 1]).det = 1
    rw [Matrix.det_mul, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero, mul_inv_cancel₀ hd]
  have hg : g = s * T _ hd := by
    apply Units.ext
    show g.val = g.val * !![(g.val.det)⁻¹, 0; 0, 1] * !![g.val.det, 0; 0, 1]
    rw [Matrix.mul_assoc]
    have : (!![(g.val.det)⁻¹, 0; 0, 1] * !![g.val.det, 0; 0, 1] : Matrix (Fin 2) (Fin 2) F) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, hd]
    rw [this, Matrix.mul_one]
  obtain ⟨N, q, hq⟩ := clear_den (!![Ad s 0 0, 0, 0; Ad s 1 0, 0, 0; Ad s 2 0, 0, 0] : Matrix (Fin 3) (Fin 3) F)
    (!![0, Ad s 0 1, 0; 0, Ad s 1 1, 0; 0, Ad s 2 1, 0] : Matrix (Fin 3) (Fin 3) F)
    (!![0, 0, Ad s 0 2; 0, 0, Ad s 1 2; 0, 0, Ad s 2 2] : Matrix (Fin 3) (Fin 3) F) P
  have hq0 : Polynomial.X * Polynomial.expand F 2 q = 0 := by
    apply Polynomial.funext
    intro c
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.expand_eval]
    by_cases hc : c = 0
    · rw [hc, zero_mul]
    · have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
      rw [hq _ hc2, ← Ad_mul_T s _ hc2]
      have hm : AdH (s * T _ hc2) ∈ steinbergAd F := by
        rw [mem_sq _ _ rfl]
        refine ⟨c, ?_⟩
        show (s.val * !![c ^ 2, 0; 0, 1]).det = _
        rw [Matrix.det_mul, hs, Matrix.det_fin_two_of]
        ring
      have := hP _ hm
      rw [AdH_val] at this
      rw [this, mul_zero, mul_zero]
  have hq1 : q = 0 := by
    rcases mul_eq_zero.1 hq0 with h | h
    · exact absurd h Polynomial.X_ne_zero
    · exact (Polynomial.expand_eq_zero (by norm_num)).1 h
  have h1 := hq _ hd
  rw [hq1, Polynomial.eval_zero, ← Ad_mul_T s _ hd, ← hg] at h1
  rcases mul_eq_zero.1 h1.symm with h | h
  · exact absurd h (pow_ne_zero _ hd)
  · exact h

lemma mem_std (g : GL (Fin 2) F) : g ∈ steinbergStd F ↔ g.val.det = 1 := by
  constructor
  · intro hg
    have hle : steinbergStd F ≤ (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)).ker := by
      refine (Subgroup.closure_le _).2 ?_
      rintro w ⟨a, h | h⟩ <;>
      · refine (MonoidHom.mem_ker).2 (Units.ext ?_)
        show w.val.det = 1
        rw [h, Matrix.det_fin_two_of]; ring
    exact congrArg Units.val ((MonoidHom.mem_ker).1 (hle hg))
  · intro hg
    exact gen (steinbergStd F) (fun a => Subgroup.subset_closure ⟨a, Or.inl rfl⟩)
      (fun a => Subgroup.subset_closure ⟨a, Or.inr rfl⟩) g hg

lemma conj_eq (g : GL (Fin 2) F) (v : Fin 3 → F) : toMat (Ad g *ᵥ v) = g.val * toMat v * (g⁻¹).val := by
  have h : toMat (Ad g *ᵥ v) * g.val = g.val * toMat v := by
    have hd := det_ne g
    have h1 : toMat (adj0 g.val *ᵥ v) * g.val = g.val.det • (g.val * toMat v) := by
      rw [Matrix.det_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [toMat, adj0, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
    have h2 : toMat (Ad g *ᵥ v) = (g.val.det)⁻¹ • toMat (adj0 g.val *ᵥ v) := by
      rw [Ad_eq, Matrix.smul_mulVec]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toMat]
    rw [h2, Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [← h, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

lemma not_sq : ¬ IsSquare (2 : ℚ) := by
  intro h
  have h2 : IsSquare (2 : ℕ) := by
    have := (Rat.isSquare_natCast_iff (n := 2)).1 (by exact_mod_cast h)
    exact this
  exact (Nat.Prime.prime Nat.prime_two).not_isSquare h2

theorem OMA_main : type_of% @OMA.S_mo_251769.main := by
  refine ⟨fun F _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, conj_eq, mem_ad, mem_sq, fun h g => closure_mem g, mem_std⟩, ?_⟩
  · intro v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMat, adE, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · intro v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMat, adF, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [adE, adE2, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [adE, adE2, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [adF, adF2, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [adF, adF2, Matrix.mul_apply, Fin.sum_univ_succ]
  · have h2 : (2 : ℚ) ≠ 0 := two_ne_zero
    refine ⟨AdH (T 2 h2), closure_mem _, fun h => not_sq ?_⟩
    have h1 := (mem_sq _ _ rfl).1 h
    have h3 : (T (2 : ℚ) h2).val.det = 2 := by
      show Matrix.det !![(2 : ℚ), 0; 0, 1] = 2
      rw [Matrix.det_fin_two_of]; norm_num
    rwa [h3] at h1

end OMA.P_mo_251769

theorem OMA.solution : type_of% @OMA.S_mo_251769.main := OMA.P_mo_251769.OMA_main
