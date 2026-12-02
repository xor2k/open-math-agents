import OMAStatements.S_mo_512942

open Matrix OMA.S_mo_512942
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace OMA.Mo512942

private theorem admissible_compl {m M p q a : ℝ} (h : Admissible m M p q a) :
    Admissible m M p (1 - q) (p - a) := by
  obtain ⟨hq₀, hq₁, ha₀, ha₁, hb₀, hb₁⟩ := h
  exact ⟨sub_nonneg.mpr hq₁, sub_le_self _ hq₀, hb₀, hb₁,
    by simpa only [sub_sub_cancel] using ha₀,
    by simpa only [sub_sub_cancel] using ha₁⟩

private theorem numerator_upper {m M p q a : ℝ} (hmM : m < M)
    (hmp : m ≤ p) (hpM : p ≤ M) (h : Admissible m M p q a) :
    a - p * q ≤ (M - p) * (p - m) / (M - m) := by
  obtain ⟨_, _, _, ha, hb, _⟩ := h
  have hd : 0 < M - m := sub_pos.mpr hmM
  -- The two affine upper bounds intersect at q = (p - m) / (M - m).
  by_cases hq : q ≤ (p - m) / (M - m)
  · calc
      a - p * q ≤ (M - p) * q := by linarith only [ha]
      _ ≤ (M - p) * ((p - m) / (M - m)) :=
        mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hpM)
      _ = _ := (mul_div_assoc _ _ _).symm
  · have hq' := (lt_of_not_ge hq).le
    have hcompl : 1 - (p - m) / (M - m) = (M - p) / (M - m) := by
      apply (eq_div_iff hd.ne').2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
      ring
    calc
      a - p * q ≤ (p - m) * (1 - q) := by linarith only [hb]
      _ ≤ (p - m) * (1 - (p - m) / (M - m)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hq' 1) (sub_nonneg.mpr hmp)
      _ = _ := by rw [hcompl, ← mul_div_assoc, mul_comm (p - m) (M - p)]

private theorem bias_eq {p : ℝ} (hp : p ≠ 0) (a q : ℝ) :
    a / p - q = (a - p * q) / p := by
  apply (eq_div_iff hp).2
  rw [sub_mul, div_mul_cancel₀ _ hp, mul_comm q p]

private theorem fixed_upper {m M p q a : ℝ} (hmM : m < M) (hp : 0 < p)
    (hmp : m ≤ p) (hpM : p ≤ M) (h : Admissible m M p q a) :
    |a / p - q| ≤ fixedBias m M p := by
  rw [bias_eq hp.ne', abs_div, abs_of_pos hp, fixedBias, mul_comm p (M - m), ← div_div]
  apply (div_le_div_iff_of_pos_right hp).2
  rw [abs_le]
  refine ⟨?_, numerator_upper hmM hmp hpM h⟩
  have h' := numerator_upper hmM hmp hpM (admissible_compl h)
  linarith only [h']

private theorem fixed_attained {m M p : ℝ} (hmM : m < M) (hp : 0 < p)
    (hmp : m ≤ p) (hpM : p ≤ M) :
    ∃ q a, Admissible m M p q a ∧ |a / p - q| = fixedBias m M p := by
  have hd : 0 < M - m := sub_pos.mpr hmM
  let q := (p - m) / (M - m)
  have hq₀ : 0 ≤ q := div_nonneg (sub_nonneg.mpr hmp) hd.le
  have hq₁ : q ≤ 1 := (div_le_one hd).2 (sub_le_sub_right hpM m)
  have hqmul : q * (M - m) = p - m := div_mul_cancel₀ _ hd.ne'
  have hcompl : p - M * q = m * (1 - q) := by linarith only [hqmul]
  refine ⟨q, M * q, ⟨hq₀, hq₁, mul_le_mul_of_nonneg_right hmM.le hq₀, le_rfl,
    hcompl.ge, ?_⟩, ?_⟩
  · rw [hcompl]
    exact mul_le_mul_of_nonneg_right hmM.le (sub_nonneg.mpr hq₁)
  · have hnum : M * q - p * q = (M - p) * q := (sub_mul _ _ _).symm
    rw [bias_eq hp.ne', hnum,
      abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hpM) hq₀) hp.le),
      fixedBias, mul_comm p (M - m), ← div_div]
    simp only [q, mul_div_assoc]

private theorem optimal_gap (l u p : ℝ) :
    (u - l) * (p * (u ^ 2 - l ^ 2)) - ((u ^ 2 - p) * (p - l ^ 2)) * (u + l) =
      (u + l) * (p - l * u) ^ 2 := by
  ring

private theorem scalar_optimum (l u : ℝ) (hl : 0 < l) (hlu : l < u) :
    (∀ p q a, Admissible (l ^ 2) (u ^ 2) p q a →
      |a / p - q| ≤ (u - l) / (u + l)) ∧
    (∃ q a, Admissible (l ^ 2) (u ^ 2) (l * u) q a ∧
      |a / (l * u) - q| = (u - l) / (u + l)) := by
  have hu := hl.trans hlu
  have hsum : 0 < u + l := add_pos hu hl
  have hsq : l ^ 2 < u ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hlu) hsum]
  refine ⟨?_, ?_⟩
  · intro p q a h
    have ⟨_, _, ha₀, ha₁, hb₀, hb₁⟩ := h
    have hmin : l ^ 2 ≤ p := by linarith only [ha₀, hb₀]
    have hmax : p ≤ u ^ 2 := by linarith only [ha₁, hb₁]
    have hp : 0 < p := (pow_pos hl 2).trans_le hmin
    refine (fixed_upper hsq hp hmin hmax h).trans ?_
    unfold fixedBias
    apply (div_le_div_iff₀ (mul_pos hp (sub_pos.mpr hsq)) hsum).2
    apply sub_nonneg.mp
    rw [optimal_gap]
    exact mul_nonneg hsum.le (sq_nonneg _)
  · have hmin : l ^ 2 ≤ l * u := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hlu.le hl.le
    have hmax : l * u ≤ u ^ 2 := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hlu.le hu.le
    have hp := mul_pos hl hu
    obtain ⟨q, a, h, heq⟩ := fixed_attained hsq hp hmin hmax
    refine ⟨q, a, h, heq.trans ?_⟩
    unfold fixedBias
    apply (div_eq_div_iff (mul_pos hp (sub_pos.mpr hsq)).ne' hsum.ne').2
    symm
    apply sub_eq_zero.mp
    simp [optimal_gap]

private theorem expectation_nonneg {ι : Type*} [Fintype ι] {ρ X : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hX : X.PosSemidef) : 0 ≤ expectation ρ X := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [expectation, hB, star_eq_conjTranspose, Matrix.mul_assoc,
    trace_mul_comm Bᴴ (B * ρ)]
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same B).trace_nonneg).1

private theorem expectation_sub {ι : Type*} [Fintype ι] (ρ X Y : Matrix ι ι ℂ) :
    expectation ρ (X - Y) = expectation ρ X - expectation ρ Y := by
  simp only [expectation, Matrix.sub_mul, trace_sub, Complex.sub_re]

private theorem expectation_smul {ι : Type*} [Fintype ι] (ρ X : Matrix ι ι ℂ) (b : ℝ) :
    expectation ρ (b • X) = b * expectation ρ X := by
  simp only [expectation, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]

private theorem tensor_sub_left {ι κ : Type*} (X Y : Matrix ι ι ℂ) (Z : Matrix κ κ ℂ) :
    (X - Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := by
  ext i j
  simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]

private theorem tensor_sub_right {ι κ : Type*} (X : Matrix ι ι ℂ) (Y Z : Matrix κ κ ℂ) :
    X ⊗ₖ (Y - Z) = X ⊗ₖ Y - X ⊗ₖ Z := by
  ext i j
  simp only [kroneckerMap_apply, Matrix.sub_apply, mul_sub]

private theorem matrix_admissible (n k : ℕ) (ρ : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) (T : Matrix (Fin k) (Fin k) ℂ) (m M : ℝ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace.re = 1)
    (hm : (E - m • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef)
    (hM : (M • (1 : Matrix (Fin n) (Fin n) ℂ) - E).PosSemidef)
    (hT : T.PosSemidef) (hTc : (1 - T).PosSemidef) :
    Admissible m M
      (expectation ρ (E ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)))
      (expectation ρ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ T))
      (expectation ρ (E ⊗ₖ T)) := by
  have bounds (X : Matrix (Fin k) (Fin k) ℂ) (hX : X.PosSemidef) :
      m * expectation ρ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ X) ≤ expectation ρ (E ⊗ₖ X) ∧
      expectation ρ (E ⊗ₖ X) ≤ M * expectation ρ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ X) := by
    have hlo := expectation_nonneg hρ (hm.kronecker hX)
    have hhi := expectation_nonneg hρ (hM.kronecker hX)
    simp only [tensor_sub_left, smul_kronecker, expectation_sub, expectation_smul] at hlo hhi
    exact ⟨sub_nonneg.mp hlo, sub_nonneg.mp hhi⟩
  let p := expectation ρ (E ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
  let q := expectation ρ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ T)
  let a := expectation ρ (E ⊗ₖ T)
  have hone : expectation ρ (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) = 1 := by
    simpa only [expectation, one_mul] using htrace
  have hqc : expectation ρ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 - T)) = 1 - q := by
    rw [tensor_sub_right, expectation_sub, one_kronecker_one, hone]
  have hac : expectation ρ (E ⊗ₖ (1 - T)) = p - a := by
    rw [tensor_sub_right, expectation_sub]
  have hI : (1 : Matrix (Fin n) (Fin n) ℂ).PosSemidef := PosSemidef.one
  have hq₀ : 0 ≤ q := expectation_nonneg hρ (hI.kronecker hT)
  have hq₁ := expectation_nonneg hρ (hI.kronecker hTc)
  have hb := bounds (1 - T) hTc
  rw [hqc] at hq₁
  rw [hqc, hac] at hb
  exact ⟨hq₀, sub_nonneg.mp hq₁, (bounds T hT).1, (bounds T hT).2, hb.1, hb.2⟩

private def realDiag {ι : Type*} [DecidableEq ι] (f : ι → ℝ) : Matrix ι ι ℂ :=
  diagonal fun i => (f i : ℂ)

private theorem realDiag_psd {ι : Type*} [DecidableEq ι] {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) :
    (realDiag f).PosSemidef := by
  rw [realDiag, posSemidef_diagonal_iff]
  intro i
  exact_mod_cast h i

private theorem realDiag_const {ι : Type*} [DecidableEq ι] (b : ℝ) :
    realDiag (fun _ : ι => b) = b • 1 := by
  calc
    realDiag (fun _ : ι => b) = diagonal (b • (fun _ : ι => (1 : ℂ))) := by
      apply congrArg diagonal
      funext i
      change (b : ℂ) = b • (1 : ℂ)
      simp only [Complex.real_smul, mul_one]
    _ = b • 1 := by rw [diagonal_smul, diagonal_one]

private theorem realDiag_sub_psd {ι : Type*} [DecidableEq ι] {f g : ι → ℝ}
    (h : ∀ i, g i ≤ f i) : (realDiag f - realDiag g).PosSemidef := by
  simp only [realDiag, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  exact sub_nonneg.mpr (Complex.real_le_real.mpr (h i))

private theorem expectation_tensor_realDiag {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (r : ι × κ → ℝ) (e : ι → ℝ) (t : κ → ℝ) :
    expectation (realDiag r) (realDiag e ⊗ₖ realDiag t) =
      ∑ i, e i.1 * t i.2 * r i := by
  simp only [expectation, realDiag, diagonal_kronecker_diagonal, diagonal_mul_diagonal,
    trace_diagonal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

private theorem matrix_attained (m M q : ℝ) (hm : 0 ≤ m) (hmM : m ≤ M) (hM : M ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∃ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (E T : Matrix (Fin 2) (Fin 2) ℂ),
      ρ.PosSemidef ∧ ρ.trace.re = 1 ∧
      E.PosSemidef ∧ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - E).PosSemidef ∧
      (E - m • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
      (M • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E).PosSemidef ∧
      T.PosSemidef ∧ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - T).PosSemidef ∧
      expectation ρ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ T) = q ∧
      expectation ρ (E ⊗ₖ T) = M * q ∧
      expectation ρ (E ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = M * q + m * (1 - q) := by
  -- The state has weights q on (0, 0) and 1 - q on (1, 1).
  let r : Fin 2 × Fin 2 → ℝ := fun ij =>
    if ij.1 = ij.2 then (if ij.1 = 0 then q else 1 - q) else 0
  let e : Fin 2 → ℝ := fun i => if i = 0 then M else m
  let t : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have hem (i : Fin 2) : m ≤ e i := by
    by_cases hi : i = 0 <;> simp [e, hi, hmM]
  have heM (i : Fin 2) : e i ≤ M := by
    by_cases hi : i = 0 <;> simp [e, hi, hmM]
  have ht (i : Fin 2) : 0 ≤ t i ∧ t i ≤ 1 := by
    by_cases hi : i = 0 <;> simp [t, hi]
  have hI : realDiag (fun _ : Fin 2 => 1) = 1 := by
    rw [realDiag_const, one_smul]
  have eval (f g : Fin 2 → ℝ) :
      expectation (realDiag r) (realDiag f ⊗ₖ realDiag g) =
        f 0 * g 0 * q + f 1 * g 1 * (1 - q) := by
    rw [expectation_tensor_realDiag]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, r]
  refine ⟨realDiag r, realDiag e, realDiag t, ?_, ?_, realDiag_psd (fun i => hm.trans (hem i)),
    ?_, ?_, ?_, realDiag_psd (fun i => (ht i).1), ?_, ?_, ?_, ?_⟩
  · apply realDiag_psd
    intro i
    simp only [r]
    split_ifs <;> linarith only [hq₀, hq₁]
  · simp only [realDiag, trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, r]
  · rw [← hI]
    exact realDiag_sub_psd (fun i => (heM i).trans hM)
  · rw [← realDiag_const]
    exact realDiag_sub_psd hem
  · rw [← realDiag_const]
    exact realDiag_sub_psd heM
  · rw [← hI]
    exact realDiag_sub_psd (fun i => (ht i).2)
  · rw [← hI, eval]
    simp [t]
  · rw [eval]
    simp [e, t]
  · rw [← hI, eval]
    simp [e]

end OMA.Mo512942

open OMA.Mo512942 in
theorem OMA.solution : type_of% @OMA.S_mo_512942.main := by
  refine ⟨?_, scalar_optimum, matrix_admissible, matrix_attained⟩
  intro m M p _ hmM hp hmp hpM
  exact ⟨fun _ _ h => fixed_upper hmM hp hmp hpM h, fixed_attained hmM hp hmp hpM⟩
