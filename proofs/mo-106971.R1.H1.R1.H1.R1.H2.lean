import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1

-- Step mo-106971.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction mo-106971.R1.H1.R1.H1.R1
-- Credit: @ordinarybob

open OMA.S_mo_106971
open scoped Topology unitInterval Matrix

section Helpers

noncomputable section

private abbrev S3 := {v : E // ∑ i : Fin 4, v i ^ 2 = 1}
private abbrev SO4 := Matrix.specialOrthogonalGroup (Fin 4) ℝ

private def e0 : E := fun i => if i = 0 then 1 else 0

private def s0 : S3 := ⟨e0, by simp [e0]⟩

private def qnormSq (a : E) : ℝ := ∑ i : Fin 4, a i ^ 2

private def qmul (a b : E) : E :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]

private def qconj (a : E) : E := ![a 0, -a 1, -a 2, -a 3]

private lemma qmul_e0 (a : E) : qmul a e0 = a := by
  ext i; fin_cases i <;> simp [qmul, e0]

private lemma e0_qmul (a : E) : qmul e0 a = a := by
  ext i; fin_cases i <;> simp [qmul, e0]

private lemma qmul_assoc (a b c : E) : qmul (qmul a b) c = qmul a (qmul b c) := by
  ext i; fin_cases i <;> simp [qmul] <;> ring

private lemma qconj_qmul (a b : E) : qconj (qmul a b) = qmul (qconj b) (qconj a) := by
  ext i; fin_cases i <;> simp [qmul, qconj] <;> ring

private lemma qconj_e0 : qconj e0 = e0 := by
  ext i; fin_cases i <;> simp [qconj, e0]

private lemma qnormSq_qmul (a b : E) : qnormSq (qmul a b) = qnormSq a * qnormSq b := by
  simp only [qnormSq, qmul, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma qnormSq_qconj (a : E) : qnormSq (qconj a) = qnormSq a := by
  simp only [qnormSq, qconj, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma qmul_qconj_self (a : E) : qmul a (qconj a) = qnormSq a • e0 := by
  ext i; fin_cases i <;>
    simp [qmul, qconj, qnormSq, e0, Fin.sum_univ_four] <;> ring

private lemma qconj_qmul_self (a : E) : qmul (qconj a) a = qnormSq a • e0 := by
  ext i; fin_cases i <;>
    simp [qmul, qconj, qnormSq, e0, Fin.sum_univ_four] <;> ring

private lemma continuous_qmul : Continuous (fun p : E × E => qmul p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [qmul] <;> fun_prop

private lemma continuous_qconj : Continuous qconj := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [qconj] <;> fun_prop

private def s3Mul (p q : S3) : S3 :=
  ⟨qmul p.1 q.1, by
    change qnormSq (qmul p.1 q.1) = 1
    rw [qnormSq_qmul]
    have hp : qnormSq p.1 = 1 := p.2
    have hq : qnormSq q.1 = 1 := q.2
    rw [hp, hq, one_mul]⟩

private def s3Neg (p : S3) : S3 :=
  ⟨-p.1, by
    simp only [Pi.neg_apply, neg_sq]
    exact p.2⟩

private lemma continuous_s3Mul : Continuous (fun p : S3 × S3 => s3Mul p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_qmul.comp (continuous_subtype_val.prodMap continuous_subtype_val)

private def p1 : S3 × S3 := (s0, s0)

private def pMul (x y : S3 × S3) : S3 × S3 := (s3Mul x.1 y.1, s3Mul x.2 y.2)

private lemma continuous_pMul : Continuous (fun p : (S3 × S3) × (S3 × S3) => pMul p.1 p.2) :=
  (continuous_s3Mul.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd))).prodMk
  (continuous_s3Mul.comp ((continuous_snd.comp continuous_fst).prodMk
    (continuous_snd.comp continuous_snd)))

private def pProd : List (S3 × S3) → S3 × S3
  | [] => p1
  | x :: xs => pMul x (pProd xs)

private def LMat (p : E) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p 0, -p 1, -p 2, -p 3;
     p 1,  p 0, -p 3,  p 2;
     p 2,  p 3,  p 0, -p 1;
     p 3, -p 2,  p 1,  p 0]

private def RMat (r : E) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![r 0, -r 1, -r 2, -r 3;
     r 1,  r 0,  r 3, -r 2;
     r 2, -r 3,  r 0,  r 1;
     r 3,  r 2, -r 1,  r 0]

private lemma LMat_e0 : LMat e0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LMat, e0]

private lemma RMat_e0 : RMat e0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [RMat, e0]

private lemma LMat_mul (p q : E) : LMat p * LMat q = LMat (qmul p q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [LMat, qmul, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma RMat_mul (r s : E) : RMat r * RMat s = RMat (qmul s r) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [RMat, qmul, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma LMat_RMat_comm (p r : E) : LMat p * RMat r = RMat r * LMat p := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [LMat, RMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma LMat_transpose (p : E) : (LMat p)ᵀ = LMat (qconj p) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LMat, qconj]

private lemma RMat_transpose (r : E) : (RMat r)ᵀ = RMat (qconj r) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [RMat, qconj]

private lemma LMat_smul (c : ℝ) (p : E) : LMat (c • p) = c • LMat p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LMat]

private lemma RMat_smul (c : ℝ) (r : E) : RMat (c • r) = c • RMat r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [RMat]

private lemma LMat_det (p : E) : (LMat p).det = qnormSq p ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, LMat, qnormSq, Fin.succAbove]
  ring

private lemma RMat_det (r : E) : (RMat r).det = qnormSq r ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, RMat, qnormSq, Fin.succAbove]
  ring

private lemma LMat_mem_SO4 (p : S3) : LMat p.1 ∈ SO4 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [LMat_transpose, LMat_mul, qmul_qconj_self]
    have hp : qnormSq p.1 = 1 := p.2
    rw [hp, one_smul, LMat_e0]
  · rw [LMat_det]
    have hp : qnormSq p.1 = 1 := p.2
    rw [hp, one_pow]

private lemma RMat_mem_SO4 (r : S3) : RMat r.1 ∈ SO4 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [RMat_transpose, RMat_mul, qconj_qmul_self]
    have hr : qnormSq r.1 = 1 := r.2
    rw [hr, one_smul, RMat_e0]
  · rw [RMat_det]
    have hr : qnormSq r.1 = 1 := r.2
    rw [hr, one_pow]

private def phiMat (p q : E) : Matrix (Fin 4) (Fin 4) ℝ :=
  LMat p * RMat (qconj q)

private def phi (x : S3 × S3) : SO4 :=
  ⟨phiMat x.1.1 x.2.1, by
    have hq : qnormSq (qconj x.2.1) = 1 := by rw [qnormSq_qconj]; exact x.2.2
    exact SO4.mul_mem (LMat_mem_SO4 x.1) (RMat_mem_SO4 ⟨qconj x.2.1, hq⟩)⟩

private lemma phi_p1 : phi p1 = 1 := by
  apply Subtype.ext
  change LMat e0 * RMat (qconj e0) = 1
  rw [qconj_e0, LMat_e0, RMat_e0, mul_one]

private lemma phi_pMul (x y : S3 × S3) : phi (pMul x y) = phi x * phi y := by
  apply Subtype.ext
  change LMat (qmul x.1.1 y.1.1) * RMat (qconj (qmul x.2.1 y.2.1)) =
    (LMat x.1.1 * RMat (qconj x.2.1)) * (LMat y.1.1 * RMat (qconj y.2.1))
  rw [← LMat_mul, qconj_qmul, ← RMat_mul]
  calc LMat x.1.1 * LMat y.1.1 * (RMat (qconj x.2.1) * RMat (qconj y.2.1))
      = LMat x.1.1 * (LMat y.1.1 * RMat (qconj x.2.1)) * RMat (qconj y.2.1) := by
          simp only [Matrix.mul_assoc]
    _ = LMat x.1.1 * (RMat (qconj x.2.1) * LMat y.1.1) * RMat (qconj y.2.1) := by
          rw [LMat_RMat_comm]
    _ = (LMat x.1.1 * RMat (qconj x.2.1)) * (LMat y.1.1 * RMat (qconj y.2.1)) := by
          simp only [Matrix.mul_assoc]

private lemma phi_pProd (l : List (S3 × S3)) : phi (pProd l) = (l.map phi).prod := by
  induction l with
  | nil => simp [pProd, phi_p1]
  | cons x xs ih => simp [pProd, phi_pMul, ih]

private lemma continuous_LMat : Continuous LMat := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [LMat] <;> fun_prop

private lemma continuous_RMat : Continuous RMat := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [RMat] <;> fun_prop

private lemma continuous_phi : Continuous phi := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun x : S3 × S3 => LMat x.1.1) :=
    continuous_LMat.comp (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous (fun x : S3 × S3 => RMat (qconj x.2.1)) :=
    continuous_RMat.comp (continuous_qconj.comp (continuous_subtype_val.comp continuous_snd))
  exact h1.mul h2

private lemma phi_eq_one_imp {x : S3 × S3} (h : phi x = 1) :
    x = p1 ∨ x = (s3Neg s0, s3Neg s0) := by
  rcases x with ⟨p, q⟩
  have hmat : LMat p.1 * RMat (qconj q.1) = 1 := congrArg Subtype.val h
  have hR_inv : RMat (qconj q.1) * RMat q.1 = 1 := by
    rw [RMat_mul, qmul_qconj_self]
    have hq : qnormSq q.1 = 1 := q.2
    rw [hq, one_smul, RMat_e0]
  have hLR : LMat p.1 = RMat q.1 := by
    calc LMat p.1 = LMat p.1 * (RMat (qconj q.1) * RMat q.1) := by rw [hR_inv, mul_one]
      _ = (LMat p.1 * RMat (qconj q.1)) * RMat q.1 := by rw [Matrix.mul_assoc]
      _ = RMat q.1 := by rw [hmat, one_mul]
  have h00 : p.1 0 = q.1 0 := by simpa [LMat, RMat] using congrFun (congrFun hLR 0) 0
  have h10 : p.1 1 = q.1 1 := by simpa [LMat, RMat] using congrFun (congrFun hLR 1) 0
  have h20 : p.1 2 = q.1 2 := by simpa [LMat, RMat] using congrFun (congrFun hLR 2) 0
  have h30 : p.1 3 = q.1 3 := by simpa [LMat, RMat] using congrFun (congrFun hLR 3) 0
  have h12 : -p.1 3 = q.1 3 := by simpa [LMat, RMat] using congrFun (congrFun hLR 1) 2
  have h13 : p.1 2 = -q.1 2 := by simpa [LMat, RMat] using congrFun (congrFun hLR 1) 3
  have h23 : -p.1 1 = q.1 1 := by simpa [LMat, RMat] using congrFun (congrFun hLR 2) 3
  have hq1 : q.1 1 = 0 := by linarith
  have hq2 : q.1 2 = 0 := by linarith
  have hq3 : q.1 3 = 0 := by linarith
  have hqnorm : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := by
    have := q.2
    simpa [Fin.sum_univ_four] using this
  have hq0sq : q.1 0 ^ 2 = 1 := by
    rw [hq1, hq2, hq3] at hqnorm
    linarith
  have hq0 : q.1 0 = 1 ∨ q.1 0 = -1 := by
    have hfac : (q.1 0 - 1) * (q.1 0 + 1) = 0 := by linear_combination hq0sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  rcases hq0 with h1 | h1
  · left
    apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i <;> simp [p1, s0, e0] <;> linarith
  · right
    apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i <;>
      simp [s3Neg, s0, e0] <;> linarith

-- Local continuous square root on (0, ∞) without relying on Mathlib.Data.Real.Sqrt
private def posSqrt (a : ℝ) : ℝ := sSup {x : ℝ | 0 ≤ x ∧ x ^ 2 ≤ a}

private lemma posSqrt_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ posSqrt a := by
  have hmem : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ x ^ 2 ≤ a} := ⟨le_rfl, by simpa using ha⟩
  have hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ x ^ 2 ≤ a} := by
    refine ⟨a + 1, ?_⟩
    rintro x ⟨hx0, hx2⟩
    nlinarith
  exact le_csSup hbdd hmem

private lemma posSqrt_sq {a : ℝ} (ha : 0 ≤ a) : posSqrt a ^ 2 = a := by
  set S : Set ℝ := {x : ℝ | 0 ≤ x ∧ x ^ 2 ≤ a}
  have hne : S.Nonempty := ⟨0, le_rfl, by simpa using ha⟩
  have hbdd : BddAbove S := ⟨a + 1, fun x ⟨hx0, hx2⟩ => by nlinarith⟩
  set r := sSup S
  have hr0 : 0 ≤ r := le_csSup hbdd ⟨le_rfl, by simpa using ha⟩
  rcases lt_trichotomy (r ^ 2) a with hlt | heq | hgt
  · exfalso
    let ε : ℝ := min 1 ((a - r ^ 2) / (2 * r + 2))
    have hε_pos : 0 < ε := by
      refine lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε * (2 * r + 2) ≤ a - r ^ 2 := by
      have h1 : ε ≤ (a - r ^ 2) / (2 * r + 2) := min_le_right _ _
      have h2 : 0 < 2 * r + 2 := by linarith
      exact (le_div_iff₀ h2).mp h1
    have hmem : r + ε ∈ S := by
      refine ⟨by linarith, ?_⟩
      nlinarith
    have hle := le_csSup hbdd hmem
    linarith
  · exact heq
  · exfalso
    have hr_pos : 0 < r := by
      by_contra h
      have : r = 0 := le_antisymm (not_lt.mp h) hr0
      rw [this] at hgt
      linarith
    let ε : ℝ := min (r / 2) ((r ^ 2 - a) / (2 * r))
    have hε_pos : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hε1 : ε ≤ r / 2 := min_le_left _ _
    have hε2 : ε * (2 * r) ≤ r ^ 2 - a := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have hub : ∀ x ∈ S, x ≤ r - ε := by
      intro x ⟨hx0, hx2⟩
      by_contra hlt'
      push Not at hlt'
      have : (r - ε) ^ 2 < x ^ 2 := by nlinarith
      nlinarith
    have hle := csSup_le hne hub
    linarith

private lemma posSqrt_pos {a : ℝ} (ha : 0 < a) : 0 < posSqrt a := by
  have hnn := posSqrt_nonneg (le_of_lt ha)
  have hsq := posSqrt_sq (le_of_lt ha)
  by_contra h
  have : posSqrt a = 0 := le_antisymm (not_lt.mp h) hnn
  rw [this] at hsq
  linarith

private lemma continuousOn_posSqrt : ContinuousOn posSqrt (Set.Ioi 0) := by
  intro a ha
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have ha_pos : 0 < a := ha
  have hr : 0 < posSqrt a := posSqrt_pos ha_pos
  refine ⟨min (a / 2) (ε * posSqrt a), lt_min (by linarith) (mul_pos hε hr), ?_⟩
  intro b hb hdist
  have hb_pos : 0 < b := hb
  have hrb : 0 < posSqrt b := posSqrt_pos hb_pos
  have hsqa : posSqrt a ^ 2 = a := posSqrt_sq (le_of_lt ha)
  have hsqb : posSqrt b ^ 2 = b := posSqrt_sq (le_of_lt hb_pos)
  rw [Real.dist_eq] at hdist ⊢
  have hlt2 : |b - a| < ε * posSqrt a := lt_of_lt_of_le hdist (min_le_right _ _)
  have hprod : |posSqrt b - posSqrt a| * (posSqrt b + posSqrt a) = |b - a| := by
    rw [← abs_of_pos (by linarith : 0 < posSqrt b + posSqrt a), ← abs_mul]
    congr 1
    nlinarith
  have hle : |posSqrt b - posSqrt a| * posSqrt a < ε * posSqrt a := by
    nlinarith [abs_nonneg (posSqrt b - posSqrt a)]
  exact (mul_lt_mul_iff_left₀ hr).mp hle

-- Explicit continuous local section σ on U = {A : SO4 | 0 < wVec A 0}
private def col0 (A : SO4) : S3 :=
  ⟨fun i => A.1 i 0, by
    have horth : A.1ᵀ * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp A.2.1
    have h00 := congrFun (congrFun horth 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_four, sq] using h00⟩

private def BMat (A : SO4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LMat (qconj (col0 A).1) * A.1

private lemma BMat_mem_SO4 (A : SO4) : BMat A ∈ SO4 := by
  have hc : qnormSq (qconj (col0 A).1) = 1 := by rw [qnormSq_qconj]; exact (col0 A).2
  exact SO4.mul_mem (LMat_mem_SO4 ⟨qconj (col0 A).1, hc⟩) A.2

private lemma BMat_col0 (A : SO4) (i : Fin 4) : BMat A i 0 = if i = 0 then 1 else 0 := by
  have hmul : BMat A i 0 = qmul (qconj (col0 A).1) (col0 A).1 i := by
    fin_cases i <;>
      simp [BMat, LMat, qconj, qmul, col0, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [hmul, qconj_qmul_self]
  have h1 : qnormSq (col0 A).1 = 1 := (col0 A).2
  rw [h1, one_smul]
  rfl

private lemma BMat_row0 (A : SO4) (j : Fin 4) : BMat A 0 j = if j = 0 then 1 else 0 := by
  have horth : (BMat A)ᵀ * BMat A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp (BMat_mem_SO4 A).1
  have h0j := congrFun (congrFun horth 0) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, BMat_col0] at h0j
  fin_cases j <;> simp [Matrix.one_apply] at h0j ⊢ <;> linarith

private def R3 (A : SO4) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => BMat A i.succ j.succ

private lemma R3_orth_col (A : SO4) : (R3 A)ᵀ * R3 A = 1 := by
  have horth : (BMat A)ᵀ * BMat A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp (BMat_mem_SO4 A).1
  ext i j
  have hij := congrFun (congrFun horth i.succ) j.succ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, BMat_row0] at hij
  fin_cases i <;> fin_cases j <;>
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at hij ⊢ <;> linarith

private lemma R3_orth_row (A : SO4) : R3 A * (R3 A)ᵀ = 1 := by
  have horth : BMat A * (BMat A)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp (BMat_mem_SO4 A).1
  ext i j
  have hij := congrFun (congrFun horth i.succ) j.succ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, BMat_col0] at hij
  fin_cases i <;> fin_cases j <;>
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at hij ⊢ <;> linarith

private lemma R3_det (A : SO4) : (R3 A).det = 1 := by
  have hdet : (BMat A).det = 1 := (BMat_mem_SO4 A).2
  rw [Matrix.det_succ_row_zero] at hdet
  simp [BMat_row0] at hdet
  simpa [R3, Matrix.det_fin_three] using hdet

private def cof3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![M 1 1 * M 2 2 - M 1 2 * M 2 1, M 2 1 * M 0 2 - M 2 2 * M 0 1, M 0 1 * M 1 2 - M 0 2 * M 1 1;
     M 1 2 * M 2 0 - M 1 0 * M 2 2, M 2 2 * M 0 0 - M 2 0 * M 0 2, M 0 2 * M 1 0 - M 0 0 * M 1 2;
     M 1 0 * M 2 1 - M 1 1 * M 2 0, M 2 0 * M 0 1 - M 2 1 * M 0 0, M 0 0 * M 1 1 - M 0 1 * M 1 0]

private lemma cof3_mul_self (M : Matrix (Fin 3) (Fin 3) ℝ) : cof3 M * M = M.det • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cof3, Matrix.mul_apply, Matrix.det_fin_three, Fin.sum_univ_three] <;> ring

private lemma cof3_R3 (A : SO4) : cof3 (R3 A) = (R3 A)ᵀ := by
  have h1 : cof3 (R3 A) * R3 A = 1 := by rw [cof3_mul_self, R3_det, one_smul]
  calc cof3 (R3 A) = cof3 (R3 A) * (R3 A * (R3 A)ᵀ) := by rw [R3_orth_row, mul_one]
    _ = (cof3 (R3 A) * R3 A) * (R3 A)ᵀ := by rw [Matrix.mul_assoc]
    _ = (R3 A)ᵀ := by rw [h1, one_mul]

private def wVec (A : SO4) : E :=
  ![1 + BMat A 1 1 + BMat A 2 2 + BMat A 3 3,
    BMat A 3 2 - BMat A 2 3,
    BMat A 1 3 - BMat A 3 1,
    BMat A 2 1 - BMat A 1 2]

private lemma wVec_identities (A : SO4) :
    qnormSq (wVec A) = 4 * wVec A 0 ∧ phiMat (wVec A) (wVec A) = (4 * wVec A 0) • BMat A := by
  have hcol := R3_orth_col A
  have hrow := R3_orth_row A
  have hcof := cof3_R3 A
  have hcol11 : BMat A 1 1 ^ 2 + BMat A 2 1 ^ 2 + BMat A 3 1 ^ 2 - 1 = 0 := by
    have := congrFun (congrFun hcol 0) 0
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
  have hcol22 : BMat A 1 2 ^ 2 + BMat A 2 2 ^ 2 + BMat A 3 2 ^ 2 - 1 = 0 := by
    have := congrFun (congrFun hcol 1) 1
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
  have hcol33 : BMat A 1 3 ^ 2 + BMat A 2 3 ^ 2 + BMat A 3 3 ^ 2 - 1 = 0 := by
    have := congrFun (congrFun hcol 2) 2
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
  have hcol12 : BMat A 1 1 * BMat A 1 2 + BMat A 2 1 * BMat A 2 2 + BMat A 3 1 * BMat A 3 2 = 0 := by
    have := congrFun (congrFun hcol 0) 1
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have hcol13 : BMat A 1 1 * BMat A 1 3 + BMat A 2 1 * BMat A 2 3 + BMat A 3 1 * BMat A 3 3 = 0 := by
    have := congrFun (congrFun hcol 0) 2
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have hcol23 : BMat A 1 2 * BMat A 1 3 + BMat A 2 2 * BMat A 2 3 + BMat A 3 2 * BMat A 3 3 = 0 := by
    have := congrFun (congrFun hcol 1) 2
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have hrow11 : BMat A 1 1 ^ 2 + BMat A 1 2 ^ 2 + BMat A 1 3 ^ 2 - 1 = 0 := by
    have := congrFun (congrFun hrow 0) 0
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
  have hrow22 : BMat A 2 1 ^ 2 + BMat A 2 2 ^ 2 + BMat A 2 3 ^ 2 - 1 = 0 := by
    have := congrFun (congrFun hrow 1) 1
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
  have hrow33 : BMat A 3 1 ^ 2 + BMat A 3 2 ^ 2 + BMat A 3 3 ^ 2 - 1 = 0 := by
    have := congrFun (congrFun hrow 2) 2
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
  have hrow12 : BMat A 1 1 * BMat A 2 1 + BMat A 1 2 * BMat A 2 2 + BMat A 1 3 * BMat A 2 3 = 0 := by
    have := congrFun (congrFun hrow 0) 1
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have hrow13 : BMat A 1 1 * BMat A 3 1 + BMat A 1 2 * BMat A 3 2 + BMat A 1 3 * BMat A 3 3 = 0 := by
    have := congrFun (congrFun hrow 0) 2
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have hrow23 : BMat A 2 1 * BMat A 3 1 + BMat A 2 2 * BMat A 3 2 + BMat A 2 3 * BMat A 3 3 = 0 := by
    have := congrFun (congrFun hrow 1) 2
    simp [R3, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have hcof11 : BMat A 2 2 * BMat A 3 3 - BMat A 2 3 * BMat A 3 2 - BMat A 1 1 = 0 := by
    have := congrFun (congrFun hcof 0) 0; simp [cof3, R3] at this; linear_combination this
  have hcof12 : BMat A 2 3 * BMat A 3 1 - BMat A 2 1 * BMat A 3 3 - BMat A 1 2 = 0 := by
    have := congrFun (congrFun hcof 1) 0; simp [cof3, R3] at this; linear_combination this
  have hcof13 : BMat A 2 1 * BMat A 3 2 - BMat A 2 2 * BMat A 3 1 - BMat A 1 3 = 0 := by
    have := congrFun (congrFun hcof 2) 0; simp [cof3, R3] at this; linear_combination this
  have hcof21 : BMat A 3 2 * BMat A 1 3 - BMat A 3 3 * BMat A 1 2 - BMat A 2 1 = 0 := by
    have := congrFun (congrFun hcof 0) 1; simp [cof3, R3] at this; linear_combination this
  have hcof22 : BMat A 3 3 * BMat A 1 1 - BMat A 3 1 * BMat A 1 3 - BMat A 2 2 = 0 := by
    have := congrFun (congrFun hcof 1) 1; simp [cof3, R3] at this; linear_combination this
  have hcof23 : BMat A 3 1 * BMat A 1 2 - BMat A 3 2 * BMat A 1 1 - BMat A 2 3 = 0 := by
    have := congrFun (congrFun hcof 2) 1; simp [cof3, R3] at this; linear_combination this
  have hcof31 : BMat A 1 2 * BMat A 2 3 - BMat A 1 3 * BMat A 2 2 - BMat A 3 1 = 0 := by
    have := congrFun (congrFun hcof 0) 2; simp [cof3, R3] at this; linear_combination this
  have hcof32 : BMat A 1 3 * BMat A 2 1 - BMat A 1 1 * BMat A 2 3 - BMat A 3 2 = 0 := by
    have := congrFun (congrFun hcof 1) 2; simp [cof3, R3] at this; linear_combination this
  have hcof33 : BMat A 1 1 * BMat A 2 2 - BMat A 1 2 * BMat A 2 1 - BMat A 3 3 = 0 := by
    have := congrFun (congrFun hcof 2) 2; simp [cof3, R3] at this; linear_combination this
  have hnorm : qnormSq (wVec A) = 4 * wVec A 0 := by
    simp only [qnormSq, wVec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination hcol11 + hcol22 + hcol33 + 2 * hcof11 + 2 * hcof22 + 2 * hcof33
  refine ⟨hnorm, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [phiMat, LMat, RMat, qconj, Matrix.mul_apply, Fin.sum_univ_four, BMat_col0]
    have := hnorm
    simp only [qnormSq, Fin.sum_univ_four] at this
    linear_combination this
  · simp [phiMat, LMat, RMat, qconj, Matrix.mul_apply, Fin.sum_univ_four, BMat_row0]; ring
  · simp [phiMat, LMat, RMat, qconj, Matrix.mul_apply, Fin.sum_univ_four, BMat_row0]; ring
  · simp [phiMat, LMat, RMat, qconj, Matrix.mul_apply, Fin.sum_univ_four, BMat_row0]; ring
  · simp [phiMat, LMat, RMat, qconj, Matrix.mul_apply, Fin.sum_univ_four, BMat_col0]; ring
  · change phiMat (wVec A) (wVec A) 1 1 = ((4 * wVec A 0) • BMat A) 1 1
    simp only [phiMat, LMat, RMat, qconj, wVec, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -hcol11 + hcol22 + hcol33 - 2 * hrow11 + 2 * hcof11 - 2 * hcof22 - 2 * hcof33
  · change phiMat (wVec A) (wVec A) 1 2 = ((4 * wVec A 0) • BMat A) 1 2
    simp only [phiMat, LMat, RMat, qconj, wVec, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -2 * hcol12 - 2 * hrow12 + 2 * hcof12 + 2 * hcof21
  · change phiMat (wVec A) (wVec A) 1 3 = ((4 * wVec A 0) • BMat A) 1 3
    simp only [phiMat, LMat, RMat, qconj, wVec, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -2 * hcol13 - 2 * hrow13 + 2 * hcof13 + 2 * hcof31
  · simp [phiMat, LMat, RMat, qconj, Matrix.mul_apply, Fin.sum_univ_four, BMat_col0]; ring
  · change phiMat (wVec A) (wVec A) 2 1 = ((4 * wVec A 0) • BMat A) 2 1
    simp only [phiMat, LMat, RMat, qconj, wVec, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -2 * hcol12 - 2 * hrow12 + 2 * hcof12 + 2 * hcof21
  · change phiMat (wVec A) (wVec A) 2 2 = ((4 * wVec A 0) • BMat A) 2 2
    simp only [phiMat, LMat, RMat, qconj, wVec, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hcol11 - hcol22 + hcol33 - 2 * hrow22 - 2 * hcof11 + 2 * hcof22 - 2 * hcof33
  · change phiMat (wVec A) (wVec A) 2 3 = ((4 * wVec A 0) • BMat A) 2 3
    simp only [phiMat, LMat, RMat, qconj, wVec, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -2 * hcol23 - 2 * hrow23 + 2 * hcof23 + 2 * hcof32
  · simp [phiMat, LMat, RMat, qconj, Matrix.mul_apply, Fin.sum_univ_four, BMat_col0]; ring
  · change phiMat (wVec A) (wVec A) 3 1 = ((4 * wVec A 0) • BMat A) 3 1
    simp only [phiMat, LMat, RMat, qconj, wVec, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -2 * hcol13 - 2 * hrow13 + 2 * hcof13 + 2 * hcof31
  · change phiMat (wVec A) (wVec A) 3 2 = ((4 * wVec A 0) • BMat A) 3 2
    simp only [phiMat, LMat, RMat, qconj, wVec, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -2 * hcol23 - 2 * hrow23 + 2 * hcof23 + 2 * hcof32
  · change phiMat (wVec A) (wVec A) 3 3 = ((4 * wVec A 0) • BMat A) 3 3
    simp only [phiMat, LMat, RMat, qconj, wVec, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hcol11 + hcol22 - hcol33 - 2 * hrow33 - 2 * hcof11 - 2 * hcof22 + 2 * hcof33

private lemma continuous_col0 : Continuous col0 := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  have hmat : Continuous (fun A : SO4 => (A.1 : Fin 4 → Fin 4 → ℝ)) := continuous_subtype_val
  exact (continuous_apply (0 : Fin 4)).comp ((continuous_apply i).comp hmat)

private lemma continuous_BMat : Continuous BMat :=
  (continuous_LMat.comp (continuous_qconj.comp (continuous_subtype_val.comp continuous_col0))).mul
    continuous_subtype_val

private lemma continuous_wVec : Continuous wVec := by
  refine continuous_pi fun i => ?_
  have hmat : Continuous (fun A : SO4 => (BMat A : Fin 4 → Fin 4 → ℝ)) := continuous_BMat
  have hentry : ∀ a b : Fin 4, Continuous (fun A : SO4 => BMat A a b) := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp hmat)
  fin_cases i
  · exact (((continuous_const (y := (1 : ℝ))).add (hentry 1 1)).add (hentry 2 2)).add (hentry 3 3)
  · exact (hentry 3 2).sub (hentry 2 3)
  · exact (hentry 1 3).sub (hentry 3 1)
  · exact (hentry 2 1).sub (hentry 1 2)

private def U : Set SO4 := {A : SO4 | 0 < wVec A 0}

private lemma isOpen_U : IsOpen U :=
  isOpen_lt continuous_const ((continuous_apply (0 : Fin 4)).comp continuous_wVec)

private lemma one_mem_U : (1 : SO4) ∈ U := by
  have hB : BMat 1 = 1 := by
    have hc : (col0 1).1 = e0 := by ext i; fin_cases i <;> simp [col0, e0]
    simp [BMat, hc, qconj_e0, LMat_e0]
  show 0 < wVec 1 0
  simp [wVec, hB]
  norm_num

private lemma sigma_q_mem (A : SO4) (h : 0 < wVec A 0) :
    ∑ i : Fin 4, (((posSqrt (4 * wVec A 0))⁻¹ • wVec A) i) ^ 2 = 1 := by
  set c : ℝ := (posSqrt (4 * wVec A 0))⁻¹
  have hpos : 0 < 4 * wVec A 0 := by linarith
  have hsq : posSqrt (4 * wVec A 0) ^ 2 = 4 * wVec A 0 := posSqrt_sq (le_of_lt hpos)
  have hnorm : qnormSq (wVec A) = 4 * wVec A 0 := (wVec_identities A).1
  have hne : 4 * wVec A 0 ≠ 0 := ne_of_gt hpos
  change ∑ i : Fin 4, (c * wVec A i) ^ 2 = 1
  calc ∑ i : Fin 4, (c * wVec A i) ^ 2
      = c ^ 2 * ∑ i : Fin 4, wVec A i ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ = (posSqrt (4 * wVec A 0) ^ 2)⁻¹ * qnormSq (wVec A) := by
          simp only [c, qnormSq, inv_pow]
    _ = (4 * wVec A 0)⁻¹ * (4 * wVec A 0) := by rw [hsq, hnorm]
    _ = 1 := inv_mul_cancel₀ hne

private def sigma (A : SO4) : S3 × S3 :=
  if h : 0 < wVec A 0 then
    let q : S3 := ⟨(posSqrt (4 * wVec A 0))⁻¹ • wVec A, sigma_q_mem A h⟩
    (s3Mul (col0 A) q, q)
  else p1

private lemma sigma_snd_val {A : SO4} (hA : A ∈ U) :
    ((sigma A).2 : E) = (posSqrt (4 * wVec A 0))⁻¹ • wVec A := by
  have hpos : 0 < wVec A 0 := hA
  simp only [sigma, dif_pos hpos]

private lemma sigma_fst_eq {A : SO4} (hA : A ∈ U) :
    (sigma A).1 = s3Mul (col0 A) (sigma A).2 := by
  have hpos : 0 < wVec A 0 := hA
  simp only [sigma, dif_pos hpos]

private lemma phi_sigma {A : SO4} (hA : A ∈ U) : phi (sigma A) = A := by
  have hpos : 0 < wVec A 0 := hA
  have h4pos : 0 < 4 * wVec A 0 := by linarith
  have hsq : posSqrt (4 * wVec A 0) ^ 2 = 4 * wVec A 0 := posSqrt_sq (le_of_lt h4pos)
  have hphiB : phiMat (wVec A) (wVec A) = (4 * wVec A 0) • BMat A := (wVec_identities A).2
  apply Subtype.ext
  simp only [sigma, dif_pos hpos, phi, phiMat, s3Mul]
  set c : ℝ := (posSqrt (4 * wVec A 0))⁻¹
  have hc2 : c * c = (4 * wVec A 0)⁻¹ := by
    rw [← sq]
    simp only [c, inv_pow, hsq]
  have hconj_smul : qconj (c • wVec A) = c • qconj (wVec A) := by
    ext i; fin_cases i <;> simp [qconj]
  have hsmul_prod : LMat (c • wVec A) * RMat (c • qconj (wVec A)) =
      (c * c) • phiMat (wVec A) (wVec A) := by
    rw [LMat_smul, RMat_smul]
    ext i j
    simp only [phiMat, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  calc LMat (qmul (col0 A).1 (c • wVec A)) * RMat (qconj (c • wVec A))
      = LMat (col0 A).1 * (LMat (c • wVec A) * RMat (c • qconj (wVec A))) := by
          rw [← LMat_mul, hconj_smul, Matrix.mul_assoc]
    _ = LMat (col0 A).1 * ((c * c) • phiMat (wVec A) (wVec A)) := by rw [hsmul_prod]
    _ = LMat (col0 A).1 * (((4 * wVec A 0)⁻¹ * (4 * wVec A 0)) • BMat A) := by
          rw [hc2, hphiB, smul_smul]
    _ = LMat (col0 A).1 * BMat A := by rw [inv_mul_cancel₀ (ne_of_gt h4pos), one_smul]
    _ = (LMat (col0 A).1 * LMat (qconj (col0 A).1)) * A.1 := by
          simp only [BMat, Matrix.mul_assoc]
    _ = A.1 := by
          rw [LMat_mul, qmul_qconj_self]
          have h1 : qnormSq (col0 A).1 = 1 := (col0 A).2
          rw [h1, one_smul, LMat_e0, one_mul]

private lemma sigma_one : sigma 1 = p1 := by
  have hB : BMat 1 = 1 := by
    have hc : (col0 1).1 = e0 := by ext i; fin_cases i <;> simp [col0, e0]
    simp [BMat, hc, qconj_e0, LMat_e0]
  have hw : wVec 1 = (4 : ℝ) • e0 := by
    ext i; fin_cases i <;> simp [wVec, hB, e0]; norm_num
  have hsqrt16 : posSqrt (4 * wVec 1 0) = 4 := by
    have h4 : 4 * wVec 1 0 = 16 := by simp [hw, e0]; norm_num
    rw [h4]
    have hnn := posSqrt_nonneg (show (0 : ℝ) ≤ 16 by norm_num)
    have hsq := posSqrt_sq (show (0 : ℝ) ≤ 16 by norm_num)
    nlinarith
  have hc0 : col0 1 = s0 := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [col0, s0, e0]
  have hsnd : (sigma 1).2 = s0 := by
    apply Subtype.ext
    rw [sigma_snd_val one_mem_U, hsqrt16, hw]
    ext i; fin_cases i <;> simp [s0, e0]
  have hfst : (sigma 1).1 = s0 := by
    rw [sigma_fst_eq one_mem_U, hc0, hsnd]
    apply Subtype.ext; simp [s3Mul, s0, e0_qmul]
  exact Prod.ext hfst hsnd

private lemma continuousOn_sigma : ContinuousOn sigma U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h4 : Continuous (fun A : U => 4 * wVec A.1 0) :=
    continuous_const.mul ((continuous_apply (0 : Fin 4)).comp (continuous_wVec.comp continuous_subtype_val))
  have hsq : Continuous (fun A : U => posSqrt (4 * wVec A.1 0)) :=
    continuousOn_posSqrt.comp_continuous h4 fun A => by
      show (0 : ℝ) < 4 * wVec A.1 0; linarith [show 0 < wVec A.1 0 from A.2]
  have hc : Continuous (fun A : U => (posSqrt (4 * wVec A.1 0))⁻¹) :=
    hsq.inv₀ fun A => ne_of_gt (posSqrt_pos (by linarith [show 0 < wVec A.1 0 from A.2]))
  have hq : Continuous (fun A : U => (posSqrt (4 * wVec A.1 0))⁻¹ • wVec A.1) :=
    hc.smul (continuous_wVec.comp continuous_subtype_val)
  have hqS3 : Continuous (fun A : U => (sigma A.1).2) := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun A : U => ((sigma A.1).2 : E))
    have heq : (fun A : U => ((sigma A.1).2 : E)) =
        fun A : U => (posSqrt (4 * wVec A.1 0))⁻¹ • wVec A.1 :=
      funext fun A => sigma_snd_val A.2
    rw [heq]
    exact hq
  have hpS3 : Continuous (fun A : U => (sigma A.1).1) := by
    have heq : (fun A : U => (sigma A.1).1) = fun A : U => s3Mul (col0 A.1) (sigma A.1).2 :=
      funext fun A => sigma_fst_eq A.2
    rw [heq]
    exact continuous_s3Mul.comp ((continuous_col0.comp continuous_subtype_val).prodMk hqS3)
  have hpair : U.domRestrict sigma = fun A : U => ((sigma A.1).1, (sigma A.1).2) :=
    funext fun A => (Prod.mk.eta (p := sigma A.1)).symm
  rw [hpair]
  exact hpS3.prodMk hqS3

private lemma SO4_inv_val (A : SO4) : (A⁻¹ : SO4).1 = A.1ᵀ := by
  have h1 : (A⁻¹ : SO4).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
  have h2 : A.1 * A.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp A.2.1
  calc (A⁻¹ : SO4).1 = (A⁻¹ : SO4).1 * (A.1 * A.1ᵀ) := by rw [h2, mul_one]
    _ = ((A⁻¹ : SO4).1 * A.1) * A.1ᵀ := by rw [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin 4) (Fin 4) ℝ) * A.1ᵀ := by rw [h1]
    _ = A.1ᵀ := one_mul _

private lemma continuous_inv_SO4 : Continuous (fun A : SO4 => A⁻¹) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun A : SO4 => (A⁻¹ : SO4).1)
  have heq : (fun A : SO4 => (A⁻¹ : SO4).1) = (fun A : SO4 => A.1ᵀ) := funext SO4_inv_val
  rw [heq]
  have hmat : Continuous (fun A : SO4 => (A.1 : Fin 4 → Fin 4 → ℝ)) := continuous_subtype_val
  exact continuous_matrix fun i j => (continuous_apply i).comp ((continuous_apply j).comp hmat)

-- Explicit uniform grid on I × I^n via tube lemma
private lemma exists_grid_step {n : ℕ} (f : GenLoop (Fin n) SO4 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ (k : ℕ) (hk : k < N), ∀ x : I^Fin n,
      (f (fun i => ⟨((k : ℝ) / N) * (x i : ℝ),
        mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) (x i).2.1,
        mul_le_one₀ (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt hk)
          (Nat.cast_nonneg N)) (x i).2.1 (x i).2.2⟩))⁻¹ *
      f (fun i => ⟨(((k + 1 : ℕ) : ℝ) / N) * (x i : ℝ),
        mul_nonneg (div_nonneg (Nat.cast_nonneg (k + 1)) (Nat.cast_nonneg N)) (x i).2.1,
        mul_le_one₀ (div_le_one_of_le₀ (by exact_mod_cast hk)
          (Nat.cast_nonneg N)) (x i).2.1 (x i).2.2⟩) ∈ U := by
  let scale : I × (I^Fin n) → I^Fin n := fun p i =>
    ⟨(p.1 : ℝ) * (p.2 i : ℝ),
      mul_nonneg p.1.2.1 (p.2 i).2.1,
      mul_le_one₀ p.1.2.2 (p.2 i).2.1 (p.2 i).2.2⟩
  have hscale_cont : Continuous scale := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  let H : I × (I^Fin n) → SO4 := fun p => f (scale p)
  have hH_cont : Continuous H := f.1.continuous.comp hscale_cont
  let G : (I × I) × (I^Fin n) → SO4 := fun p => (H (p.1.1, p.2))⁻¹ * H (p.1.2, p.2)
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun p : (I × I) × (I^Fin n) => H (p.1.1, p.2)) :=
      hH_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h2 : Continuous (fun p : (I × I) × (I^Fin n) => H (p.1.2, p.2)) :=
      hH_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (continuous_inv_SO4.comp h1).mul h2
  have hGU_open : IsOpen (G ⁻¹' U) := isOpen_U.preimage hG_cont
  have hdiag : ∀ t : I, ∃ δ : ℝ, 0 < δ ∧
      ∀ s₁ s₂ : I, |(s₁ : ℝ) - (t : ℝ)| < δ → |(s₂ : ℝ) - (t : ℝ)| < δ →
        ∀ x : I^Fin n, G ((s₁, s₂), x) ∈ U := by
    intro t
    have hsub : ({(t, t)} : Set (I × I)) ×ˢ (Set.univ : Set (I^Fin n)) ⊆ G ⁻¹' U := by
      rintro ⟨⟨s₁, s₂⟩, x⟩ ⟨hs, _⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hs
      rcases hs with ⟨hs1, hs2⟩
      show (H (s₁, x))⁻¹ * H (s₂, x) ∈ U
      rw [hs1, hs2, inv_mul_cancel]
      exact one_mem_U
    obtain ⟨W, V, hW_open, _, htW, hV_univ, hWV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hGU_open hsub
    have htt : (t, t) ∈ W := htW (Set.mem_singleton (t, t))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open (t, t) htt
    refine ⟨δ, hδ_pos, fun s₁ s₂ hs₁ hs₂ x => ?_⟩
    have hmemW : (s₁, s₂) ∈ W := by
      apply hδ_sub
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Subtype.dist_eq, Real.dist_eq] using hs₁,
        by simpa [Subtype.dist_eq, Real.dist_eq] using hs₂⟩
    exact hWV ⟨hmemW, hV_univ trivial⟩
  choose δ hδ_pos hδ_prop using hdiag
  let B : I → Set I := fun t => {s : I | |(s : ℝ) - (t : ℝ)| < δ t / 2}
  have hB_open : ∀ t : I, IsOpen (B t) := fun t =>
    isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const
  have hcov : (Set.univ : Set I) ⊆ ⋃ t : I, B t := fun s _ =>
    Set.mem_iUnion.mpr ⟨s, by show |(s : ℝ) - (s : ℝ)| < δ s / 2; simp [hδ_pos s]⟩
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover B hB_open hcov
  have hF_ne : F.Nonempty := by
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ (0 : I)))
    exact ⟨t, ht⟩
  let d : ℝ := (F.image fun t => δ t / 2).min' (hF_ne.image _)
  have hd_pos : 0 < d := by
    rw [Finset.lt_min'_iff]
    rintro y hy
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
    exact half_pos (hδ_pos t)
  obtain ⟨N, hN_pos, hN_lt⟩ : ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / N < d := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hd_pos
    exact ⟨N + 1, Nat.succ_pos N, by simpa using hN⟩
  refine ⟨N, hN_pos, fun k hk x => ?_⟩
  let s₁ : I := ⟨(k : ℝ) / N, div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N),
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt hk) (Nat.cast_nonneg N)⟩
  let s₂ : I := ⟨((k + 1 : ℕ) : ℝ) / N, div_nonneg (Nat.cast_nonneg (k + 1)) (Nat.cast_nonneg N),
    div_le_one_of_le₀ (by exact_mod_cast (by omega : k + 1 ≤ N)) (Nat.cast_nonneg N)⟩
  obtain ⟨t, htF, hs₁B⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ s₁))
  have hs₁B' : |(s₁ : ℝ) - (t : ℝ)| < δ t / 2 := hs₁B
  have hd_le : d ≤ δ t / 2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ htF)
  have hdiff : (s₂ : ℝ) - (s₁ : ℝ) = (1 : ℝ) / N := by
    simp only [s₁, s₂, Nat.cast_add, Nat.cast_one]
    ring
  have hs₁_lt : |(s₁ : ℝ) - (t : ℝ)| < δ t := lt_trans hs₁B' (half_lt_self (hδ_pos t))
  have hs₂_lt : |(s₂ : ℝ) - (t : ℝ)| < δ t := by
    have htri : |(s₂ : ℝ) - (t : ℝ)| ≤ |(s₂ : ℝ) - (s₁ : ℝ)| + |(s₁ : ℝ) - (t : ℝ)| := by
      have : (s₂ : ℝ) - (t : ℝ) = ((s₂ : ℝ) - (s₁ : ℝ)) + ((s₁ : ℝ) - (t : ℝ)) := by ring
      rw [this]; exact abs_add_le _ _
    have habs : |(s₂ : ℝ) - (s₁ : ℝ)| = (1 : ℝ) / N := by
      rw [hdiff, abs_of_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hN_pos))]
    linarith
  exact hδ_prop t s₁ s₂ hs₁_lt hs₂_lt x

private lemma telescoping_prod {G : Type*} [Group G] (a : ℕ → G) (N : ℕ) :
    ((List.range N).map fun k => (a k)⁻¹ * a (k + 1)).prod = (a 0)⁻¹ * a N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp [mul_assoc]

private lemma const_on_boundary_path {n : ℕ} (f : GenLoop (Fin n) SO4 1)
    (g : C(I^Fin n, S3 × S3)) (hphi : ∀ x, phi (g x) = f x)
    (γ : C(I, I^Fin n)) (hbd : ∀ t, γ t ∈ Cube.boundary (Fin n)) (h0 : g (γ 0) = p1) :
    g (γ 1) = p1 := by
  let h : I → ℝ := fun t => (g (γ t)).1.1 0
  have hh_cont : Continuous h :=
    ((continuous_apply (0 : Fin 4)).comp (continuous_subtype_val.comp continuous_fst)).comp
      (g.continuous.comp γ.continuous)
  have hh_vals : ∀ t : I, h t = 1 ∨ h t = -1 := by
    intro t
    have h1 : phi (g (γ t)) = 1 := (hphi (γ t)).trans (f.2 (γ t) (hbd t))
    rcases phi_eq_one_imp h1 with hpos | hneg
    · left; simp [h, hpos, p1, s0, e0]
    · right; simp [h, hneg, s3Neg, s0, e0]
  have hh0 : h 0 = 1 := by simp [h, h0, p1, s0, e0]
  have hh1 : h 1 = 1 := by
    rcases hh_vals 1 with h1 | h1
    · exact h1
    · exfalso
      have hsub : Set.Icc (h 1) (h 0) ⊆ h '' Set.Icc (0 : I) 1 := by
        have hconn : IsPreconnected (Set.Icc (0 : I) 1) := isPreconnected_Icc
        have h0_mem : h 0 ∈ h '' Set.Icc (0 : I) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        have h1_mem : h 1 ∈ h '' Set.Icc (0 : I) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        exact (hconn.image h hh_cont.continuousOn).Icc_subset h1_mem h0_mem
      have h0_in : (0 : ℝ) ∈ Set.Icc (h 1) (h 0) := by rw [h1, hh0]; norm_num
      obtain ⟨t, _, ht0⟩ := hsub h0_in
      rcases hh_vals t with ht | ht <;> linarith
  have h1 : phi (g (γ 1)) = 1 := (hphi (γ 1)).trans (f.2 (γ 1) (hbd 1))
  rcases phi_eq_one_imp h1 with hpos | hneg
  · exact hpos
  · exfalso
    have : h 1 = -1 := by simp [h, hneg, s3Neg, s0, e0]
    linarith

private lemma exists_lift_genLoop {n : ℕ} (hn : 2 ≤ n) (f : GenLoop (Fin n) SO4 1) :
    ∃ (a b : GenLoop (Fin n) S3 s0), ∀ x : I^Fin n, phi (a x, b x) = f x := by
  obtain ⟨N, hN_pos, hN_grid⟩ := exists_grid_step f
  let pt (k : ℕ) (hk : k ≤ N) (x : I^Fin n) : I^Fin n := fun i =>
    ⟨((k : ℝ) / N) * (x i : ℝ),
      mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) (x i).2.1,
      mul_le_one₀ (div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg N))
        (x i).2.1 (x i).2.2⟩
  let step (k : ℕ) (x : I^Fin n) : SO4 :=
    if hk : k < N then
      (f (pt k (Nat.le_of_lt hk) x))⁻¹ * f (pt (k + 1) hk x)
    else 1
  have hstep_cont : ∀ k, Continuous (step k) := by
    intro k
    by_cases hk : k < N
    · have heq : step k = fun x => (f (pt k (Nat.le_of_lt hk) x))⁻¹ * f (pt (k + 1) hk x) := by
        ext x; simp [step, dif_pos hk]
      rw [heq]
      have hpt : ∀ m (hm : m ≤ N), Continuous (pt m hm) := fun m hm => by
        refine continuous_pi fun i => Continuous.subtype_mk ?_ _
        exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
      exact (continuous_inv_SO4.comp (f.1.continuous.comp (hpt k (Nat.le_of_lt hk)))).mul
        (f.1.continuous.comp (hpt (k + 1) hk))
    · have heq : step k = fun _ => 1 := by ext x; simp [step, dif_neg hk]
      rw [heq]
      exact continuous_const
  have hstep_U : ∀ k, ∀ x : I^Fin n, step k x ∈ U := by
    intro k x
    by_cases hk : k < N
    · simp only [step, dif_pos hk]
      exact hN_grid k hk x
    · simp only [step, dif_neg hk]
      exact one_mem_U
  let liftF : (I^Fin n) → S3 × S3 := fun x => pProd ((List.range N).map fun k => sigma (step k x))
  have hlift_cont : Continuous liftF := by
    have haux : ∀ l : List ℕ, Continuous (fun x : I^Fin n => pProd (l.map fun k => sigma (step k x))) := by
      intro l
      induction l with
      | nil => exact continuous_const
      | cons k ks ih =>
        have hk_cont : Continuous (fun x : I^Fin n => sigma (step k x)) :=
          continuousOn_sigma.comp_continuous (hstep_cont k) (hstep_U k)
        exact continuous_pMul.comp (hk_cont.prodMk ih)
    exact haux (List.range N)
  have hlift_phi : ∀ x : I^Fin n, phi (liftF x) = f x := by
    intro x
    have h0_bd : (0 : I^Fin n) ∈ Cube.boundary (Fin n) :=
      ⟨⟨0, by omega⟩, Or.inl rfl⟩
    have hf0 : f (0 : I^Fin n) = 1 := f.2 0 h0_bd
    have hpt0 : pt 0 (Nat.zero_le N) x = 0 := by
      ext i; simp [pt]
    have hptN : pt N le_rfl x = x := by
      ext i
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
      simp [pt, div_self hNne]
    let seq : ℕ → SO4 := fun k => if hk : k ≤ N then f (pt k hk x) else 1
    have hmap : ((List.range N).map fun k => phi (sigma (step k x))) =
        (List.range N).map fun k => (seq k)⁻¹ * seq (k + 1) := by
      refine List.map_congr_left fun k hk => ?_
      have hkN : k < N := List.mem_range.mp hk
      rw [phi_sigma (hstep_U k x)]
      simp [step, seq, dif_pos hkN, dif_pos (Nat.le_of_lt hkN)]
    calc phi (liftF x)
        = (((List.range N).map fun k => sigma (step k x)).map phi).prod := phi_pProd _
      _ = ((List.range N).map fun k => phi (sigma (step k x))).prod := by rw [List.map_map]; rfl
      _ = ((List.range N).map fun k => (seq k)⁻¹ * seq (k + 1)).prod := by rw [hmap]
      _ = (seq 0)⁻¹ * seq N := telescoping_prod seq N
      _ = (f (pt 0 (Nat.zero_le N) x))⁻¹ * f (pt N le_rfl x) := by
            simp [seq, dif_pos (Nat.zero_le N), dif_pos le_rfl]
      _ = f x := by rw [hpt0, hptN, hf0, inv_one, one_mul]
  have hlift_zero : liftF (0 : I^Fin n) = p1 := by
    have hstep0 : ∀ k, step k (0 : I^Fin n) = 1 := by
      intro k
      by_cases hk : k < N
      · have hpt_zero : ∀ m (hm : m ≤ N), pt m hm (0 : I^Fin n) = 0 := fun m hm => by
          ext i; simp [pt]
        simp [step, dif_pos hk, hpt_zero]
      · simp [step, dif_neg hk]
    have hprod1 : ∀ l : List ℕ, pProd (l.map fun k => sigma (step k (0 : I^Fin n))) = p1 := by
      intro l
      induction l with
      | nil => rfl
      | cons k ks ih =>
        simp only [List.map_cons, pProd, hstep0 k, sigma_one, ih]
        apply Prod.ext <;> apply Subtype.ext <;> simp [pMul, s3Mul, p1, s0, e0_qmul]
    exact hprod1 (List.range N)
  have hlift_bd : ∀ x ∈ Cube.boundary (Fin n), liftF x = p1 := by
    intro x hx
    let gC : C(I^Fin n, S3 × S3) := ⟨liftF, hlift_cont⟩
    obtain ⟨i, hi⟩ := hx
    rcases hi with hi0 | hi1
    · let γ : C(I, I^Fin n) :=
        ⟨fun t k => ⟨(t : ℝ) * (x k : ℝ),
            mul_nonneg t.2.1 (x k).2.1,
            mul_le_one₀ t.2.2 (x k).2.1 (x k).2.2⟩,
          continuous_pi fun k => Continuous.subtype_mk
            (continuous_subtype_val.mul continuous_const) _⟩
      have hγ0 : γ 0 = 0 := by ext k; simp [γ]
      have hγ1 : γ 1 = x := by ext k; simp [γ]
      have hγbd : ∀ t : I, γ t ∈ Cube.boundary (Fin n) := fun t =>
        ⟨i, Or.inl (by apply Subtype.ext; simp [γ, hi0])⟩
      have hres := const_on_boundary_path f gC hlift_phi γ hγbd (by simpa [gC, hγ0] using hlift_zero)
      simpa [gC, hγ1] using hres
    · obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
        by_cases h0i : (⟨0, by omega⟩ : Fin n) = i
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0i.symm); simp at this⟩
        · exact ⟨⟨0, by omega⟩, h0i⟩
      let v : I^Fin n := fun k => if k = i then 1 else 0
      let γ₁ : C(I, I^Fin n) :=
        ⟨fun t k => if k = i then t else 0,
          continuous_pi fun k => by by_cases hk : k = i <;> simp [hk] <;> fun_prop⟩
      have hγ₁0 : γ₁ 0 = 0 := by ext k; by_cases hk : k = i <;> simp [γ₁, hk]
      have hγ₁1 : γ₁ 1 = v := by ext k; by_cases hk : k = i <;> simp [γ₁, v, hk]
      have hγ₁bd : ∀ t : I, γ₁ t ∈ Cube.boundary (Fin n) := fun t =>
        ⟨j, Or.inl (by simp [γ₁, hji])⟩
      have hv : liftF v = p1 := by
        have hres := const_on_boundary_path f gC hlift_phi γ₁ hγ₁bd
          (by simpa [gC, hγ₁0] using hlift_zero)
        simpa [gC, hγ₁1] using hres
      let γ₂ : C(I, I^Fin n) :=
        ⟨fun t k => if k = i then 1 else
            ⟨(t : ℝ) * (x k : ℝ),
              mul_nonneg t.2.1 (x k).2.1,
              mul_le_one₀ t.2.2 (x k).2.1 (x k).2.2⟩,
          continuous_pi fun k => by
            by_cases hk : k = i
            · simp [hk]; exact continuous_const
            · simp [hk]; exact Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _⟩
      have hγ₂0 : γ₂ 0 = v := by ext k; by_cases hk : k = i <;> simp [γ₂, v, hk]
      have hγ₂1 : γ₂ 1 = x := by
        ext k
        by_cases hk : k = i
        · subst hk; simp [γ₂, hi1]
        · simp [γ₂, hk]
      have hγ₂bd : ∀ t : I, γ₂ t ∈ Cube.boundary (Fin n) := fun t =>
        ⟨i, Or.inr (by simp [γ₂])⟩
      have hres := const_on_boundary_path f gC hlift_phi γ₂ hγ₂bd (by simpa [gC, hγ₂0] using hv)
      simpa [gC, hγ₂1] using hres
  refine ⟨⟨⟨fun x => (liftF x).1, continuous_fst.comp hlift_cont⟩,
      fun x hx => by simp [hlift_bd x hx, p1]⟩,
    ⟨⟨fun x => (liftF x).2, continuous_snd.comp hlift_cont⟩,
      fun x hx => by simp [hlift_bd x hx, p1]⟩,
    fun x => hlift_phi x⟩

private def mapLoopPair {n : ℕ} (a b : GenLoop (Fin n) S3 s0) : GenLoop (Fin n) SO4 1 :=
  ⟨⟨fun x => phi (a x, b x), continuous_phi.comp (a.1.continuous.prodMk b.1.continuous)⟩,
    fun x hx => by
      have ha : a x = s0 := a.2 x hx
      have hb : b x = s0 := b.2 x hx
      change phi (a x, b x) = 1
      rw [ha, hb]
      exact phi_p1⟩

private lemma mapLoopPair_homotopic {n : ℕ} {a₁ a₂ b₁ b₂ : GenLoop (Fin n) S3 s0}
    (ha : GenLoop.Homotopic a₁ a₂) (hb : GenLoop.Homotopic b₁ b₂) :
    GenLoop.Homotopic (mapLoopPair a₁ b₁) (mapLoopPair a₂ b₂) := by
  obtain ⟨Ha⟩ := ha
  obtain ⟨Hb⟩ := hb
  refine ⟨⟨⟨⟨fun p => phi (Ha p, Hb p),
      continuous_phi.comp (Ha.continuous.prodMk Hb.continuous)⟩,
      fun x => by simp [mapLoopPair],
      fun x => by simp [mapLoopPair]⟩,
    fun t x hx => congrArg phi (Prod.ext (Ha.prop' t x hx) (Hb.prop' t x hx))⟩⟩

end

end Helpers

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1.H2 := by
  intro n hn hfin
  let F : HomotopyGroup.Pi n S3 s0 × HomotopyGroup.Pi n S3 s0 →
      HomotopyGroup.Pi n SO4 1 := fun p =>
    Quotient.liftOn₂ p.1 p.2
      (fun a b => (⟦mapLoopPair a b⟧ : HomotopyGroup.Pi n SO4 1))
      (fun _ _ _ _ ha hb => Quotient.sound (mapLoopPair_homotopic ha hb))
  have hsurj : Function.Surjective F := by
    intro y
    refine Quotient.inductionOn y fun f => ?_
    obtain ⟨a, b, hab⟩ := exists_lift_genLoop (by omega : 2 ≤ n) f
    refine ⟨(⟦a⟧, ⟦b⟧), ?_⟩
    change (⟦mapLoopPair a b⟧ : HomotopyGroup.Pi n SO4 1) = ⟦f⟧
    congr 1
    exact Subtype.ext (ContinuousMap.ext hab)
  have _ : Finite (HomotopyGroup.Pi n S3 s0) := hfin
  exact Finite.of_surjective F hsurj
