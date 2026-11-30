import OMAStatements.S_mo_293159
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Finset.Sort

/-!
# Proof of MO 293159, question (ii)

Factoring `G m` as `D * C * D` where `D` is diagonal with entries `1 / cos (angle m i)`
and `C` is the symmetric Cauchy matrix `1 / (tan (angle m i) + tan (angle m j))` yields
positive definiteness and exact formulas for all principal minors via induction.
Expanding `det (1 - X G)` by principal minors matches `Q m`, and spectral diagonalization
gives both the power-trace logarithmic derivative formula and `trace (CFC.log G)`.
-/

namespace MO293159Proof

open Real Matrix PowerSeries
open scoped BigOperators

lemma angle_pos {m : ℕ} (hm : 0 < m) (i : Fin m) : 0 < OMA.S_mo_293159.angle m i := by
  unfold OMA.S_mo_293159.angle
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  positivity

lemma angle_lt_pi_div_two {m : ℕ} (hm : 0 < m) (i : Fin m) :
    OMA.S_mo_293159.angle m i < π / 2 := by
  unfold OMA.S_mo_293159.angle
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hi : (i.val : ℝ) + 1 / 4 < m := by
    have : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

lemma cos_angle_pos {m : ℕ} (hm : 0 < m) (i : Fin m) :
    0 < Real.cos (OMA.S_mo_293159.angle m i) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [angle_pos hm i, Real.pi_pos]
  · exact angle_lt_pi_div_two hm i

lemma sin_angle_pos {m : ℕ} (hm : 0 < m) (i : Fin m) :
    0 < Real.sin (OMA.S_mo_293159.angle m i) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact angle_pos hm i
  · linarith [angle_lt_pi_div_two hm i, Real.pi_pos]

lemma tan_angle_pos {m : ℕ} (hm : 0 < m) (i : Fin m) :
    0 < Real.tan (OMA.S_mo_293159.angle m i) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_angle_pos hm i) (cos_angle_pos hm i)

lemma strictMono_angle {m : ℕ} (hm : 0 < m) : StrictMono (OMA.S_mo_293159.angle m) := by
  intro i j hij
  unfold OMA.S_mo_293159.angle
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  gcongr

lemma strictMono_tan_angle {m : ℕ} (hm : 0 < m) :
    StrictMono (fun i => Real.tan (OMA.S_mo_293159.angle m i)) := by
  intro i j hij
  apply Real.strictMonoOn_tan
  · constructor <;> linarith [angle_pos hm i, angle_lt_pi_div_two hm i, Real.pi_pos]
  · constructor <;> linarith [angle_pos hm j, angle_lt_pi_div_two hm j, Real.pi_pos]
  · exact strictMono_angle hm hij

lemma sin_add_eq_cos_mul_tan {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    Real.sin (OMA.S_mo_293159.angle m i + OMA.S_mo_293159.angle m j) =
      Real.cos (OMA.S_mo_293159.angle m i) * Real.cos (OMA.S_mo_293159.angle m j) *
        (Real.tan (OMA.S_mo_293159.angle m i) + Real.tan (OMA.S_mo_293159.angle m j)) := by
  have hi := (cos_angle_pos hm i).ne'
  have hj := (cos_angle_pos hm j).ne'
  rw [Real.sin_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp

noncomputable def cauchy {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 / (x i + x j)

lemma cauchy_quadForm_pos : ∀ {n : ℕ} (x : Fin n → ℝ),
    (∀ i, 0 < x i) → Function.Injective x →
    ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((cauchy x).mulVec v)
  | 0, _, _, _, v, hv => False.elim (hv (Subsingleton.elim v 0))
  | n + 1, x, hx_pos, hx_inj, v, hv => by
    let x' : Fin n → ℝ := fun i => x i.succ
    let w : Fin n → ℝ := fun i => v i.succ
    let u : Fin n → ℝ := fun i => w i * ((x' i - x 0) / (x' i + x 0))
    have hx'_pos : ∀ i, 0 < x' i := fun i => hx_pos i.succ
    have hx'_inj : Function.Injective x' := fun i j h => Fin.succ_injective _ (hx_inj h)
    have hsum : dotProduct v ((cauchy x).mulVec v) =
        (1 / (2 * x 0)) * (v 0 + ∑ i : Fin n, (2 * x 0 / (x' i + x 0)) * w i) ^ 2 +
          dotProduct u ((cauchy x').mulVec u) := by
      simp only [dotProduct, Matrix.mulVec, cauchy, Matrix.of_apply]
      simp_rw [Fin.sum_univ_succ]
      have hx0 : x 0 ≠ 0 := (hx_pos 0).ne'
      have h0i : ∀ i : Fin n, x' i + x 0 ≠ 0 := fun i => (add_pos (hx'_pos i) (hx_pos 0)).ne'
      have hij : ∀ i j : Fin n, x' i + x' j ≠ 0 := fun i j => (add_pos (hx'_pos i) (hx'_pos j)).ne'
      have hsq : ∀ (a : ℝ) (f : Fin n → ℝ), (a + ∑ i, f i) ^ 2 =
          a ^ 2 + 2 * a * ∑ i, f i + ∑ i, ∑ j, f i * f j := by
        intro a f
        rw [add_sq, sq (∑ i, f i), Finset.sum_mul_sum]
      rw [hsq]
      simp_rw [Finset.mul_sum]
      have hLHS : v 0 * (1 / (x 0 + x 0) * v 0 + ∑ j : Fin n, 1 / (x 0 + x' j) * w j) +
          ∑ i : Fin n, w i * (1 / (x' i + x 0) * v 0 + ∑ j : Fin n, 1 / (x' i + x' j) * w j) =
          v 0 ^ 2 / (2 * x 0) +
          2 * v 0 * ∑ i : Fin n, w i / (x' i + x 0) +
          ∑ i : Fin n, ∑ j : Fin n, w i * w j / (x' i + x' j) := by
        have h1 : v 0 * (1 / (x 0 + x 0) * v 0 + ∑ j : Fin n, 1 / (x 0 + x' j) * w j) =
            v 0 ^ 2 / (2 * x 0) + v 0 * ∑ j : Fin n, w j / (x' j + x 0) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · field_simp; ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [add_comm (x 0) (x' j)]
            ring
        have h2 : ∑ i : Fin n, w i * (1 / (x' i + x 0) * v 0 + ∑ j : Fin n, 1 / (x' i + x' j) * w j) =
            v 0 * ∑ i : Fin n, w i / (x' i + x 0) +
            ∑ i : Fin n, ∑ j : Fin n, w i * w j / (x' i + x' j) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            ring
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
        rw [h1, h2]
        ring
      rw [hLHS]
      have hRHS1 : 1 / (2 * x 0) *
          (v 0 ^ 2 + ∑ i : Fin n, 2 * v 0 * (2 * x 0 / (x' i + x 0) * w i) +
            ∑ i : Fin n, ∑ j : Fin n, (2 * x 0 / (x' i + x 0) * w i) * (2 * x 0 / (x' j + x 0) * w j)) =
          v 0 ^ 2 / (2 * x 0) + 2 * v 0 * ∑ i : Fin n, w i / (x' i + x 0) +
          ∑ i : Fin n, ∑ j : Fin n, 2 * x 0 * w i * w j / ((x' i + x 0) * (x' j + x 0)) := by
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · congr 1
          · ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have := h0i i
            field_simp
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := h0i i
          have := h0i j
          field_simp
      have hRHS2 : ∑ i : Fin n, ∑ j : Fin n, u i * (1 / (x' i + x' j) * u j) =
          ∑ i : Fin n, ∑ j : Fin n,
            (x' i - x 0) * (x' j - x 0) * w i * w j / ((x' i + x 0) * (x' j + x 0) * (x' i + x' j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [u, div_eq_mul_inv, mul_inv]
        ring
      rw [hRHS1, hRHS2]
      have hassoc : (v 0 ^ 2 / (2 * x 0) + 2 * v 0 * ∑ i : Fin n, w i / (x' i + x 0) +
          ∑ i : Fin n, ∑ j : Fin n, 2 * x 0 * w i * w j / ((x' i + x 0) * (x' j + x 0))) +
          ∑ i : Fin n, ∑ j : Fin n,
            (x' i - x 0) * (x' j - x 0) * w i * w j / ((x' i + x 0) * (x' j + x 0) * (x' i + x' j)) =
          v 0 ^ 2 / (2 * x 0) + 2 * v 0 * ∑ i : Fin n, w i / (x' i + x 0) +
          ((∑ i : Fin n, ∑ j : Fin n, 2 * x 0 * w i * w j / ((x' i + x 0) * (x' j + x 0))) +
          ∑ i : Fin n, ∑ j : Fin n,
            (x' i - x 0) * (x' j - x 0) * w i * w j / ((x' i + x 0) * (x' j + x 0) * (x' i + x' j))) := by
        ring
      rw [hassoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi := h0i i
      have hj := h0i j
      have hij' := hij i j
      field_simp
      ring
    rw [hsum]
    have hfirst_nonneg : 0 ≤ (1 / (2 * x 0)) * (v 0 + ∑ i : Fin n, (2 * x 0 / (x' i + x 0)) * w i) ^ 2 := by
      have hx0 := hx_pos 0
      positivity
    by_cases hw : w = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congr_fun hw j
      have hu0 : u = 0 := by
        ext i
        simp [u, congr_fun hw i]
      have hfirst_pos : 0 < (1 / (2 * x 0)) * (v 0 + ∑ i : Fin n, (2 * x 0 / (x' i + x 0)) * w i) ^ 2 := by
        have hsum0 : ∑ i : Fin n, (2 * x 0 / (x' i + x 0)) * w i = 0 := by
          simp [congr_fun hw]
        rw [hsum0, add_zero]
        have hx0 := hx_pos 0
        positivity
      have hsecond0 : dotProduct u ((cauchy x').mulVec u) = 0 := by
        simp [hu0]
      linarith
    · have hu_ne : u ≠ 0 := by
        intro hu0
        apply hw
        ext i
        have hui := congr_fun hu0 i
        dsimp [u] at hui
        have hdiff : x' i - x 0 ≠ 0 := by
          intro h
          have : i.succ = 0 := hx_inj (sub_eq_zero.mp h)
          exact Fin.succ_ne_zero i this
        have hsum_ne : x' i + x 0 ≠ 0 := (add_pos (hx'_pos i) (hx_pos 0)).ne'
        have hfac : (x' i - x 0) / (x' i + x 0) ≠ 0 := div_ne_zero hdiff hsum_ne
        exact (mul_eq_zero.mp hui).resolve_right hfac
      have hsecond_pos : 0 < dotProduct u ((cauchy x').mulVec u) :=
        cauchy_quadForm_pos x' hx'_pos hx'_inj u hu_ne
      linarith

lemma det_cauchy : ∀ {n : ℕ} (x : Fin n → ℝ), (∀ i, 0 < x i) →
    (cauchy x).det = (∏ i : Fin n, 1 / (2 * x i)) *
      ∏ i : Fin n, ∏ j : Fin n, if i < j then ((x j - x i) / (x i + x j)) ^ 2 else 1
  | 0, _, _ => by simp [cauchy]
  | n + 1, x, hx_pos => by
    let x' : Fin n → ℝ := fun i => x i.succ
    let c : Fin n → ℝ := fun i => -(2 * x 0) / (x' i + x 0)
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j => Fin.cases (if j = 0 then 1 else 0)
        (fun i' => if j = i'.succ then 1 else if j = 0 then c i' else 0) i
    have hL_tri : L.IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      dsimp [L]
      induction i using Fin.cases with
      | zero =>
        have hj0 : j ≠ 0 := (ne_of_lt hij).symm
        simp [hj0]
      | succ i' =>
        have h1 : j ≠ i'.succ := (ne_of_lt hij).symm
        have h2 : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) hij).ne'
        simp [h1, h2]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular L hL_tri]
      refine Finset.prod_eq_one fun i _ => ?_
      dsimp [L]
      induction i using Fin.cases <;> simp
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := L * cauchy x
    have hM_det : M.det = (cauchy x).det := by
      rw [Matrix.det_mul, hL_det, one_mul]
    have hx'_pos : ∀ i, 0 < x' i := fun i => hx_pos i.succ
    have hx0 : x 0 ≠ 0 := (hx_pos 0).ne'
    have h0i : ∀ i : Fin n, x' i + x 0 ≠ 0 := fun i => (add_pos (hx'_pos i) (hx_pos 0)).ne'
    have hM00 : M 0 0 = 1 / (2 * x 0) := by
      simp only [M, Matrix.mul_apply, L, Matrix.of_apply, Fin.cases_zero]
      rw [Finset.sum_eq_single 0]
      · simp [cauchy]; ring
      · intro k _ hk; simp [hk]
      · simp
    have hMi0 : ∀ i : Fin n, M i.succ 0 = 0 := by
      intro i
      simp only [M, Matrix.mul_apply, L, Matrix.of_apply, Fin.cases_succ]
      rw [Fin.sum_univ_succ]
      have hsum0 : ∑ k : Fin n, (if (k.succ : Fin (n + 1)) = i.succ then (1 : ℝ) else 0) *
          cauchy x k.succ 0 = cauchy x i.succ 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk
          simp [Fin.succ_inj.ne.mpr hk]
        · simp
      have h0 : (if (0 : Fin (n + 1)) = i.succ then (1 : ℝ) else if (0 : Fin (n + 1)) = 0 then c i else 0) = c i := by
        simp [(Fin.succ_ne_zero i).symm]
      simp_rw [Fin.succ_ne_zero, if_false] at *
      rw [h0]
      have hsum0' : ∑ k : Fin n, (if k.succ = i.succ then (1 : ℝ) else 0) * cauchy x k.succ 0 =
          cauchy x i.succ 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      rw [hsum0']
      simp only [c, cauchy, Matrix.of_apply, x']
      have := h0i i
      field_simp
      ring
    have hMij : ∀ i j : Fin n, M i.succ j.succ =
        ((x' i - x 0) / (x' i + x 0)) * (1 / (x' i + x' j)) * ((x' j - x 0) / (x' j + x 0)) := by
      intro i j
      simp only [M, Matrix.mul_apply, L, Matrix.of_apply, Fin.cases_succ]
      rw [Fin.sum_univ_succ]
      have h0 : (if (0 : Fin (n + 1)) = i.succ then (1 : ℝ) else if (0 : Fin (n + 1)) = 0 then c i else 0) = c i := by
        simp [(Fin.succ_ne_zero i).symm]
      rw [h0]
      have hsum : ∑ k : Fin n, (if k.succ = i.succ then (1 : ℝ) else if k.succ = (0 : Fin (n + 1)) then c i else 0) *
          cauchy x k.succ j.succ = cauchy x i.succ j.succ := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk
          simp [Fin.succ_inj.ne.mpr hk, Fin.succ_ne_zero]
        · simp
      rw [hsum]
      simp only [c, cauchy, Matrix.of_apply]
      dsimp [x'] at *
      have hi : x i.succ + x 0 ≠ 0 := h0i i
      have hj : x 0 + x j.succ ≠ 0 := (add_pos (hx_pos 0) (hx'_pos j)).ne'
      have hj' : x j.succ + x 0 ≠ 0 := h0i j
      have hij : x i.succ + x j.succ ≠ 0 := (add_pos (hx'_pos i) (hx'_pos j)).ne'
      dsimp [x'] at hi hj'
      field_simp
      ring
    have hdet_succ : M.det = (1 / (2 * x 0)) * (M.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero M, Fin.sum_univ_succ]
      have h0 : (-1 : ℝ) ^ (0 : Fin (n + 1)).val * M 0 0 * (M.submatrix (Fin.succAbove 0) Fin.succ).det =
          (1 / (2 * x 0)) * (M.submatrix Fin.succ Fin.succ).det := by
        simp [hM00, Fin.succAbove_zero]
      have hrest : ∑ i : Fin n, (-1 : ℝ) ^ (i.succ : Fin (n + 1)).val * M i.succ 0 *
          (M.submatrix i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hMi0 i]
      rw [h0, hrest, add_zero]
    let D' : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => (x' i - x 0) / (x' i + x 0))
    have hsub : M.submatrix Fin.succ Fin.succ = D' * cauchy x' * D' := by
      ext i j
      simp only [Matrix.submatrix_apply, hMij i j, D', cauchy, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.of_apply]
    have hsub_det : (M.submatrix Fin.succ Fin.succ).det =
        (∏ i : Fin n, ((x' i - x 0) / (x' i + x 0)) ^ 2) * (cauchy x').det := by
      rw [hsub, Matrix.det_mul, Matrix.det_mul]
      dsimp [D']
      rw [Matrix.det_diagonal, mul_right_comm, ← Finset.prod_mul_distrib]
      have hsq : ∏ i : Fin n, ((x' i - x 0) / (x' i + x 0)) ^ 2 =
          ∏ i : Fin n, (x' i - x 0) / (x' i + x 0) * ((x' i - x 0) / (x' i + x 0)) := by
        refine Finset.prod_congr rfl fun i _ => sq _
      rw [hsq]
    rw [← hM_det, hdet_succ, hsub_det, det_cauchy x' hx'_pos]
    have hprod1 : (∏ i : Fin (n + 1), 1 / (2 * x i)) =
        (1 / (2 * x 0)) * ∏ i : Fin n, 1 / (2 * x' i) := Fin.prod_univ_succ _
    have hprod2 : (∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
          if i < j then ((x j - x i) / (x i + x j)) ^ 2 else 1) =
        (∏ i : Fin n, ((x' i - x 0) / (x' i + x 0)) ^ 2) *
          ∏ i : Fin n, ∏ j : Fin n, if i < j then ((x' j - x' i) / (x' i + x' j)) ^ 2 else 1 := by
      rw [Fin.prod_univ_succ]
      congr 1
      · rw [Fin.prod_univ_succ]
        simp [x', add_comm (x 0)]
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.prod_univ_succ]
        have hnot : ¬ (i.succ < (0 : Fin (n + 1))) := not_lt_of_ge (Fin.zero_le _)
        simp [hnot, Fin.succ_lt_succ_iff, x']
    rw [hprod1, hprod2]
    ring

lemma det_G_submatrix_eq_weight {m : ℕ} (hm : 0 < m) (s : Finset (Fin m)) :
    ((OMA.S_mo_293159.G m).submatrix (Subtype.val : s → Fin m) Subtype.val).det =
      OMA.S_mo_293159.weight s := by
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  have hreindex : ((OMA.S_mo_293159.G m).submatrix (Subtype.val : s → Fin m) Subtype.val).det =
      ((OMA.S_mo_293159.G m).submatrix (fun i => (e i).val) (fun j => (e j).val)).det := by
    rw [← Matrix.det_reindex_self e.toEquiv.symm]
    congr 1
  rw [hreindex]
  let θ : Fin s.card → ℝ := fun i => OMA.S_mo_293159.angle m (e i).val
  let x : Fin s.card → ℝ := fun i => Real.tan (θ i)
  let D : Matrix (Fin s.card) (Fin s.card) ℝ := Matrix.diagonal (fun i => 1 / Real.cos (θ i))
  have hfac : (OMA.S_mo_293159.G m).submatrix (fun i => (e i).val) (fun j => (e j).val) =
      D * cauchy x * D := by
    ext i j
    simp only [Matrix.submatrix_apply, OMA.S_mo_293159.G, Matrix.of_apply, D, cauchy,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [sin_add_eq_cos_mul_tan hm (e i).val (e j).val]
    have hcos_i := (cos_angle_pos hm (e i).val).ne'
    have hcos_j := (cos_angle_pos hm (e j).val).ne'
    have htan_pos := (add_pos (tan_angle_pos hm (e i).val) (tan_angle_pos hm (e j).val)).ne'
    simp only [θ, x]
    field_simp
  rw [hfac, Matrix.det_mul, Matrix.det_mul]
  dsimp [D]
  rw [Matrix.det_diagonal]
  have hx_pos : ∀ i, 0 < x i := fun i => tan_angle_pos hm (e i).val
  rw [det_cauchy x hx_pos]
  have h1 : (∏ i : Fin s.card, 1 / Real.cos (θ i)) *
      ((∏ i : Fin s.card, 1 / (2 * x i)) *
        ∏ i : Fin s.card, ∏ j : Fin s.card, if i < j then ((x j - x i) / (x i + x j)) ^ 2 else 1) *
      (∏ i : Fin s.card, 1 / Real.cos (θ i)) =
      (∏ i : Fin s.card, 1 / Real.sin (2 * θ i)) *
        ∏ i : Fin s.card, ∏ j : Fin s.card,
          if i < j then (Real.sin (θ j - θ i) / Real.sin (θ i + θ j)) ^ 2 else 1 := by
    have hdiag : (∏ i : Fin s.card, 1 / Real.cos (θ i)) * (∏ i : Fin s.card, 1 / (2 * x i)) *
        (∏ i : Fin s.card, 1 / Real.cos (θ i)) =
        ∏ i : Fin s.card, 1 / Real.sin (2 * θ i) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcos := (cos_angle_pos hm (e i).val).ne'
      have hsin := (sin_angle_pos hm (e i).val).ne'
      simp only [x, θ]
      rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos]
      field_simp
    have hoff : (∏ i : Fin s.card, ∏ j : Fin s.card,
          if i < j then ((x j - x i) / (x i + x j)) ^ 2 else 1) =
        ∏ i : Fin s.card, ∏ j : Fin s.card,
          if i < j then (Real.sin (θ j - θ i) / Real.sin (θ i + θ j)) ^ 2 else 1 := by
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      split_ifs
      · congr 1
        have hci := (cos_angle_pos hm (e i).val).ne'
        have hcj := (cos_angle_pos hm (e j).val).ne'
        simp only [x, θ]
        rw [Real.sin_sub, Real.sin_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
        field_simp
      · rfl
    calc (∏ i : Fin s.card, 1 / Real.cos (θ i)) *
          ((∏ i : Fin s.card, 1 / (2 * x i)) *
            ∏ i : Fin s.card, ∏ j : Fin s.card, if i < j then ((x j - x i) / (x i + x j)) ^ 2 else 1) *
          (∏ i : Fin s.card, 1 / Real.cos (θ i))
        = ((∏ i : Fin s.card, 1 / Real.cos (θ i)) * (∏ i : Fin s.card, 1 / (2 * x i)) *
            (∏ i : Fin s.card, 1 / Real.cos (θ i))) *
            ∏ i : Fin s.card, ∏ j : Fin s.card, if i < j then ((x j - x i) / (x i + x j)) ^ 2 else 1 := by ring
      _ = _ := by rw [hdiag, hoff]
  rw [h1]
  unfold OMA.S_mo_293159.weight
  congr 1
  · exact Fintype.prod_equiv e.toEquiv _ _ fun i => rfl
  · refine Fintype.prod_equiv e.toEquiv _ _ fun i => ?_
    refine Fintype.prod_equiv e.toEquiv _ _ fun j => ?_
    simp [θ, e.lt_iff_lt]

lemma det_G_eq_weight_univ {m : ℕ} (hm : 0 < m) :
    (OMA.S_mo_293159.G m).det = OMA.S_mo_293159.weight (Finset.univ : Finset (Fin m)) := by
  rw [← det_G_submatrix_eq_weight hm Finset.univ]
  symm
  let e : (Finset.univ : Finset (Fin m)) ≃ Fin m :=
    ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
  rw [← Matrix.det_reindex_self e]
  congr 1

lemma det_one_add_eq_sum_submatrix {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (B : Matrix n n R) :
    (1 + B).det = ∑ s : Finset n, (B.submatrix (Subtype.val : s → n) Subtype.val).det := by
  rw [Matrix.det_apply]
  have hprod : ∀ σ : Equiv.Perm n,
      (∏ i : n, (1 + B) (σ i) i) =
        ∑ s : Finset n, (∏ i ∈ s, B (σ i) i) * ∏ i ∈ sᶜ, (1 : Matrix n n R) (σ i) i := by
    intro σ
    have hadd : ∀ i : n, (1 + B) (σ i) i = B (σ i) i + (1 : Matrix n n R) (σ i) i :=
      fun i => add_comm ((1 : Matrix n n R) (σ i) i) (B (σ i) i)
    simp_rw [hadd]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.compl_eq_univ_sdiff]
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hzero : ∀ σ : Equiv.Perm n, ¬ (∀ i, i ∉ s → σ i = i) →
      (Equiv.Perm.sign σ) • ((∏ i ∈ s, B (σ i) i) * ∏ i ∈ sᶜ, (1 : Matrix n n R) (σ i) i) = 0 := by
    intro σ hσ
    push Not at hσ
    rcases hσ with ⟨i, his, hne⟩
    have hprod0 : ∏ j ∈ sᶜ, (1 : Matrix n n R) (σ j) j = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_compl.mpr his) ?_
      simp [hne]
    simp [hprod0]
  have hone : ∀ σ : Equiv.Perm n, (∀ i, i ∉ s → σ i = i) →
      ∏ i ∈ sᶜ, (1 : Matrix n n R) (σ i) i = 1 := by
    intro σ hσ
    refine Finset.prod_eq_one fun i hi => ?_
    simp [Matrix.one_apply, hσ i (Finset.mem_compl.mp hi)]
  rw [← Finset.sum_filter_of_ne (fun σ _ h => by
    by_contra h'
    exact h (hzero σ h'))]
  rw [Matrix.det_apply]
  symm
  refine Finset.sum_nbij (fun τ : Equiv.Perm s => Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_
  · intro τ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i his
    exact Equiv.Perm.ofSubtype_apply_of_not_mem τ his
  · intro τ₁ _ τ₂ _ h
    exact Equiv.Perm.ofSubtype_injective h
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hmem : ∀ i ∈ s, σ i ∈ s := by
      intro i hi
      by_contra hni
      have hfix := hσ (σ i) hni
      exact False.elim (hni (by rw [σ.injective hfix]; exact hi))
    have hmem_symm : ∀ i ∈ s, σ.symm i ∈ s := by
      intro i hi
      by_contra hni
      have hfix := hσ (σ.symm i) hni
      rw [Equiv.apply_symm_apply] at hfix
      rw [← hfix] at hni
      exact hni hi
    let τ : Equiv.Perm s :=
      { toFun := fun i => ⟨σ i.val, hmem i.val i.prop⟩
        invFun := fun i => ⟨σ.symm i.val, hmem_symm i.val i.prop⟩
        left_inv := fun i => Subtype.ext (σ.symm_apply_apply i.val)
        right_inv := fun i => Subtype.ext (σ.apply_symm_apply i.val) }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext i
    by_cases hi : i ∈ s
    · exact Equiv.Perm.ofSubtype_apply_coe τ ⟨i, hi⟩
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, hσ i hi]
  · intro τ _
    have hσ : ∀ i, i ∉ s → (Equiv.Perm.ofSubtype τ) i = i :=
      fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem τ hi
    rw [hone _ hσ, mul_one, Equiv.Perm.sign_ofSubtype]
    congr 1
    symm
    rw [← Finset.prod_attach (s := s)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Matrix.submatrix_apply, Equiv.Perm.ofSubtype_apply_coe]

lemma Q_eq_det {m : ℕ} (hm : 0 < m) :
    OMA.S_mo_293159.Q m =
      ((1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) -
        (PowerSeries.X : PowerSeries ℝ) •
          (OMA.S_mo_293159.G m).map (PowerSeries.C : ℝ →+* PowerSeries ℝ)).det := by
  have hsub : (1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) -
      (PowerSeries.X : PowerSeries ℝ) •
        (OMA.S_mo_293159.G m).map (PowerSeries.C : ℝ →+* PowerSeries ℝ) =
      1 + (-(PowerSeries.X : PowerSeries ℝ)) •
        (OMA.S_mo_293159.G m).map (PowerSeries.C : ℝ →+* PowerSeries ℝ) := by
    rw [sub_eq_add_neg, neg_smul]
  have hterm : ∀ s : Finset (Fin m),
      (((-(PowerSeries.X : PowerSeries ℝ)) •
          (OMA.S_mo_293159.G m).map (PowerSeries.C : ℝ →+* PowerSeries ℝ)).submatrix
          (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det =
        (-1 : PowerSeries ℝ) ^ s.card * PowerSeries.C (OMA.S_mo_293159.weight s) *
          PowerSeries.X ^ s.card := by
    intro s
    have hsm : ((-(PowerSeries.X : PowerSeries ℝ)) •
          (OMA.S_mo_293159.G m).map (PowerSeries.C : ℝ →+* PowerSeries ℝ)).submatrix
        (Subtype.val : s → Fin m) (Subtype.val : s → Fin m) =
        (-(PowerSeries.X : PowerSeries ℝ)) • (((OMA.S_mo_293159.G m).submatrix
          (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).map (PowerSeries.C : ℝ →+* PowerSeries ℝ)) := by
      ext i j
      simp
    rw [hsm, Matrix.det_smul, Fintype.card_coe]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_G_submatrix_eq_weight hm s]
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have hdet_sum : ((1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) +
      (-(PowerSeries.X : PowerSeries ℝ)) •
        (OMA.S_mo_293159.G m).map (PowerSeries.C : ℝ →+* PowerSeries ℝ)).det =
      ∑ s : Finset (Fin m), (-1 : PowerSeries ℝ) ^ s.card *
        PowerSeries.C (OMA.S_mo_293159.weight s) * PowerSeries.X ^ s.card := by
    rw [det_one_add_eq_sum_submatrix]
    refine Finset.sum_congr rfl fun s _ => hterm s
  rw [hsub, hdet_sum]
  ext j
  rw [OMA.S_mo_293159.Q, PowerSeries.coeff_mk, map_sum]
  have hcoeff : ∀ s : Finset (Fin m),
      PowerSeries.coeff j ((-1 : PowerSeries ℝ) ^ s.card *
        PowerSeries.C (OMA.S_mo_293159.weight s) * PowerSeries.X ^ s.card) =
        if s.card = j then (-1 : ℝ) ^ j * OMA.S_mo_293159.weight s else 0 := by
    intro s
    have h1 : (-1 : PowerSeries ℝ) ^ s.card * PowerSeries.C (OMA.S_mo_293159.weight s) =
        PowerSeries.C ((-1 : ℝ) ^ s.card * OMA.S_mo_293159.weight s) := by
      simp
    rw [h1, PowerSeries.coeff_C_mul_X_pow]
    by_cases hsj : s.card = j
    · simp [hsj]
    · simp [hsj, Ne.symm hsj]
  simp_rw [hcoeff]
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun s _ => rfl
  ext s
  simp [Finset.mem_powersetCard]

lemma log_deriv_prod {R ι : Type*} [Field R] (s : Finset ι) (f : ι → PowerSeries R)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0) :
    PowerSeries.derivative R (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹ =
      ∑ i ∈ s, PowerSeries.derivative R (f i) * (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : PowerSeries.constantCoeff (f a) ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : PowerSeries.constantCoeff (∏ i ∈ s, f i) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_insert has, Finset.sum_insert has]
    rw [Derivation.leibniz]
    have hinv : (f a * ∏ i ∈ s, f i)⁻¹ = (∏ i ∈ s, f i)⁻¹ * (f a)⁻¹ := by
      have hmul : (f a * ∏ i ∈ s, f i) * ((∏ i ∈ s, f i)⁻¹ * (f a)⁻¹) = 1 := by
        calc (f a * ∏ i ∈ s, f i) * ((∏ i ∈ s, f i)⁻¹ * (f a)⁻¹)
            = f a * ((∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹) * (f a)⁻¹ := by ring
          _ = f a * 1 * (f a)⁻¹ := by rw [PowerSeries.mul_inv_cancel _ hprod_ne]
          _ = f a * (f a)⁻¹ := by ring
          _ = 1 := PowerSeries.mul_inv_cancel _ ha
      have hL : (f a * ∏ i ∈ s, f i)⁻¹ * ((f a * ∏ i ∈ s, f i) * ((∏ i ∈ s, f i)⁻¹ * (f a)⁻¹)) =
          (f a * ∏ i ∈ s, f i)⁻¹ * 1 := congrArg ((f a * ∏ i ∈ s, f i)⁻¹ * ·) hmul
      rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [map_mul]; exact mul_ne_zero ha hprod_ne),
        one_mul, mul_one] at hL
      exact hL.symm
    rw [hinv, smul_eq_mul, smul_eq_mul]
    calc (f a * PowerSeries.derivative R (∏ i ∈ s, f i) +
            (∏ i ∈ s, f i) * PowerSeries.derivative R (f a)) * ((∏ i ∈ s, f i)⁻¹ * (f a)⁻¹)
        = (f a * (f a)⁻¹) * (PowerSeries.derivative R (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹) +
            ((∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹) * (PowerSeries.derivative R (f a) * (f a)⁻¹) := by ring
      _ = PowerSeries.derivative R (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹ +
            PowerSeries.derivative R (f a) * (f a)⁻¹ := by
          rw [PowerSeries.mul_inv_cancel _ ha, PowerSeries.mul_inv_cancel _ hprod_ne, one_mul, one_mul]
      _ = PowerSeries.derivative R (f a) * (f a)⁻¹ +
            PowerSeries.derivative R (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹ := add_comm _ _
      _ = PowerSeries.derivative R (f a) * (f a)⁻¹ + ∑ i ∈ s, PowerSeries.derivative R (f i) * (f i)⁻¹ := by
          rw [ih hs]

lemma coeff_log_deriv_linear (r : ℝ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.derivative ℝ (1 - PowerSeries.C r * PowerSeries.X) *
      (1 - PowerSeries.C r * PowerSeries.X)⁻¹) = -r ^ (k + 1) := by
  let f : PowerSeries ℝ := 1 - PowerSeries.C r * PowerSeries.X
  let g : PowerSeries ℝ := PowerSeries.mk fun n => r ^ n
  have hf_cc : PowerSeries.constantCoeff f ≠ 0 := by
    simp [f]
  have hfg : f * g = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub]
    simp only [g, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ n =>
      have hmul : PowerSeries.C r * PowerSeries.X * PowerSeries.mk (fun k => r ^ k) =
          PowerSeries.C r * (PowerSeries.X * PowerSeries.mk (fun k => r ^ k)) := by ring
      rw [hmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      simp [pow_succ']
  have hginv : f⁻¹ = g := by
    have h := congrArg (f⁻¹ * ·) hfg
    rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hf_cc, one_mul, mul_one] at h
    exact h.symm
  have hderiv : PowerSeries.derivative ℝ f = -PowerSeries.C r := by
    simp [f, Derivation.leibniz]
  rw [show (1 - PowerSeries.C r * PowerSeries.X) = f from rfl, hginv, hderiv]
  simp [g, pow_succ']

end MO293159Proof

open scoped Matrix.Norms.L2Operator in
open MO293159Proof in
theorem OMA.solution : type_of% @OMA.S_mo_293159.main := by
  intro m hm
  have hG_herm : (OMA.S_mo_293159.G m).IsHermitian := by
    ext i j
    simp [OMA.S_mo_293159.G, add_comm]
  have hG_pos : (OMA.S_mo_293159.G m).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hG_herm fun v hv => ?_
    let x : Fin m → ℝ := fun i => Real.tan (OMA.S_mo_293159.angle m i)
    let D : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.diagonal (fun i => 1 / Real.cos (OMA.S_mo_293159.angle m i))
    have hG_fac : OMA.S_mo_293159.G m = D * cauchy x * D := by
      ext i j
      simp only [OMA.S_mo_293159.G, Matrix.of_apply, D, cauchy, Matrix.mul_diagonal,
        Matrix.diagonal_mul]
      rw [sin_add_eq_cos_mul_tan hm i j]
      have hci := (cos_angle_pos hm i).ne'
      have hcj := (cos_angle_pos hm j).ne'
      have htan := (add_pos (tan_angle_pos hm i) (tan_angle_pos hm j)).ne'
      dsimp [x]
      field_simp
    have hx_pos : ∀ i, 0 < x i := fun i => tan_angle_pos hm i
    have hx_inj : Function.Injective x := (strictMono_tan_angle hm).injective
    have hDv : D.mulVec v ≠ 0 := by
      intro h0
      apply hv
      ext i
      have hi := congr_fun h0 i
      simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
      have hne : 1 / Real.cos (OMA.S_mo_293159.angle m i) ≠ 0 :=
        div_ne_zero one_ne_zero (cos_angle_pos hm i).ne'
      exact (mul_eq_zero.mp hi).resolve_left hne
    have hquad : star v ⬝ᵥ (OMA.S_mo_293159.G m).mulVec v =
        dotProduct (D.mulVec v) ((cauchy x).mulVec (D.mulVec v)) := by
      rw [hG_fac, star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hD_sym : D.transpose = D := Matrix.diagonal_transpose _
      have hvt : Matrix.vecMul v D = D.mulVec v := by
        have h := Matrix.vecMul_transpose D v
        rwa [hD_sym] at h
      rw [Matrix.dotProduct_mulVec, hvt]
    rw [hquad]
    exact cauchy_quadForm_pos x hx_pos hx_inj (D.mulVec v) hDv
  let hH := hG_pos.isHermitian
  let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  let lam : Fin m → ℝ := hH.eigenvalues
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : OMA.S_mo_293159.G m = U * Matrix.diagonal lam * star U := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hpow : ∀ r : ℕ, (OMA.S_mo_293159.G m) ^ r = U * Matrix.diagonal (fun i => lam i ^ r) * star U := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hU_mul]
    | succ r ih =>
      rw [pow_succ, ih, hspec]
      calc (U * Matrix.diagonal (fun i => lam i ^ r) * star U) * (U * Matrix.diagonal lam * star U)
          = U * Matrix.diagonal (fun i => lam i ^ r) * (star U * U) * Matrix.diagonal lam * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => lam i ^ r) * Matrix.diagonal lam) * star U := by
            rw [hU_mul', Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lam i ^ (r + 1)) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]
  refine ⟨hG_pos, ?_, ?_, ?_⟩
  · simp [pow_zero, Matrix.trace_one]
  · intro k
    have htr : ((OMA.S_mo_293159.G m) ^ (k + 1)).trace = ∑ i : Fin m, lam i ^ (k + 1) := by
      rw [hpow (k + 1), Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul,
        Matrix.trace_diagonal]
    rw [htr]
    have hQ_prod : OMA.S_mo_293159.Q m =
        ∏ i : Fin m, (1 - PowerSeries.C (lam i) * PowerSeries.X) := by
      rw [Q_eq_det hm]
      let UC := U.map (PowerSeries.C : ℝ →+* PowerSeries ℝ)
      let UstarC := (star U).map (PowerSeries.C : ℝ →+* PowerSeries ℝ)
      have hU_C : UC * UstarC = 1 := by
        have := congrArg (Matrix.map · (PowerSeries.C : ℝ →+* PowerSeries ℝ)) hU_mul
        simpa [UC, UstarC, ← RingHom.mapMatrix_apply] using this
      have hspecC : (OMA.S_mo_293159.G m).map (PowerSeries.C : ℝ →+* PowerSeries ℝ) =
          UC * (Matrix.diagonal lam).map (PowerSeries.C : ℝ →+* PowerSeries ℝ) * UstarC := by
        have := congrArg (Matrix.map · (PowerSeries.C : ℝ →+* PowerSeries ℝ)) hspec
        simpa [UC, UstarC, ← RingHom.mapMatrix_apply] using this
      have hfacC : (1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) -
          (PowerSeries.X : PowerSeries ℝ) •
            (OMA.S_mo_293159.G m).map (PowerSeries.C : ℝ →+* PowerSeries ℝ) =
          UC * Matrix.diagonal (fun i => 1 - PowerSeries.C (lam i) * PowerSeries.X) * UstarC := by
        rw [hspecC]
        have h1 : (1 : Matrix (Fin m) (Fin m) (PowerSeries ℝ)) = UC * 1 * UstarC := by
          rw [Matrix.mul_one, hU_C]
        rw [h1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub]
        congr 2
        ext i j
        by_cases hij : i = j <;> simp [hij, mul_comm]
      rw [hfacC, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_C,
        Matrix.det_one, one_mul, Matrix.det_diagonal]
    rw [hQ_prod, log_deriv_prod Finset.univ (fun i => 1 - PowerSeries.C (lam i) * PowerSeries.X)
      (fun i _ => by simp)]
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_log_deriv_linear, neg_neg]
  · have hcfc : CFC.log (OMA.S_mo_293159.G m) =
        U * Matrix.diagonal (Real.log ∘ lam) * star U := by
      change cfc Real.log (OMA.S_mo_293159.G m) = _
      rw [hH.cfc_eq]
      simp [Matrix.IsHermitian.cfc, U, lam, Unitary.conjStarAlgAut_apply]
    have htr_cfc : (CFC.log (OMA.S_mo_293159.G m)).trace = ∑ i : Fin m, Real.log (lam i) := by
      rw [hcfc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul,
        Matrix.trace_diagonal]
      rfl
    have hdet_eig : (OMA.S_mo_293159.G m).det = ∏ i : Fin m, lam i := by
      simpa [lam] using hH.det_eq_prod_eigenvalues
    rw [htr_cfc, ← Real.log_prod (fun i _ => (hG_pos.eigenvalues_pos i).ne')]
    change Real.log (∏ i : Fin m, lam i) = Real.log (OMA.S_mo_293159.weight Finset.univ)
    rw [← hdet_eig, det_G_eq_weight_univ hm]
