import OMAStatements.S_mo_472282
import Mathlib

namespace H472282
open OMA.S_mo_472282

noncomputable def av {n : ℕ} (v : Model n) (i : Fin (n + 1)) : ℝ :=
  if h : i.val < n then v ⟨n + 1 + i.val, by omega⟩ else 0

noncomputable def xv {n : ℕ} (v : Model n) (i : Fin (n + 1)) : ℝ := v ⟨i.val, by omega⟩

noncomputable def S {n : ℕ} (v : Model n) : ℝ := ∑ j, Real.exp (av v j)

theorem S_pos {n : ℕ} (v : Model n) : 0 < S v :=
  Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty

noncomputable def cv {n : ℕ} (v : Model n) (i : Fin (n + 1)) : ℝ := Real.exp (av v i) / S v

theorem cv_pos {n : ℕ} (v : Model n) (i : Fin (n + 1)) : 0 < cv v i :=
  div_pos (Real.exp_pos _) (S_pos v)

theorem cv_sum {n : ℕ} (v : Model n) : ∑ i, cv v i = 1 := by
  unfold cv; rw [← Finset.sum_div]; exact div_self (S_pos v).ne'

noncomputable def hmap {n : ℕ} (v : Model n) : ↥(momentMatrices (n + 1)) :=
  ⟨fun k i => cv v i * xv v i ^ k, cv v, xv v, cv_sum v, cv_pos v, fun _ _ => rfl⟩

theorem pos0 {n : ℕ} (M : ↥(momentMatrices (n + 1))) (i : Fin (n + 1)) : 0 < M.1 0 i := by
  obtain ⟨c, x, _, hc, hM⟩ := M.2
  rw [hM]; simpa using hc i

noncomputable def fmap {n : ℕ} (M : ↥(momentMatrices (n + 1))) : Model n :=
  (WithLp.equiv 2 _).symm (fun j => if hj : j.val ≤ n then M.1 1 ⟨j.val, by omega⟩ / M.1 0 ⟨j.val, by omega⟩
    else Real.log (M.1 0 ⟨j.val - n - 1, by omega⟩) - Real.log (M.1 0 (Fin.last n)))

theorem fmap_apply {n : ℕ} (M : ↥(momentMatrices (n + 1))) (j : Fin (2 * n + 1)) :
    fmap M j = if hj : j.val ≤ n then M.1 1 ⟨j.val, by omega⟩ / M.1 0 ⟨j.val, by omega⟩
    else Real.log (M.1 0 ⟨j.val - n - 1, by omega⟩) - Real.log (M.1 0 (Fin.last n)) := rfl

theorem shape {n : ℕ} (M : ↥(momentMatrices (n + 1))) (k : ℕ) (i : Fin (n + 1)) :
    M.1 k i = M.1 0 i * (M.1 1 i / M.1 0 i) ^ k := by
  obtain ⟨c, x, _, hc, hM⟩ := M.2
  rw [hM, hM 0, hM 1]
  have := (hc i).ne'
  field_simp

theorem sum0 {n : ℕ} (M : ↥(momentMatrices (n + 1))) : ∑ i, M.1 0 i = 1 := by
  obtain ⟨c, x, hs, _, hM⟩ := M.2
  simp [hM, hs]

theorem av_fmap {n : ℕ} (M : ↥(momentMatrices (n + 1))) (i : Fin (n + 1)) :
    av (fmap M) i = Real.log (M.1 0 i) - Real.log (M.1 0 (Fin.last n)) := by
  unfold av
  split_ifs with h
  · rw [fmap_apply, dif_neg (by simp; omega)]
    simp only [show n + 1 + i.val - n - 1 = i.val by omega]
  · have : i = Fin.last n := Fin.ext (by have := i.2; simp; omega)
    subst this; ring

theorem cv_fmap {n : ℕ} (M : ↥(momentMatrices (n + 1))) (i : Fin (n + 1)) :
    cv (fmap M) i = M.1 0 i := by
  have hl := pos0 M (Fin.last n)
  have hexp : ∀ j, Real.exp (av (fmap M) j) = M.1 0 j / M.1 0 (Fin.last n) := by
    intro j
    rw [av_fmap, Real.exp_sub, Real.exp_log (pos0 M j), Real.exp_log hl]
  unfold cv S
  simp_rw [hexp]
  rw [← Finset.sum_div, sum0]
  field_simp

theorem xv_fmap {n : ℕ} (M : ↥(momentMatrices (n + 1))) (i : Fin (n + 1)) :
    xv (fmap M) i = M.1 1 i / M.1 0 i := by
  unfold xv
  rw [fmap_apply, dif_pos (by simp; omega)]

theorem left {n : ℕ} (M : ↥(momentMatrices (n + 1))) : hmap (fmap M) = M := by
  apply Subtype.ext
  funext k i
  show cv (fmap M) i * xv (fmap M) i ^ k = M.1 k i
  rw [cv_fmap, xv_fmap, shape M k i]

theorem right {n : ℕ} (v : Model n) : fmap (hmap v) = v := by
  ext j
  rw [fmap_apply]
  split_ifs with hj
  · show cv v _ * xv v _ ^ 1 / (cv v _ * xv v _ ^ 0) = v j
    have := (cv_pos v ⟨j.val, by omega⟩).ne'
    rw [pow_one, pow_zero, mul_one, mul_div_cancel_left₀ _ this]
    rfl
  · show Real.log (cv v _ * xv v _ ^ 0) - Real.log (cv v _ * xv v _ ^ 0) = v j
    simp only [pow_zero, mul_one]
    unfold cv
    rw [Real.log_div (Real.exp_pos _).ne' (S_pos v).ne', Real.log_div (Real.exp_pos _).ne' (S_pos v).ne',
      Real.log_exp, Real.log_exp]
    unfold av
    rw [dif_pos (by simp; omega), dif_neg (by simp)]
    simp only [sub_zero, sub_sub_sub_cancel_right]
    simp only [show n + 1 + (j.val - n - 1) = j.val by omega]

theorem cont_coord {n : ℕ} (j : Fin (2 * n + 1)) : Continuous (fun v : Model n => v j) := by
  fun_prop

theorem cont_av {n : ℕ} (i : Fin (n + 1)) : Continuous (fun v : Model n => av v i) := by
  unfold av; split_ifs
  · exact cont_coord _
  · exact continuous_const

theorem cont_S {n : ℕ} : Continuous (fun v : Model n => S v) := by
  unfold S
  exact continuous_finsetSum _ (fun j _ => (cont_av j).rexp)

theorem cont_hmap {n : ℕ} : Continuous (hmap (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi; intro k; apply continuous_pi; intro i
  unfold cv xv
  exact (((cont_av i).rexp).div cont_S (fun v => (S_pos v).ne')).mul ((cont_coord _).pow k)

theorem cont_M {n : ℕ} (k : ℕ) (i : Fin (n + 1)) :
    Continuous (fun M : ↥(momentMatrices (n + 1)) => M.1 k i) :=
  (continuous_apply i).comp ((continuous_apply k).comp continuous_subtype_val)

theorem cont_fmap {n : ℕ} : Continuous (fmap (n := n)) := by
  unfold fmap
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi; intro j
  split_ifs
  · exact (cont_M 1 _).div (cont_M 0 _) (fun M => (pos0 M _).ne')
  · exact ((cont_M 0 _).log (fun M => (pos0 M _).ne')).sub ((cont_M 0 _).log (fun M => (pos0 M _).ne'))

noncomputable def homeo (n : ℕ) : ↥(momentMatrices (n + 1)) ≃ₜ Model n where
  toFun := fmap
  invFun := hmap
  left_inv := left
  right_inv := right
  continuous_toFun := cont_fmap
  continuous_invFun := cont_hmap

end H472282

open H472282 in
theorem OMA.solution : type_of% @OMA.S_mo_472282.main := by
  intro n
  have : Nonempty ↥(OMA.S_mo_472282.momentMatrices (n + 1)) := ⟨hmap 0⟩
  exact ⟨(homeo n).isOpenEmbedding.singletonChartedSpace,
    (homeo n).isOpenEmbedding.isManifold_singleton⟩
