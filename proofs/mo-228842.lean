import OMAStatements.S_mo_228842

namespace OMA.S_mo_228842.Helper
open OMA.S_mo_228842

lemma sheet_addS {n : ℕ} (s t r : ℝ) :
    (sheet s t : Coord n) + r • axis alongS = sheet (s + r) t := by
  ext i
  rcases i with b | m
  · cases b <;> simp [sheet, axis, alongS, alongT, Pi.single_apply] <;> ring
  · simp [sheet, axis, alongS, alongT, Pi.single_apply]

lemma sheet_addT {n : ℕ} (s t r : ℝ) :
    (sheet s t : Coord n) + r • axis alongT = sheet s (t + r) := by
  ext i
  rcases i with b | m
  · cases b <;> simp [sheet, axis, alongS, alongT, Pi.single_apply] <;> ring
  · simp [sheet, axis, alongS, alongT, Pi.single_apply]

lemma cdS {n : ℕ} (f : Coord n → ℝ) (s t : ℝ) :
    coordDeriv alongS f (sheet s t) = deriv (fun r => f (sheet (s + r) t)) 0 := by
  simp only [coordDeriv, sheet_addS]

lemma cdT {n : ℕ} (f : Coord n → ℝ) (s t : ℝ) :
    coordDeriv alongT f (sheet s t) = deriv (fun r => f (sheet s (t + r))) 0 := by
  simp only [coordDeriv, sheet_addT]

lemma key {n : ℕ} (g : MetricCoeffs n) (w : ℝ → ℝ) (s t : ℝ)
    (hg : ∀ i j u v, g i j (sheet u v) = if i = j then diagonal (w u) i else 0)
    (hw : w s ≠ 0) :
    sectional g (sheet s t) (w s) =
      -deriv (deriv w) s / (2 * w s) + (deriv w s)^2 / (4 * (w s)^2) +
      (∑ m : Fin n, ((christoffel g (sheet s t) alongS alongT (.inr m))^2 -
        christoffel g (sheet s t) alongS alongS (.inr m) *
          christoffel g (sheet s t) alongT alongT (.inr m))) / w s := by
  have dT : ∀ i j u v, coordDeriv alongT (g i j) (sheet u v) = 0 := by
    intro i j u v
    rw [cdT]; simp_rw [hg]; simp
  have dSTT : ∀ u v, coordDeriv alongS (g alongT alongT) (sheet u v) = deriv w u := by
    intro u v
    rw [cdS]; simp_rw [hg]; simp [diagonal, deriv_comp_const_add w u 0]
  have dSSS : ∀ u v, coordDeriv alongS (g alongS alongS) (sheet u v) = 0 := by
    intro u v
    rw [cdS]; simp_rw [hg]; simp [diagonal, alongS, alongT]
  have dSST : ∀ u v, coordDeriv alongS (g alongS alongT) (sheet u v) = 0 := by
    intro u v
    rw [cdS]; simp_rw [hg]; simp [diagonal, alongS, alongT]
  have dSTS : ∀ u v, coordDeriv alongS (g alongT alongS) (sheet u v) = 0 := by
    intro u v
    rw [cdS]; simp_rw [hg]; simp [diagonal, alongS, alongT]
  have d2a : coordDeriv alongS (coordDeriv alongT (g alongS alongT)) (sheet s t) = 0 := by
    rw [cdS]; simp_rw [dT]; simp
  have d2b : coordDeriv alongT (coordDeriv alongT (g alongS alongS)) (sheet s t) = 0 := by
    rw [cdT]; simp_rw [dT]; simp
  have d2c : coordDeriv alongS (coordDeriv alongS (g alongT alongT)) (sheet s t)
      = deriv (deriv w) s := by
    rw [cdS]; simp_rw [dSTT]; simp [deriv_comp_const_add (deriv w) s 0]
  have c1 : christoffel g (sheet s t) alongS alongT alongS = 0 := by
    simp only [christoffel, dSTS, dT, dSST]; ring
  have c2 : christoffel g (sheet s t) alongS alongS alongS = 0 := by
    simp only [christoffel, dSSS]; ring
  have c3 : christoffel g (sheet s t) alongS alongT alongT = deriv w s / 2 := by
    simp only [christoffel, dSTT, dT]; ring
  have c4 : christoffel g (sheet s t) alongS alongS alongT = 0 := by
    simp only [christoffel, dSST, dT]; ring
  have hsum : ∀ (F : Index n → ℝ), ∑ k : Index n, F k =
      F alongS + F alongT + ∑ m : Fin n, F (.inr m) := by
    intro F
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp [alongS, alongT]; ring
  unfold sectional
  rw [hsum, d2a, d2b, d2c, c1, c2, c3, c4]
  have e1 : diagonal (w s) (alongS : Index n) = 1 := by simp [diagonal, alongS, alongT]
  have e2 : diagonal (w s) (alongT : Index n) = w s := by simp [diagonal]
  have e3 : ∀ m : Fin n, diagonal (w s) (Sum.inr m : Index n) = 1 := by
    intro m; simp [diagonal, alongT]
  simp only [e1, e2, e3]
  field_simp
  ring

end OMA.S_mo_228842.Helper

open OMA.S_mo_228842 OMA.S_mo_228842.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_228842.main := by
  intro n g w a b s t hab hwa hwb hws hwc hgc hsym hg hΓ
  have hw : w s ≠ 0 := hws.ne'
  have hi : ∀ i j u v, intrinsic w i j (sheet u v) = if i = j then diagonal (w u) i else 0 := by
    intro i j u v
    simp [intrinsic, sheet, axis, alongS, alongT]
  have h1 := key (intrinsic w) w s t hi hw
  have h2 := key g w s t hg hw
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div, add_zero] at h1
  have hm : 0 ≤ mixedNormSq g (sheet s t) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h3 : gaussian w s t = sectional g (sheet s t) (w s) -
      mixedNormSq g (sheet s t) / w s := by
    rw [gaussian, h1, h2, mixedNormSq]
    simp only [hΓ, zero_mul, sub_zero]
    ring
  refine ⟨by rw [gaussian, h1], h3, ?_⟩
  rw [h3]
  have : 0 ≤ mixedNormSq g (sheet s t) / w s := div_nonneg hm hws.le
  linarith
