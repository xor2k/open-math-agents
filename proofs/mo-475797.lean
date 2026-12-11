import OMAStatements.S_mo_475797
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

namespace OMA.S_mo_475797_aux

open OMA.S_mo_475797

private lemma spectral (α β γ δ B C : ℂ) :
    (-Matrix.det (diagSl2 α) = α ^ 2 ∧
     -Matrix.det (sl2Matrix β γ δ) = β ^ 2 + δ * γ ∧
     -Matrix.det (diagSl2 α + sl2Matrix β γ δ) = (α + β) ^ 2 + δ * γ) ∧
    (α ≠ 0 →
      ((β ^ 2 + δ * γ = B ^ 2 ∧ (α + β) ^ 2 + δ * γ = C ^ 2) ↔
        (β = (C ^ 2 - B ^ 2 - α ^ 2) / (2 * α) ∧
         δ * γ = -((α + B + C) * (α + B - C) * (α - B + C) * (α - B - C)) /
           (4 * α ^ 2)))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [diagSl2, Matrix.det_fin_two]; ring
  · simp [sl2Matrix, Matrix.det_fin_two]; ring
  · simp [diagSl2, sl2Matrix, Matrix.det_fin_two]; ring
  · intro hα
    constructor
    · rintro ⟨hB, hC⟩
      have hβ : β = (C ^ 2 - B ^ 2 - α ^ 2) / (2 * α) := by
        apply (eq_div_iff (mul_ne_zero (by norm_num) hα)).2
        linear_combination hC - hB
      refine ⟨hβ, ?_⟩
      calc
        δ * γ = B ^ 2 - β ^ 2 := by linear_combination hB
        _ = _ := by
          rw [hβ]
          field_simp [hα]
          ring
    · rintro ⟨hβ, hdg⟩
      constructor <;> rw [hβ, hdg] <;> field_simp [hα] <;> ring

private lemma gauge (α β γ δ u : ℂ) (hu : u ≠ 0) :
    diagGauge u * diagSl2 α * diagGauge u⁻¹ = diagSl2 α ∧
    diagGauge u * sl2Matrix β γ δ * diagGauge u⁻¹ =
      sl2Matrix β (u ^ 2 * γ) (u⁻¹ ^ 2 * δ) ∧
    (u⁻¹ ^ 2 * δ) * (u ^ 2 * γ) = δ * γ := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGauge, diagSl2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hu]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGauge, sl2Matrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hu]
  · field_simp [hu]

private lemma conj_antipodal (z : ℂ) :
    starRingEnd ℂ (antipodal z) = -z⁻¹ := by
  simp only [antipodal, map_neg, map_inv₀, starRingEnd_self_apply]

private lemma conj_antipodal_inv (z : ℂ) :
    starRingEnd ℂ (antipodal z)⁻¹ = -z := by
  rw [map_inv₀, conj_antipodal, inv_neg, inv_inv]

private lemma antipodal_involutive (z : ℂ) (_ : z ≠ 0) :
    antipodal (antipodal z) = z := by
  change -(starRingEnd ℂ (antipodal z))⁻¹ = z
  rw [conj_antipodal, inv_neg, inv_inv, neg_neg]

private lemma coefficients {a b c d e f : ℂ}
    (h : ∀ z : ℂ, z ≠ 0 → a * z⁻¹ + b + c * z = d * z⁻¹ + e + f * z) :
    b = e ∧ c = f := by
  have hp := h 1 (by norm_num)
  have hm := h (-1) (by norm_num)
  have ht := h 2 (by norm_num)
  norm_num at hp hm ht
  constructor
  · linear_combination (1 / 2) * hp + (1 / 2) * hm
  · linear_combination (2 / 3) * ht - (1 / 2) * hp - (1 / 6) * hm

private lemma scalar_reality (f : SimpleLaurent) :
    (∀ lam : ℂ, lam ≠ 0 → f.eval lam = starRingEnd ℂ (f.eval (antipodal lam))) ↔
      (f.c1 = -starRingEnd ℂ f.cNeg1 ∧ starRingEnd ℂ f.c0 = f.c0) := by
  have heval (z : ℂ) :
      starRingEnd ℂ (f.eval (antipodal z)) =
        (-starRingEnd ℂ f.c1) * z⁻¹ + starRingEnd ℂ f.c0 + (-starRingEnd ℂ f.cNeg1) * z := by
    simp only [SimpleLaurent.eval, map_add, map_mul, conj_antipodal, conj_antipodal_inv]
    ring
  simp only [heval]
  simp only [SimpleLaurent.eval]
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := coefficients h
    exact ⟨h1, h0.symm⟩
  · rintro ⟨h1, h0⟩ z _
    have hneg : starRingEnd ℂ f.c1 = -f.cNeg1 := by
      rw [h1, map_neg, starRingEnd_self_apply]
    rw [hneg, neg_neg, h0, ← h1]

private lemma jconj_traceless (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : M 0 0 + M 1 1 = 0) :
    JMat * conjMatrix M * JMatInv = -M.conjTranspose := by
  have hdiag : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right h
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, JMatInv, conjMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, hdiag]

private lemma jconj_eval (A : Sl2Laurent)
    (hX : A.X 0 0 + A.X 1 1 = 0) (hY : A.Y 0 0 + A.Y 1 1 = 0)
    (hZ : A.Z 0 0 + A.Z 1 1 = 0) (z : ℂ) :
    JMat * conjMatrix (A.eval (antipodal z)) * JMatInv =
      z⁻¹ • A.Z.conjTranspose + (-A.Y.conjTranspose) + z • A.X.conjTranspose := by
  have h (t : ℂ) : A.eval t 0 0 + A.eval t 1 1 = 0 := by
    simp only [Sl2Laurent.eval, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination t⁻¹ * hX + hY + t * hZ
  rw [jconj_traceless _ (h _)]
  apply Matrix.ext
  intro i j
  simp only [Matrix.neg_apply, Matrix.conjTranspose_apply, Sl2Laurent.eval, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, ← starRingEnd_apply, map_add, map_mul,
    conj_antipodal, conj_antipodal_inv]
  ring

private lemma matrix_reality (A : Sl2Laurent)
    (hX : A.X 0 0 + A.X 1 1 = 0) (hY : A.Y 0 0 + A.Y 1 1 = 0)
    (hZ : A.Z 0 0 + A.Z 1 1 = 0) :
    (∀ lam : ℂ, lam ≠ 0 →
        JMat * conjMatrix (A.eval (antipodal lam)) * JMatInv = A.eval lam) ↔
      (A.Z = A.X.conjTranspose ∧ A.Y = -A.Y.conjTranspose) := by
  simp only [jconj_eval A hX hY hZ]
  simp only [Sl2Laurent.eval]
  constructor
  · intro h
    have hc (i j : Fin 2) :=
      coefficients (a := A.Z.conjTranspose i j) (b := (-A.Y.conjTranspose) i j)
        (c := A.X.conjTranspose i j) (d := A.X i j) (e := A.Y i j) (f := A.Z i j)
        (fun z hz => by
          have he := congr_fun (congr_fun (h z hz) i) j
          simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using he)
    exact ⟨Matrix.ext (fun i j => (hc i j).2.symm), Matrix.ext (fun i j => (hc i j).1.symm)⟩
  · rintro ⟨hZeq, hYeq⟩ z _
    have hXeq : A.Z.conjTranspose = A.X := by
      rw [hZeq, Matrix.conjTranspose_conjTranspose]
    rw [hXeq, ← hYeq, ← hZeq]

private lemma residue (α β γ δ B C : SimpleLaurent) (hα : α.cNeg1 ≠ 0)
    (h : ∀ lam : ℂ, lam ≠ 0 →
      (β.eval lam) ^ 2 + δ.eval lam * γ.eval lam = (B.eval lam) ^ 2 ∧
      (α.eval lam + β.eval lam) ^ 2 + δ.eval lam * γ.eval lam = (C.eval lam) ^ 2) :
    β.cNeg1 = (C.cNeg1 ^ 2 - B.cNeg1 ^ 2 - α.cNeg1 ^ 2) / (2 * α.cNeg1) ∧
    δ.cNeg1 * γ.cNeg1 = B.cNeg1 ^ 2 - β.cNeg1 ^ 2 := by
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  have h5 := h 5 (by norm_num)
  norm_num [SimpleLaurent.eval] at h1 h2 h3 h4 h5
  have hB : β.cNeg1 ^ 2 + δ.cNeg1 * γ.cNeg1 = B.cNeg1 ^ 2 := by
    linear_combination 5 * h1.1 - 40 * h2.1 + 90 * h3.1 - 80 * h4.1 + 25 * h5.1
  have hC : (α.cNeg1 + β.cNeg1) ^ 2 + δ.cNeg1 * γ.cNeg1 = C.cNeg1 ^ 2 := by
    linear_combination 5 * h1.2 - 40 * h2.2 + 90 * h3.2 - 80 * h4.2 + 25 * h5.2
  constructor
  · apply (eq_div_iff (mul_ne_zero (by norm_num) hα)).2
    linear_combination hC - hB
  · linear_combination hB

end OMA.S_mo_475797_aux

open OMA.S_mo_475797_aux in
theorem OMA.solution : type_of% @OMA.S_mo_475797.main :=
  ⟨spectral, gauge, ⟨antipodal_involutive, scalar_reality, matrix_reality⟩, residue⟩
