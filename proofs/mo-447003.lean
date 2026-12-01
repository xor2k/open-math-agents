import OMAStatements.S_mo_447003
import Mathlib

namespace OMA.P_mo_447003

open LinearMap (BilinForm)

private theorem proportional_of_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : BilinForm ℝ V} (ha : a.IsSymm) (hb : b.IsSymm)
    (ha_pos : ∀ x : V, x ≠ 0 → 0 < a x x)
    (hb_pos : ∀ x : V, x ≠ 0 → 0 < b x x)
    (hzero : ∀ x y, a x y = 0 → b x y = 0)
    {u : V} (hu : u ≠ 0) : ∃ c : ℝ, 0 < c ∧ b = c • a := by
  let ratio (x : V) : ℝ := b x x / a x x
  -- Subtracting the projection onto x gives a vector orthogonal to x for both forms.
  have row {x : V} (hx : x ≠ 0) (y : V) : b x y = ratio x * a x y := by
    have hproj : a x (y - (a x y / a x x) • x) = 0 := by
      rw [BilinForm.sub_right, BilinForm.smul_right,
        div_mul_cancel₀ _ (ha_pos x hx).ne', sub_self]
    have h := hzero _ _ hproj
    rw [BilinForm.sub_right, BilinForm.smul_right] at h
    calc
      b x y = (a x y / a x x) * b x x := sub_eq_zero.mp h
      _ = ratio x * a x y := by dsimp [ratio]; ring
  have ratio_eq {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : a x y ≠ 0) :
      ratio x = ratio y := by
    apply mul_right_cancel₀ hxy
    calc
      ratio x * a x y = b x y := (row hx y).symm
      _ = b y x := hb.eq x y
      _ = ratio y * a y x := row hy x
      _ = ratio y * a x y := by rw [ha.eq y x]
  refine ⟨ratio u, div_pos (hb_pos u hu) (ha_pos u hu), ?_⟩
  apply BilinForm.ext
  intro x y
  simp only [LinearMap.smul_apply, smul_eq_mul]
  by_cases hx : x = 0
  · simp [hx]
  have same_ratio : ratio x = ratio u := by
    by_cases hxu : a x u = 0
    · -- The sum pairs nontrivially with each of the two orthogonal vectors.
      have hx_sum : a x (x + u) ≠ 0 := by
        rw [BilinForm.add_right, hxu, add_zero]
        exact (ha_pos x hx).ne'
      have hu_sum : a u (x + u) ≠ 0 := by
        rw [BilinForm.add_right, ha.eq u x, hxu, zero_add]
        exact (ha_pos u hu).ne'
      have hsum : x + u ≠ 0 := by
        intro h
        exact hx_sum (by simp [h])
      exact (ratio_eq hx hsum hx_sum).trans (ratio_eq hu hsum hu_sum).symm
    · exact ratio_eq hx hu hxu
  rw [row hx y, same_ratio]

private theorem matrix_proportional_of_orthogonal {d : ℕ} (hd : 0 < d)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hzero : ∀ x y, A.toBilin' x y = 0 → B.toBilin' x y = 0) :
    ∃ c : ℝ, 0 < c ∧ B = c • A := by
  have diag_pos {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
      (x : Fin d → ℝ) (hx : x ≠ 0) : 0 < M.toBilin' x x := by
    simpa [Matrix.toBilin'_apply'] using hM.dotProduct_mulVec_pos hx
  let u : Fin d → ℝ := fun _ => 1
  have hu : u ≠ 0 := by
    intro h
    have hentry := congrFun h (⟨0, hd⟩ : Fin d)
    exact one_ne_zero hentry
  obtain ⟨c, hc, h⟩ := proportional_of_orthogonal
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian))
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian))
    (diag_pos hA) (diag_pos hB) hzero hu
  exact ⟨c, hc, Matrix.toBilin'.injective (by simpa only [map_smul] using h)⟩

end OMA.P_mo_447003

theorem OMA.solution : type_of% @OMA.S_mo_447003.main := by
  intro d hd orthogonal ⟨A, hA, hOrthA⟩ volumeDensity hVolume
  have hDetA : 0 < A.det := hA.det_pos
  let r : ℝ := volumeDensity ^ 2 / A.det
  have hr : 0 < r := div_pos (pow_pos hVolume _) hDetA
  let c : ℝ := r ^ ((d : ℝ)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos hr _
  have hc_pow : c ^ d = r := Real.rpow_inv_natCast_pow hr.le hd.ne'
  have hdet : (c • A).det = volumeDensity ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, hc_pow, div_mul_cancel₀ _ hDetA.ne']
  refine ⟨c • A, ⟨hA.smul hc, hdet, ?_⟩, ?_⟩
  · intro x y
    rw [hOrthA x y]
    simp [map_smul, LinearMap.smul_apply, smul_eq_mul, hc.ne']
  · rintro B ⟨hB, hDetB, hOrthB⟩
    obtain ⟨t, ht, rfl⟩ := OMA.P_mo_447003.matrix_proportional_of_orthogonal hd hA hB
      (fun x y h => (hOrthB x y).mp ((hOrthA x y).mpr h))
    have hpow : t ^ d = c ^ d := by
      apply mul_right_cancel₀ hDetA.ne'
      simpa only [Matrix.det_smul, Fintype.card_fin] using hDetB.trans hdet.symm
    rw [(pow_left_inj₀ ht.le hc.le hd.ne').mp hpow]
