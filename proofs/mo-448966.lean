import OMAStatements.S_mo_448966
import Mathlib

open OMA.S_mo_448966

theorem OMA.solution : type_of% @OMA.S_mo_448966.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Bijection S_0(3) ~= R^5
    let toM : (Fin 5 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun v =>
      ![![v 0, v 2, v 3], ![v 2, v 1, v 4], ![v 3, v 4, -(v 0 + v 1)]]
    refine ⟨{
      toFun := fun k => ![k.1 0 0, k.1 1 1, k.1 0 1, k.1 0 2, k.1 1 2]
      invFun := fun v => ⟨toM v, by
        constructor
        · ext i j; fin_cases i <;> fin_cases j <;> rfl
        · rw [Matrix.trace, Fin.sum_univ_three]; dsimp only [Matrix.diag, toM]; simp⟩
      left_inv := fun ⟨k, hsym, htr⟩ => by
        apply Subtype.ext
        have h10 : k 1 0 = k 0 1 := by
          have := congr_fun (congr_fun hsym 0) 1; simpa [Matrix.transpose_apply] using this
        have h20 : k 2 0 = k 0 2 := by
          have := congr_fun (congr_fun hsym 0) 2; simpa [Matrix.transpose_apply] using this
        have h21 : k 2 1 = k 1 2 := by
          have := congr_fun (congr_fun hsym 1) 2; simpa [Matrix.transpose_apply] using this
        have h22 : k 2 2 = -(k 0 0 + k 1 1) := by
          rw [Matrix.trace, Fin.sum_univ_three] at htr; simp at htr; linarith
        ext i j; fin_cases i <;> fin_cases j <;> simp [toM, h10, h20, h21, h22]
      right_inv := fun v => funext fun i => by fin_cases i <;> rfl
    }⟩
  · -- (1b) Frobenius norm squared PSD and positive definite
    intro k
    refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _, ?_⟩
    constructor
    · intro h
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg (k a b))).mp h i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (k i b))).mp
        hi j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj
    · rintro rfl; simp
  · -- (2) Rescaled time derivative identity
    intro φ u t hφ hdφ _ hdu'
    have hinv : HasDerivAt (fun s => (φ s)⁻¹) (-(deriv φ t) / (φ t) ^ 2) t :=
      hdφ.hasDerivAt.inv hφ
    have hprod := hinv.fun_mul hdu'.hasDerivAt
    rw [hprod.deriv]
    field_simp [hφ]
    ring
  · -- (3) Trace compatibility
    intro φ ddtk deltak hessDot f h1 h2 heq
    have ht := congr_arg Matrix.trace heq
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, h1, h2, mul_zero, add_zero] at ht
    linarith
  · -- (4) 1D elliptic maximum principle for phi'' = c phi >= 0
    intro a b φ c hab hnn hdiff x hx
    have hconv : ConvexOn ℝ (Set.Icc a b) φ := by
      refine convexOn_of_deriv2_nonneg (convex_Icc a b) ?_ ?_ ?_ ?_
      · exact fun s hs => (hdiff s hs).1.continuousAt.continuousWithinAt
      · exact fun s hs => (hdiff s (interior_subset hs)).1.differentiableWithinAt
      · exact fun s hs => (hdiff s (interior_subset hs)).2.1.differentiableWithinAt
      · intro s hs
        have hmem := interior_subset hs
        rw [show deriv^[2] φ s = deriv (deriv φ) s from rfl, (hdiff s hmem).2.2]
        exact mul_nonneg (hnn s hmem).1 (hnn s hmem).2
    by_cases hlen : a = b
    · subst hlen
      have hxa : x = a := le_antisymm hx.2 hx.1
      rw [hxa]; exact le_max_left _ _
    · have hlt : a < b := lt_of_le_of_ne hab hlen
      have hba : 0 < b - a := sub_pos.mpr hlt
      let t : ℝ := (x - a) / (b - a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
      have ht1 : 0 ≤ 1 - t := by
        have : t ≤ 1 := (div_le_one hba).mpr (by linarith [hx.2])
        linarith
      have hcombo : (1 - t) * a + t * b = x := by
        dsimp only [t]; field_simp [hba.ne']; ring
      have hc := hconv.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ht1 ht0 (by ring)
      simp only [smul_eq_mul] at hc
      rw [hcombo] at hc
      calc φ x ≤ (1 - t) * φ a + t * φ b := hc
        _ ≤ (1 - t) * max (φ a) (φ b) + t * max (φ a) (φ b) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = max (φ a) (φ b) := by ring
