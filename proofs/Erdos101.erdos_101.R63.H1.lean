import OMAReductions.R_Erdos101_erdos_101_R63
import Mathlib

/-! The perimeter-splitter, Nagel point, and medial incenter identities follow from the triangle
inequalities and the affine weights of the triangle centers. -/

open EuclideanGeometry AffineMap

/-- The Nagel weights are the perimeter minus twice each opposite side, divided by the perimeter. -/
private lemma nagel_weights (P Q R : ℝ²) (u v w : ℝ) (hu : u ≠ 0)
    (hp : u + v + w ≠ 0) :
    lineMap P (lineMap Q R ((u + v - w) / (2 * u))) ((2 * u) / (u + v + w)) =
      ((u + v + w - 2 * u) / (u + v + w)) • P +
      ((u + v + w - 2 * v) / (u + v + w)) • Q +
      ((u + v + w - 2 * w) / (u + v + w)) • R := by
  ext i
  simp only [lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hu, hp]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R63.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R63.H1
  intro S B _hB A B₀ C hdet a b c M₁ M₂ M₃ T_A T_B T_C Na I G Sp
  have ha : 0 < a := dist_pos.mpr (by
    intro h
    apply hdet
    rw [h]
    ring)
  have hb : 0 < b := dist_pos.mpr (by
    intro h
    apply hdet
    rw [h]
    ring)
  have hc : 0 < c := dist_pos.mpr (by
    intro h
    apply hdet
    rw [h]
    ring)
  have hp : 0 < a + b + c := by positivity
  have hbc : 0 < b + c := by positivity

  -- The triangle inequalities place the extouch parameter in the unit interval.
  have hcle : c ≤ a + b := by
    calc
      c ≤ dist A C + dist C B₀ := dist_triangle _ _ _
      _ = a + b := by
        change dist A C + dist C B₀ = dist B₀ C + dist C A
        rw [dist_comm A C, dist_comm C B₀, add_comm]
  have hble : b ≤ a + c := by
    calc
      b ≤ dist C B₀ + dist B₀ A := dist_triangle _ _ _
      _ = a + c := by
        change dist C B₀ + dist B₀ A = dist B₀ C + dist A B₀
        rw [dist_comm C B₀, dist_comm B₀ A]
  let t := (a + b - c) / (2 * a)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hcle) (by positivity)
  have ht₁ : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * a)).mpr (by linarith)
  have hleft : dist B₀ T_A = (a + b - c) / 2 := by
    change dist B₀ (lineMap B₀ C t) = _
    rw [dist_left_lineMap, Real.norm_of_nonneg ht₀]
    change (a + b - c) / (2 * a) * a = _
    field_simp [ha.ne']
  have hright : dist T_A C = (a + c - b) / 2 := by
    change dist (lineMap B₀ C t) C = _
    rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht₁)]
    change (1 - (a + b - c) / (2 * a)) * a = _
    field_simp [ha.ne']
    ring

  have hNa : Na = ((a + b + c - 2 * a) / (a + b + c)) • A +
      ((a + b + c - 2 * b) / (a + b + c)) • B₀ +
      ((a + b + c - 2 * c) / (a + b + c)) • C :=
    nagel_weights A B₀ C a b c ha.ne' hp.ne'
  have hNaB : Na = lineMap B₀ T_B ((2 * b) / (a + b + c)) := by
    have h := nagel_weights B₀ C A b c a hb.ne' (by linarith : b + c + a ≠ 0)
    simpa only [T_B, hNa, add_assoc, add_comm, add_left_comm] using h.symm
  have hNaC : Na = lineMap C T_C ((2 * c) / (a + b + c)) := by
    have h := nagel_weights C A B₀ c a b hc.ne' (by linarith : c + a + b ≠ 0)
    simpa only [T_C, hNa, add_assoc, add_comm, add_left_comm] using h.symm
  have hI : I = (a / (a + b + c)) • A + (b / (a + b + c)) • B₀ +
      (c / (a + b + c)) • C := by
    ext i
    simp only [I, lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hbc.ne', hp.ne']
    ring

  -- At one third from the incenter to the Nagel point all three weights are equal.
  have hG : lineMap I Na (1 / 3 : ℝ) = G := by
    ext i
    simp only [hI, hNa, G, M₁, lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hp.ne']
    ring
  have hratio : 2 * dist I G = dist G Na := by
    rw [← hG, dist_left_lineMap, dist_lineMap_right]
    norm_num [Real.norm_eq_abs]
    ring

  -- The midpoint weights are obtained by giving the side midpoints weights proportional to a, b, c.
  have hSp : Sp = lineMap M₁ (lineMap M₂ M₃ (c / (b + c))) ((b + c) / (a + b + c)) := by
    ext i
    simp only [Sp, hI, hNa, M₁, M₂, M₃, lineMap_apply_module, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hbc.ne', hp.ne']
    ring

  refine ⟨?_, ?_, hNaB, hNaC, hG, hratio, hSp, ?_⟩
  · rw [hleft, hright]
    ring
  · rw [hleft]
    ring
  · intro L₁ _ L₂ _ L₃ _ hA hT_A hB₀ hT_B hC hT_C
    exact ⟨lineMap_mem _ hA hT_A, hNaB.symm ▸ lineMap_mem _ hB₀ hT_B,
      hNaC.symm ▸ lineMap_mem _ hC hT_C⟩
