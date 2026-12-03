import OMAStatements.S_mo_316975
import Mathlib

namespace OMA.S_mo_316975.Aux
open OMA.S_mo_316975

lemma box_std {K : Type} [NormedField K] {n : ℕ} (c : Fin n → K) (hc : ∀ i, c i ≠ 0) :
    box (Pi.basisFun K (Fin n)) c = {v | ∀ i, ‖v i‖ ≤ ‖c i‖} := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have : (∑ j, (x j * c j) • (Pi.basisFun K (Fin n)) j) i = x i * c i := by
      simp [Finset.sum_apply, Pi.single_apply]
    show ‖(∑ j, (x j * c j) • (Pi.basisFun K (Fin n)) j) i‖ ≤ ‖c i‖
    rw [this, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hx i)
  · intro hv
    refine ⟨fun i => v i / c i, fun i => ?_, ?_⟩
    · rw [norm_div]
      have : 0 < ‖c i‖ := norm_pos_iff.2 (hc i)
      exact (div_le_one this).2 (hv i)
    · ext j
      simp [Finset.sum_apply, Pi.single_apply, div_mul_cancel₀ _ (hc j)]

lemma norm_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  have := Padic.norm_p (p := 2)
  simpa using this

lemma det_le (M : Matrix (Fin 3) (Fin 3) ℚ_[2]) (b : Fin 3 → Fin 3 → ℝ) (C : ℝ)
    (hb : ∀ i j, ‖M i j‖ ≤ b i j)
    (h1 : b 0 0 * b 1 1 * b 2 2 ≤ C) (h2 : b 0 0 * b 1 2 * b 2 1 ≤ C)
    (h3 : b 0 1 * b 1 0 * b 2 2 ≤ C) (h4 : b 0 1 * b 1 2 * b 2 0 ≤ C)
    (h5 : b 0 2 * b 1 0 * b 2 1 ≤ C) (h6 : b 0 2 * b 1 1 * b 2 0 ≤ C) :
    ‖M.det‖ ≤ C := by
  have hn : ∀ i j, 0 ≤ b i j := fun i j => (norm_nonneg _).trans (hb i j)
  have prod : ∀ i j k l p q, ‖M i j * M k l * M p q‖ ≤ b i j * b k l * b p q := by
    intro i j k l p q
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) (hn _ _)) (hb _ _)
      (norm_nonneg _) (mul_nonneg (hn _ _) (hn _ _))
  have hC : 0 ≤ C := (mul_nonneg (mul_nonneg (hn 0 0) (hn 1 1)) (hn 2 2)).trans h1
  rw [Matrix.det_fin_three]
  have e1 := (prod 0 0 1 1 2 2).trans h1
  have e2 := (prod 0 0 1 2 2 1).trans h2
  have e3 := (prod 0 1 1 0 2 2).trans h3
  have e4 := (prod 0 1 1 2 2 0).trans h4
  have e5 := (prod 0 2 1 0 2 1).trans h5
  have e6 := (prod 0 2 1 1 2 0).trans h6
  have ns : ∀ x y : ℚ_[2], ‖x‖ ≤ C → ‖y‖ ≤ C → ‖x + y‖ ≤ C := fun x y hx hy =>
    (Padic.nonarchimedean x y).trans (max_le hx hy)
  have ng : ∀ x : ℚ_[2], ‖x‖ ≤ C → ‖-x‖ ≤ C := fun x hx => by rwa [norm_neg]
  have : ∀ x y : ℚ_[2], ‖x‖ ≤ C → ‖y‖ ≤ C → ‖x - y‖ ≤ C := fun x y hx hy => by
    rw [sub_eq_add_neg]; exact ns _ _ hx (ng _ hy)
  exact this _ _ (ns _ _ (ns _ _ (this _ _ (this _ _ e1 e2) e3) e4) e5) e6


lemma fwd (G : Matrix (Fin 3) (Fin 3) ℚ_[2]) (S T : Set (Fin 3 → ℚ_[2])) (s : ℚ_[2])
    (ns nt : Fin 3 → ℝ) (hns : ∀ i, 0 ≤ ns i)
    (hS : ∀ v, v ∈ S ↔ ∀ i, ‖v i‖ ≤ ns i) (hT : ∀ v, v ∈ T ↔ ∀ i, ‖v i‖ ≤ nt i)
    (d : Fin 3 → ℚ_[2]) (hd : ∀ j, ‖d j‖ = ns j)
    (h : G.mulVec '' S = (fun v => s • v) '' T) :
    ∀ i j, ‖G i j‖ * ns j ≤ ‖s‖ * nt i := by
  intro i j
  have hv : (Pi.single j (d j) : Fin 3 → ℚ_[2]) ∈ S := by
    rw [hS]
    intro k
    by_cases hk : k = j
    · subst hk; simp [hd]
    · simp [hk]
      exact hns k
  have : G.mulVec (Pi.single j (d j)) ∈ (fun v => s • v) '' T := h ▸ ⟨_, hv, rfl⟩
  obtain ⟨y, hy, hyv⟩ := this
  have h1 := congrFun hyv i
  have h2 := (hT y).1 hy i
  have e : G.mulVec (Pi.single j (d j)) i = G i j * d j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [e] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have : ‖G i j‖ * ns j = ‖s‖ * ‖y i‖ := by rw [← hd j, ← norm_mul, ← h1, norm_mul]
  rw [this]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)


lemma bwd (H G : Matrix (Fin 3) (Fin 3) ℚ_[2]) (hHG : ∀ v, H.mulVec (G.mulVec v) = v)
    (S T : Set (Fin 3 → ℚ_[2])) (s : ℚ_[2])
    (ns nt : Fin 3 → ℝ) (hnt : ∀ i, 0 ≤ nt i)
    (hS : ∀ v, v ∈ S ↔ ∀ i, ‖v i‖ ≤ ns i) (hT : ∀ v, v ∈ T ↔ ∀ i, ‖v i‖ ≤ nt i)
    (d : Fin 3 → ℚ_[2]) (hd : ∀ j, ‖d j‖ = nt j)
    (h : G.mulVec '' S = (fun v => s • v) '' T) :
    ∀ i j, ‖s‖ * nt j * ‖H i j‖ ≤ ns i := by
  intro i j
  have hv : (Pi.single j (d j) : Fin 3 → ℚ_[2]) ∈ T := by
    rw [hT]
    intro k
    by_cases hk : k = j
    · subst hk; simp [hd]
    · simp [hk]
      exact hnt k
  have : s • (Pi.single j (d j) : Fin 3 → ℚ_[2]) ∈ G.mulVec '' S := by
    rw [h]; exact ⟨_, hv, rfl⟩
  obtain ⟨v, hvS, hvv⟩ := this
  have h1 : v = H.mulVec (s • (Pi.single j (d j) : Fin 3 → ℚ_[2])) := by
    rw [← hvv, hHG]
  have h2 := (hS v).1 hvS i
  have e : H.mulVec (s • (Pi.single j (d j) : Fin 3 → ℚ_[2])) i = s * (H i j * d j) := by
    rw [Matrix.mulVec_smul]
    simp
    left; ring
  rw [h1, e, norm_mul, norm_mul, hd] at h2
  linarith


noncomputable def bGm : Fin 3 → Fin 3 → ℝ := fun i j => if i = 0 ∨ j = 0 then 1 else 1 / 4

noncomputable def nc : Fin 3 → ℝ := ![1 / 4, 2, 2]
noncomputable def nc' : Fin 3 → ℝ := ![4, 1 / 2, 1 / 2]
noncomputable def dd : Fin 3 → ℚ_[2] := ![2 ^ 2, 2⁻¹, 2⁻¹]
noncomputable def dd' : Fin 3 → ℚ_[2] := ![(2⁻¹) ^ 2, 2, 2]

lemma dd_norm : ∀ j, ‖dd j‖ = nc j := by
  intro j
  fin_cases j <;> simp [dd, nc, norm_pow, norm_inv, norm_two] <;> norm_num

lemma dd'_norm : ∀ j, ‖dd' j‖ = nc' j := by
  intro j
  fin_cases j <;> simp [dd', nc', norm_pow, norm_inv, norm_two] <;> norm_num

lemma contra (g : Matrix.SpecialLinearGroup (Fin 3) ℚ_[2]) (a b : ℚ_[2]) (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) '' {v | ∀ i, ‖v i‖ ≤ 1} =
      (fun v => a • v) '' {v | ∀ i, ‖v i‖ ≤ 1})
    (h2 : Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) '' {v | ∀ i, ‖v i‖ ≤ nc i} =
      (fun v => b • v) '' {v | ∀ i, ‖v i‖ ≤ nc' i}) : False := by
  set G : Matrix (Fin 3) (Fin 3) ℚ_[2] := (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) with hG
  set H : Matrix (Fin 3) (Fin 3) ℚ_[2] := ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ_[2]) :
    Matrix (Fin 3) (Fin 3) ℚ_[2]) with hH
  have hHG : ∀ v, H.mulVec (G.mulVec v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec]
    have : H * G = 1 := by
      rw [hH, hG, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one]
    rw [this, Matrix.one_mulVec]
  have hdetG : G.det = 1 := g.2
  have hdetH : H.det = 1 := (g⁻¹).2
  have hA : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hB : 0 < ‖b‖ := norm_pos_iff.2 hb
  have e1 := fwd G _ _ a (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun v => Iff.rfl)
    (fun v => Iff.rfl) (fun _ => 1) (fun _ => by simp) h1
  have e2 := bwd H G hHG _ _ a (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun v => Iff.rfl)
    (fun v => Iff.rfl) (fun _ => 1) (fun _ => by simp) h1
  have hnc : ∀ i, 0 ≤ nc i := by intro i; fin_cases i <;> simp [nc]
  have hnc' : ∀ i, 0 ≤ nc' i := by intro i; fin_cases i <;> simp [nc']
  have e3 := fwd G _ _ b nc nc' hnc (fun v => Iff.rfl) (fun v => Iff.rfl) dd dd_norm h2
  have e4 := bwd H G hHG _ _ b nc nc' hnc' (fun v => Iff.rfl) (fun v => Iff.rfl) dd' dd'_norm h2
  -- ‖a‖ ≤ 1
  have hAle : ‖a‖ ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hb1 : ∀ i j, ‖H i j‖ ≤ 1 / ‖a‖ := by
      intro i j
      refine (le_div_iff₀ hA).2 ?_
      have := e2 i j
      linarith
    have := det_le H (fun _ _ => 1 / ‖a‖) ((1 / ‖a‖) * (1 / ‖a‖) * (1 / ‖a‖)) hb1
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    rw [hdetH, norm_one] at this
    have c1 : 1 / ‖a‖ < 1 := (div_lt_one hA).2 hlt
    have c0 : 0 < 1 / ‖a‖ := by positivity
    nlinarith [mul_pos c0 c0]
  -- ‖b‖ ≤ 1
  have hnc'pos : ∀ j, 0 < nc' j := by intro j; fin_cases j <;> simp [nc']
  have hBle : ‖b‖ ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hb1 : ∀ i j, ‖H i j‖ ≤ nc i / (‖b‖ * nc' j) := by
      intro i j
      refine (le_div_iff₀ (mul_pos hB (hnc'pos j))).2 ?_
      have := e4 i j
      linarith
    have := det_le H (fun i j => nc i / (‖b‖ * nc' j)) ((1 / ‖b‖) * (1 / ‖b‖) * (1 / ‖b‖)) hb1
      (by apply le_of_eq; simp [nc, nc']; field_simp; ring)
      (by apply le_of_eq; simp [nc, nc']; field_simp; ring)
      (by apply le_of_eq; simp [nc, nc']; field_simp; ring)
      (by apply le_of_eq; simp [nc, nc']; field_simp; ring)
      (by apply le_of_eq; simp [nc, nc']; field_simp; ring)
      (by apply le_of_eq; simp [nc, nc']; field_simp; ring)
    rw [hdetH, norm_one] at this
    have c1 : 1 / ‖b‖ < 1 := (div_lt_one hB).2 hlt
    have c0 : 0 < 1 / ‖b‖ := by positivity
    nlinarith [mul_pos c0 c0]
  have hall : ∀ i j, ‖G i j‖ ≤ 1 := fun i j => by
    have := e1 i j
    linarith
  have g11 : ‖G 1 1‖ ≤ 1 / 4 := by have := e3 1 1; simp [nc, nc'] at this; linarith
  have g12 : ‖G 1 2‖ ≤ 1 / 4 := by have := e3 1 2; simp [nc, nc'] at this; linarith
  have g21 : ‖G 2 1‖ ≤ 1 / 4 := by have := e3 2 1; simp [nc, nc'] at this; linarith
  have g22 : ‖G 2 2‖ ≤ 1 / 4 := by have := e3 2 2; simp [nc, nc'] at this; linarith
  have hbGm : ∀ i j, ‖G i j‖ ≤ bGm i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [bGm] <;> first | exact hall _ _ | (norm_num; linarith [g11, g12, g21, g22])
  have := det_le G bGm (1 / 4) hbGm (by norm_num [bGm, Fin.ext_iff]) (by norm_num [bGm, Fin.ext_iff]) (by norm_num [bGm, Fin.ext_iff])
    (by norm_num [bGm, Fin.ext_iff]) (by norm_num [bGm, Fin.ext_iff]) (by norm_num [bGm, Fin.ext_iff])
  rw [hdetG, norm_one] at this
  norm_num at this

lemma dd_ne : ∀ i, dd i ≠ 0 := by
  intro i
  fin_cases i <;> simp [dd]

lemma dd'_ne : ∀ i, dd' i ≠ 0 := by
  intro i
  fin_cases i <;> simp [dd']

lemma l4 : Real.log (1 / 4) = -2 * Real.log 2 := by
  rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

lemma l4' : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

lemma l2' : Real.log (1 / 2) = -Real.log 2 := by
  rw [one_div, Real.log_inv]

end OMA.S_mo_316975.Aux

open OMA.S_mo_316975 OMA.S_mo_316975.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316975.main) := by
  intro h
  let e := Pi.basisFun ℚ_[2] (Fin 3)
  have hX : box e 1 = {v : Fin 3 → ℚ_[2] | ∀ i, ‖v i‖ ≤ 1} := by
    refine (box_std (1 : Fin 3 → ℚ_[2]) (fun i => one_ne_zero)).trans ?_
    simp
  have hY : box e dd = {v : Fin 3 → ℚ_[2] | ∀ i, ‖v i‖ ≤ nc i} := by
    rw [box_std _ dd_ne]
    simp only [dd_norm]
  have hY' : box e dd' = {v : Fin 3 → ℚ_[2] | ∀ i, ‖v i‖ ≤ nc' i} := by
    rw [box_std _ dd'_ne]
    simp only [dd'_norm]
  have p1 : ‖∏ i, dd i‖ = 1 := by
    rw [Fin.prod_univ_three, norm_mul, norm_mul, dd_norm, dd_norm, dd_norm]
    simp [nc]
    norm_num
  have p2 : ‖∏ i, dd' i‖ = 1 := by
    rw [Fin.prod_univ_three, norm_mul, norm_mul, dd'_norm, dd'_norm, dd'_norm]
    simp [nc']
    norm_num
  have s1 : ∑ i, (Real.log ‖dd i‖ - (∑ j, Real.log ‖dd j‖) / (3 : ℕ)) ^ 2 =
      6 * Real.log 2 ^ 2 := by
    simp [Fin.sum_univ_three, dd_norm, nc]
    rw [l4']
    ring
  have s2 : ∑ i, (Real.log ‖dd' i‖ - (∑ j, Real.log ‖dd' j‖) / (3 : ℕ)) ^ 2 =
      6 * Real.log 2 ^ 2 := by
    simp [Fin.sum_univ_three, dd'_norm, nc', l2']
    rw [l4']
    ring
  obtain ⟨g, a, b, ha, hb, h1, h2⟩ := h 2 ℚ_[2] 3 (by norm_num) (box e 1) (box e dd) (box e 1)
    (box e dd')
    ⟨e, dd, dd_ne, rfl, rfl, 1, one_ne_zero, by rw [p1]; simp⟩
    ⟨e, fun _ => 1, fun _ => one_ne_zero, rfl, rfl, 1, one_ne_zero, by simp⟩
    ⟨e, dd', dd'_ne, rfl, rfl, 1, one_ne_zero, by rw [p2]; simp⟩
    ⟨6 * Real.log 2 ^ 2, ⟨e, dd, dd_ne, rfl, rfl, s1.symm⟩, ⟨e, dd', dd'_ne, rfl, rfl, s2.symm⟩⟩
  rw [hX] at h1
  rw [hY, hY'] at h2
  exact contra g a b ha hb h1 h2
