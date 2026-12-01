import OMAStatements.S_mo_455023
import Mathlib

namespace OMA.P455023

open MeasureTheory Complex ComplexConjugate

noncomputable def th : ℝ := 4 * Real.pi / 5
noncomputable def cc : ℂ := -((th : ℂ) * Complex.I)
noncomputable def ind (a b k : ℝ) (s : ℝ) : ℝ := Set.indicator (Set.Ico a b) (fun _ => k) s

lemma ind_int (a b k : ℝ) : Integrable (ind a b k) := by
  unfold ind
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp) (by simp)

lemma cc_ne : cc ≠ 0 := by
  unfold cc th
  have := Real.pi_pos
  intro h
  have h2 := congrArg Complex.im h
  simp at h2

lemma ind_exp_int (a b k : ℝ) :
    Integrable (fun s : ℝ => Complex.exp (cc * (s : ℂ)) * ((ind a b k s : ℝ) : ℂ)) := by
  have : (fun s : ℝ => Complex.exp (cc * (s : ℂ)) * ((ind a b k s : ℝ) : ℂ)) =
      Set.indicator (Set.Ico a b) (fun s : ℝ => Complex.exp (cc * (s : ℂ)) * (k : ℂ)) := by
    funext s
    unfold ind
    by_cases h : s ∈ Set.Ico a b <;> simp [Set.indicator, h]
  rw [this, integrable_indicator_iff measurableSet_Ico]
  have hc : Continuous (fun s : ℝ => Complex.exp (cc * (s : ℂ)) * (k : ℂ)) := by fun_prop
  exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

lemma ind_exp_val {a b : ℝ} (hab : a ≤ b) (k : ℝ) :
    ∫ s : ℝ, Complex.exp (cc * (s : ℂ)) * ((ind a b k s : ℝ) : ℂ) =
      (k : ℂ) * ((Complex.exp (cc * (b : ℂ)) - Complex.exp (cc * (a : ℂ))) / cc) := by
  have : (fun s : ℝ => Complex.exp (cc * (s : ℂ)) * ((ind a b k s : ℝ) : ℂ)) =
      Set.indicator (Set.Ico a b) (fun s : ℝ => Complex.exp (cc * (s : ℂ)) * (k : ℂ)) := by
    funext s
    unfold ind
    by_cases h : s ∈ Set.Ico a b <;> simp [Set.indicator, h]
  rw [this, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const,
    integral_exp_mul_complex cc_ne]
  ring


noncomputable def E (x : ℝ) : ℂ := Complex.exp (cc * (x : ℂ))

lemma re_pair (x y : ℝ) : (conj (E x) * E y).re = Real.cos (th * (y - x)) := by
  have hE : ∀ x : ℝ, E x = Complex.exp (((-(th * x) : ℝ) : ℂ) * Complex.I) := by
    intro x; unfold E cc; congr 1; push_cast; ring
  rw [hE x, hE y, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
    mul_sub, Real.cos_sub]
  simp [Real.cos_neg, Real.sin_neg]
  ring

lemma re_sum (α β x : Fin 5 → ℝ) :
    (conj (∑ j, (α j : ℂ) * E (x j)) * ∑ k, (β k : ℂ) * E (x k)).re =
      ∑ j, ∑ k, α j * β k * Real.cos (th * (x k - x j)) := by
  rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have : conj ((α j : ℂ) * E (x j)) * ((β k : ℂ) * E (x k)) =
      ((α j * β k : ℝ) : ℂ) * (conj (E (x j)) * E (x k)) := by
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  rw [this, Complex.re_ofReal_mul, re_pair]

noncomputable def cs (m : ℤ) : ℝ := Real.cos (th * m)

lemma cs_neg (m : ℤ) : cs (-m) = cs m := by
  unfold cs; push_cast; rw [mul_neg, Real.cos_neg]

lemma c_pi5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five

lemma cs0 : cs 0 = 1 := by simp [cs]
lemma cs1 : cs 1 = -((1 + Real.sqrt 5) / 4) := by
  unfold cs th
  have : 4 * Real.pi / 5 * ((1 : ℤ) : ℝ) = Real.pi - Real.pi / 5 := by push_cast; ring
  rw [this, Real.cos_pi_sub, c_pi5]
lemma cs2 : cs 2 = (Real.sqrt 5 - 1) / 4 := by
  unfold cs th
  have : 4 * Real.pi / 5 * ((2 : ℤ) : ℝ) = 2 * Real.pi - 2 * (Real.pi / 5) := by push_cast; ring
  rw [this, Real.cos_two_pi_sub, Real.cos_two_mul, c_pi5]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith
lemma cs3 : cs 3 = (Real.sqrt 5 - 1) / 4 := by
  unfold cs th
  have : 4 * Real.pi / 5 * ((3 : ℤ) : ℝ) = 2 * (Real.pi / 5) + 2 * Real.pi := by push_cast; ring
  rw [this, Real.cos_add_two_pi, Real.cos_two_mul, c_pi5]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith
lemma cs4 : cs 4 = -((1 + Real.sqrt 5) / 4) := by
  unfold cs th
  have : 4 * Real.pi / 5 * ((4 : ℤ) : ℝ) = (Real.pi / 5 + Real.pi) + 2 * Real.pi := by push_cast; ring
  rw [this, Real.cos_add_two_pi, Real.cos_add_pi, c_pi5]
lemma cs5 : cs 5 = 1 := by
  unfold cs th
  have : 4 * Real.pi / 5 * ((5 : ℤ) : ℝ) = ((2 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [this]
  exact Real.cos_nat_mul_two_pi 2


noncomputable def Tf (a1 a2 a3 : ℝ) : ℂ :=
  ((a1 : ℂ) * (E 1 - E 0) + (a2 : ℂ) * (E 2 - E 1) + (a3 : ℂ) * (E 5 - E 4)) / cc

lemma Tf_eq (a1 a2 a3 : ℝ) :
    ∫ s : ℝ, Complex.exp (cc * (s : ℂ)) * ((ind 0 1 a1 s + ind 1 2 a2 s + ind 4 5 a3 s : ℝ) : ℂ) =
      Tf a1 a2 a3 := by
  have e : (fun s : ℝ => Complex.exp (cc * (s : ℂ)) * ((ind 0 1 a1 s + ind 1 2 a2 s + ind 4 5 a3 s : ℝ) : ℂ)) =
      fun s : ℝ => (Complex.exp (cc * (s : ℂ)) * ((ind 0 1 a1 s : ℝ) : ℂ) +
        Complex.exp (cc * (s : ℂ)) * ((ind 1 2 a2 s : ℝ) : ℂ)) +
        Complex.exp (cc * (s : ℂ)) * ((ind 4 5 a3 s : ℝ) : ℂ) := by
    funext s; push_cast; ring
  have i1 : Integrable (fun s : ℝ => Complex.exp (cc * (s : ℂ)) * ((ind 0 1 a1 s : ℝ) : ℂ)) :=
    ind_exp_int _ _ _
  have i2 : Integrable (fun s : ℝ => Complex.exp (cc * (s : ℂ)) * ((ind 1 2 a2 s : ℝ) : ℂ)) :=
    ind_exp_int _ _ _
  have i3 : Integrable (fun s : ℝ => Complex.exp (cc * (s : ℂ)) * ((ind 4 5 a3 s : ℝ) : ℂ)) :=
    ind_exp_int _ _ _
  have i12 : Integrable (fun s : ℝ => Complex.exp (cc * (s : ℂ)) * ((ind 0 1 a1 s : ℝ) : ℂ) +
      Complex.exp (cc * (s : ℂ)) * ((ind 1 2 a2 s : ℝ) : ℂ)) := i1.add i2
  rw [e, integral_add i12 i3, integral_add i1 i2,
    ind_exp_val (by norm_num), ind_exp_val (by norm_num), ind_exp_val (by norm_num)]
  unfold Tf E
  push_cast
  ring

lemma re_neg : (conj (Tf 2 1 1) * Tf (2 / 3) (1 / 2) (1 / 2)).re < 0 := by
  have hth : 0 < th := by unfold th; have := Real.pi_pos; positivity
  have hden : conj cc * cc = ((th ^ 2 : ℝ) : ℂ) := by
    unfold cc
    simp [map_neg, map_mul, Complex.conj_ofReal]
    ring_nf
    simp [Complex.I_sq]
  have hNu : (((2 : ℝ) : ℂ) * (E 1 - E 0) + ((1 : ℝ) : ℂ) * (E 2 - E 1) + ((1 : ℝ) : ℂ) * (E 5 - E 4) : ℂ) =
      ∑ j : Fin 5, ((![-2, 1, 1, -1, 1] j : ℝ) : ℂ) * E (![0, 1, 2, 4, 5] j) := by
    simp [Fin.sum_univ_five]; push_cast; ring
  have hNv : ((2 / 3 : ℝ) * (E 1 - E 0) + (1 / 2 : ℝ) * (E 2 - E 1) + (1 / 2 : ℝ) * (E 5 - E 4) : ℂ) =
      ∑ j : Fin 5, ((![-2 / 3, 1 / 6, 1 / 2, -1 / 2, 1 / 2] j : ℝ) : ℂ) * E (![0, 1, 2, 4, 5] j) := by
    simp [Fin.sum_univ_five]; push_cast; ring
  have hre : (conj (∑ j : Fin 5, ((![-2, 1, 1, -1, 1] j : ℝ) : ℂ) * E (![0, 1, 2, 4, 5] j)) *
      ∑ j : Fin 5, ((![-2 / 3, 1 / 6, 1 / 2, -1 / 2, 1 / 2] j : ℝ) : ℂ) * E (![0, 1, 2, 4, 5] j)).re < 0 := by
    rw [re_sum]
    have hcs : ∀ j k : Fin 5, Real.cos (th * ((![0, 1, 2, 4, 5] : Fin 5 → ℝ) k - (![0, 1, 2, 4, 5] : Fin 5 → ℝ) j)) =
        cs ((![0, 1, 2, 4, 5] : Fin 5 → ℤ) k - (![0, 1, 2, 4, 5] : Fin 5 → ℤ) j) := by
      intro j k
      unfold cs
      fin_cases j <;> fin_cases k <;> simp <;> ring_nf <;> simp
    simp only [hcs]
    simp [Fin.sum_univ_five, cs_neg, cs0, cs1, cs2, cs3, cs4, cs5]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h6 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  rw [← hNu, ← hNv] at hre
  have hT : conj (Tf 2 1 1) * Tf (2 / 3) (1 / 2) (1 / 2) =
      (conj (((2 : ℝ) : ℂ) * (E 1 - E 0) + ((1 : ℝ) : ℂ) * (E 2 - E 1) + ((1 : ℝ) : ℂ) * (E 5 - E 4)) *
        (((2 / 3 : ℝ) : ℂ) * (E 1 - E 0) + ((1 / 2 : ℝ) : ℂ) * (E 2 - E 1) + ((1 / 2 : ℝ) : ℂ) * (E 5 - E 4))) /
        ((th ^ 2 : ℝ) : ℂ) := by
    unfold Tf
    rw [map_div₀, div_mul_div_comm, hden]
  rw [hT, Complex.div_ofReal_re]
  exact div_neg_of_neg_of_pos hre (by positivity)


noncomputable def Fn (t : ℝ) : ℝ := t / (1 + t)

lemma Fn_FU (s : ℝ) : Fn (ind 0 1 2 s + ind 1 2 1 s + ind 4 5 1 s) =
    ind 0 1 (2 / 3) s + ind 1 2 (1 / 2) s + ind 4 5 (1 / 2) s := by
  by_cases h1 : s ∈ Set.Ico (0 : ℝ) 1
  · have h2 : s ∉ Set.Ico (1 : ℝ) 2 := by simp only [Set.mem_Ico] at h1 ⊢; intro h; linarith [h.1, h1.2]
    have h3 : s ∉ Set.Ico (4 : ℝ) 5 := by simp only [Set.mem_Ico] at h1 ⊢; intro h; linarith [h.1, h1.2]
    simp [ind, Set.indicator, h1, h2, h3, Fn]; norm_num
  · by_cases h2 : s ∈ Set.Ico (1 : ℝ) 2
    · have h3 : s ∉ Set.Ico (4 : ℝ) 5 := by simp only [Set.mem_Ico] at h2 ⊢; intro h; linarith [h.1, h2.2]
      simp [ind, Set.indicator, h1, h2, h3, Fn]; norm_num
    · by_cases h3 : s ∈ Set.Ico (4 : ℝ) 5
      · simp [ind, Set.indicator, h1, h2, h3, Fn]; norm_num
      · simp [ind, Set.indicator, h1, h2, h3, Fn]

lemma ind_nonneg {a b k : ℝ} (hk : 0 ≤ k) (s : ℝ) : 0 ≤ ind a b k s :=
  Set.indicator_nonneg (fun _ _ => hk) s

lemma transfer_int (g : ℝ → ℝ) (hg : Integrable g) :
    Integrable (fun x : Fin 1 → ℝ => g (x 0)) := by
  have := (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (g := g)
  exact this.2 hg

lemma transfer (g : ℝ → ℂ) : ∫ x : Fin 1 → ℝ, g (x 0) = ∫ s : ℝ, g s :=
  (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' (f := MeasurableEquiv.funUnique (Fin 1) ℝ) g

end OMA.P455023

theorem OMA.solution : type_of% @OMA.S_mo_455023.main := by
  intro H
  open OMA.P455023 in
  have hmono : MonotoneOn Fn (Set.Ici 0) := by
    intro a ha b hb hab
    have ha' : 0 ≤ a := ha
    have hb' : 0 ≤ b := hb
    unfold Fn
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  open OMA.P455023 in
  have hcd : ContDiffOn ℝ 1 Fn (Set.Ici 0) := by
    unfold Fn
    refine ContDiffOn.div contDiffOn_id (contDiffOn_const.add contDiffOn_id) (fun t ht => ?_)
    have h0 : 0 ≤ t := ht
    have h : (0 : ℝ) < 1 + t := by linarith
    exact h.ne'
  open OMA.P455023 in
  have hlip : ∃ L : NNReal, LipschitzOnWith L Fn (Set.Ici 0) := by
    refine ⟨1, LipschitzOnWith.of_dist_le_mul (fun a ha b hb => ?_)⟩
    have ha' : 0 ≤ a := ha
    have hb' : 0 ≤ b := hb
    have e : Fn a - Fn b = (a - b) / ((1 + a) * (1 + b)) := by
      unfold Fn; field_simp; ring
    rw [Real.dist_eq, Real.dist_eq, e, abs_div, abs_of_pos (by positivity : 0 < (1 + a) * (1 + b))]
    simp only [NNReal.coe_one, one_mul]
    exact div_le_self (abs_nonneg _) (by nlinarith)
  open OMA.P455023 in
  have hF0 : Fn 0 = 0 := by simp [Fn]
  open OMA.P455023 in
  have hFnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Fn t := fun t ht => div_nonneg ht (by linarith)
  open OMA.P455023 in
  have hUint : MeasureTheory.Integrable (fun x : Fin 1 → ℝ => ind 0 1 2 (x 0) + ind 1 2 1 (x 0) + ind 4 5 1 (x 0)) :=
    transfer_int (fun s => ind 0 1 2 s + ind 1 2 1 s + ind 4 5 1 s)
      (((ind_int _ _ _).add (ind_int _ _ _)).add (ind_int _ _ _))
  open OMA.P455023 in
  have hFUint : MeasureTheory.Integrable (fun x : Fin 1 → ℝ => Fn (ind 0 1 2 (x 0) + ind 1 2 1 (x 0) + ind 4 5 1 (x 0))) := by
    have : (fun x : Fin 1 → ℝ => Fn (ind 0 1 2 (x 0) + ind 1 2 1 (x 0) + ind 4 5 1 (x 0))) =
        fun x : Fin 1 → ℝ => (fun s => ind 0 1 (2 / 3) s + ind 1 2 (1 / 2) s + ind 4 5 (1 / 2) s) (x 0) := by
      funext x; exact Fn_FU (x 0)
    rw [this]
    exact transfer_int _ (((ind_int _ _ _).add (ind_int _ _ _)).add (ind_int _ _ _))
  open OMA.P455023 in
  have key := H 1 Fn hmono hcd hlip hF0 hFnn
    (fun x : Fin 1 → ℝ => ind 0 1 2 (x 0) + ind 1 2 1 (x 0) + ind 4 5 1 (x 0)) hUint
    (fun x => add_nonneg (add_nonneg (ind_nonneg (by norm_num) _) (ind_nonneg (by norm_num) _))
      (ind_nonneg (by norm_num) _)) hFUint (fun _ => 2 / 5)
  have hexp : ∀ x : Fin 1 → ℝ, Complex.exp (-(2 * Real.pi * Complex.I) *
      ((∑ i, x i * (fun _ : Fin 1 => (2 / 5 : ℝ)) i : ℝ) : ℂ)) =
      Complex.exp (OMA.P455023.cc * ((x 0 : ℝ) : ℂ)) := by
    intro x
    simp only [Fin.sum_univ_one]
    unfold OMA.P455023.cc OMA.P455023.th
    congr 1
    push_cast
    ring
  have e1 : (∫ x : Fin 1 → ℝ, Complex.exp (-(2 * Real.pi * Complex.I) *
      ((∑ i, x i * (fun _ : Fin 1 => (2 / 5 : ℝ)) i : ℝ) : ℂ)) *
      (((fun x : Fin 1 → ℝ => OMA.P455023.ind 0 1 2 (x 0) + OMA.P455023.ind 1 2 1 (x 0) +
        OMA.P455023.ind 4 5 1 (x 0)) x : ℝ) : ℂ)) = OMA.P455023.Tf 2 1 1 := by
    simp only [hexp]
    exact (OMA.P455023.transfer (fun s => Complex.exp (OMA.P455023.cc * (s : ℂ)) *
      ((OMA.P455023.ind 0 1 2 s + OMA.P455023.ind 1 2 1 s + OMA.P455023.ind 4 5 1 s : ℝ) : ℂ))).trans
      (OMA.P455023.Tf_eq 2 1 1)
  have e2 : (∫ x : Fin 1 → ℝ, Complex.exp (-(2 * Real.pi * Complex.I) *
      ((∑ i, x i * (fun _ : Fin 1 => (2 / 5 : ℝ)) i : ℝ) : ℂ)) *
      ((OMA.P455023.Fn ((fun x : Fin 1 → ℝ => OMA.P455023.ind 0 1 2 (x 0) + OMA.P455023.ind 1 2 1 (x 0) +
        OMA.P455023.ind 4 5 1 (x 0)) x) : ℝ) : ℂ)) = OMA.P455023.Tf (2 / 3) (1 / 2) (1 / 2) := by
    simp only [hexp, OMA.P455023.Fn_FU]
    exact (OMA.P455023.transfer (fun s => Complex.exp (OMA.P455023.cc * (s : ℂ)) *
      ((OMA.P455023.ind 0 1 (2 / 3) s + OMA.P455023.ind 1 2 (1 / 2) s + OMA.P455023.ind 4 5 (1 / 2) s : ℝ) : ℂ))).trans
      (OMA.P455023.Tf_eq _ _ _)
  rw [e1, e2] at key
  exact absurd key (not_le.2 OMA.P455023.re_neg)
