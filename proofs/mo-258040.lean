import OMAStatements.S_mo_258040

namespace OMA.S_mo_258040

open Polynomial
open scoped ComplexConjugate

private lemma normSq_factor (a z : ℂ) :
    Complex.normSq (1 - conj a * z) - Complex.normSq (z - a) =
      (Complex.normSq a - 1) * (Complex.normSq z - 1) := by
  have hre : (1 * conj (conj a * z)).re = (z * conj a).re := by
    rw [one_mul, mul_comm (conj a) z, Complex.conj_re]
  rw [Complex.normSq_sub, Complex.normSq_sub, hre, Complex.normSq_one,
    Complex.normSq_mul, Complex.normSq_conj]
  ring

private lemma prod_lt_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  by_cases h : ∀ i ∈ s, 0 < f i
  · exact Finset.prod_lt_prod_of_nonempty h hfg hs
  · push Not at h
    obtain ⟨i, hi, hfi⟩ := h
    rw [Finset.prod_eq_zero hi (le_antisymm hfi (hf i hi))]
    exact Finset.prod_pos fun j hj => (hf j hj).trans_lt (hfg j hj)

private lemma norm_eq_one_of_products {n : ℕ} (hn : 0 < n) {a : Fin n → ℂ}
    (ha : ∀ i, 1 < ‖a i‖) {c z : ℂ} (hc : ‖c‖ = 1)
    (h : (∏ i, (1 - conj (a i) * z)) = c * ∏ i, (z - a i)) :
    ‖z‖ = 1 := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have he : (∏ i, ‖1 - conj (a i) * z‖) = ∏ i, ‖z - a i‖ := by
    simpa only [norm_prod, norm_mul, hc, one_mul] using congrArg norm h
  have ha' (i : Fin n) : 0 < Complex.normSq (a i) - 1 :=
    sub_pos.mpr (Complex.one_lt_normSq_iff.mpr (ha i))
  rcases lt_trichotomy ‖z‖ 1 with hz | hz | hz
  · have hz' : Complex.normSq z - 1 < 0 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    have hlt : ∀ i : Fin n, ‖1 - conj (a i) * z‖ < ‖z - a i‖ := by
      intro i
      have hi := mul_neg_of_pos_of_neg (ha' i) hz'
      rw [← normSq_factor, sub_neg] at hi
      simp only [Complex.normSq_eq_norm_sq] at hi
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hi
    exact (ne_of_lt (prod_lt_prod_of_nonneg hs (fun i _ => norm_nonneg _)
      (fun i _ => hlt i)) he).elim
  · exact hz
  · have hz' : 0 < Complex.normSq z - 1 := by
      exact sub_pos.mpr (Complex.one_lt_normSq_iff.mpr hz)
    have hlt : ∀ i : Fin n, ‖z - a i‖ < ‖1 - conj (a i) * z‖ := by
      intro i
      have hi := mul_pos (ha' i) hz'
      rw [← normSq_factor, sub_pos] at hi
      simp only [Complex.normSq_eq_norm_sq] at hi
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hi
    exact (ne_of_lt (prod_lt_prod_of_nonneg hs (fun i _ => norm_nonneg _)
      (fun i _ => hlt i)) he.symm).elim

private lemma eval_derivative_product {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ)
    (h : ∀ i ∈ s, (f i).eval z ≠ 0) :
    (derivative (∏ i ∈ s, f i)).eval z =
      (∏ i ∈ s, (f i).eval z) * ∑ i ∈ s, (derivative (f i)).eval z / (f i).eval z := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_mul, eval_prod, ← Finset.prod_erase_mul s (fun j => (f j).eval z) hi]
  field_simp [h i hi]

private lemma factors_on_circle {a z : ℂ} (ha : 1 < ‖a‖) (hz : ‖z‖ = 1) :
    z - a ≠ 0 ∧ 1 - conj a * z ≠ 0 ∧
      z * (-conj a / (1 - conj a * z) - 1 / (z - a)) =
        (((Complex.normSq a - 1) / Complex.normSq (z - a) : ℝ) : ℂ) := by
  have hd : z - a ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [← h, hz] at ha
    exact lt_irrefl _ ha
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have he : 1 - conj a * z = z * conj (z - a) := by
    rw [map_sub, mul_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one, mul_comm z (conj a)]
  have he0 : 1 - conj a * z ≠ 0 := by
    rw [he]
    refine mul_ne_zero hz0 fun h => hd ((starRingEnd ℂ).injective ?_)
    simpa only [map_zero] using h
  refine ⟨hd, he0, ?_⟩
  calc
    _ = (z * (conj a * a - 1)) / ((1 - conj a * z) * (z - a)) := by
      rw [div_sub_div _ _ he0 hd, ← mul_div_assoc]
      congr 1
      ring
    _ = _ := by
      rw [he, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
        ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, mul_div_mul_left _ _ hz0, Complex.ofReal_div]

end OMA.S_mo_258040

open Polynomial OMA.S_mo_258040
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_258040.main := by
  classical
  intro n a hn ha c hc
  have hc' : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc'
  have hs : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let F (i : Fin n) : ℂ[X] := C (-conj (a i)) * X + C 1
  let G (i : Fin n) : ℂ[X] := X - C (a i)
  let P := ∏ i, F i
  let Q := ∏ i, G i
  let R := P - C c * Q
  have hF (i : Fin n) : -conj (a i) ≠ 0 := by
    have h : a i ≠ 0 := by
      intro h
      have hi := ha i
      rw [h, norm_zero] at hi
      linarith
    simpa using h
  have hFdeg (i : Fin n) : (F i).natDegree = 1 := natDegree_linear (hF i)
  have hPdeg : P.natDegree = n := by
    dsimp only [P]
    rw [natDegree_prod]
    · simp [hFdeg]
    · intro i _ h
      simpa [h] using hFdeg i
  have hQdeg : Q.natDegree = n := by simp [Q, G]
  have hPcoeff : P.coeff n = ∏ i, -conj (a i) := by
    conv_lhs => rw [← hPdeg, coeff_natDegree]
    simp only [P, leadingCoeff_prod]
    exact Finset.prod_congr rfl fun i _ => leadingCoeff_linear (hF i)
  have hQcoeff : Q.coeff n = 1 := by
    rw [← hQdeg, coeff_natDegree]
    simp [Q, G, leadingCoeff_prod, leadingCoeff_X_sub_C]
  -- The numerator has a leading coefficient of modulus greater than one.
  have hcoeff : R.coeff n ≠ 0 := by
    dsimp only [R]
    rw [coeff_sub, coeff_C_mul, hPcoeff, hQcoeff, mul_one, sub_ne_zero]
    intro h
    have hk : 1 < ‖∏ i, -conj (a i)‖ := by
      simp only [norm_prod, norm_neg, Complex.norm_conj]
      have h := Finset.prod_lt_prod_of_nonempty (f := fun _ : Fin n => (1 : ℝ))
        (g := fun i => ‖a i‖) (fun _ _ => zero_lt_one) (fun i _ => ha i) hs
      simpa using h
    rw [h, hc'] at hk
    exact (lt_irrefl _ hk)
  have hRdeg : R.natDegree = n := by
    apply le_antisymm _ (le_natDegree_of_ne_zero hcoeff)
    simpa only [R, max_self] using
      natDegree_sub_le_of_le hPdeg.le ((natDegree_C_mul_le c Q).trans hQdeg.le)
  have hR0 : R ≠ 0 := by intro h; exact hcoeff (by simp [h])
  have hFeval (i : Fin n) (z : ℂ) : (F i).eval z = 1 - conj (a i) * z := by
    simp [F, sub_eq_add_neg, add_comm]
  have hGeval (i : Fin n) (z : ℂ) : (G i).eval z = z - a i := by simp [G]
  have hPeval (z : ℂ) : P.eval z = ∏ i, (1 - conj (a i) * z) := by
    simp only [P, eval_prod, hFeval]
  have hQeval (z : ℂ) : Q.eval z = ∏ i, (z - a i) := by
    simp only [Q, eval_prod, hGeval]
  have hB (z : ℂ) : B a z = P.eval z / Q.eval z := by
    simp only [B, Finset.prod_div_distrib, hPeval, hQeval]
  have hunit (z : ℂ) (h : P.eval z = c * Q.eval z) : ‖z‖ = 1 :=
    norm_eq_one_of_products hn ha hc' (by simpa only [hPeval, hQeval] using h)
  have hden (z : ℂ) (hz : ‖z‖ = 1) : Q.eval z ≠ 0 := by
    rw [hQeval, Finset.prod_ne_zero_iff]
    exact fun i _ => (factors_on_circle (ha i) hz).1
  have hroot (z : ℂ) : R.IsRoot z ↔ B a z = c := by
    change R.eval z = 0 ↔ B a z = c
    simp only [R, eval_sub, eval_mul, eval_C, sub_eq_zero, hB]
    constructor
    · intro h
      exact (div_eq_iff (hden z (hunit z h))).mpr h
    · intro h
      have hq : Q.eval z ≠ 0 := by
        intro hq
        rw [hq, div_zero] at h
        exact hc0 h.symm
      exact (div_eq_iff hq).mp h
  have hreval (z : ℂ) (hz : R.IsRoot z) : P.eval z = c * Q.eval z := by
    simpa only [IsRoot, R, eval_sub, eval_mul, eval_C, sub_eq_zero] using hz
  have hsimple (z : ℂ) (hr : R.IsRoot z) : ¬R.derivative.IsRoot z := by
    have he := hreval z hr
    have hz := hunit z he
    have hd (i : Fin n) := (factors_on_circle (ha i) hz).1
    have hf (i : Fin n) := (factors_on_circle (ha i) hz).2.1
    let u (i : Fin n) := -conj (a i) / (1 - conj (a i) * z)
    let v (i : Fin n) := 1 / (z - a i)
    have hPlog : P.derivative.eval z = P.eval z * ∑ i, u i := by
      simpa only [P, eval_prod, hFeval, F, derivative_add, derivative_mul,
        derivative_C, derivative_X, zero_mul, mul_one, zero_add, add_zero, eval_C, u]
        using eval_derivative_product Finset.univ F z (fun i _ => by rw [hFeval]; exact hf i)
    have hQlog : Q.derivative.eval z = Q.eval z * ∑ i, v i := by
      simpa only [Q, eval_prod, hGeval, G, derivative_sub, derivative_X, derivative_C,
        sub_zero, eval_one, v]
        using eval_derivative_product Finset.univ G z (fun i _ => by rw [hGeval]; exact hd i)
    have hRlog : R.derivative.eval z = P.eval z * ∑ i, (u i - v i) := by
      simp only [R, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
        eval_sub, eval_mul, eval_C]
      rw [hPlog, hQlog, ← mul_assoc, ← he, ← mul_sub, ← Finset.sum_sub_distrib]
    -- At a root, multiplying the difference of logarithmic derivatives by z
    -- gives a sum of positive real numbers.
    let r (i : Fin n) : ℝ := (Complex.normSq (a i) - 1) / Complex.normSq (z - a i)
    have hsum : z * (∑ i, (u i - v i)) = ((∑ i, r i : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => (factors_on_circle (ha i) hz).2.2
    have hpos : 0 < ∑ i, r i :=
      Finset.sum_pos (fun i _ => div_pos
        (sub_pos.mpr (Complex.one_lt_normSq_iff.mpr (ha i))) (Complex.normSq_pos.mpr (hd i))) hs
    have hsum0 : (∑ i, (u i - v i)) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hsum
      exact hpos.ne' (Complex.ofReal_eq_zero.mp hsum.symm)
    change R.derivative.eval z ≠ 0
    rw [hRlog, he]
    exact mul_ne_zero (mul_ne_zero hc0 (hden z hz)) hsum0
  have hnodup : R.roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.mpr fun z => ?_
    rw [count_roots]
    exact le_of_not_gt fun h => by
      obtain ⟨hr, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hR0).mp h
      exact hsimple z hr hd
  refine ⟨fun z hz => hunit z (hreval z ((hroot z).mpr hz)), ?_⟩
  have hset : {z : ℂ | B a z = c} = (R.roots.toFinset : Set ℂ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hR0, hroot]
  rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnodup,
    IsAlgClosed.card_roots_eq_natDegree, hRdeg]
