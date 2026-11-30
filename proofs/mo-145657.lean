import OMAStatements.S_mo_145657
import Mathlib

namespace OMA.Sol145657
open OMA.S_mo_145657 Matrix

lemma tp_cyc (a b c : Fin 3 → ℝ) : a ⬝ᵥ b ⨯₃ c = c ⬝ᵥ a ⨯₃ b := by
  rw [triple_product_permutation, triple_product_permutation]

lemma li_iff (a b c : Fin 3 → ℝ) : LinearIndependent ℝ ![a, b, c] ↔ a ⬝ᵥ (b ⨯₃ c) ≠ 0 := by
  rw [triple_product_eq_det]
  have h := Matrix.linearIndependent_rows_iff_isUnit (K := ℝ) (A := Matrix.of ![a, b, c])
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h
  exact h

lemma orth_zero (a b c v : Fin 3 → ℝ) (h : a ⬝ᵥ (b ⨯₃ c) ≠ 0) (ha : v ⬝ᵥ a = 0)
    (hb : v ⬝ᵥ b = 0) (hc : v ⬝ᵥ c = 0) : v = 0 := by
  rw [triple_product_eq_det] at h
  refine Matrix.eq_zero_of_mulVec_eq_zero (M := Matrix.of ![a, b, c]) h ?_
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct_comm] using ha
  · simpa [Matrix.mulVec, dotProduct_comm] using hb
  · simpa [Matrix.mulVec, dotProduct_comm] using hc

lemma exists_unit (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ (s • v) ⬝ᵥ (s • v) = 1 := by
  have hpos : 0 < v ⬝ᵥ v := by
    rcases (dotProduct_self_eq_zero (v := v)).not.mpr hv |> fun h => lt_of_le_of_ne
      (dotProduct_self_star_nonneg v) (Ne.symm h) with h
    exact h
  refine ⟨1 / Real.sqrt (v ⬝ᵥ v), by positivity, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have := Real.mul_self_sqrt hpos.le
  field_simp
  linarith

lemma step1 (F : S2 → S2) (hF1 : ∀ X : S2, (F X).1 ⬝ᵥ X.1 = 0)
    (hF2 : ∀ X₁ X₂ X₃ : S2, LinearIndependent ℝ ![X₁.1, X₂.1, X₃.1] →
      LinearIndependent ℝ ![(F X₁).1, (F X₂).1, (F X₃).1])
    (X₁ X₂ : S2) : ((F X₁).1 ⬝ᵥ X₂.1) * ((F X₂).1 ⬝ᵥ X₁.1) = 0 := by
  have hA : ((F X₁).1 ⨯₃ (F X₂).1) ⬝ᵥ (X₁.1 ⨯₃ X₂.1) = 0 := by
    by_contra hA
    have hn : (F X₁).1 ⨯₃ (F X₂).1 ≠ 0 := by
      intro h; rw [h] at hA; simp at hA
    obtain ⟨s, hs0, hs⟩ := exists_unit _ hn
    let N : S2 := ⟨s • ((F X₁).1 ⨯₃ (F X₂).1), hs⟩
    have h1 : LinearIndependent ℝ ![X₁.1, X₂.1, N.1] := by
      rw [li_iff]
      have : X₁.1 ⬝ᵥ (X₂.1 ⨯₃ N.1) = s * (((F X₁).1 ⨯₃ (F X₂).1) ⬝ᵥ (X₁.1 ⨯₃ X₂.1)) := by
        show X₁.1 ⬝ᵥ (X₂.1 ⨯₃ (s • ((F X₁).1 ⨯₃ (F X₂).1))) = _
        rw [map_smul, dotProduct_smul, smul_eq_mul]
        rw [tp_cyc]
      rw [this]
      exact mul_ne_zero hs0 hA
    have h2 := (li_iff _ _ _).mp (hF2 _ _ _ h1)
    have h3 : (F N).1 ⬝ᵥ ((F X₁).1 ⨯₃ (F X₂).1) = 0 := by
      have := hF1 N
      show (F N).1 ⬝ᵥ _ = 0
      have h4 : (F N).1 ⬝ᵥ (s • ((F X₁).1 ⨯₃ (F X₂).1)) = 0 := this
      rw [dotProduct_smul, smul_eq_mul] at h4
      rcases mul_eq_zero.mp h4 with h | h
      · exact absurd h hs0
      · exact h
    apply h2
    rw [tp_cyc]
    exact h3
  have hB := hA
  rw [cross_dot_cross, hF1 X₁, hF1 X₂] at hB
  linarith

theorem main_aux : ¬ ∃ F : S2 → S2,
    (∀ X : S2, (F X).1 ⬝ᵥ X.1 = 0) ∧
    (∀ X₁ X₂ X₃ : S2, LinearIndependent ℝ ![X₁.1, X₂.1, X₃.1] →
      LinearIndependent ℝ ![(F X₁).1, (F X₂).1, (F X₃).1]) := by
  rintro ⟨F, hF1, hF2⟩
  have s1 := step1 F hF1 hF2
  let X : S2 := ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three]⟩
  have huu : (F X).1 ⬝ᵥ (F X).1 = 1 := (F X).2
  have hXu : (F X).1 ⬝ᵥ X.1 = 0 := hF1 X
  have hXX : X.1 ⬝ᵥ X.1 = 1 := X.2
  generalize hu : (F X).1 = u at huu hXu s1
  have huX : X.1 ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact hXu
  have hww : (X.1 ⨯₃ u) ⬝ᵥ (X.1 ⨯₃ u) = 1 := by
    rw [cross_dot_cross, hXX, huu, huX]; norm_num
  generalize hw : X.1 ⨯₃ u = w at hww
  have hXw : X.1 ⬝ᵥ w = 0 := by rw [← hw]; exact dot_self_cross _ _
  have huw : u ⬝ᵥ w = 0 := by rw [← hw]; exact dot_cross_self _ _
  have hdet : X.1 ⬝ᵥ ((X.1 + u) ⨯₃ (u + w)) = 1 := by
    simp only [map_add, LinearMap.add_apply, dotProduct_add]
    rw [dot_self_cross, cross_self, dotProduct_zero]
    have e1 : X.1 ⬝ᵥ X.1 ⨯₃ w = 0 := dot_self_cross _ _
    have e2 : X.1 ⬝ᵥ u ⨯₃ w = 1 := by
      rw [tp_cyc, hw]
      exact hww
    rw [e1, e2]
    norm_num
  have hne1 : X.1 + u ≠ 0 := by
    intro h
    have := congrArg (fun v => u ⬝ᵥ v) h
    simp [dotProduct_add, huu, hXu] at this
  have hne2 : u + w ≠ 0 := by
    intro h
    have := congrArg (fun v => u ⬝ᵥ v) h
    simp [dotProduct_add, huu, huw] at this
  obtain ⟨s, hs0, hs⟩ := exists_unit _ hne1
  obtain ⟨s', hs0', hs'⟩ := exists_unit _ hne2
  let Y : S2 := ⟨s • (X.1 + u), hs⟩
  let Y' : S2 := ⟨s' • (u + w), hs'⟩
  have hY : u ⬝ᵥ Y.1 = s := by
    show u ⬝ᵥ (s • (X.1 + u)) = s
    rw [dotProduct_smul, dotProduct_add, hXu, huu]; simp
  have hY' : u ⬝ᵥ Y'.1 = s' := by
    show u ⬝ᵥ (s' • (u + w)) = s'
    rw [dotProduct_smul, dotProduct_add, huw, huu]; simp
  have hd : X.1 ⬝ᵥ (Y.1 ⨯₃ Y'.1) = s * s' := by
    show X.1 ⬝ᵥ ((s • (X.1 + u)) ⨯₃ (s' • (u + w))) = s * s'
    simp only [map_smul, LinearMap.smul_apply, dotProduct_smul, smul_eq_mul, hdet]
    ring
  have hd0 : X.1 ⬝ᵥ (Y.1 ⨯₃ Y'.1) ≠ 0 := by rw [hd]; exact mul_ne_zero hs0 hs0'
  have hd1 : X.1 ⬝ᵥ (Y'.1 ⨯₃ Y.1) ≠ 0 := by
    rw [← cross_anticomm, dotProduct_neg]; exact neg_ne_zero.mpr hd0
  have a1 : (F Y).1 ⬝ᵥ X.1 = 0 := by
    have := s1 X Y
    rw [hu, hY] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs0
    · exact h
  have a2 : (F Y').1 ⬝ᵥ X.1 = 0 := by
    have := s1 X Y'
    rw [hu, hY'] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs0'
    · exact h
  have c1 : (F Y).1 ⬝ᵥ Y'.1 ≠ 0 := by
    intro h
    have h0 := orth_zero X.1 Y.1 Y'.1 (F Y).1 hd0 a1 (hF1 Y) h
    have := (F Y).2
    simp [h0] at this
  have c2 : (F Y').1 ⬝ᵥ Y.1 ≠ 0 := by
    intro h
    have h0 := orth_zero X.1 Y'.1 Y.1 (F Y').1 hd1 a2 (hF1 Y') h
    have := (F Y').2
    simp [h0] at this
  exact mul_ne_zero c1 c2 (s1 Y Y')

end OMA.Sol145657

theorem OMA.solution : type_of% @OMA.S_mo_145657.main := OMA.Sol145657.main_aux
