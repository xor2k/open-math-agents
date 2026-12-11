import OMAStatements.S_mo_301154

namespace OMA.Helper
open OMA.S_mo_301154

lemma size_nonneg {n} (f : Test n) : 0 ≤ size f := by
  unfold size; exact MeasureTheory.integral_nonneg (fun x => norm_nonneg _)

lemma sum_apply' {n} (F : ℕ → Test n) (x : E n) (m : ℕ) :
    (∑ k ∈ Finset.range m, F k) x = ∑ k ∈ Finset.range m, F k x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, SchwartzMap.add_apply, ih]

lemma decomp {n} (P Q : Resolution n) (j : ℕ) (f : Test n) :
    Q.block j f = ∑ k ∈ Finset.range (j + P.width + Q.width + 1), P.block k (Q.block j f) := by
  ext x
  rw [sum_apply']
  simp only [P.acts, Q.acts]
  rw [← Finset.sum_mul]
  by_cases hQ : Q.cut j x = 0
  · simp [hQ]
  · have hv : ∀ k ≥ j + P.width + Q.width + 1, P.cut k x = 0 := by
      intro k hk
      by_contra hne
      have h2 := Q.upper j x hQ
      have h3 := P.lower k x hne (by omega)
      have h4 : (2:ℝ)^(k-P.width) ≤ 2^(j+Q.width) := h3.trans h2
      have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).1 h4
      omega
    obtain ⟨N0, h⟩ := P.unity x
    have h1 := h (max N0 (j + P.width + Q.width + 1)) (le_max_left _ _)
    have h5 : ∀ m, ∑ k ∈ Finset.range (j + P.width + Q.width + 1 + m), P.cut k x
        = ∑ k ∈ Finset.range (j + P.width + Q.width + 1), P.cut k x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [← add_assoc, Finset.sum_range_succ, ih, hv _ (by omega), add_zero]
    obtain ⟨m, hm⟩ : ∃ m, max N0 (j + P.width + Q.width + 1) = j + P.width + Q.width + 1 + m :=
      ⟨max N0 (j + P.width + Q.width + 1) - (j + P.width + Q.width + 1), by omega⟩
    rw [hm, h5] at h1
    rw [h1, one_mul]

lemma mono {n} (P : Resolution n) (u : Test n →L[ℂ] ℂ) (s A B : ℝ) (h : Bound P u s A)
    (hAB : A ≤ B) : Bound P u s B := by
  intro j f
  refine (h j f).trans ?_
  have := size_nonneg f
  have : 0 ≤ ((2:ℝ)^(-s))^j := by positivity
  gcongr

lemma key {n} (P Q : Resolution n) (s : ℝ) (hs : s < 0) (u : Test n →L[ℂ] ℂ) (M : ℝ)
    (hM : 0 ≤ M) (h : Bound P u s M) :
    Bound Q u s (Q.K * ((2:ℝ)^(-s))^(P.width+Q.width+1) / ((2:ℝ)^(-s) - 1) * M) := by
  intro j f
  have r1 : 1 < (2:ℝ)^(-s) := Real.one_lt_rpow (by norm_num) (by linarith)
  set r := (2:ℝ)^(-s) with hr
  rw [decomp P Q j f, map_sum]
  have hg := Q.uniform j f
  have hsf := size_nonneg f
  have hsg := size_nonneg (Q.block j f)
  have hK := Q.positive
  have geo : ∑ k ∈ Finset.range (j + P.width + Q.width + 1), r^k
      ≤ r^(j + P.width + Q.width + 1) / (r - 1) := by
    rw [geom_sum_eq (ne_of_gt r1)]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  calc ‖∑ k ∈ Finset.range (j + P.width + Q.width + 1), u (P.block k (Q.block j f))‖
      ≤ ∑ k ∈ Finset.range (j + P.width + Q.width + 1), ‖u (P.block k (Q.block j f))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (j + P.width + Q.width + 1), M * r^k * size (Q.block j f) :=
        Finset.sum_le_sum (fun k _ => h k _)
    _ = M * size (Q.block j f) * ∑ k ∈ Finset.range (j + P.width + Q.width + 1), r^k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    _ ≤ M * (Q.K * size f) * (r^(j + P.width + Q.width + 1) / (r - 1)) := by
        gcongr
    _ = Q.K * r^(P.width+Q.width+1) / (r - 1) * M * r^j * size f := by
        rw [show j + P.width + Q.width + 1 = j + (P.width+Q.width+1) by omega, pow_add]
        have : r - 1 ≠ 0 := by linarith
        field_simp

end OMA.Helper

open OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_301154.main := by
  intro n hn P Q s hs
  have r1 : 1 < (2:ℝ)^(-s) := Real.one_lt_rpow (by norm_num) (by linarith)
  set r := (2:ℝ)^(-s) with hr
  have hP := P.positive
  have hQ := Q.positive
  have hr1 : 0 < r - 1 := by linarith
  have hpow : 0 < r^(P.width+Q.width+1) := by positivity
  refine ⟨(P.K + Q.K) * r^(P.width+Q.width+1) / (r-1), by positivity, ?_⟩
  intro u M hM
  constructor
  · intro h
    refine mono Q u s _ _ (key P Q s hs u M hM h) ?_
    gcongr
    linarith
  · intro h
    refine mono P u s _ _ (key Q P s hs u M hM h) ?_
    rw [show Q.width + P.width + 1 = P.width + Q.width + 1 by omega]
    gcongr
    linarith
