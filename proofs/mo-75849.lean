import OMAStatements.S_mo_75849
import Mathlib

open OMA.S_mo_75849

theorem OMA.solution : type_of% @OMA.S_mo_75849.main := by
  intro V _ _ I m Γ hsym hdisj hneg
  have hsum_zero : ∀ (H : V) (c : Fin m → ℝ),
      (∀ i : Fin m, c i ≠ 0 → I H (Γ i) = 0) → I H (∑ i : Fin m, c i • Γ i) = 0 := by
    intro H c hc
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hci : c i = 0
    · simp [hci]
    · simp [hc i hci]
  have hhalf : ∀ (H1 H2 : V) (a b : Fin m → ℝ),
      H1 + ∑ i : Fin m, a i • Γ i = H2 + ∑ i : Fin m, b i • Γ i →
      (∀ i : Fin m, 0 ≤ a i) → (∀ i : Fin m, 0 ≤ b i) →
      (∀ i : Fin m, 0 ≤ I H2 (Γ i)) →
      (∀ i : Fin m, a i ≠ 0 → I H1 (Γ i) = 0) →
      ∀ i : Fin m, a i ≤ b i := by
    intro H1 H2 a b heq ha hb hH2 hH1
    let p : Fin m → ℝ := fun i => max (a i - b i) 0
    let q : Fin m → ℝ := fun i => max (b i - a i) 0
    let P : V := ∑ i : Fin m, p i • Γ i
    let Q : V := ∑ i : Fin m, q i • Γ i
    have hPQ : P - Q = H2 - H1 := by
      have h1 : (∑ i : Fin m, a i • Γ i) - ∑ i : Fin m, b i • Γ i = H2 - H1 := by
        have := congrArg (fun x => x - H1 - ∑ i : Fin m, b i • Γ i) heq
        abel_nf at this ⊢
        exact this
      rw [← h1]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul, ← sub_smul]
      congr 1
      simp only [p, q]
      by_cases h : b i ≤ a i
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hP_eq : P = (H2 - H1) + Q := by
      rw [← hPQ]; abel
    have hH1P : I H1 P = 0 := by
      apply hsum_zero
      intro i hpi
      apply hH1 i
      have hpos : 0 < a i - b i := by
        by_contra hle
        push Not at hle
        exact hpi (max_eq_right hle)
      linarith [hb i]
    have hH2P : 0 ≤ I H2 P := by
      rw [show P = ∑ i : Fin m, p i • Γ i from rfl, map_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (le_max_right _ _) (hH2 i)
    have hQP : 0 ≤ I Q P := by
      have hQexp : I Q P = ∑ i : Fin m, q i * I (Γ i) P := by
        have h1 : I Q = ∑ i : Fin m, q i • I (Γ i) := by
          change I (∑ i : Fin m, q i • Γ i) = _
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => map_smul I (q i) (Γ i)
        rw [h1, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, smul_eq_mul]
      rw [hQexp]
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases hqi : q i = 0
      · simp [hqi]
      · have hpi : p i = 0 := by
          have hpos : 0 < b i - a i := by
            by_contra hle; push Not at hle; exact hqi (max_eq_right hle)
          exact max_eq_right (by linarith)
        change 0 ≤ q i * I (Γ i) (∑ j : Fin m, p j • Γ j)
        rw [map_sum]
        refine mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun j _ => ?_)
        rw [map_smul, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp [hpi]
        · exact mul_nonneg (le_max_right _ _) (hdisj i j hij)
    have hPP : 0 ≤ I P P := by
      calc 0 ≤ I H2 P - I H1 P + I Q P := by linarith
        _ = I ((H2 - H1) + Q) P := by simp [map_add, map_sub]
        _ = I P P := by rw [← hP_eq]
    have hp0 : p = 0 := hneg p hPP
    intro i
    have hpi : max (a i - b i) 0 = 0 := congrFun hp0 i
    linarith [le_max_left (a i - b i) 0]
  constructor
  · intro H1 H2 a b heq ha hb hH1 hH2 ho1 ho2
    have hab : a = b := funext fun i =>
      le_antisymm (hhalf H1 H2 a b heq ha hb hH2 ho1 i)
        (hhalf H2 H1 b a heq.symm hb ha hH1 ho2 i)
    subst hab
    exact ⟨rfl, add_right_cancel heq⟩
  · intro H a ho
    have hHN : I H (∑ i : Fin m, a i • Γ i) = 0 := hsum_zero H a ho
    have hNH : I (∑ i : Fin m, a i • Γ i) H = 0 := (hsym _ _).trans hHN
    have hNN : I (∑ i : Fin m, a i • Γ i) (∑ i : Fin m, a i • Γ i) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have ha0 : a = 0 := hneg a hpos.le
      rw [ha0] at hpos
      simp at hpos
    have hexp : I (H + ∑ i : Fin m, a i • Γ i) (H + ∑ i : Fin m, a i • Γ i) =
        I H H + I (∑ i : Fin m, a i • Γ i) (∑ i : Fin m, a i • Γ i) := by
      have h1 : I (H + ∑ i : Fin m, a i • Γ i) H = I H H + I (∑ i : Fin m, a i • Γ i) H := by
        rw [map_add, LinearMap.add_apply]
      have h2 : I (H + ∑ i : Fin m, a i • Γ i) (∑ i : Fin m, a i • Γ i) =
          I H (∑ i : Fin m, a i • Γ i) + I (∑ i : Fin m, a i • Γ i) (∑ i : Fin m, a i • Γ i) := by
        rw [map_add, LinearMap.add_apply]
      rw [map_add, h1, h2, hHN, hNH]
      ring
    exact ⟨hexp, by linarith⟩
