import OMAStatements.S_mo_406433
import Mathlib

open OMA.S_mo_406433

theorem OMA.solution : type_of% @OMA.S_mo_406433.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Spectral flow = signed crossing count
    intro n a b ha hb
    classical
    unfold specFlow negCount
    let SnegB := Finset.univ.filter fun i : Fin n => b i < 0
    let SnegA := Finset.univ.filter fun i : Fin n => a i < 0
    let Sboth := Finset.univ.filter fun i : Fin n => a i < 0 ∧ b i < 0
    let SposNeg := Finset.univ.filter fun i : Fin n => 0 < a i ∧ b i < 0
    let SnegPos := Finset.univ.filter fun i : Fin n => a i < 0 ∧ 0 < b i
    have hdisj1 : Disjoint Sboth SposNeg := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Sboth, SposNeg, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      linarith
    have hdisj2 : Disjoint Sboth SnegPos := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Sboth, SnegPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      linarith
    have hunionB : SnegB = Sboth ∪ SposNeg := by
      ext i
      simp only [SnegB, Sboth, SposNeg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases lt_or_gt_of_ne (ha i) with h | h
      · exact ⟨fun hbi => Or.inl ⟨h, hbi⟩, fun hh => hh.elim And.right And.right⟩
      · exact ⟨fun hbi => Or.inr ⟨h, hbi⟩, fun hh => hh.elim And.right And.right⟩
    have hunionA : SnegA = Sboth ∪ SnegPos := by
      ext i
      simp only [SnegA, Sboth, SnegPos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases lt_or_gt_of_ne (hb i) with h | h
      · exact ⟨fun hai => Or.inl ⟨hai, h⟩, fun hh => hh.elim And.left And.left⟩
      · exact ⟨fun hai => Or.inr ⟨hai, h⟩, fun hh => hh.elim And.left And.left⟩
    have hcB : SnegB.card = Sboth.card + SposNeg.card := by
      rw [hunionB, Finset.card_union_of_disjoint hdisj1]
    have hcA : SnegA.card = Sboth.card + SnegPos.card := by
      rw [hunionA, Finset.card_union_of_disjoint hdisj2]
    change (SnegB.card : ℤ) - (SnegA.card : ℤ) = (SposNeg.card : ℤ) - (SnegPos.card : ℤ)
    rw [hcB, hcA]; push_cast; ring
  · -- (2) Additivity, reversal, loop vanishing
    intro n a b c
    unfold specFlow; exact ⟨by ring, by ring, by ring⟩
  · -- (3) C^infty endpoint clamping via Real.smoothTransition
    intro T hT
    have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (clampT T) := by
      unfold clampT
      exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const (2 * T))
    refine ⟨hsmooth, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
    · unfold clampT
      exact Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))
    · unfold clampT
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    · unfold clampT
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · -- (4) Clamped path agrees with endpoints outside [-T, T]
    intro T α Ψ hT
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h1 : clampT T t = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))
      rw [h1]; congr 1; ring
    · have h0 : clampT T t = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      rw [h0]; congr 1; ring
