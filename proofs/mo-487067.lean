import OMAStatements.S_mo_487067
import Mathlib

open OMA.S_mo_487067

theorem OMA.solution : type_of% @OMA.S_mo_487067.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ _ F _ _ _ _ g x
    have hcont : Continuous (fun h : G => h • x) := continuous_smul.comp (continuous_id.prodMk continuous_const)
    have hconst : ∀ h₁ h₂ : G, h₁ • x = h₂ • x := by
      intro h₁ h₂
      have hopen_eq : IsClopen ((fun h : G => h • x) ⁻¹' {h₁ • x}) :=
        (isClopen_discrete {h₁ • x}).preimage hcont
      have hne : ((fun h : G => h • x) ⁻¹' {h₁ • x}).Nonempty := ⟨h₁, rfl⟩
      have huniv : ((fun h : G => h • x) ⁻¹' {h₁ • x}) = Set.univ :=
        isClopen_iff.mp hopen_eq |>.resolve_left hne.ne_empty
      have hmem : h₂ ∈ (fun h : G => h • x) ⁻¹' {h₁ • x} := by rw [huniv]; trivial
      exact hmem.symm
    exact (hconst g 1).trans (one_smul G x)
  · decide
  · intro d b
    unfold gmE2Rank
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ m ∈ Finset.range (d + 2),
        (-1 : ℤ) ^ m * (if hm : m ≤ d then b ⟨m, by omega⟩ else 0) =
        ∑ i : Fin (d + 1), (-1 : ℤ) ^ i.1 * b i := by
      rw [Finset.sum_range_succ]
      simp only [show ¬ (d + 1 ≤ d) by omega, ↓reduceDIte, mul_zero, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro i _
      simp [show i.1 ≤ d by omega]
    have h2 : ∑ m ∈ Finset.range (d + 2),
        (-1 : ℤ) ^ m * (if hm : 1 ≤ m ∧ m - 1 ≤ d then b ⟨m - 1, by omega⟩ else 0) =
        -(∑ i : Fin (d + 1), (-1 : ℤ) ^ i.1 * b i) := by
      rw [Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ 0 ∧ 0 - 1 ≤ d) by omega, ↓reduceDIte, mul_zero, add_zero]
      rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [show 1 ≤ i.1 + 1 by omega, Nat.add_sub_cancel, show i.1 ≤ d by omega,
        and_self, ↓reduceDIte, pow_succ]
      ring
    rw [h1, h2, add_neg_cancel]
  · refine ⟨by decide, by decide, by decide, by decide, ?_, by norm_num⟩
    exact ⟨fun a b h => by simpa using h, fun c => ⟨c, by simp⟩⟩
