import OMAStatements.S_mo_439499
import Mathlib

namespace OMA_Helpers

theorem part1 (N : Type) [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (B : N →ₗ[ℝ] N →ₗ[ℝ] ℝ) (h : N) (hh : 0 < B h h) (ι : Type) (C : ι → N)
    (hC : ∀ a : ι →₀ ℝ, a ≠ 0 →
      B (Finsupp.linearCombination ℝ C a) (Finsupp.linearCombination ℝ C a) < 0) :
    LinearIndependent ℝ C ∧ Finite ι ∧ Nat.card ι + 1 ≤ Module.finrank ℝ N := by
  have hli : LinearIndependent ℝ C := by
    rw [linearIndependent_iff]
    intro a ha
    by_contra hne
    have := hC a hne
    simp [ha] at this
  have hfin : Finite ι := hli.finite
  refine ⟨hli, hfin, ?_⟩
  have hns : h ∉ Submodule.span ℝ (Set.range C) := by
    intro hmem
    obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hmem
    have ha' : Finsupp.linearCombination ℝ C a = h := by
      rw [Finsupp.linearCombination_apply]; exact ha
    have hne : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha'
      simp [← ha'] at hh
    have := hC a hne
    rw [ha'] at this
    linarith
  haveI := Fintype.ofFinite ι
  have h1 := (hli.option hns).fintype_card_le_finrank
  rwa [Fintype.card_option, ← Nat.card_eq_fintype_card] at h1

theorem pos_zero (N : Type) [AddCommGroup N] [Module ℝ N]
    (B : N →ₗ[ℝ] N →ₗ[ℝ] ℝ) (h : N) (ι : Type) (C : ι → N)
    (hC : ∀ i, 0 < B h (C i)) (p : ι →₀ ℝ) (hp : ∀ i, 0 ≤ p i)
    (h0 : Finsupp.linearCombination ℝ C p = 0) : p = 0 := by
  have h1 : B h (Finsupp.linearCombination ℝ C p) = 0 := by rw [h0, map_zero]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h1
  simp only [map_smul, smul_eq_mul] at h1
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hp i) (hC i).le)] at h1
  ext i
  by_cases hi : i ∈ p.support
  · exact (mul_eq_zero.1 (h1 i hi)).resolve_right (hC i).ne'
  · simpa using hi

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_439499.main := by
  intro N _ _ _ B _ h hh ι C
  refine ⟨OMA_Helpers.part1 N B h hh ι C, ?_⟩
  intro H _ hodge hHC hij hpos
  have key : ∀ a : ι →₀ ℝ, a ≠ 0 →
      B (Finsupp.linearCombination ℝ C a) (Finsupp.linearCombination ℝ C a) < 0 := by
    have hperp : ∀ a : ι →₀ ℝ, B H (Finsupp.linearCombination ℝ C a) = 0 := by
      intro a
      simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, hHC]
    intro a ha
    refine hodge _ (hperp a) ?_
    intro hx
    apply ha
    let p : ι →₀ ℝ := a.mapRange (fun t => max t 0) (by simp)
    let q : ι →₀ ℝ := a.mapRange (fun t => max (-t) 0) (by simp)
    have hp : ∀ i, p i = max (a i) 0 := fun i => by simp [p]
    have hq : ∀ i, q i = max (-a i) 0 := fun i => by simp [q]
    have hp0 : ∀ i, 0 ≤ p i := fun i => by rw [hp]; exact le_max_right _ _
    have hq0 : ∀ i, 0 ≤ q i := fun i => by rw [hq]; exact le_max_right _ _
    have hapq : a = p - q := by
      ext i
      rw [Finsupp.sub_apply, hp, hq]
      rcases le_total (a i) 0 with h1 | h1
      · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    have hpq : ∀ i, p i * q i = 0 := by
      intro i
      rw [hp, hq]
      rcases le_total (a i) 0 with h1 | h1
      · rw [max_eq_right h1, zero_mul]
      · rw [max_eq_right (a := -a i) (by linarith), mul_zero]
    have heq : Finsupp.linearCombination ℝ C p = Finsupp.linearCombination ℝ C q := by
      rw [hapq, map_sub] at hx
      exact sub_eq_zero.1 hx
    have hnn : 0 ≤ B (Finsupp.linearCombination ℝ C p) (Finsupp.linearCombination ℝ C q) := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        Finsupp.sum, map_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases e : i = j
      · subst e
        have := hpq i
        apply le_of_eq
        linear_combination (-(B (C i) (C i))) * this
      · have := hij i j e
        have := hp0 i
        have := hq0 j
        positivity
    have hy : Finsupp.linearCombination ℝ C p = 0 := by
      by_contra hne
      have := hodge _ (hperp p) hne
      rw [← heq] at hnn
      linarith
    have p0 := OMA_Helpers.pos_zero N B h ι C hpos p hp0 hy
    have q0 := OMA_Helpers.pos_zero N B h ι C hpos q hq0 (heq ▸ hy)
    rw [hapq, p0, q0, sub_zero]
  exact ⟨key, (OMA_Helpers.part1 N B h hh ι C key).2⟩
