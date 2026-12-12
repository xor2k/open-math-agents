import OMAStatements.S_mo_486425
import Mathlib.Tactic.Linarith

open OMA.S_mo_486425

theorem OMA.solution : type_of% @OMA.S_mo_486425.main := by
  constructor
  · intro N K k hKN M lam f hmono hf hK
    unfold kPointSum topKPointSum
    symm
    apply Finset.sum_subset
    · intro τ hτ
      obtain ⟨hu, hi, _⟩ := Finset.mem_filter.mp hτ
      exact Finset.mem_filter.mpr ⟨hu, hi⟩
    · intro τ hτ hout
      obtain ⟨hu, hi⟩ := Finset.mem_filter.mp hτ
      have hbad : ¬ ∀ r : Fin k, (τ r).val < K :=
        fun h => hout (Finset.mem_filter.mpr ⟨hu, hi, h⟩)
      obtain ⟨r, hr⟩ := not_forall.mp hbad
      have hle : (⟨K, hKN⟩ : Fin N) ≤ τ r := Nat.le_of_not_gt hr
      exact hf _ ⟨r, lt_of_le_of_lt (hmono hle) hK⟩
  · intro E T A L hT hA herr
    refine Metric.tendsto_atTop.mpr ?_
    intro ε hε
    have hp : 0 < ε / 3 := by linarith
    obtain ⟨K₀, h₀⟩ := herr _ hp
    obtain ⟨K₁, h₁⟩ := Metric.tendsto_atTop.mp hA _ hp
    let K := max K₀ K₁
    have ha : dist (A K) L < ε / 3 := h₁ K (le_max_right _ _)
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (hT K) _ hp
    refine ⟨n₀, fun n hn => ?_⟩
    have he : dist (E n) (T K n) ≤ ε / 3 := by
      rw [Real.dist_eq]
      exact h₀ K (le_max_left _ _) n
    have ht : dist (T K n) (A K) < ε / 3 := hn₀ n hn
    apply lt_of_le_of_lt (dist_triangle4 (E n) (T K n) (A K) L)
    linarith
