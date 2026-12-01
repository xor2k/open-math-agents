import OMAStatements.S_mo_361197

open OMA.S_mo_361197
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_361197.main := by
  intro L R _ _ E w p q
  have cost_shift (M : L ≃ R) :
      cost (reduced w p q) M = cost w M - (∑ l, p l) - (∑ r, q r) := by
    simp only [cost, reduced, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp M q]
  refine ⟨cost_shift, ?_⟩
  rintro hnonneg ⟨M₀, hallowed₀, hzero₀⟩ M hallowed
  have edge_nonneg (N : L ≃ R) (hN : allowed E N) (l : L) :
      0 ≤ reduced w p q l (N l) :=
    hnonneg l (N l) (hN l)
  have cost_nonneg (N : L ≃ R) (hN : allowed E N) :
      0 ≤ cost (reduced w p q) N :=
    Finset.sum_nonneg fun l _ => edge_nonneg N hN l
  have cost_zero_iff (N : L ≃ R) (hN : allowed E N) :
      cost (reduced w p q) N = 0 ↔ ∀ l, reduced w p q l (N l) = 0 := by
    unfold cost
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun l _ => edge_nonneg N hN l)]
    simp only [Finset.mem_univ, true_implies]
  have cost_le_iff (N : L ≃ R) :
      cost (reduced w p q) M ≤ cost (reduced w p q) N ↔ cost w M ≤ cost w N := by
    simp only [cost_shift, sub_le_sub_iff_right]
  constructor
  · intro hoptimal
    have hle := (cost_le_iff M₀).mpr (hoptimal M₀ hallowed₀)
    rw [(cost_zero_iff M₀ hallowed₀).mpr hzero₀] at hle
    exact (cost_zero_iff M hallowed).mp (le_antisymm hle (cost_nonneg M hallowed))
  · intro hzero N hN
    apply (cost_le_iff N).mp
    rw [(cost_zero_iff M hallowed).mpr hzero]
    exact cost_nonneg N hN
