import OMAStatements.S_mo_298674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298674.main := by
  intro D V W _ _ _ _ F σ δ t hex hlift hinj hobs ht P
  have hc : (2 * t - 1) ≠ 0 := by
    intro h
    apply ht
    linear_combination h / 2
  have key : ∀ n, P ∈ F n → P ∈ F 0 := by
    intro n
    induction n with
    | zero => exact fun h => h
    | succ n ih =>
      intro h
      apply ih
      apply hlift n P h
      apply hinj n
      rw [map_zero]
      exact (smul_eq_zero.mp (hobs n P h)).resolve_left hc
  obtain ⟨n, hn⟩ := hex P
  exact key n hn
