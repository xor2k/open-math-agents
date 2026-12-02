import OMAStatements.S_mo_475212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475212.main := by
  intro R _ hfg
  obtain ⟨N, hN⟩ : ∃ N : ℕ, nilradical R ^ N = ⊥ := by
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
      (I := nilradical R) (J := (⊥ : Ideal R)) le_rfl hfg
    exact ⟨k, le_bot_iff.mp hk⟩
  refine ⟨⟨N, hN⟩, ?_⟩
  have hbot : ∀ n, N ≤ n → (nilradical R ^ n • (⊤ : Submodule R R)) = ⊥ := by
    intro n hn
    show (nilradical R ^ n) • (⊤ : Ideal R) = ⊥
    rw [smul_eq_mul, Ideal.mul_top]
    exact le_bot_iff.mp ((Ideal.pow_le_pow_right hn).trans hN.le)
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have := hx N
    rw [hbot N le_rfl, SModEq.zero] at this
    simpa using this
  · intro f hf
    refine ⟨f N, fun n => ?_⟩
    rcases le_total n N with h | h
    · exact hf h
    · rw [hbot n h]
      have := hf (m := N) (n := n) h
      rw [hbot N le_rfl] at this
      exact this.symm
