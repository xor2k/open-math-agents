import OMAStatements.S_mo_144256
import Mathlib

open MatrixGroups

namespace OMA_Helpers

lemma rank_ne_zero_even {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    Module.rank ℂ (ModularForm 𝒮ℒ (k : ℤ)) ≠ 0 := by
  rw [ModularForm.rank_eq_one_add_rank_cuspForm hk hk2]
  intro h
  have := (add_eq_zero.mp h).1
  exact one_ne_zero this

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_144256.main := by
  refine ⟨fun k hk => ⟨by positivity, ?_, ?_⟩, ?_⟩
  · constructor
    · intro h
      by_contra hc
      push_neg at hc
      have he : Even k := by simpa using hc.2
      have h3 : 3 ≤ k := by
        obtain ⟨r, hr⟩ := he
        omega
      exact OMA_Helpers.rank_ne_zero_even h3 he h
    · rintro (rfl | ho)
      · exact ModularForm.levelOne_weight_two_rank_zero
      · exact ModularForm.levelOne_odd_weight_rank_zero (ho.natCast (R := ℤ))
  · exact OMA_Helpers.rank_ne_zero_even (by omega) ⟨6 * k, by ring⟩
  · intro n m a ha deg hpos
    simp only [deg] at hpos ⊢
    by_cases hm : ∃ i, m i ≠ 0
    · obtain ⟨i, hi⟩ := hm
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ (m j : ℚ) / (a j : ℚ) := fun j _ => by positivity
      have h1 := Finset.single_le_sum hnn (Finset.mem_univ i)
      have ha1 : (1 : ℚ) ≤ a i := by exact_mod_cast (ha i).1
      have ha6 : (a i : ℚ) ≤ 6 := by exact_mod_cast (ha i).2
      have hm1 : (1 : ℚ) ≤ m i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
      have : 1 / 6 ≤ (m i : ℚ) / (a i : ℚ) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      linarith
    · push_neg at hm
      simp [hm] at hpos
