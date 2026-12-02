import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
  dsimp only
  intro h ε δ hε _ hδ _
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hε hδ)
  have hthreshold : 1 / ((m : ℝ) + 3) ≤ min ε δ := by
    calc
      1 / ((m : ℝ) + 3) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ min ε δ := hm.le
  obtain ⟨hεm, hδm⟩ := le_min_iff.mp hthreshold
  obtain ⟨r, hr⟩ := h m
  refine ⟨1 / ((r : ℚ) + 1), by positivity, ?_⟩
  intro q s _ hs c
  have hq : q = 2 ^ s := by
    simpa only [Fintype.card_fin, Fintype.card_fun, ZMod.card] using Fintype.card_congr c
  subst q
  obtain ⟨k, g, hg, hgap⟩ := hr s hs c
  refine ⟨k, g, hg, ?_⟩
  intro z
  constructor
  · intro hgood
    push_cast at hgood
    obtain ⟨a, ha⟩ := (hgap z).1 hgood
    exact ⟨a, (sub_le_sub_left hδm 1).trans ha⟩
  · intro hbad a
    exact ((hgap z).2 hbad a).trans hεm
