import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1
import Mathlib

/-! Infinite maximum degree makes the bound automatic, and finite maximum degree bounds the
clique number under the strict inequality. -/

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1.H1 := by
  intro colorable V G hlt
  rcases eq_top_or_lt_top G.emaxDegree with htop | hfinite
  · simp [htop]
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfinite.ne
    obtain ⟨ω, hω⟩ := ENat.ne_top_iff_exists.mp (hlt.trans hfinite).ne
    rw [← hω, ← hd] at hlt ⊢
    have hωd : ω < d := ENat.natCast_lt_natCast.mp hlt
    have hχ := (colorable G ω d hω.symm hd.symm hωd).chromaticNumber_le
    calc
      2 * G.chromaticNumber ≤ 2 * (↑((ω + d + 2) / 2) : ℕ∞) := by gcongr
      _ ≤ (ω : ℕ∞) + d + 2 := by
        exact_mod_cast (show 2 * ((ω + d + 2) / 2) ≤ ω + d + 2 by omega)
