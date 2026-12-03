import OMAReductions.R_opg_p_vs_np_R1
import Mathlib

/-! If the language `L` is accepted by a verifier whose accepted witnesses all have the exact
length `n ^ d + d`, then `L` has polynomially bounded witnesses (bound `X ^ d + d`), so `L` is in
the nondeterministic class; since `L` is not polynomial-time decidable, the two classes differ. -/

theorem OMA.solution : OMA.R_opg_p_vs_np_R1.H1 := by
  unfold OMA.R_opg_p_vs_np_R1.H1
  rintro ⟨d, R, L, hR, hlen, hL, hnot⟩ hEq
  apply hnot
  have hmem : L ∈ OMA.S_opg_p_vs_np.NPClass := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, fun x => ?_⟩
    rw [hL x]
    constructor
    · rintro ⟨w, hw, hr⟩
      exact ⟨w, by simp [hw], hr⟩
    · rintro ⟨w, _, hr⟩
      exact ⟨w, hlen x w hr, hr⟩
  rw [← hEq] at hmem
  exact hmem
