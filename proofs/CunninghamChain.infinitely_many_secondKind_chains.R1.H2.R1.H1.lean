import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1
import Mathlib

/-! Along the residue class `p = 6 m + 1` the second-kind recurrence `q ↦ 2 q - 1` has the
closed form `6 * 2 ^ i * m + 1`, since `2 (6 * 2 ^ i * m + 1) - 1 = 6 * 2 ^ (i+1) * m + 1`.
Hence each `m ≥ B` provided by the hypothesis yields a chain start `6 m + 1 > B`, so the set of
chain starts is unbounded and therefore infinite. -/

namespace CunninghamSecondKindClosedForm

lemma term_closed (m i : ℕ) :
    CunninghamChain.secondKindTerm (6 * m + 1) i = 6 * 2 ^ i * m + 1 := by
  induction i with
  | zero => simp [CunninghamChain.secondKindTerm]
  | succ i ih =>
    rw [CunninghamChain.secondKindTerm, ih, pow_succ]
    have : 2 * (6 * 2 ^ i * m + 1) = 6 * (2 ^ i * 2) * m + 1 + 1 := by ring
    omega

end CunninghamSecondKindClosedForm

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1 := by
  unfold OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1
  intro h k hk
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨m, hm, hp, hn⟩ := h k hk N
  refine ⟨6 * m + 1, ⟨by omega, ?_, ?_⟩, by omega⟩
  · intro i hi
    rw [CunninghamSecondKindClosedForm.term_closed]
    exact hp i hi
  · rw [CunninghamSecondKindClosedForm.term_closed]
    exact hn
