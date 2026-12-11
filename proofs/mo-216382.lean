import OMAStatements.S_mo_216382
import Mathlib.Tactic.Ring

namespace OMA.S_mo_216382

private theorem neg_add_right (G : AbGrp) (a b : G.Carrier) :
    G.neg a = G.add (G.neg (G.add a b)) b := by
  have hc : G.add (G.add a b) (G.neg a) = b := by
    rw [G.add_comm a b, G.add_assoc, G.add_neg, G.add_comm b G.zero, G.zero_add]
  calc
    G.neg a = G.add (G.neg (G.add a b)) (G.add (G.add a b) (G.neg a)) := by
      rw [← G.add_assoc, G.add_comm (G.neg (G.add a b)) (G.add a b),
        G.add_neg, G.zero_add]
    _ = G.add (G.neg (G.add a b)) b := by rw [hc]

end OMA.S_mo_216382

open OMA.S_mo_216382 in
theorem OMA.solution : type_of% @OMA.S_mo_216382.main := by
  constructor
  · intro B
    have hC : B.sigmaStarC = B.A1Xtilde.add (B.jPush B.xi)
        (B.A1Xtilde.smul B.degN (B.jPush B.fE)) := by
      rw [B.sigmaStarC_eq, B.c1Q_eq, B.jPush_add, B.jPush_smul]
    have hE2 : B.E2 = B.A1Xtilde.add (B.A1Xtilde.neg B.sigmaStarC)
        (B.A1Xtilde.smul B.degN (B.jPush B.fE)) := by
      rw [B.E2_eq, B.jPush_neg, hC]
      exact neg_add_right _ _ _
    refine ⟨hE2, ?_, ?_, ?_⟩
    · rw [hC, B.intE_add, B.intE_jPush_xi, B.intE_smul, B.intE_jPush_fE]
      ring
    · rw [B.E2_eq, B.jPush_neg, B.intE_neg, B.intE_jPush_xi]
    · intro dC
      constructor
      · rw [hE2, B.intPullDiv_add, B.intPullDiv_neg, B.intPullDiv_sigmaStarC,
          B.intPullDiv_smul, B.intPullDiv_f, mul_zero, add_zero]
      · constructor
        · rw [B.intE_smul, B.intE_jPush_fE]
          ring
        · rw [B.intPullDiv_smul, B.intPullDiv_f, mul_zero]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    all_goals
      first
      | intro h
        have hf : (1 : Int) = 0 := congrArg ChowBlLineP3.cf h
        exact Int.one_ne_zero hf
      | intros
        simp only [blAdd, blNeg, blMul, blZero, blOne, ChowBlLineP3.mk.injEq]
        repeat' apply And.intro
        all_goals ring
