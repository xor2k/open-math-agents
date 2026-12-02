import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1
import Mathlib

/-! The fixed prime-factor count theorem of Subbarao and Warren gives a uniform bound
on the exponent of two when the number of prime factors is at most sixteen. -/

/-- Bounded prime-factor counts give a finite set of possible 2-adic valuations. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1.H1 := by
  -- The finite union over prime-factor counts is also used in Erdos1052.erdos_1052.R5.H2.R4.H1.
  have hfinite :
      (⋃ k ∈ Set.Iic (16 : ℕ),
        {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}).Finite :=
    (Set.finite_Iic _).biUnion fun k _ =>
      OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hfinite.image (padicValNat 2)).bddAbove
  refine ⟨A, fun n hn hcard => ?_⟩
  have hnmem : n ∈ ⋃ k ∈ Set.Iic (16 : ℕ),
      {m | Erdos1052.IsUnitaryPerfect m ∧ m.primeFactors.card = k} :=
    Set.mem_biUnion (Set.mem_Iic.mpr hcard) ⟨hn, rfl⟩
  have hval : padicValNat 2 n ≤ A := hA ⟨n, hnmem, rfl⟩
  intros
  exact hval
