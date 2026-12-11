import OMAStatements.S_mo_34312

open LieAlgebra

namespace OMA.Helper

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]

def q (I : LieIdeal K L) : L →ₗ⁅K⁆ L ⧸ I :=
  { (LieSubmodule.Quotient.mk' I : L →ₗ[K] L ⧸ I) with
    map_lie' := fun {_ _} => rfl }

lemma q_apply (I : LieIdeal K L) (x : L) : q I x = LieSubmodule.Quotient.mk x := rfl

lemma q_surj (I : LieIdeal K L) : Function.Surjective (q I) :=
  LieSubmodule.Quotient.surjective_mk' I

lemma q_ker (I : LieIdeal K L) : (q I).ker = I := by
  ext x
  rw [LieHom.mem_ker, q_apply, LieSubmodule.Quotient.mk_eq_zero']

lemma map_D (I J : LieIdeal K L) (k : ℕ) :
    (derivedSeriesOfIdeal K L k J).map (q I) =
      derivedSeriesOfIdeal K (L ⧸ I) k (J.map (q I)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ,
      LieIdeal.map_bracket_eq _ (q_surj I), ih]

lemma ext_le [FiniteDimensional K L] (I J : LieIdeal K L) (hI : I ≤ radical K L)
    (h : J.map (q I) ≤ radical K (L ⧸ I)) : J ≤ radical K L := by
  rw [← LieIdeal.solvable_iff_le_radical] at hI h ⊢
  obtain ⟨n, hn⟩ := IsSolvable.solvable (R := K) (L := ↥(J.map (q I)))
  obtain ⟨m, hm⟩ := IsSolvable.solvable (R := K) (L := ↥I)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn hm
  have h1 : derivedSeriesOfIdeal K L n J ≤ I := by
    rw [← map_D, LieIdeal.map_eq_bot_iff, q_ker] at hn
    exact hn
  refine (LieAlgebra.isSolvable_iff K _).mpr ⟨m + n, ?_⟩
  rw [LieIdeal.derivedSeries_eq_bot_iff, derivedSeriesOfIdeal_add, eq_bot_iff, ← hm]
  exact derivedSeriesOfIdeal_le h1 le_rfl

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_34312.main := by
  intro K _ _ L _ _ _ I h0 hI
  have mem : ∀ k (x : L), x ∈ I (k + 1) ↔
      (LieSubmodule.Quotient.mk x : L ⧸ I k) ∈ LieIdeal.killingCompl K (L ⧸ I k) ⊤ := by
    intro k x
    rw [hI, LieIdeal.mem_killingCompl]
    constructor
    · intro h y _
      obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (I k) y
      rw [LieModule.traceForm_comm]
      exact h y
    · intro h y
      rw [LieModule.traceForm_comm]
      exact h _ (LieSubmodule.mem_top _)
  have mono : Monotone I := by
    refine monotone_nat_of_le_succ fun k x hx => ?_
    rw [mem]
    have : (LieSubmodule.Quotient.mk x : L ⧸ I k) = 0 :=
      LieSubmodule.Quotient.mk_eq_zero'.mpr hx
    rw [this]; exact zero_mem _
  have le : ∀ k, I k ≤ radical K L := by
    intro k
    induction k with
    | zero => rw [h0]; exact bot_le
    | succ k ih =>
      refine OMA.Helper.ext_le (I k) (I (k+1)) ih ?_
      rw [LieIdeal.map_le_iff_le_comap]
      intro x hx
      rw [mem] at hx
      exact killingCompl_top_le_radical (R := K) (L := L ⧸ I k) hx
  obtain ⟨N, hN'⟩ := WellFoundedGT.monotone_chain_condition (⟨I, mono⟩ : ℕ →o LieIdeal K L)
  have hN : ∀ m, N ≤ m → I N = I m := hN'
  have hK : LieAlgebra.IsKilling K (L ⧸ I N) := by
    constructor
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (I N) z
    have : x ∈ I (N + 1) := (mem N x).mpr hz
    rw [← hN (N+1) (by omega)] at this
    exact (LieSubmodule.mem_bot _).mpr (LieSubmodule.Quotient.mk_eq_zero'.mpr this)
  have hrad : radical K L ≤ I N := by
    have hs : LieAlgebra.IsSolvable ((radical K L).map (OMA.Helper.q (I N))) := by
      obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable (R := K) (L := ↥(radical K L))
      rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
      refine (LieAlgebra.isSolvable_iff K _).mpr ⟨n, ?_⟩
      rw [LieIdeal.derivedSeries_eq_bot_iff, ← OMA.Helper.map_D, hn]
      exact LieIdeal.map_eq_bot_iff.mpr bot_le
    have := HasTrivialRadical.eq_bot_of_isSolvable ((radical K L).map (OMA.Helper.q (I N)))
    rw [LieIdeal.map_eq_bot_iff, OMA.Helper.q_ker] at this
    exact this
  refine ⟨N, fun m hm => ?_, inferInstance⟩
  rw [← hN m hm]
  exact le_antisymm (le N) hrad
