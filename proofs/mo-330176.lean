import OMAStatements.S_mo_330176
import Mathlib

open OMA.S_mo_330176 TopologicalSpace Topology Set
noncomputable section

/-- The heights along a strict chain of generalizations would strictly decrease. -/
private theorem noPrimeChain (R : Type) [CommRing R] [IsNoetherianRing R] :
    ¬ InfChain (PrimeSpectrum R) := by
  rintro ⟨f, hf⟩
  let height (n : ℕ) := Order.height (f n)
  apply not_strictAnti_of_wellFoundedLT height
  apply strictAnti_nat_of_succ_lt
  intro n
  apply Order.height_strictMono
  · exact lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr (hf n).1) (hf n).2
  · rw [← PrimeSpectrum.height_eq_orderHeight]
    exact Ideal.height_lt_top_of_isPrime

private abbrev UpperENat := WithUpper ℕ∞

private theorem upperSpecializes {x y : UpperENat} : x ⤳ y ↔ y ≤ x := by
  rw [specializes_iff_mem_closure, IsUpper.closure_singleton]
  rfl

/-- A neighborhood of the least point of a subset covers that subset. -/
private theorem upperNoetherian : NoetherianSpace UpperENat := by
  rw [noetherianSpace_iff_isCompact]
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact isCompact_empty
  · have wf : WellFounded ((· < ·) : UpperENat → UpperENat → Prop) :=
      (inferInstance : WellFoundedLT ℕ∞).wf
    obtain ⟨a, ha, hmin⟩ := wf.has_min s hs
    refine isCompact_iff_finite_subcover.mpr fun U hU hcover => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ha)
    refine ⟨{i}, fun x hx => ?_⟩
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self _, (upperSpecializes.mpr
      (le_of_not_gt (hmin x hx))).mem_open (hU i) hi⟩

private theorem upperQuasiSober : QuasiSober UpperENat := by
  let : CompleteLinearOrder UpperENat := inferInstanceAs (CompleteLinearOrder ℕ∞)
  constructor
  intro s hs hclosed
  rcases (IsUpper.isTopologicalSpace_basis sᶜ).mp hclosed.isOpen_compl with h | ⟨a, ha⟩
  · exact False.elim (hs.nonempty.ne_empty (compl_injective (h.trans compl_empty.symm)))
  · exact ⟨a, (IsUpper.closure_singleton a).trans (compl_injective ha)⟩

private theorem upperChain : InfChain UpperENat := by
  refine ⟨fun n => WithUpper.toUpper (n : ℕ∞), fun n => ?_⟩
  have h : WithUpper.toUpper (n : ℕ∞) < WithUpper.toUpper ((n + 1 : ℕ) : ℕ∞) :=
    WithUpper.toUpper_lt_toUpper.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))
  exact ⟨upperSpecializes.mpr h.le, h.ne.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_330176.main := by
  let : NoetherianSpace UpperENat := upperNoetherian
  let : QuasiSober UpperENat := upperQuasiSober
  refine ⟨noPrimeChain, UpperENat, inferInstance, ?_, upperNoetherian, upperChain, ?_⟩
  · exact {}
  · intro R _ _
    refine ⟨fun e => noPrimeChain R ?_⟩
    obtain ⟨f, hf⟩ := upperChain
    exact ⟨fun n => e.symm (f n), fun n =>
      ⟨(hf n).1.map e.continuous_symm, fun h => (hf n).2 (e.symm.injective h)⟩⟩
