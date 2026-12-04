import OMAStatements.S_mo_185741

open OMA.S_mo_185741

theorem OMA.solution : type_of% @OMA.S_mo_185741.main := by
  try dsimp only
  intro M _ _ _ _ _ _ hgen N hclosed
  letI : TopologicalSpace (PowerSeries (ZMod 2)) := coeffTopology
  have hmk : Continuous (PowerSeries.mk (R := ZMod 2)) := by
    change @Continuous (ℕ → ZMod 2) (PowerSeries (ZMod 2)) inferInstance
      (TopologicalSpace.induced
        (fun (f : PowerSeries (ZMod 2)) (n : ℕ) => PowerSeries.coeff n f)
        (inferInstance : TopologicalSpace (ℕ → ZMod 2)))
      (PowerSeries.mk (R := ZMod 2))
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro n
    simpa only [Function.comp_apply, PowerSeries.coeff_mk] using
      (continuous_apply n : Continuous (fun c : ℕ → ZMod 2 => c n))
  have hsurj : Function.Surjective (PowerSeries.mk (R := ZMod 2)) := by
    intro f
    refine ⟨fun n => PowerSeries.coeff n f, ?_⟩
    apply PowerSeries.ext
    intro n
    exact PowerSeries.coeff_mk n _
  letI : CompactSpace (PowerSeries (ZMod 2)) := by
    refine ⟨?_⟩
    rw [← Set.range_eq_univ.mpr hsurj]
    exact isCompact_range hmk
  obtain ⟨s, hs⟩ := hgen
  have hspan : (Submodule.span (PowerSeries (ZMod 2)) (↑s : Set M)).FG :=
    ⟨s, rfl⟩
  have hspanClosed :
      IsClosed (Submodule.span (PowerSeries (ZMod 2)) (↑s : Set M) : Set M) :=
    (Submodule.isCompact_of_fg hspan).isClosed
  rw [hspanClosed.closure_eq] at hs
  letI : Module.Finite (PowerSeries (ZMod 2)) M :=
    ⟨⟨s, Submodule.coe_eq_univ.mp hs⟩⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := (IsNoetherian.noetherian N : N.FG)
  refine ⟨t, ?_⟩
  rw [ht, hclosed.closure_eq]
