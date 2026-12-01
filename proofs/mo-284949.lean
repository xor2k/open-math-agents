import OMAStatements.S_mo_284949

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_284949.main := by
  intro n Ω hΩ
  constructor
  · classical
    intro p _ u d hu
    let v := (↑p : Set _).piecewise d u
    refine ⟨v, ?_, ?_, ?_⟩
    · -- adapted from `measurable_spike` in proofs/mse-3543357.lean
      refine hu.measurable_of_countable_ne (p.countable_toSet.mono ?_)
      intro x hx
      by_contra hx'
      exact hx (Set.piecewise_eq_of_notMem _ _ _ hx').symm
    · -- adapted from `hae` in proofs/mo-467184.lean
      filter_upwards [p.countable_toSet.ae_notMem (volume.restrict Ω)] with x hx
      exact Set.piecewise_eq_of_notMem _ _ _ hx
    · intro x hx
      exact Set.piecewise_eq_of_mem _ _ _ hx
  · intro u v hu hv huv
    exact Measure.eqOn_open_of_ae_eq huv hΩ hu hv
