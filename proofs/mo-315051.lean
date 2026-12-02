import OMAStatements.S_mo_315051
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315051.main := by
  intro K hc hn s hs
  have key : ∀ (i : ℕ) (n : ℕ), @MeasurableSet ℝ (MeasurableSpace.generateFrom OMA.S_mo_315051.jordan) (s ∩ (K i ∩ Set.Icc (-(n:ℝ)) n)) := by
    intro i n
    apply MeasurableSpace.measurableSet_generateFrom
    have hC : IsClosed (K i ∩ Set.Icc (-(n:ℝ)) n) := (hc i).inter isClosed_Icc
    have hsub : s ∩ (K i ∩ Set.Icc (-(n:ℝ)) n) ⊆ K i ∩ Set.Icc (-(n:ℝ)) n := Set.inter_subset_right
    refine ⟨?_, ?_⟩
    · exact (Metric.isBounded_Icc _ _).subset (hsub.trans Set.inter_subset_right)
    · apply MeasureTheory.measure_mono_null _ (show MeasureTheory.volume (K i) = 0 from hn i)
      intro x hx
      have := frontier_subset_closure hx
      exact (closure_minimal hsub hC this).1
  have : s = ⋃ (i : ℕ) (n : ℕ), s ∩ (K i ∩ Set.Icc (-(n:ℝ)) n) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hx)
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨i, n, hx, hi, by constructor <;> linarith [abs_le.mp hn]⟩
    · rintro ⟨i, n, hx, -⟩; exact hx
  rw [this]
  exact @MeasurableSet.iUnion ℝ ℕ (MeasurableSpace.generateFrom OMA.S_mo_315051.jordan) _ _ fun i => @MeasurableSet.iUnion ℝ ℕ (MeasurableSpace.generateFrom OMA.S_mo_315051.jordan) _ _ fun n => key i n
