import OMAStatements.S_mo_317039
import Mathlib.Topology.MetricSpace.PiNat

theorem OMA.solution : type_of% @OMA.S_mo_317039.main := by
  intro X _ _
  obtain ⟨φ, hφ⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  exact ⟨φ, hφ, isClosed_closure.isCompact⟩
