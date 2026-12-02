import OMAStatements.S_mo_472149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π
  refine ((SimpleGraph.Iso.map π M).isAcyclic_iff).1 ?_
  intro v c hc
  have h1 := c.adj_snd hc.not_nil
  have h2 := (c.adj_penultimate hc.not_nil).symm
  exact hc.snd_ne_penultimate ((hM v).unique h1 h2)
