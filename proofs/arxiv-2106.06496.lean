import OMAStatements.S_arxiv_2106_06496
import Mathlib

open OMA.S_arxiv_2106_06496

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06496.main := by
  intro V A src dst h a b hsrc hdst
  obtain ⟨C, ha⟩ := h a
  rw [Set.mem_range] at ha
  obtain ⟨i, hi⟩ := ha
  have hb_src : src b ∈ Set.range C.vertex := by
    rw [Set.mem_range]
    refine ⟨i, ?_⟩
    calc
      C.vertex i = src (C.arrow i) := (C.source i).symm
      _ = src a := congrArg src hi
      _ = src b := hsrc
  have hb_dst : dst b ∈ Set.range C.vertex := by
    rw [Set.mem_range]
    refine ⟨finRotate C.length i, ?_⟩
    calc
      C.vertex (finRotate C.length i) = dst (C.arrow i) := (C.target i).symm
      _ = dst a := congrArg dst hi
      _ = dst b := hdst
  have hb : b ∈ Set.range C.arrow := C.full b hb_src hb_dst
  rw [Set.mem_range] at hb
  obtain ⟨j, hj⟩ := hb
  have hij : i = j := by
    apply C.vertex.injective
    calc
      C.vertex i = src (C.arrow i) := (C.source i).symm
      _ = src a := congrArg src hi
      _ = src b := hsrc
      _ = src (C.arrow j) := (congrArg src hj).symm
      _ = C.vertex j := C.source j
  calc
    a = C.arrow i := hi.symm
    _ = C.arrow j := congrArg C.arrow hij
    _ = b := hj
