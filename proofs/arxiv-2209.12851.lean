import OMAStatements.S_arxiv_2209_12851
import Mathlib

open OMA.S_arxiv_2209_12851

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_12851.main := by
  intro n squares h
  induction h
  · simp
  · simp_all <;> omega
