import OMAStatements.S_mo_470520
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470520.main) := by
  intro h
  obtain ⟨μ, h0, -, hf⟩ := h (Bool × Bool) (fun p => if p = (false, false) then 0 else 1)
    (by intro a b hab; rcases a with ⟨_|_, _|_⟩ <;> rcases b with ⟨_|_, _|_⟩ <;> simp_all [Prod.le_def] <;> exact absurd hab (by decide))
    (by intro p; split_ifs <;> norm_num) (by intro p; split_ifs <;> norm_num) (by show (if ((true,true):Bool×Bool) = (false,false) then (0:ℝ) else 1) = 1; simp)
  have e1 := hf (false, false)
  have e2 := hf (true, false)
  have e3 := hf (false, true)
  have e4 := hf (true, true)
  have f1 : (Finset.univ.filter (fun q : Bool × Bool => q ≤ (false, false))) = {(false,false)} := by decide
  have f2 : (Finset.univ.filter (fun q : Bool × Bool => q ≤ (true, false))) = {(false,false),(true,false)} := by decide
  have f3 : (Finset.univ.filter (fun q : Bool × Bool => q ≤ (false, true))) = {(false,false),(false,true)} := by decide
  have f4 : (Finset.univ.filter (fun q : Bool × Bool => q ≤ (true, true))) = {(false,false),(true,false),(false,true),(true,true)} := by decide
  rw [f1] at e1
  rw [f2] at e2
  rw [f3] at e3
  rw [f4] at e4
  simp [Finset.sum_insert] at e1 e2 e3 e4
  linarith [h0 (true, true)]
