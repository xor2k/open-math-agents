import OMAStatements.S_mo_86597
import Mathlib

namespace H86597
theorem key (s : Set ℝ) (f : ℝ → ℝ) (hf : StrictConvexOn ℝ s f) (x y z : ℝ)
    (hx : x ∈ s ∧ f x = 0) (hy : y ∈ s ∧ f y = 0) (hz : z ∈ s ∧ f z = 0)
    (h1 : x < y) (h2 : y < z) : False := by
  have := hf.lt_on_openSegment hx.1 hz.1 (ne_of_lt (h1.trans h2)) (show y ∈ openSegment ℝ x z from by
    rw [openSegment_eq_Ioo (h1.trans h2)]; exact ⟨h1, h2⟩)
  rw [hx.2, hz.2, hy.2] at this
  simp at this
end H86597
theorem OMA.solution : type_of% @OMA.S_mo_86597.main := by
  intro s f hf
  by_contra h
  push Not at h
  have h3 : (3 : ℕ∞) ≤ {x | x ∈ s ∧ f x = 0}.encard := Order.add_one_le_of_lt h
  obtain ⟨t, ht, htc⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 htc
  have hx := ht (by simp : x ∈ ({x, y, z} : Set ℝ)); have hy := ht (by simp : y ∈ ({x, y, z} : Set ℝ)); have hz := ht (by simp : z ∈ ({x, y, z} : Set ℝ))
  rcases lt_or_gt_of_ne hxy with a | a <;> rcases lt_or_gt_of_ne hxz with b | b <;>
    rcases lt_or_gt_of_ne hyz with c | c
  all_goals first
    | exact H86597.key s f hf _ _ _ hx hy hz ‹_› ‹_›
    | exact H86597.key s f hf _ _ _ hx hz hy ‹_› ‹_›
    | exact H86597.key s f hf _ _ _ hy hx hz ‹_› ‹_›
    | exact H86597.key s f hf _ _ _ hy hz hx ‹_› ‹_›
    | exact H86597.key s f hf _ _ _ hz hx hy ‹_› ‹_›
    | exact H86597.key s f hf _ _ _ hz hy hx ‹_› ‹_›
    | linarith
