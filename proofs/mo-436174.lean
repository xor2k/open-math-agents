import OMAStatements.S_mo_436174
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436174.main := by
  intro R _ a c u _ huc hau haa
  have key : u * (a * a) = a := by rw [haa, ← mul_assoc, huc, one_mul]
  refine ⟨u * a, ?_, fun x => ⟨?_, ?_⟩⟩
  · calc u * a * (u * a) = u * (a * u) * a := by simp only [mul_assoc]
      _ = u * (u * (a * a)) := by rw [hau]; simp only [mul_assoc]
      _ = u * a := by rw [key]
  · rintro ⟨y, rfl⟩
    exact ⟨u * y, by rw [← mul_assoc, hau]⟩
  · rintro ⟨y, rfl⟩
    refine ⟨a * y, ?_⟩
    calc u * a * (a * y) = u * (a * a) * y := by simp only [mul_assoc]
      _ = a * y := by rw [key]
