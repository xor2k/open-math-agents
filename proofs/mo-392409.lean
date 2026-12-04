import OMAStatements.S_mo_392409

open OMA.S_mo_392409

open Classical in
lemma mo392409_count_two (p : Fin 2 → Prop) :
    count p = (if p 0 then 1 else 0) + (if p 1 then 1 else 0) := by
  have hu : (Finset.univ : Finset (Fin 2)) = insert 0 (insert 1 ∅) := by decide
  unfold count
  rw [hu]
  by_cases h0 : p 0 <;> by_cases h1 : p 1 <;>
    simp only [Finset.filter_insert, Finset.filter_empty, h0, h1, if_true, if_false] <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392409.main) := by
  classical
  intro h
  let Y : ℝ → Fin 2 → ℝ := fun x w => if w = 0 then x - 1 else x + 1
  let a : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hmean (x : ℝ) : (∑ w, Y x w) / ((2 : ℕ) : ℝ) = x := by
    rw [Fin.sum_univ_two]
    simp [Y, hne]
  have hroot : ∃! x : ℝ, (∑ w, Y x w) / ((2 : ℕ) : ℝ) = 0 :=
    ⟨0, hmean 0, fun x hx => (hmean x).symm.trans hx⟩
  have ha : Summable (fun n => (a n)^2) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [a, hn]
  have hone (x : ℝ) : count (fun w => Y x w ≤ x) = 1 := by
    rw [mo392409_count_two]
    have hlt : x < x + 1 := by linarith
    have hle : x - 1 ≤ x := by linarith
    simp [Y, hne, hle, not_le.mpr hlt]
  obtain ⟨X, Z, hstart, hstep, hcdf⟩ := h 2 (by decide) Y 0 0 hroot a ha
  have hz := hcdf 0 0 0
  rw [hone] at hz
  simp [mo392409_count_two, hstart] at hz
  have hxne : X 1 0 ≠ X 1 1 := by
    intro heq
    have h0 := hstep 0 0
    have h1 := hstep 0 1
    simp [a, hstart] at h0 h1
    have hz' : Z 0 0 = Z 0 1 := by linarith
    rw [hz'] at hz
    by_cases hz1 : Z 0 1 ≤ 0 <;> norm_num [hz1] at hz
  have hlast := hcdf 1 (X 1 0) (X 1 0)
  rw [hone] at hlast
  have hfiber : count (fun w => X 1 w = X 1 0) = 1 := by
    rw [mo392409_count_two]
    simp [Ne.symm hxne]
  rw [hfiber, Nat.mul_one] at hlast
  omega
