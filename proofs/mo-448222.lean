import OMAStatements.S_mo_448222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448222.main := by
  intro R _ ι S _ f P hP hcov hcompat
  let Q : Ideal R :=
    { carrier := {x | ∃ i, ∃ a : S i, f i a = x ∧ a ∈ P i}
      zero_mem' := by
        obtain ⟨i, _, _, _, _⟩ := hcov 0 0
        exact ⟨i, 0, map_zero _, (P i).zero_mem⟩
      add_mem' := by
        rintro x y ⟨j, c, hc, hcP⟩ ⟨k, d, hd, hdP⟩
        obtain ⟨i, a, b, ha, hb⟩ := hcov x y
        exact ⟨i, a + b, by rw [map_add, ha, hb],
          (P i).add_mem ((hcompat i j a c (ha.trans hc.symm)).2 hcP)
            ((hcompat i k b d (hb.trans hd.symm)).2 hdP)⟩
      smul_mem' := by
        rintro r x ⟨j, c, hc, hcP⟩
        obtain ⟨i, a, b, ha, hb⟩ := hcov r x
        exact ⟨i, a * b, by rw [map_mul, ha, hb, smul_eq_mul],
          (P i).mul_mem_left a ((hcompat i j b c (hb.trans hc.symm)).2 hcP)⟩ }
  have key : ∀ i (a : S i), f i a ∈ Q ↔ a ∈ P i := by
    intro i a
    constructor
    · rintro ⟨j, c, hc, hcP⟩
      exact (hcompat i j a c hc.symm).2 hcP
    · intro h
      exact ⟨i, a, rfl, h⟩
  refine ⟨Q, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro h
    obtain ⟨i, _, _, _, _⟩ := hcov 0 0
    have h1 : f i 1 ∈ Q := by rw [h]; trivial
    exact (hP i).ne_top ((Ideal.eq_top_iff_one _).2 ((key i 1).1 h1))
  · intro x y hxy
    obtain ⟨i, a, b, rfl, rfl⟩ := hcov x y
    rw [← map_mul, key] at hxy
    rw [key, key]
    exact (hP i).mem_or_mem hxy
  · intro i
    ext a
    exact key i a
  · rintro Q' ⟨_, hQ'⟩
    ext x
    obtain ⟨i, a, _, rfl, _⟩ := hcov x x
    rw [key, ← hQ' i, Ideal.mem_comap]
