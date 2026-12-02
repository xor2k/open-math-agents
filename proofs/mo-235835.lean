import OMAStatements.S_mo_235835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235835.main := by
  intro G _ n f x
  have key : ∀ y, y ∈ (OMA.S_mo_235835.augIdeal G).map (Ideal.Quotient.mk (OMA.S_mo_235835.augIdeal G ^ n)) ↔ IsNilpotent y := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨b, hb, hba⟩
      refine ⟨n, ?_⟩
      rw [← hba, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hb n
    · rintro ⟨k, hk⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨0, Ideal.zero_mem _, ?_⟩
        rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
        rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      refine ⟨a, ?_, rfl⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
      have h1 : a ^ k ∈ OMA.S_mo_235835.augIdeal G := Ideal.pow_le_self hn.ne' hk
      rw [RingHom.mem_ker, map_pow] at h1
      rw [RingHom.mem_ker]
      exact IsNilpotent.eq_zero ⟨k, h1⟩
  rw [key, key]
  exact ⟨fun h => by simpa using h.map f.symm.toRingHom, fun h => h.map f.toRingHom⟩
