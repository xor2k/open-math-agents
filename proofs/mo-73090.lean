import OMAStatements.S_mo_73090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_73090.main := by
  intro H G D _ _ _ _ f q
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨B, hpos, hzero, hle⟩
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      exact ⟨f h, rfl⟩
    · rintro _ ⟨g, rfl⟩
      by_contra hg
      have h0 := hzero 1 g (by simpa using hg)
      have h1 := hle 1 g
      have h2 := hpos 1
      have h3 := hpos g
      linarith
  · intro he
    refine ⟨fun _ _ => 1, fun _ => one_pos, ?_, fun _ _ => by norm_num⟩
    intro g h hn
    exact absurd (he ▸ ⟨g⁻¹ * h, rfl⟩) hn
  · intro he g
    have hg : q g ∈ (q.comp f).range := he ▸ ⟨g, rfl⟩
    obtain ⟨h, hh⟩ := hg
    have hh' : q (f h) = q g := hh
    refine ⟨h, (f h)⁻¹ * g, ?_, by group⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, hh', inv_mul_cancel]
  · intro hf
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      exact ⟨f h, rfl⟩
    · rintro _ ⟨g, rfl⟩
      obtain ⟨h, k, hk, rfl⟩ := hf g
      refine ⟨h, ?_⟩
      rw [map_mul, MonoidHom.mem_ker.mp hk, mul_one]
      rfl
