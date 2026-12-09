import OMAStatements.S_arxiv_2008_13423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13423.main := by
  intro G _ A B H hA hAB hsup hBH hcomm
  have := hA
  have dec : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b := by
    intro g
    have : g ∈ (A ⊔ B : Subgroup G) := by rw [hsup]; trivial
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at this
    obtain ⟨a, ha, b, hb, rfl⟩ := this
    exact ⟨a, ha, b, hb, rfl⟩
  have cin : ∀ b ∈ B, ∀ h : G, h ∈ H ⊓ A → b * h * b⁻¹ ∈ H ⊓ A := by
    intro b hb h hh
    have hb' := hBH hb
    exact ⟨H.mul_mem (H.mul_mem hb' hh.1) (H.inv_mem hb'), hA.conj_mem _ hh.2 b⟩
  have ciff : ∀ b ∈ B, ∀ h : G, h ∈ H ⊓ A ↔ b * h * b⁻¹ ∈ H ⊓ A := by
    intro b hb h
    refine ⟨cin b hb h, fun h2 => ?_⟩
    have := cin b⁻¹ (B.inv_mem hb) _ h2
    simpa [mul_assoc] using this
  have key : ∀ b ∈ B, ∀ x : G, x ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A →
      b * x * b⁻¹ ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A := by
    intro b hb x hx
    refine ⟨?_, hA.conj_mem _ hx.2 b⟩
    refine Subgroup.mem_normalizer_iff.mpr ?_
    intro h
    have h1 := (Subgroup.mem_normalizer_iff.mp hx.1) (b⁻¹ * h * b)
    have e : b * x * b⁻¹ * h * (b * x * b⁻¹)⁻¹ = b * (x * (b⁻¹ * h * b) * x⁻¹) * b⁻¹ := by group
    rw [e, ← ciff b hb, ← h1]
    have := ciff b⁻¹ (B.inv_mem hb) h
    simpa using this
  have fwd : ∀ x ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A, ∀ h ∈ H,
      x * h * x⁻¹ ∈ H := by
    intro x hx h hh
    obtain ⟨a, ha, b, hb, rfl⟩ := dec h
    have haH : a ∈ H := by
      have := H.mul_mem hh (H.inv_mem (hBH hb))
      simpa using this
    have h1 : x * a * x⁻¹ ∈ H ⊓ A :=
      (Subgroup.mem_normalizer_iff.mp hx.1 a).mp ⟨haH, ha⟩
    have e : x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹ * b⁻¹) * b := by group
    rw [e]
    exact H.mul_mem (H.mul_mem h1.1 (hcomm x hx b hb)) (hBH hb)
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    refine Subgroup.mem_normalizer_iff.mpr ?_
    intro x
    refine ⟨key b hb x, fun h2 => ?_⟩
    have := key b⁻¹ (B.inv_mem hb) _ h2
    simpa [mul_assoc] using this
  · rw [eq_bot_iff, ← hAB]
    exact inf_le_inf_right _ inf_le_right
  · apply le_antisymm
    · intro g hg
      obtain ⟨a, ha, b, hb, rfl⟩ := dec g
      have haN : a ∈ Subgroup.normalizer (H : Set G) := by
        have := (Subgroup.normalizer (H : Set G)).mul_mem hg
          ((Subgroup.normalizer (H : Set G)).inv_mem (Subgroup.le_normalizer (hBH hb)))
        simpa using this
      have : a ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A := by
        refine ⟨?_, ha⟩
        refine Subgroup.mem_normalizer_iff.mpr ?_
        intro h
        constructor
        · intro hh
          exact ⟨(Subgroup.mem_normalizer_iff.mp haN h).mp hh.1, hA.conj_mem _ hh.2 a⟩
        · intro hh
          exact ⟨(Subgroup.mem_normalizer_iff.mp haN h).mpr hh.1, by
            have := hA.conj_mem _ hh.2 a⁻¹
            simpa [mul_assoc] using this⟩
      exact Subgroup.mul_mem_sup this hb
    · apply sup_le
      · intro x hx
        refine Subgroup.mem_normalizer_iff.mpr ?_
        intro h
        refine ⟨fwd x hx h, fun h2 => ?_⟩
        have hx' : x⁻¹ ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A :=
          Subgroup.inv_mem _ hx
        have := fwd x⁻¹ hx' _ h2
        simpa [mul_assoc] using this
      · exact fun b hb => Subgroup.le_normalizer (hBH hb)
