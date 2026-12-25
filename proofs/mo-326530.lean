import OMAStatements.S_mo_326530
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326530.main := by
  intro A F B _ _ _ ψ φ δ i h1 h2 h3
  have hmem : ∀ a, a ∈ (ψ - AddMonoidHom.id A).range ↔ δ a = 0 := by
    intro a
    rw [h1, AddMonoidHom.mem_range]
    simp
  let d : (A ⧸ (ψ - AddMonoidHom.id A).range) →+ F :=
    QuotientAddGroup.lift _ δ (fun a ha => (hmem a).1 ha)
  have hd : ∀ a : A, d (a : A ⧸ (ψ - AddMonoidHom.id A).range) = δ a := fun a => rfl
  have hinj : Function.Injective d := by
    rw [injective_iff_map_eq_zero]
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H a =>
      intro h
      exact (QuotientAddGroup.eq_zero_iff a).2 ((hmem a).2 h)
  have hid : ∀ q, i (d q) = 0 := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H a => exact (h2 _).2 ⟨a, rfl⟩
  choose s hs using fun b : {b // φ b = b} => (h3 b.1).1 b.2
  refine ⟨Equiv.ofBijective (fun p => d p.1 + s p.2) ⟨?_, ?_⟩⟩
  · rintro ⟨q, b⟩ ⟨q', b'⟩ h
    have h : d q + s b = d q' + s b' := h
    have hb : b = b' := by
      have := congrArg i h
      rw [map_add, map_add, hid, hid, hs, hs, zero_add, zero_add] at this
      exact Subtype.ext this
    subst hb
    rw [hinj (add_right_cancel h)]
  · intro f
    let b : {b // φ b = b} := ⟨i f, (h3 _).2 ⟨f, rfl⟩⟩
    have h0 : i (f - s b) = 0 := by
      rw [map_sub, hs, sub_self]
    obtain ⟨a, ha⟩ := (h2 _).1 h0
    refine ⟨((a : A ⧸ (ψ - AddMonoidHom.id A).range), b), ?_⟩
    change δ a + s b = f
    rw [ha, sub_add_cancel]
