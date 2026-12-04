import OMAStatements.S_mo_32182

open OMA.S_mo_32182

theorem OMA.solution : type_of% @OMA.S_mo_32182.main := by
  intro A C δ Q R _hR
  constructor
  · intro h
    let γ : {p : A × A // R p.1 p.2} →
        Set ({l : C × C // Q l.1 l.2} × {p : A × A // R p.1 p.2}) :=
      fun p => {t | (t.1.val.1, t.2.val.1) ∈ δ p.val.1 ∧
        (t.1.val.2, t.2.val.2) ∈ δ p.val.2}
    refine ⟨γ, ?_, ?_⟩
    · intro p
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ht.1
      · rcases z with ⟨a, x'⟩
        intro hz
        obtain ⟨b, y', hy, hQ, hR⟩ := h p.property hz
        exact ⟨(⟨(a, b), hQ⟩, ⟨(x', y'), hR⟩), ⟨hz, hy⟩, rfl⟩
    · intro p z
      rintro ⟨t, ht, rfl⟩
      exact ht.2
  · rintro ⟨γ, h₁, h₂⟩ x y hxy a x' hx
    let p : {p : A × A // R p.1 p.2} := ⟨(x, y), hxy⟩
    change (a, x') ∈ δ p.val.1 at hx
    rw [← h₁ p] at hx
    obtain ⟨t, ht, he⟩ := hx
    change (t.1.val.1, t.2.val.1) = (a, x') at he
    have ha : t.1.val.1 = a := congrArg Prod.fst he
    have hx' : t.2.val.1 = x' := congrArg Prod.snd he
    refine ⟨t.1.val.2, t.2.val.2, h₂ p ⟨t, ht, rfl⟩, ?_, ?_⟩
    · rw [← ha]
      exact t.1.property
    · rw [← hx']
      exact t.2.property
