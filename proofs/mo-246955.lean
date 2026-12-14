import OMAStatements.S_mo_246955

open OMA.S_mo_246955 OrderDual

namespace ProductRO

variable {P : Type} [PartialOrder P]

lemma changeLevel (V : RegularOpens (P × ℕᵒᵈ)) {p : P} {i j : ℕᵒᵈ}
    (h : (p, i) ∈ V.val) : (p, j) ∈ V.val := by
  apply V.property.2
  rintro ⟨q, k⟩ hq
  exact ⟨(q, k ⊓ i), ⟨le_rfl, inf_le_left⟩,
    V.property.1 _ h _ ⟨hq.1, inf_le_right⟩⟩

def cylinder (U : RegularOpens P) : RegularOpens (P × ℕᵒᵈ) := by
  refine ⟨{x | x.1 ∈ U.val}, ?_, ?_⟩
  · intro x hx y hy
    exact U.property.1 x.1 hx y.1 hy.1
  · intro x hd
    apply U.property.2 x.1
    intro q hq
    obtain ⟨r, hr, hU⟩ := hd (q, x.2) ⟨hq, le_rfl⟩
    exact ⟨r.1, hr.1, hU⟩

def slice (V : RegularOpens (P × ℕᵒᵈ)) : RegularOpens P := by
  refine ⟨{p | (p, toDual 0) ∈ V.val}, ?_, ?_⟩
  · intro p hp q hq
    exact V.property.1 (p, toDual 0) hp (q, toDual 0) ⟨hq, le_rfl⟩
  · intro p hd
    apply V.property.2 (p, toDual 0)
    rintro ⟨q, k⟩ hq
    obtain ⟨r, hr, hV⟩ := hd q hq.1
    exact ⟨(r, k), ⟨hr, le_rfl⟩, changeLevel V (i := toDual 0) hV⟩

def iso (P : Type) [PartialOrder P] :
    RegularOpens P ≃o RegularOpens (P × ℕᵒᵈ) where
  toFun := cylinder
  invFun := slice
  left_inv := fun _ => rfl
  right_inv := by
    intro V
    apply Subtype.ext
    ext ⟨p, i⟩
    change (p, toDual 0) ∈ V.val ↔ (p, i) ∈ V.val
    exact ⟨changeLevel V, changeLevel V⟩
  map_rel_iff' := by
    intro U V
    change (cylinder U).val ⊆ (cylinder V).val ↔ U.val ⊆ V.val
    constructor
    · intro h p hp
      exact h (a := (p, toDual 0)) hp
    · intro h x hx
      exact h (a := x.1) hx

end ProductRO

theorem OMA.solution : type_of% @OMA.S_mo_246955.main := by
  intro P inst hP
  obtain ⟨p⟩ := hP
  refine ⟨P × ℕᵒᵈ, inferInstance, ⟨ProductRO.iso P⟩, ?_⟩
  intro hc
  obtain ⟨q, hq⟩ := hc (fun n => (p, toDual n))
    (fun n => ⟨le_rfl, toDual_le_toDual.mpr (Nat.le_succ n)⟩)
  exact Nat.not_succ_le_self (ofDual q.2) (hq (ofDual q.2 + 1)).2
