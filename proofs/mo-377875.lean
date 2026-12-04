import OMAStatements.S_mo_377875

open OMA.S_mo_377875

universe u

abbrev omaTrivialAction (G X : Type u) [Group G] : MulAction G X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def omaTrivialEquiv (G X : Type u) [Group G] :
    @MulAction.orbitRel.Quotient G X _ (omaTrivialAction G X) ≃ X := by
  letI : MulAction G X := omaTrivialAction G X
  refine
    { toFun := Quotient.lift id ?_
      invFun := Quotient.mk _
      left_inv := ?_
      right_inv := fun _ => rfl }
  · intro x y h
    change (MulAction.orbitRel G X).r x y at h
    first
    | change ∃ g : G, g • x = y at h
      obtain ⟨g, hg⟩ := h
      exact hg
    | change ∃ g : G, g • y = x at h
      obtain ⟨g, hg⟩ := h
      exact hg.symm
    | unfold MulAction.orbitRel at h
      trace_state
  · intro q
    refine Quotient.inductionOn q ?_
    intro x
    rfl

lemma omaRegularSubsingleton (G : Type u) [Group G] :
    Subsingleton (MulAction.orbitRel.Quotient G G) := by
  constructor
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  apply Quotient.sound
  change (MulAction.orbitRel G G).r x y
  first
  | exact ⟨y * x⁻¹, by change (y * x⁻¹) * x = y; simp [mul_assoc]⟩
  | exact ⟨x * y⁻¹, by change (x * y⁻¹) * y = x; simp [mul_assoc]⟩
  | unfold MulAction.orbitRel
    trace_state

theorem OMA.solution : type_of% @OMA.S_mo_377875.main := by
  intro A cls separates h
  obtain ⟨Q, hQ⟩ := h
  let G := ULift (Multiplicative (ZMod 2))
  have h₁ := @hQ G inferInstance (omaTrivialAction G G)
  have h₂ := @hQ G inferInstance (inferInstance : MulAction G G)
  have hc : Nat.card G = 2 := by
    rw [Nat.card_congr Equiv.ulift]
    change Nat.card (ZMod 2) = 2
    simp
  have ht := Nat.card_congr (omaTrivialEquiv G G)
  letI := omaRegularSubsingleton G
  letI : Unique (MulAction.orbitRel.Quotient G G) :=
    ⟨⟨Quotient.mk _ 1⟩, fun _ => Subsingleton.elim _ _⟩
  have hr : Nat.card (MulAction.orbitRel.Quotient G G) = 1 := Nat.card_unique
  refine @separates _ _ inferInstance inferInstance ?_ (h₁.symm.trans h₂)
  rw [ht, hc, hr]
  decide
