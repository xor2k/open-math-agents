import OMAStatements.S_mo_143778

/-!
Source: https://mathoverflow.net/questions/143778
Credit: @Kay0k1

Group-theoretic core of the Andre maximality result quoted in the question: if a normal subgroup H (the connected monodromy group) together with a commutative subgroup T (the Mumford-Tate torus of a CM point) generates G (the generic Mumford-Tate group), then the derived group of G lies in H; so if also H lies in the derived group, then H equals it (monodromy is maximal). Abstract groups only; algebraic groups, variations of Hodge structure, existence of CM points and the other maximality phenomena asked about are not formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_143778.main := by
  intro G _ H T hN hT hsup
  haveI := hN
  have dec : ∀ x : G, ∃ h ∈ H, ∃ t ∈ T, x = h * t := by
    intro x
    have hx : x ∈ ((H ⊔ T : Subgroup G) : Set G) := by
      rw [hsup]
      trivial
    rw [Subgroup.normal_mul] at hx
    obtain ⟨h, hh, t, ht, rfl⟩ := Set.mem_mul.mp hx
    exact ⟨h, hh, t, ht, rfl⟩
  have hle : commutator G ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨h1, hh1, t1, ht1, rfl⟩ := dec a
    obtain ⟨h2, hh2, t2, ht2, rfl⟩ := dec b
    have e1 : ((h1 : G) : G ⧸ H) = 1 := (QuotientGroup.eq_one_iff _).mpr hh1
    have e2 : ((h2 : G) : G ⧸ H) = 1 := (QuotientGroup.eq_one_iff _).mpr hh2
    have hc : ((t1 * t2 : G) : G ⧸ H) = ((t2 * t1 : G) : G ⧸ H) := by
      rw [hT t1 ht1 t2 ht2]
    rw [← QuotientGroup.eq_one_iff]
    simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv, e1, e2,
      one_mul] at hc ⊢
    rw [hc]
    group
  exact ⟨hle, fun h => le_antisymm h hle⟩
