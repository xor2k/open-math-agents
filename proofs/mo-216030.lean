import OMAStatements.S_mo_216030

/-- In Jan-Christoph Schlage-Puchta's uniformity argument (MathOverflow answer 216119),
each possible output occurs once for every fixed first coordinate. -/
private theorem card_pairs_of_mem {G : Type*} [Fintype G] [DecidableEq G]
    (s : Finset G) (e : G → Equiv.Perm G) :
    Fintype.card {ab : G × G // e ab.1 ab.2 ∈ s} = Fintype.card G * s.card := by
  let equiv : {ab : G × G // e ab.1 ab.2 ∈ s} ≃ ↥((Finset.univ : Finset G) ×ˢ s) :=
    (Equiv.prodCongrRight e).subtypeEquiv (fun ab => by simp)
  calc
    _ = Fintype.card ↥((Finset.univ : Finset G) ×ˢ s) := Fintype.card_congr equiv
    _ = _ := by rw [Fintype.card_coe, Finset.card_product, Finset.card_univ]

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N hα
  let s := OMA.S_mo_216030.smallResidueUnits α N
  exact ⟨card_pairs_of_mem s (fun a => (Equiv.mulLeft a).trans (Equiv.inv _)),
    card_pairs_of_mem s (fun a => Equiv.mulLeft a⁻¹)⟩
