import OMAStatements.S_mse_69325

open OMA.S_mse_69325

/-- The group label is the intercept on a slope day and the first coordinate
on the vertical day. -/
private def groupLabel : Option (ZMod 5) → Golfer → ZMod 5
  | none, p => p.1
  | some a, p => p.2 - a * p.1

private theorem groupLabel_valid : valid groupLabel := by
  constructor
  · intro d b
    cases d with
    | none =>
      let line : ZMod 5 → Golfer := fun y => (b, y)
      have hline : Function.Injective line := fun _ _ h => congrArg Prod.snd h
      have hfiber :
          (Finset.univ.filter fun p => groupLabel none p = b) = Finset.univ.image line := by
        apply Finset.ext
        intro p
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, groupLabel]
        exact ⟨fun h => ⟨p.2, Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ => (congrArg Prod.fst h).symm⟩
      rw [hfiber, Finset.card_image_of_injective _ hline]
      simp [ZMod.card]
    | some a =>
      let line : ZMod 5 → Golfer := fun x => (x, b + a * x)
      have hline : Function.Injective line := fun _ _ h => congrArg Prod.fst h
      have hfiber :
          (Finset.univ.filter fun p => groupLabel (some a) p = b) = Finset.univ.image line := by
        apply Finset.ext
        intro p
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, groupLabel]
        exact ⟨fun h => ⟨p.1, Prod.ext rfl (sub_eq_iff_eq_add.mp h).symm⟩,
          fun ⟨_, h⟩ => sub_eq_iff_eq_add.mpr (by rw [← h])⟩
      rw [hfiber, Finset.card_image_of_injective _ hline]
      simp [ZMod.card]
  · intro d e hde p q hd he
    cases d with
    | none =>
      cases e with
      | none => exact (hde rfl).elim
      | some b =>
        change p.1 = q.1 at hd
        exact Prod.ext hd (by simpa [groupLabel, hd] using he)
    | some a =>
      cases e with
      | none =>
        change p.1 = q.1 at he
        exact Prod.ext he (by simpa [groupLabel, he] using hd)
      | some b =>
        let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
        have hab : a ≠ b := fun h => hde (congrArg some h)
        change p.2 - a * p.1 = q.2 - a * q.1 at hd
        change p.2 - b * p.1 = q.2 - b * q.1 at he
        have hprod : (a - b) * (p.1 - q.1) = 0 := by
          linear_combination he - hd
        have hx := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hab))
        exact Prod.ext hx (by simpa [hx] using hd)

theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  refine ⟨⟨groupLabel, groupLabel_valid⟩, ?_⟩
  intro D _ g hg
  classical
  let p : Golfer := (0, 0)
  let partners (d : D) : Finset Golfer :=
    (Finset.univ.filter fun q => g d q = g d p).erase p
  have hcard (d : D) : (partners d).card = 4 := by
    have hp : p ∈ Finset.univ.filter (fun q => g d q = g d p) := by simp
    dsimp only [partners]
    rw [Finset.card_erase_of_mem hp, hg.1 d (g d p)]
  have hdisjoint : (↑(Finset.univ : Finset D) : Set D).PairwiseDisjoint partners := by
    intro d _ e _ hde
    refine Finset.disjoint_left.mpr ?_
    intro q hd he
    simp only [partners, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hd he
    exact hd.1 (hg.2 d e hde q p hd.2 he.2)
  have hsubset : Finset.univ.biUnion partners ⊆ Finset.univ.erase p := by
    intro q hq
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1, Finset.mem_univ q⟩
  have h := Finset.card_le_card hsubset
  rw [Finset.card_biUnion hdisjoint] at h
  simp [hcard, Finset.card_erase_of_mem, Fintype.card_prod, ZMod.card] at h
  omega
