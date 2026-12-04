import OMAStatements.S_mo_292406

open OMA.S_mo_292406

lemma mo292406_shared {a b c x : ℝ × ℝ} (hx : x ≠ a)
    (hb : collinear a b x) (hc : collinear a c x) : collinear a b c := by
  unfold collinear at hb hc ⊢
  apply sub_eq_zero.mp
  by_cases h : x.1 - a.1 = 0
  · have hy : x.2 - a.2 ≠ 0 := by
      intro h'
      exact hx (Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp h'))
    apply (mul_eq_zero.mp ?_).resolve_left hy
    linear_combination (c.2 - a.2) * hb - (b.2 - a.2) * hc
  · apply (mul_eq_zero.mp ?_).resolve_left h
    linear_combination (c.1 - a.1) * hb - (b.1 - a.1) * hc

theorem OMA.solution : type_of% @OMA.S_mo_292406.main := by
  classical
  intro S N hS
  apply Finset.sum_le_sum
  intro x hxN
  have unpack {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p ∈ pairsThrough S x) :
      p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ collinear p.1 p.2 x := by
    simpa [pairsThrough, and_assoc] using hp
  by_cases hx : x ∈ S
  · rw [if_pos hx]
    calc
      (pairsThrough S x).card ≤
          (((S.erase x).image (fun y => (x, y))) ∪
            ((S.erase x).image (fun y => (y, x)))).card := by
        apply Finset.card_le_card
        rintro ⟨a, b⟩ hp
        obtain ⟨ha, hb, hab, hcol⟩ := unpack hp
        change a ≠ b at hab
        change collinear a b x at hcol
        rcases eq_or_ne x a with rfl | hxa
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
            ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩, rfl⟩))
        rcases eq_or_ne x b with rfl | hxb
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
            ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, rfl⟩))
        exact (hS a ha b hb x hx hab hxa.symm hxb.symm hcol).elim
      _ ≤ ((S.erase x).image (fun y => (x, y))).card +
            ((S.erase x).image (fun y => (y, x))).card := Finset.card_union_le _ _
      _ ≤ (S.erase x).card + (S.erase x).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (S.card - 1) := by rw [Finset.card_erase_of_mem hx, two_mul]
  · rw [if_neg hx]
    apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      exact (unpack hp).1
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
      change a = c at h
      subst c
      obtain ⟨ha, hb, hab, hbcol⟩ := unpack hp
      obtain ⟨_, hd, had, hdcol⟩ := unpack hq
      have hxa : x ≠ a := by
        intro h
        subst x
        exact hx ha
      by_cases hbd : b = d
      · subst d
        rfl
      · exact (hS a ha b hb d hd hab had hbd
          (mo292406_shared hxa hbcol hdcol)).elim
