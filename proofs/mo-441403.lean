import OMAStatements.S_mo_441403

open OMA.S_mo_441403

lemma OMA.mo_441403_overlap_of_point (a z p : Pt) (b : Box)
    (hseg : along a z p)
    (hbox : ∀ i, b.lo i ≤ p i ∧ p i ≤ b.hi i) : overlaps a z b := by
  obtain ⟨t, ht0, ht1, hp⟩ := hseg
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  intro i
  constructor
  · calc
      min (a i) (z i) =
          (1 - t) * min (a i) (z i) + t * min (a i) (z i) := by ring
      _ ≤ (1 - t) * a i + t * z i :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht')
          (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0)
      _ = p i := (hp i).symm
      _ ≤ b.hi i := (hbox i).2
  · calc
      b.lo i ≤ p i := (hbox i).1
      _ = (1 - t) * a i + t * z i := hp i
      _ ≤ (1 - t) * max (a i) (z i) + t * max (a i) (z i) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht')
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = max (a i) (z i) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_441403.main := by
  intro α surf a z tree
  induction tree with
  | leaf s =>
      intro _ p
      rfl
  | node b l r ihl ihr =>
      intro hv p
      simp only [Valid] at hv
      obtain ⟨hb, hl, hr⟩ := hv
      simp only [visit, ids]
      by_cases ho : overlaps a z b
      · simp only [if_pos ho]
        constructor
        · rintro ⟨s, hs, hps, ha⟩
          rcases List.mem_append.mp hs with hsl | hsr
          · obtain ⟨u, hu, hpu, hau⟩ := (ihl hl p).mp ⟨s, hsl, hps, ha⟩
            exact ⟨u, List.mem_append.mpr (Or.inl hu), hpu, hau⟩
          · obtain ⟨u, hu, hpu, hau⟩ := (ihr hr p).mp ⟨s, hsr, hps, ha⟩
            exact ⟨u, List.mem_append.mpr (Or.inr hu), hpu, hau⟩
        · rintro ⟨s, hs, hps, ha⟩
          rcases List.mem_append.mp hs with hsl | hsr
          · obtain ⟨u, hu, hpu, hau⟩ := (ihl hl p).mpr ⟨s, hsl, hps, ha⟩
            exact ⟨u, List.mem_append.mpr (Or.inl hu), hpu, hau⟩
          · obtain ⟨u, hu, hpu, hau⟩ := (ihr hr p).mpr ⟨s, hsr, hps, ha⟩
            exact ⟨u, List.mem_append.mpr (Or.inr hu), hpu, hau⟩
      · simp only [if_neg ho]
        constructor
        · rintro ⟨s, hs, _, _⟩
          simp at hs
        · rintro ⟨s, hs, hps, ha⟩
          exact (ho (OMA.mo_441403_overlap_of_point a z p b ha (hb s hs p hps))).elim
