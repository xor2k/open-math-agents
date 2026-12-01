import OMAStatements.S_arxiv_2510_05640

open OMA.S_arxiv_2510_05640

private theorem level_lt {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : sectionLT crown x y) : x.1.val < y.1.val := by
  rcases h with h | ⟨h, _⟩ <;> omega

private theorem adjacent_iff {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : x.1.val + 1 = y.1.val) :
    sectionLT crown x y ↔ (if crown x.1.val then x.2 ≠ y.2 else x.2 = y.2) := by
  have hgap : ¬ x.1.val + 2 ≤ y.1.val := by omega
  simp [sectionLT, h, hgap]

private theorem covers_adjacent {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : x.1.val + 1 = y.1.val)
    (hlabels : if crown x.1.val then x.2 ≠ y.2 else x.2 = y.2) : Covers crown x y := by
  refine ⟨(adjacent_iff h).mpr hlabels, ?_⟩
  rintro ⟨z, hxz, hzy⟩
  have := level_lt hxz
  have := level_lt hzy
  omega

private theorem covers_gap_two {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : x.1.val + 2 = y.1.val)
    (hmid : ∀ z : Point n, x.1.val + 1 = z.1.val →
      sectionLT crown x z → sectionLT crown z y → False) : Covers crown x y := by
  refine ⟨Or.inl h.le, ?_⟩
  rintro ⟨z, hxz, hzy⟩
  have := level_lt hxz
  have := level_lt hzy
  exact hmid z (by omega) hxz hzy

private theorem crown_labels (a : Fin 3) :
    ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  fin_cases a <;> decide

private theorem missing_label (crown : Bool) (a : Fin 3) :
    ∃ b : Fin 3, (¬ (if crown then a ≠ b else a = b)) ∧
      (¬ (if crown then b ≠ a else b = a)) := by
  cases crown <;> fin_cases a <;> decide

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n crown _ hfirst hlast
  constructor
  · intro ⟨i, a⟩ hUnique
    obtain ⟨p, hp⟩ := hUnique.exists
    have hip : i.val < p.1.val := level_lt hp.1
    have hpBound := p.1.isLt
    let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    cases hType : crown i.val with
    | true =>
        obtain ⟨b, c, hab, hac, hbc⟩ := crown_labels a
        have hb : Covers crown (i, a) (j, b) :=
          covers_adjacent rfl (by simpa [hType] using hab)
        have hc : Covers crown (i, a) (j, c) :=
          covers_adjacent rfl (by simpa [hType] using hac)
        exact hbc (congrArg Prod.snd (hUnique.unique hb hc))
    | false =>
        have hi : i.val ≠ n - 1 := by
          intro heq
          rw [heq, hlast] at hType
          cases hType
        let k : Fin (n + 1) := ⟨i.val + 2, by omega⟩
        obtain ⟨b, hbMissing, _⟩ := missing_label (crown j.val) a
        have ha : Covers crown (i, a) (j, a) := covers_adjacent rfl (by simp [hType])
        have hb : Covers crown (i, a) (k, b) := by
          refine covers_gap_two rfl ?_
          intro z hz hxz hzy
          have hzj : z.1.val = j.val := hz.symm
          have hza : a = z.2 := by
            simpa [hType] using (adjacent_iff hz).mp hxz
          have hzk : z.1.val + 1 = k.val := congrArg (· + 1) hz.symm
          apply hbMissing
          simpa only [hzj, ← hza] using (adjacent_iff hzk).mp hzy
        have hjk := congrArg (fun q : Point n => q.1.val) (hUnique.unique ha hb)
        change i.val + 1 = i.val + 2 at hjk
        omega
  · intro ⟨i, a⟩ hUnique
    obtain ⟨p, hp⟩ := hUnique.exists
    have hpi : p.1.val < i.val := level_lt hp.1
    have hiBound := i.isLt
    let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 = i.val := by dsimp [j]; omega
    cases hType : crown j.val with
    | true =>
        obtain ⟨b, c, hab, hac, hbc⟩ := crown_labels a
        have hb : Covers crown (j, b) (i, a) :=
          covers_adjacent hj (by simpa [hType] using hab.symm)
        have hc : Covers crown (j, c) (i, a) :=
          covers_adjacent hj (by simpa [hType] using hac.symm)
        exact hbc (congrArg Prod.snd (hUnique.unique hb hc))
    | false =>
        have hjPos : j.val ≠ 0 := by
          intro heq
          rw [heq, hfirst] at hType
          cases hType
        let k : Fin (n + 1) := ⟨i.val - 2, by omega⟩
        have hk : k.val + 2 = i.val := by dsimp [k]; omega
        obtain ⟨b, _, hbMissing⟩ := missing_label (crown k.val) a
        have ha : Covers crown (j, a) (i, a) := covers_adjacent hj (by simp [hType])
        have hb : Covers crown (k, b) (i, a) := by
          refine covers_gap_two hk ?_
          intro z hz hxz hzy
          have hzj : z.1.val = j.val := by
            change k.val + 1 = z.1.val at hz
            omega
          have hzi : z.1.val + 1 = i.val := hzj ▸ hj
          have hza : z.2 = a := by
            simpa [hzj, hType] using (adjacent_iff hzi).mp hzy
          apply hbMissing
          simpa only [hza] using (adjacent_iff hz).mp hxz
        have hjk := congrArg (fun q : Point n => q.1.val) (hUnique.unique ha hb)
        change j.val = k.val at hjk
        omega
