import OMAStatements.S_mo_403700

open OMA.S_mo_403700

lemma mo403700_inv_lt {a b : ℚ} (h : a < b) (hs : 0 < a ∨ b < 0) :
    b⁻¹ < a⁻¹ := by
  rcases hs with ha | hb
  · exact (inv_lt_inv₀ (ha.trans h) ha).2 h
  · have ha : a < 0 := h.trans hb
    have hh := (inv_lt_inv₀ (neg_pos.mpr ha) (neg_pos.mpr hb)).2 (neg_lt_neg h)
    simpa only [inv_neg, neg_lt_neg_iff] using hh

lemma mo403700_inv_le {a b : ℚ} (h : a ≤ b) (hs : 0 < a ∨ b < 0) :
    b⁻¹ ≤ a⁻¹ := by
  rcases h.lt_or_eq with hab | hab
  · exact (mo403700_inv_lt hab hs).le
  · rw [hab]

def mo403700_recip (i : I) : I where
  l := i.r⁻¹
  r := i.l⁻¹
  lt := mo403700_inv_lt i.lt i.sep
  sep := by
    rcases i.sep with h | h
    · exact Or.inl (inv_pos.mpr (h.trans i.lt))
    · exact Or.inr (inv_lt_zero.mpr (i.lt.trans h))

lemma mo403700_invol (i : I) : mo403700_recip (mo403700_recip i) = i := by
  cases i
  simp [mo403700_recip]

lemma mo403700_inside {i j : I} (h : Inside i j) :
    Inside (mo403700_recip i) (mo403700_recip j) := by
  obtain ⟨hl, hr⟩ := h
  change j.r⁻¹ ≤ i.r⁻¹ ∧ i.l⁻¹ ≤ j.l⁻¹
  rcases j.sep with hp | hn
  · exact ⟨mo403700_inv_le hr (Or.inl ((hp.trans_le hl).trans i.lt)),
      mo403700_inv_le hl (Or.inl hp)⟩
  · exact ⟨mo403700_inv_le hr (Or.inr hn),
      mo403700_inv_le hl (Or.inr (i.lt.trans (hr.trans_lt hn)))⟩

lemma mo403700_wayIn {i j : I} (h : WayIn i j) :
    WayIn (mo403700_recip i) (mo403700_recip j) := by
  obtain ⟨hl, hr⟩ := h
  change j.r⁻¹ < i.r⁻¹ ∧ i.l⁻¹ < j.l⁻¹
  rcases j.sep with hp | hn
  · exact ⟨mo403700_inv_lt hr (Or.inl ((hp.trans hl).trans i.lt)),
      mo403700_inv_lt hl (Or.inl hp)⟩
  · exact ⟨mo403700_inv_lt hr (Or.inr hn),
      mo403700_inv_lt hl (Or.inr (i.lt.trans (hr.trans hn)))⟩

theorem OMA.solution : type_of% @OMA.S_mo_403700.main := by
  refine ⟨mo403700_recip, fun _ => ⟨rfl, rfl⟩, mo403700_invol, ?_⟩
  intro F _ m
  refine ⟨{ v := fun i => m.v (mo403700_recip i)
            total := ?_
            mono := ?_
            inter := ?_
            round := ?_
            glue := ?_ }, fun _ => rfl⟩
  · apply top_unique
    rw [← m.total]
    refine iSup_le fun i => ?_
    exact le_iSup_of_le (mo403700_recip i) (by rw [mo403700_invol])
  · intro i j h
    exact m.mono _ _ (mo403700_inside h)
  · intro i j
    refine (m.inter _ _).trans (iSup_le fun k => iSup_le fun hk => ?_)
    have hki : Inside (mo403700_recip k) i := by
      simpa only [mo403700_invol] using mo403700_inside hk.1
    have hkj : Inside (mo403700_recip k) j := by
      simpa only [mo403700_invol] using mo403700_inside hk.2
    exact le_iSup_of_le (mo403700_recip k)
      (le_iSup_of_le ⟨hki, hkj⟩ (by rw [mo403700_invol]))
  · intro i
    refine (m.round _).trans (iSup_le fun k => iSup_le fun hk => ?_)
    have hki : WayIn (mo403700_recip k) i := by
      simpa only [mo403700_invol] using mo403700_wayIn hk
    exact le_iSup_of_le (mo403700_recip k)
      (le_iSup_of_le hki (by rw [mo403700_invol]))
  · intro i j k hil hjr hji
    rw [sup_comm]
    apply m.glue (mo403700_recip j) (mo403700_recip i) (mo403700_recip k)
    · change j.r⁻¹ = k.r⁻¹
      rw [hjr]
    · change i.l⁻¹ = k.l⁻¹
      rw [hil]
    · change i.r⁻¹ < j.l⁻¹
      apply mo403700_inv_lt hji
      rcases k.sep with hp | hn
      · left
        rcases j.sep with hj | hj
        · exact hj
        · linarith only [hj, hjr, hp, k.lt]
      · right
        rcases i.sep with hi | hi
        · linarith only [hi, hil, hn, k.lt]
        · exact hi
