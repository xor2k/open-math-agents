import OMAStatements.S_arxiv_1805_12297

open Finset OMA.S_arxiv_1805_12297

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12297.main := by
  intro K _ _ n k d hkd _ w U _
  have hrange : range k ⊆ range d := range_subset_range.mpr hkd
  have htail : (range d \ range k).card = d - k := by
    rw [card_sdiff_of_subset hrange, card_range, card_range]
  have hsplit (i : ℕ) :
      ((range d \ range k).filter (fun a => permutationValue w a < i)).card +
        rankCount w i k = rankCount w i d := by
    let p (a : ℕ) := permutationValue w a < i
    have hsubset : (range k).filter p ⊆ (range d).filter p :=
      filter_subset_filter p hrange
    have hdiff : (range d).filter p \ (range k).filter p = (range d \ range k).filter p := by
      ext a
      simp only [mem_sdiff, mem_filter]
      tauto
    simpa only [hdiff, rankCount, p] using card_sdiff_add_card_eq_card hsubset
  constructor
  · intro schubert i hi
    have hbound := card_filter_le (range d \ range k) (fun a => permutationValue w a < i)
    rw [htail] at hbound
    have hcount := hsplit i
    have hrank := schubert i hi
    omega
  · intro hanti relaxed i hi
    by_cases hzero : rankCount w i k = 0
    · simp [hzero]
    have hpos : 0 < ((range k).filter (fun a => permutationValue w a < i)).card :=
      Nat.pos_of_ne_zero hzero
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    obtain ⟨hak, hai⟩ := mem_filter.mp ha
    have hfull : (range d \ range k).filter (fun b => permutationValue w b < i) =
        range d \ range k := by
      apply filter_eq_self.mpr
      intro b hb
      obtain ⟨hbd, hbk⟩ := mem_sdiff.mp hb
      have hak' := mem_range.mp hak
      have hkb : k ≤ b := Nat.le_of_not_gt (fun h => hbk (mem_range.mpr h))
      have hab := hak'.trans_le hkb
      exact (hanti (hak'.trans_le hkd) (mem_range.mp hbd) hab).trans hai
    have hcount := hsplit i
    rw [hfull, htail] at hcount
    have hrank := relaxed i hi
    omega
