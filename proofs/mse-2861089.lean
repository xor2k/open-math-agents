import OMAStatements.S_mse_2861089

open OMA.S_mse_2861089

namespace OMA.S_mse_2861089

lemma ramsey_singleton {V : Type} (colour : V → V → Bool) (c : Bool)
    {s : Finset V} (hs : 1 ≤ s.card) :
    ∃ t ⊆ s, 1 ≤ t.card ∧ monochromatic colour c t := by
  have hpos : 0 < s.card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
  intro x hx y hy hxy
  have hxv : x = v := Finset.mem_singleton.mp hx
  have hyv : y = v := Finset.mem_singleton.mp hy
  exact (hxy (hxv.trans hyv.symm)).elim

lemma ramsey_insert {V : Type} [DecidableEq V] (colour : V → V → Bool)
    (hsym : ∀ x y, colour x y = colour y x) {s t : Finset V} {v : V} {c : Bool}
    (hv : v ∈ s) (ht : t ⊆ s.erase v)
    (hedge : ∀ x ∈ t, colour v x = c) (hm : monochromatic colour c t) :
    insert v t ⊆ s ∧ (insert v t).card = t.card + 1 ∧
      monochromatic colour c (insert v t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with hxv | hx
    · subst x
      exact hv
    · exact Finset.mem_of_mem_erase (ht hx)
  · have hnot : v ∉ t := by
      intro hx
      exact (Finset.mem_erase.mp (ht hx)).1 rfl
    simp [hnot]
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxv | hx
    · subst x
      rcases Finset.mem_insert.mp hy with hyv | hy
      · exact (hxy hyv.symm).elim
      · exact hedge y hy
    · rcases Finset.mem_insert.mp hy with hyv | hy
      · subst y
        exact (hsym x v).trans (hedge x hx)
      · exact hm x hx y hy hxy

lemma ramsey_binomial_bound {V : Type} [DecidableEq V]
    (colour : V → V → Bool) (hsym : ∀ x y, colour x y = colour y x) :
    ∀ a b : ℕ, ∀ s : Finset V, (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ monochromatic colour true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ monochromatic colour false t) := by
  intro a
  induction a with
  | zero =>
      intro b s hs
      exact Or.inl (ramsey_singleton colour true (s := s)
        (by simpa only [Nat.zero_add, Nat.choose_zero_right] using hs))
  | succ a iha =>
      intro b
      induction b with
      | zero =>
          intro s hs
          exact Or.inr (ramsey_singleton colour false (s := s)
            (by simpa only [Nat.add_zero, Nat.choose_self] using hs))
      | succ b ihb =>
          intro s hs
          have hindex : a.succ ≤ a.succ + b.succ := by omega
          have hpos : 0 < (a.succ + b.succ).choose a.succ := Nat.choose_pos hindex
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le hpos hs)
          let red := (s.erase v).filter (fun x => colour v x = true)
          let blue := (s.erase v).filter (fun x => colour v x ≠ true)
          have hred : red ⊆ s.erase v := Finset.filter_subset _ _
          have hblue : blue ⊆ s.erase v := Finset.filter_subset _ _
          have hsum : red.card + blue.card = (s.erase v).card :=
            Finset.card_filter_add_card_filter_not (s := s.erase v)
              (fun x => colour v x = true)
          have hpart : red.card + blue.card + 1 = s.card :=
            (congrArg (fun k : ℕ => k + 1) hsum).trans (Finset.card_erase_add_one hv)
          have hpascal : (a.succ + b.succ).choose a.succ =
              (a + b.succ).choose a + (a.succ + b).choose a.succ := by
            simpa only [Nat.succ_add, Nat.add_succ] using
              Nat.choose_succ_succ (a + b.succ) a
          have hcount : (a + b.succ).choose a + (a.succ + b).choose a.succ ≤ s.card := by
            rw [← hpascal]
            exact hs
          by_cases hr : (a + b.succ).choose a ≤ red.card
          · rcases iha b.succ red hr with ⟨t, ht, hcard, hm⟩ | ⟨t, ht, hcard, hm⟩
            · have htErase : t ⊆ s.erase v := fun _ hx => hred (ht hx)
              have hedge : ∀ x ∈ t, colour v x = true := by
                intro x hx
                have hxr : x ∈ (s.erase v).filter (fun y => colour v y = true) := ht hx
                exact (Finset.mem_filter.mp hxr).2
              obtain ⟨hts, hnew, hmono⟩ :=
                ramsey_insert colour hsym hv htErase hedge hm
              refine Or.inl ⟨insert v t, hts, ?_, hmono⟩
              rw [hnew]
              exact Nat.add_le_add_right hcard 1
            · refine Or.inr ⟨t, ?_, hcard, hm⟩
              intro x hx
              exact Finset.mem_of_mem_erase (hred (ht hx))
          · have hb : (a.succ + b).choose a.succ ≤ blue.card := by omega
            rcases ihb blue hb with ⟨t, ht, hcard, hm⟩ | ⟨t, ht, hcard, hm⟩
            · refine Or.inl ⟨t, ?_, hcard, hm⟩
              intro x hx
              exact Finset.mem_of_mem_erase (hblue (ht hx))
            · have htErase : t ⊆ s.erase v := fun _ hx => hblue (ht hx)
              have hedge : ∀ x ∈ t, colour v x = false := by
                intro x hx
                have hxb : x ∈ (s.erase v).filter (fun y => colour v y ≠ true) := ht hx
                exact Bool.eq_false_iff.mpr (Finset.mem_filter.mp hxb).2
              obtain ⟨hts, hnew, hmono⟩ :=
                ramsey_insert colour hsym hv htErase hedge hm
              refine Or.inr ⟨insert v t, hts, ?_, hmono⟩
              rw [hnew]
              exact Nat.add_le_add_right hcard 1

end OMA.S_mse_2861089

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V inst colour hsym
  refine ⟨ramsey_binomial_bound colour hsym, ?_⟩
  intro n s hs
  have hmem : n ∈ Finset.range (n + n + 1) := Finset.mem_range.mpr (by omega)
  have hdiag : (n + n).choose n ≤ 4 ^ n := by
    calc
      (n + n).choose n ≤ (Finset.range (n + n + 1)).sum (fun k => (n + n).choose k) :=
        Finset.single_le_sum (fun k _ => Nat.zero_le ((n + n).choose k)) hmem
      _ = 2 ^ (n + n) := Nat.sum_range_choose (n + n)
      _ = (2 : ℕ) ^ n * 2 ^ n := pow_add 2 n n
      _ = (2 * 2 : ℕ) ^ n := (mul_pow 2 2 n).symm
      _ = 4 ^ n := rfl
  rcases ramsey_binomial_bound colour hsym n n s (hdiag.trans hs) with
    ⟨t, ht, hcard, hm⟩ | ⟨t, ht, hcard, hm⟩
  · exact ⟨true, t, ht, hcard, hm⟩
  · exact ⟨false, t, ht, hcard, hm⟩
