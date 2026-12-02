import OMAStatements.S_mo_253627
import Mathlib

open scoped BigOperators

private lemma sum_fin_entries (k : ℕ) :
    (∑ i : Fin k, ((i.val : ℝ) + 1)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, ih, Fin.val_last, Nat.cast_succ]
    ring

/-- Keeping a prescribed number of the smallest weights gives a sum at most
the corresponding fraction of the full sum. -/
private lemma exists_subset_sum_le {α : Type*} (s : Finset α) (f : α → ℝ)
    (k : ℕ) (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ (∑ x ∈ t, f x) * (s.card : ℝ) ≤ (k : ℝ) * ∑ x ∈ s, f x := by
  classical
  by_cases hk0 : k = 0
  · subst k
    exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hks : k = s.card
    · exact ⟨s, Finset.Subset.rfl, hks.symm, by rw [hks, mul_comm]⟩
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image f hs
    let u := s.erase a
    have hus : u ⊆ s := Finset.erase_subset _ _
    have hcard : u.card + 1 = s.card := by
      simpa only [u, Finset.card_erase_of_mem ha] using
        (Nat.sub_add_cancel (show 1 ≤ s.card from Finset.card_pos.mpr hs))
    have hku : k ≤ u.card := by omega
    obtain ⟨t, htu, ht, hsum⟩ := ih u (Finset.erase_ssubset ha) hku
    have hupper : (∑ x ∈ u, f x) ≤ (u.card : ℝ) * f a := by
      calc
        (∑ x ∈ u, f x) ≤ ∑ _x ∈ u, f a := Finset.sum_le_sum fun x hx => hmax x (hus hx)
        _ = _ := by simp
    have hsplit : (∑ x ∈ u, f x) + f a = ∑ x ∈ s, f x :=
      Finset.sum_erase_add _ _ ha
    have hcardR : (u.card : ℝ) + 1 = (s.card : ℝ) := by exact_mod_cast hcard
    have hratio : (∑ x ∈ u, f x) * (s.card : ℝ) ≤ (∑ x ∈ s, f x) * (u.card : ℝ) := by
      rw [← hcardR, ← hsplit]
      linarith only [hupper]
    have hu_pos : (0 : ℝ) < u.card := by exact_mod_cast (show 0 < u.card by omega)
    refine ⟨t, htu.trans hus, ht, (le_of_mul_le_mul_right ?_ hu_pos)⟩
    calc
      ((∑ x ∈ t, f x) * (s.card : ℝ)) * (u.card : ℝ) =
          ((∑ x ∈ t, f x) * (u.card : ℝ)) * (s.card : ℝ) := by ring
      _ ≤ ((k : ℝ) * ∑ x ∈ u, f x) * (s.card : ℝ) :=
        mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)
      _ = (k : ℝ) * ((∑ x ∈ u, f x) * (s.card : ℝ)) := by ring
      _ ≤ (k : ℝ) * ((∑ x ∈ s, f x) * (u.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_253627.main := by
  classical
  intro n m hm hmn A hrow hcol
  -- Keep the first row and the columns containing its entries 1 through m.
  let i₀ : Fin n := ⟨0, by omega⟩
  let entry (i j : Fin n) : ℝ := ((A i j).val : ℝ) + 1
  let rowPerm := Equiv.ofBijective (A i₀) (hrow i₀)
  let cols := (Fin.castLEEmb hmn.le).trans rowPerm.symm.toEmbedding
  let C := (Finset.univ : Finset (Fin m)).map cols
  have hC : C.card = m := by simp [C]
  let w (i : Fin n) := ∑ j ∈ C, entry i j
  have hw₀ : w i₀ = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    calc
      w i₀ = ∑ j : Fin m, entry i₀ (cols j) := by simp [w, C]
      _ = ∑ j : Fin m, ((j.val : ℝ) + 1) := by
        apply Finset.sum_congr rfl
        intro j _
        have happly : A i₀ (cols j) = Fin.castLE hmn.le j :=
          rowPerm.apply_symm_apply _
        simp [entry, happly]
      _ = _ := sum_fin_entries m
  have hcolumn (j : Fin n) :
      (∑ i : Fin n, entry i j) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    let colPerm := Equiv.ofBijective (fun i => A i j) (hcol j)
    calc
      (∑ i : Fin n, entry i j) = ∑ a : Fin n, ((a.val : ℝ) + 1) :=
        Fintype.sum_equiv colPerm _ _ fun _ => rfl
      _ = _ := sum_fin_entries n
  have htotal : (∑ i : Fin n, w i) = (m : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
    change (∑ i : Fin n, ∑ j ∈ C, entry i j) = _
    rw [Finset.sum_comm]
    simp [hcolumn, hC]
  -- Choose the other m - 1 rows using the average over the remaining rows.
  let S := (Finset.univ : Finset (Fin n)).erase i₀
  have hS : S.card = n - 1 := by simp [S]
  have hS_real : (S.card : ℝ) = (n : ℝ) - 1 := by
    rw [hS, Nat.cast_sub (by omega)]
    norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨T, hTS, hT, hsum⟩ := exists_subset_sum_le S w (m - 1) (by omega)
  have hi₀ : i₀ ∉ T := fun h => Finset.notMem_erase i₀ _ (hTS h)
  have hS_sum : (∑ i ∈ S, w i) = (∑ i : Fin n, w i) - w i₀ :=
    eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i₀))
  rw [hS_real, Nat.cast_sub hm, Nat.cast_one, hS_sum, htotal, hw₀] at hsum
  refine ⟨insert i₀ T, C, ?_, hC, ?_⟩
  · rw [Finset.card_insert_of_notMem hi₀, hT]
    omega
  · change (∑ i ∈ insert i₀ T, w i) ≤ _
    rw [Finset.sum_insert hi₀, hw₀]
    calc
      _ ≤ (m : ℝ) * ((m : ℝ) + 1) / 2 +
          ((m : ℝ) - 1) * ((m : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / 2) -
            (m : ℝ) * ((m : ℝ) + 1) / 2) / ((n : ℝ) - 1) :=
        add_le_add_right ((le_div_iff₀ hn_pos).mpr hsum) _
      _ = _ := by
        field_simp [ne_of_gt hn_pos]
        ring
