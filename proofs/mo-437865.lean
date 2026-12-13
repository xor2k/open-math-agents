import OMAStatements.S_mo_437865

namespace OMA.S_mo_437865_proof

private lemma mem_iff_val_lt_card {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (hdown : ∀ i j : Fin N, i ≤ j → P j → P i) (j : Fin N) :
    P j ↔ (j : ℕ) < (Finset.univ.filter P).card := by
  let S := Finset.univ.filter P
  constructor
  · intro hj
    have hsub : (Finset.range ((j : ℕ) + 1)) ⊆ Finset.image Fin.val S := by
      intro x hx
      rw [Finset.mem_range] at hx
      have hxN : x < N := lt_of_lt_of_le hx j.isLt
      refine Finset.mem_image.mpr ⟨⟨x, hxN⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hdown ⟨x, hxN⟩ j (Nat.lt_succ_iff.mp hx) hj⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact lt_of_lt_of_le hcard Finset.card_image_le
  · intro hjlt
    by_contra hj
    have hsub : Finset.image Fin.val S ⊆ Finset.range (j : ℕ) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_range]
      by_contra hle
      exact hj (hdown j i (Nat.le_of_not_lt hle) hi.2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, Finset.card_image_of_injective S Fin.val_injective] at hcard
    exact absurd hjlt (not_lt_of_ge hcard)

end OMA.S_mo_437865_proof

theorem OMA.solution : type_of% @OMA.S_mo_437865.main := by
  refine ⟨fun f l r hlr => Finset.sum_Ico_eq_sub f hlr, fun N f β => ?_⟩
  refine ⟨Tuple.sort β, Tuple.monotone_sort β, fun γ₀ => ?_⟩
  classical
  let k := (Finset.univ.filter (fun j : Fin N => β (Tuple.sort β j) ≤ γ₀)).card
  refine ⟨k, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)
  · intro j
    exact OMA.S_mo_437865_proof.mem_iff_val_lt_card
      (fun x : Fin N => β (Tuple.sort β x) ≤ γ₀)
      (fun a b hab hb => le_trans (Tuple.monotone_sort β hab) hb) j
  · have hfilt : Finset.univ.filter (fun j : Fin N => β (Tuple.sort β j) ≤ γ₀) =
        Finset.univ.filter (fun j : Fin N => (j : ℕ) < k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact OMA.S_mo_437865_proof.mem_iff_val_lt_card
        (fun x : Fin N => β (Tuple.sort β x) ≤ γ₀)
        (fun a b hab hb => le_trans (Tuple.monotone_sort β hab) hb) j
    rw [← hfilt, Finset.sum_filter, Finset.sum_filter]
    exact (Equiv.sum_comp (Tuple.sort β) (fun i : Fin N => if β i ≤ γ₀ then f i else 0)).symm
