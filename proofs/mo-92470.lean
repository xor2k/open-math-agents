import OMAStatements.S_mo_92470

open OMA.S_mo_92470
open Finset
open scoped BigOperators

private theorem sums_card_le {m k : ℕ} (C : Fin m → Fin k → ℕ) :
    (sums C).card ≤ 2 ^ k := by
  classical
  unfold sums
  calc
    (univ.image (selectedSum C)).card ≤ (univ : Finset (Fin k → Bool)).card :=
      card_image_le
    _ = 2 ^ k := by rw [card_univ, Fintype.card_pi_const, Fintype.card_bool]

private theorem mem_sums_iff {m k : ℕ} {C : Fin m → Fin k → ℕ} {v : Fin m → ℤ} :
    v ∈ sums C ↔ ∃ x : Fin k → Bool, selectedSum C x = v := by
  classical
  simp only [sums, mem_image, mem_univ, true_and]

theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  intro m n _ A b _ _ L R target
  refine ⟨sums_card_le L, sums_card_le R, ?_⟩
  have split (x : Fin n → Bool) :
      selectedSum A x =
        selectedSum L (fun j => x (halfSplit n (Sum.inl j))) +
        selectedSum R (fun j => x (halfSplit n (Sum.inr j))) := by
    funext i
    let f : Fin n → ℤ := fun j => if x j then (A i j : ℤ) else 0
    change (∑ j, f j) =
      (∑ j, f (halfSplit n (Sum.inl j))) + (∑ j, f (halfSplit n (Sum.inr j)))
    rw [← Equiv.sum_comp (halfSplit n) f, Fintype.sum_sum_type]
  constructor
  · rintro ⟨x, hx⟩
    let l := fun j => x (halfSplit n (Sum.inl j))
    let r := fun j => x (halfSplit n (Sum.inr j))
    refine ⟨selectedSum L l, mem_sums_iff.mpr ⟨l, rfl⟩, mem_sums_iff.mpr ⟨r, ?_⟩⟩
    rw [← hx, split x, add_sub_cancel_left]
  · rintro ⟨y, hy, hz⟩
    obtain ⟨l, rfl⟩ := mem_sums_iff.mp hy
    obtain ⟨r, hr⟩ := mem_sums_iff.mp hz
    let x := fun j => Sum.elim l r ((halfSplit n).symm j)
    refine ⟨x, ?_⟩
    calc
      selectedSum A x = selectedSum L l + selectedSum R r := by
        simpa [x] using split x
      _ = target := (add_comm _ _).trans (eq_sub_iff_add_eq.mp hr)
