import OMAStatements.S_mo_370597

namespace OMA.Helper
open OMA.S_mo_370597

theorem transfer_pow' {β : Type} [Fintype β] [DecidableEq β] (f : β → β) (k : ℕ) (x y : β) :
    (transfer f ^ k) x y = if f^[k] x = y then 1 else 0 := by
  induction k generalizing y with
  | zero => by_cases h : x = y <;> simp [h, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [transfer, Matrix.of_apply, Function.iterate_succ_apply']
    rw [Finset.sum_eq_single (f^[k] x)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp

variable {α : Type} [Fintype α] [DecidableEq α]

theorem iter_none (f : Option α → Option α) (hf : f none = none) (m : ℕ) : f^[m] none = none :=
  Function.iterate_fixed hf m

theorem iter_mono (f : Option α → Option α) (hf : f none = none) (x : Option α) {m m' : ℕ}
    (h : f^[m] x = none) (hm : m ≤ m') : f^[m'] x = none := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, Function.iterate_add_apply, h, iter_none f hf]

theorem cycle (f : Option α → Option α) (hf : f none = none) (s : α)
    (h : f^[Fintype.card α] (some s) ≠ none) :
    ∃ i j, i < j ∧ j ≤ Fintype.card α ∧ f^[i] (some s) = f^[j] (some s) := by
  have hall : ∀ m ≤ Fintype.card α, f^[m] (some s) ≠ none :=
    fun m hm h' => h (iter_mono f hf _ h' hm)
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => (f^[i] (some s)).getD s) (by simp)
  have key : ∀ i j : Fin (Fintype.card α + 1), (f^[i] (some s)).getD s = (f^[j] (some s)).getD s →
      f^[i] (some s) = f^[j] (some s) := by
    intro i j hij
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (hall i (Nat.lt_succ_iff.mp i.2))
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall j (Nat.lt_succ_iff.mp j.2))
    rw [hu, hv] at hij ⊢; simp at hij; rw [hij]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hl | hl
  · exact ⟨x, y, hl, Nat.lt_succ_iff.mp y.2, key x y he⟩
  · exact ⟨y, x, hl, Nat.lt_succ_iff.mp x.2, (key x y he).symm⟩

theorem shift (f : Option α → Option α) (x : Option α) {i j : ℕ} (h : f^[i] x = f^[j] x) (c : ℕ) :
    f^[c + i] x = f^[c + j] x := by
  rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply]

theorem forever (f : Option α → Option α) (hf : f none = none) (s : α)
    (h : f^[Fintype.card α] (some s) ≠ none) (m : ℕ) : f^[m] (some s) ≠ none := by
  obtain ⟨i, j, hij, hjN, he⟩ := cycle f hf s h
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m ≤ Fintype.card α
    · exact fun h' => h (iter_mono f hf _ h' hm)
    · have h1 : m = (m - j) + j := by omega
      rw [h1, ← shift f _ he]
      exact ih _ (by omega)

theorem first_return (f : Option α → Option α) (hf : f none = none) (s : α)
    (h : f^[Fintype.card α] (some s) ≠ none) (Q : Option α → Prop) (r : ℕ) (hr : 0 < r)
    (hQ : Q (f^[r] (some s))) :
    ∃ r', 0 < r' ∧ r' ≤ Fintype.card α ∧ Q (f^[r'] (some s)) := by
  obtain ⟨i, j, hij, hjN, he⟩ := cycle f hf s h
  revert hr hQ
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr hQ
    by_cases hm : r ≤ Fintype.card α
    · exact ⟨r, hr, hm, hQ⟩
    · have h1 : r = (r - j) + j := by omega
      rw [h1, ← shift f _ he] at hQ
      exact ih _ (by omega) (by omega) hQ

open Classical in
theorem filter_iter (f : Option α → Option α) (hf : f none = none) (p : α → Bool) (x : Option α)
    (k : ℕ) :
    (fun y => (f y).filter p)^[k] x =
      if (∀ j, 0 < j → j ≤ k → ∀ t, f^[j] x = some t → p t = true) then f^[k] x else none := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hk : ∀ j, 0 < j → j ≤ k → ∀ t, f^[j] x = some t → p t = true
    · rw [if_pos hk]
      rw [← Function.iterate_succ_apply' f]
      by_cases hk1 : ∀ j, 0 < j → j ≤ k+1 → ∀ t, f^[j] x = some t → p t = true
      · rw [if_pos hk1]
        cases hfx : f^[k+1] x with
        | none => rfl
        | some t => simp [hk1 (k+1) (by omega) (le_refl _) t hfx]
      · rw [if_neg hk1]
        push_neg at hk1
        obtain ⟨j, hj0, hjk, t, hjt, hpt⟩ := hk1
        have : j = k + 1 := by
          by_contra hne
          exact hpt (hk j hj0 (by omega) t hjt)
        subst this
        rw [hjt]; simp [hpt]
    · rw [if_neg hk, if_neg (fun h => hk (fun j h0 hj t ht => h j h0 (by omega) t ht))]
      simp [hf]

end OMA.Helper

open OMA.S_mo_370597 OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_370597.main := by
  intro a b n full K
  have hs : (step (a := a) (b := b) (n := n)) none = none := rfl
  have hstop : ∀ s : Config a b n, stop full s = fun y => (step y).filter (fun t => !(returned full s t)) := fun s => rfl
  unfold maximum
  simp only [transfer_pow', Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, hstop, filter_iter step hs]
  constructor
  · intro H s hsv
    have hN : step^[Fintype.card (Config a b n)] (some s) ≠ none := hsv _
    by_contra hcon
    push_neg at hcon
    have h1 := H s (by rw [if_neg hN]) (min K (Fintype.card (Config a b n))) (by omega)
    have hc : ∀ j, 0 < j → j ≤ min K (Fintype.card (Config a b n)) → ∀ t, step^[j] (some s) = some t → (!returned full s t) = true := by
      intro j hj hjK t ht
      have := hcon j hj (by omega) t ht
      simpa using this
    rw [if_pos hc, if_neg (hsv _), if_pos rfl] at h1
    omega
  · intro H s hlive k hk
    have hN : step^[Fintype.card (Config a b n)] (some s) ≠ none := by
      intro h'; rw [if_pos h'] at hlive; exact one_ne_zero hlive
    have hsv := forever step hs s hN
    obtain ⟨r, hr0, hrK, t, ht, hret⟩ := H s hsv
    by_cases hc : ∀ j, 0 < j → j ≤ k → ∀ t, step^[j] (some s) = some t → (!returned full s t) = true
    · have hrk : k < r := by
        by_contra hh
        have := hc r hr0 (by omega) t ht
        simp [hret] at this
      obtain ⟨r', hr'0, hr'N, t', ht', hret'⟩ := first_return step hs s hN
        (fun o => ∃ t, o = some t ∧ returned full s t = true) r hr0 ⟨t, ht, hret⟩
      have hrk' : k < r' := by
        by_contra hh
        have := hc r' hr'0 (by omega) t' ht'
        simp [hret'] at this
      rw [if_pos hc, if_neg (hsv _), if_pos rfl]
      omega
    · rw [if_neg hc, if_pos rfl, if_neg one_ne_zero]; exact Nat.zero_le _
