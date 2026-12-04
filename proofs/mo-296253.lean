import OMAStatements.S_mo_296253

open OMA.S_mo_296253

lemma mo296253_through_injective (k : ℕ) :
    Function.Injective (@through k) := by
  intro p q h
  apply Equiv.ext
  intro i
  have hi := congrArg (fun d : Diagram k => d.val (Sum.inl i)) h
  exact Sum.inr.inj hi

lemma mo296253_through_colors {k n : ℕ} (p : Equiv.Perm (Fin k))
    (a b : Fin k → Fin n) :
    (∀ v, Sum.elim a b ((through p).val v) = Sum.elim a b v) ↔
      ∀ i, b (p i) = a i := by
  constructor
  · intro h i
    exact h (Sum.inl i)
  · intro h v
    cases v with
    | inl i => exact h i
    | inr j =>
      change a (p.symm j) = b j
      simpa using (h (p.symm j)).symm

lemma mo296253_cancel {k n : ℕ} (hn : n < k) (a b : Fin k → Fin n) :
    (∑ p : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b) = 0 := by
  classical
  have ha : ¬ Function.Injective a := by
    intro hai
    have hc : k ≤ n := by simpa using Fintype.card_le_of_injective a hai
    omega
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, a i = a j ∧ i ≠ j := by
    by_contra h
    apply ha
    intro x y hxy
    by_contra hne
    exact h ⟨x, y, hxy, hne⟩
  have hs (x : Fin k) : a (Equiv.swap i j x) = a x := by
    by_cases hxi : x = i
    · subst x
      simpa using hij.symm
    by_cases hxj : x = j
    · subst x
      simpa using hij
    · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  have he (p : Equiv.Perm (Fin k)) :
      entry (through (p * Equiv.swap i j)) a b = entry (through p) a b := by
    unfold entry
    have hp : (∀ v, Sum.elim a b ((through (p * Equiv.swap i j)).val v) =
        Sum.elim a b v) ↔ (∀ v, Sum.elim a b ((through p).val v) = Sum.elim a b v) := by
      rw [mo296253_through_colors, mo296253_through_colors]
      constructor
      · intro h x
        have hx := h (Equiv.swap i j x)
        simpa [Equiv.Perm.mul_apply, hs] using hx
      · intro h x
        change b (p (Equiv.swap i j x)) = a x
        rw [h, hs]
    exact if_congr hp rfl rfl
  let f : Equiv.Perm (Fin k) → ℚ :=
    fun p => ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b
  have hf (p : Equiv.Perm (Fin k)) : f (p * Equiv.swap i j) = -f p := by
    simp [f, he, map_mul, Equiv.Perm.sign_swap hne]
  change (∑ p, f p) = 0
  have hsum : (∑ p, f (p * Equiv.swap i j)) = ∑ p, f p :=
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) f
  simp only [hf, Finset.sum_neg_distrib] at hsum
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_296253.main := by
  classical
  intro n k hn
  constructor
  · intro h
    have hc := congrArg (fun f : Diagram k →₀ ℚ => f (through 1)) h
    simpa [antisym, Finsupp.finsetSum_apply, Finsupp.single_apply,
      (mo296253_through_injective k).eq_iff] using hc
  · intro e
    let L : (Diagram k →₀ ℚ) →+ ℚ :=
      { toFun := fun f => f.sum (fun d c => c * pairing n d e)
        map_zero' := by simp
        map_add' := by
          intro f g
          exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _) }
    change L (antisym k) = 0
    rw [antisym, map_sum]
    change (∑ p : Equiv.Perm (Fin k),
      (Finsupp.single (through p) ((Equiv.Perm.sign p : ℤ) : ℚ)).sum
        (fun d c => c * pairing n d e)) = 0
    calc
      _ = ∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign p : ℤ) : ℚ) *
          pairing n (through p) e := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finsupp.sum_single_index (zero_mul _)
      _ = 0 := by
        simp only [pairing, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro b _
        rw [← Finset.sum_mul, mo296253_cancel hn a b, zero_mul]
