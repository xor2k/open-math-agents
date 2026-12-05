import OMAStatements.S_mo_509066

open OMA.S_mo_509066
open scoped BigOperators

lemma mo509066_outside_empty {n : ℕ} (r : Fin n) (τ : P n) :
    outside r τ = ∅ ↔ Long r τ := by
  classical
  simp [outside, Long, Finset.eq_empty_iff_forall_notMem]

lemma mo509066_cancel {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) :
    ∑ M ∈ s.powerset, (-1 : ℤ)^M.card = 0 := by
  exact Finset.sum_powerset_neg_one_pow_card_of_nonempty hs

lemma mo509066_cut_twice {n : ℕ} (τ : P n) (e : CutPair n) :
    cut (cut τ e) e = τ := by
  simp [cut, mul_assoc]

lemma mo509066_cut_short {n : ℕ} (r : Fin n) (τ : P n) (e : CutPair n)
    (h : Long r τ) : ¬ Long r (cut τ e) := by
  classical
  let a := e.val.1
  let b := e.val.2
  have hab : a ≠ b := e.property
  have hn : ∃ k : ℕ, (τ ^ k) a = b :=
    ((h a).symm.trans (h b)).exists_nat_pow_eq
  let k := Nat.find hn
  have hk : (τ ^ k) a = b := Nat.find_spec hn
  have hmin {i : ℕ} (hi : i < k) : (τ ^ i) a ≠ b := by
    intro he
    exact (not_lt_of_ge (Nat.find_min' hn he)) hi
  have hkpos : 0 < k := by
    by_contra! hle
    have hz : k = 0 := by omega
    exact hab (by simpa [hz] using hk)
  let S : Fin n → Prop := fun x => ∃ i : ℕ, 0 < i ∧ i ≤ k ∧ (τ ^ i) a = x
  have ha : ¬ S a := by
    rintro ⟨i, hi, hik, hia⟩
    refine hmin (i := k - i) (by omega) ?_
    calc
      (τ ^ (k - i)) a = (τ ^ (k - i)) ((τ ^ i) a) := by rw [hia]
      _ = (τ ^ (k - i + i)) a := by rw [pow_add, Equiv.Perm.mul_apply]
      _ = b := by rw [show k - i + i = k by omega, hk]
  have hb : S b := ⟨k, hkpos, le_rfl, hk⟩
  have hstep {x : Fin n} (hx : S x) : S (cut τ e x) := by
    have hxa : x ≠ a := fun he => ha (he ▸ hx)
    by_cases hxb : x = b
    · subst x
      refine ⟨1, by omega, by omega, ?_⟩
      change (τ ^ 1) a = (τ * Equiv.swap a b) b
      simp [Equiv.Perm.mul_apply]
    · obtain ⟨i, hi, hik, hix⟩ := hx
      have hilt : i < k := by
        by_contra! he
        have hki : i = k := by omega
        rw [hki, hk] at hix
        exact hxb hix.symm
      refine ⟨i + 1, by omega, by omega, ?_⟩
      change (τ ^ (i + 1)) a = (τ * Equiv.swap a b) x
      rw [show i + 1 = 1 + i by omega, pow_add]
      simp only [Equiv.Perm.mul_apply, pow_one, hix, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have horbit (j : ℕ) : S (((cut τ e) ^ j) b) := by
    induction j with
    | zero => simpa using hb
    | succ j ih =>
        rw [show j + 1 = 1 + j by omega, pow_add,
          Equiv.Perm.mul_apply, pow_one]
        exact hstep ih
  intro h'
  obtain ⟨j, hj⟩ := ((h' b).symm.trans (h' a)).exists_nat_pow_eq
  exact ha (hj ▸ horbit j)

theorem OMA.solution : type_of% @OMA.S_mo_509066.main := by
  classical
  intro n r pick F
  constructor
  · intro W τ
    by_cases h : Long r τ
    · have he := (mo509066_outside_empty r τ).2 h
      simp [fiber, allowed, h, he, eq_comm]
    · have he : (outside r τ).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (fun he => h ((mo509066_outside_empty r τ).1 he))
      simp [fiber, allowed, h, ← Finset.sum_mul, mo509066_cancel _ he]
  · let Q (e : CutPair n) (M : Finset (Fin n)) (τ : P n) : Prop :=
      valid r pick τ e M ∧ valid r pick (cut τ e) e M ∧ F (cut τ e) = -F τ
    have hs (e : CutPair n) (M : Finset (Fin n)) (τ : P n) :
        Q e M τ → Q e M (cut τ e) := by
      intro ⟨h₁, h₂, hf⟩
      refine ⟨h₂, ?_, ?_⟩
      · simpa only [mo509066_cut_twice] using h₁
      · rw [mo509066_cut_twice, hf, neg_neg]
    let J (e : CutPair n) (M : Finset (Fin n)) (τ : P n) : P n :=
      if Q e M τ then cut τ e else τ
    refine ⟨J, ?_, ?_, ?_, ?_, ?_⟩
    · intro e M τ
      by_cases h : Q e M τ
      · simp [J, h, hs e M τ h, mo509066_cut_twice]
      · simp [J, h]
    · intro e M τ hv
      by_cases h : Q e M τ
      · simpa only [J, if_pos h] using h.2.1
      · simpa only [J, if_neg h] using hv
    · intro e M τ h₁ h₂ hf
      exact if_pos (show Q e M τ from ⟨h₁, h₂, hf⟩)
    · intro e M τ hm
      by_cases h : Q e M τ
      · simp [J, h, weight, h.2.2]
      · exact (hm (if_neg h)).elim
    · intro τ h hf
      apply if_pos
      exact ⟨⟨Or.inr rfl, Finset.empty_subset _⟩,
        ⟨Or.inl (mo509066_cut_short r τ (pick τ) h), Finset.empty_subset _⟩, hf⟩
