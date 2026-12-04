import OMAStatements.S_mo_38063
open OMA.S_mo_38063

lemma mo38063_digits (n : ℕ) (d : Fin n → ℤ) (c : ℤ)
    (hd : ∀ i, -4 ≤ d i ∧ d i ≤ 4)
    (h : (∑ i, d i * (5 : ℤ)^i.val) + c * 5^n = 0) :
    (∀ i, d i = 0) ∧ c = 0 := by
  induction n generalizing c with
  | zero =>
    simp at h
    exact ⟨fun i => Fin.elim0 i, h⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at h
    have hs :
        (∑ i : Fin n, d i.succ * (5 : ℤ)^(i.val + 1)) =
          5 * ∑ i : Fin n, d i.succ * (5 : ℤ)^i.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_succ]
      ring
    rw [hs, pow_succ] at h
    have hh : d 0 + 5 * ((∑ i : Fin n, d i.succ * (5 : ℤ)^i.val) + c * 5^n) = 0 := by
      convert h using 1
      ring
    have hzero : d 0 = 0 := by
      have := hd 0
      omega
    have htail : (∑ i : Fin n, d i.succ * (5 : ℤ)^i.val) + c * 5^n = 0 := by
      omega
    obtain ⟨hz, hc⟩ := ih (fun i => d i.succ) c (fun i => hd i.succ) htail
    exact ⟨fun i => Fin.cases hzero hz i, hc⟩

lemma mo38063_expand (n : ℕ) (a : Fin n → ℤ) (T t : ℤ) (x y : Fin n → ℤ) :
    t * (-(∑ i : Fin n, (5 : ℤ)^i.val) - T * 5^n) +
        (∑ i, x i * (5 : ℤ)^i.val) +
        (∑ i, y i * (2 * (5 : ℤ)^i.val + a i * 5^n)) =
      (∑ i, (x i + 2 * y i - t) * (5 : ℤ)^i.val) +
        ((∑ i, y i * a i) - t * T) * 5^n := by
  have hy : (∑ i, y i * (2 * (5 : ℤ)^i.val + a i * 5^n)) =
      (∑ i, (2 * y i) * (5 : ℤ)^i.val) + (∑ i, y i * a i) * 5^n := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hy]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_38063.main := by
  intro n a T
  constructor
  · rintro ⟨b, hb⟩
    let x : Fin n → ℤ := fun i => if b i then -1 else 1
    let y : Fin n → ℤ := fun i => if b i then 1 else 0
    refine ⟨1, x, y, by norm_num, ?_, Or.inl (by norm_num), ?_⟩
    · intro i
      cases hbi : b i <;> norm_num [x, y, hbi]
    rw [mo38063_expand]
    have hd (i : Fin n) : x i + 2 * y i - 1 = 0 := by
      cases hbi : b i <;> norm_num [x, y, hbi]
    have hy (i : Fin n) : y i * a i = (if b i then a i else 0) := by
      cases hbi : b i <;> simp [y, hbi]
    simp [hd, hy, hb]
  · rintro ⟨t, x, y, ht, hxy, hnz, he⟩
    rw [mo38063_expand] at he
    obtain ⟨hd, hc⟩ :=
      mo38063_digits n (fun i => x i + 2 * y i - t) _ (fun i => by
        have := hxy i
        omega) he
    have htne : t ≠ 0 := by
      intro ht0
      rcases hnz with ht' | ⟨i, hi⟩
      · exact ht' ht0
      · have hb := hxy i
        have hdi := hd i
        rcases hi with hx | hy <;> omega
    let b : Fin n → Bool := fun i => decide (y i ≠ 0)
    have hya (i : Fin n) : y i * a i = t * (if b i then a i else 0) := by
      by_cases hy : y i = 0
      · simp [b, hy]
      · have hbi : b i = true := by simp [b, hy]
        have hy' : y i = t := by
          have := hxy i
          have := hd i
          omega
        simp [hbi, hy']
    have hprod : t * ((∑ i, if b i then a i else 0) - T) = 0 := by
      rw [mul_sub, Finset.mul_sum]
      simpa only [hya] using hc
    exact ⟨b, sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left htne)⟩
