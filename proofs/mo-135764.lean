import OMAStatements.S_mo_135764

namespace OMA.Mo135764Proof

open OMA.S_mo_135764

private theorem wedge_div {n : ℕ} (a : Fin n → ℕ) (l : List (Fin n))
    (u : List (Fin n) → ℂ) (c : ℂ) :
    wedge a l (fun s => u s / c) = wedge a l u / c := by
  induction l generalizing u with
  | nil => simp [wedge]
  | cons i l ih =>
      rw [wedge, wedge, ih, sub_div, mul_div_assoc]

private theorem zero_weight {n k : ℕ} {L : Fin n → Prop} {f : Form n}
    (hL : ∀ i j, L i → L j → i = j) (hk : 2 ≤ k) (hf : Good L k f)
    (a : Fin n → ℕ) (ha : ∀ i, a i = 0) (l : List (Fin n)) :
    f a l = 0 := by
  classical
  obtain ⟨hlen, halt, hsupp, _⟩ := hf
  cases l with
  | nil => exact hlen a [] (by simp <;> omega)
  | cons i l =>
      cases l with
      | nil => exact hlen a [i] (by simp <;> omega)
      | cons j l =>
          by_cases hi : L i
          · by_cases hj : L j
            · rw [← hL i j hi hj]
              have h := halt a [] i i l
              simp only [List.nil_append] at h
              linear_combination (1 / 2 : ℂ) * h
            · exact hsupp a _ j (by simp) hj (ha j)
          · exact hsupp a _ i (by simp) hi (ha i)

end OMA.Mo135764Proof

open OMA.S_mo_135764 OMA.Mo135764Proof in
theorem OMA.solution : type_of% @OMA.S_mo_135764.main := by
  classical
  intro n k L hL hk f hf hclosed
  have hzero := zero_weight hL hk hf
  obtain ⟨hlen, halt, hsupp, C, R, hC, hR, hbound⟩ := hf
  let g : Form n := fun a l =>
    if h : ∃ i, 0 < a i then
      f a (Classical.choose h :: l) / (a (Classical.choose h) : ℂ)
    else 0
  refine ⟨g, ⟨?_, ?_, ?_, C, R, hC, hR, ?_⟩, ?_⟩
  · intro a l hl
    by_cases h : ∃ i, 0 < a i
    · simp only [g, dif_pos h]
      rw [hlen a _ (by simp only [List.length_cons]; omega), zero_div]
    · simp [g, h]
  · intro a p i j s
    by_cases h : ∃ i, 0 < a i
    · simp only [g, dif_pos h]
      have he := congrArg (fun z : ℂ => z / (a (Classical.choose h) : ℂ))
        (halt a (Classical.choose h :: p) i j s)
      simpa only [List.cons_append, neg_div] using he
    · simp [g, h]
  · intro a l i hi hn hz
    by_cases h : ∃ j, 0 < a j
    · simp only [g, dif_pos h]
      rw [hsupp a _ i (List.mem_cons_of_mem _ hi) hn hz, zero_div]
    · simp [g, h]
  · intro a l
    by_cases h : ∃ i, 0 < a i
    · simp only [g, dif_pos h, norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (Nat.one_le_cast.mpr (Classical.choose_spec h))).trans
        (hbound a _)
    · simpa [g, h] using mul_nonneg hC (pow_nonneg (by linarith : 0 ≤ R) (∑ i, a i))
  · intro a l
    by_cases h : ∃ i, 0 < a i
    · simp only [g, dif_pos h, wedge_div]
      let j := Classical.choose h
      have hj : (a j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Classical.choose_spec h))
      apply (div_eq_iff hj).2
      have he := hclosed a (j :: l)
      rw [wedge] at he
      rw [mul_comm]
      exact (sub_eq_zero.mp he).symm
    · simp only [g, dif_neg h]
      have ha (i : Fin n) : a i = 0 := Nat.eq_zero_of_not_pos (fun hi => h ⟨i, hi⟩)
      rw [hzero a ha l]
      simpa only [div_zero] using wedge_div a l (f a) 0
