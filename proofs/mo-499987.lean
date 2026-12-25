import OMAStatements.S_mo_499987

open OMA.S_mo_499987

theorem OMA.solution : type_of% @OMA.S_mo_499987.main := by
  -- change of the three boundary terms and of chi(T) under one blow-up
  have key : ∀ (L : Type) [AddCommGroup L] (B : L →+ L →+ ℤ), (∀ x y, B x y = B y x) →
      ∀ (K : L) (z : ℤ) (n : ℕ) (D : Fin n → L) (S : Finset (Fin n)) (a b c : ℤ),
        S.card = 1 ∨ S.card = 2 →
        chiRen (blowB B) (K, 1) z a b c (blowD D S)
          = chiRen B K z a b c D - 2 + a - b * ((S.card : ℚ) - 1) ^ 2 + c * (if S.card = 1 then 1 else 1) := by
    intro L _ B hB K z n D S a b c hS
    have bb : ∀ x y : L × ℤ, blowB B x y = B x.1 y.1 - x.2 * y.2 := fun _ _ => rfl
    have hc : ∀ i : Fin n, blowD D S i.castSucc = (D i, if i ∈ S then -1 else 0) := by
      intro i; simp [blowD]
    have hl : blowD D S (Fin.last n) = (0, 1) := by simp [blowD]
    have hsum : ∑ i, blowD D S i = (∑ i, D i, 1 - (S.card : ℤ)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [hc, hl]
      ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_ite_mem]; ring
    have h1 : ∑ i, (-((blowB B (blowD D S i) (blowD D S i) : ℚ) + blowB B (K, 1) (blowD D S i)) / 2)
        = ∑ i, (-((B (D i) (D i) : ℚ) + B K (D i)) / 2) + 1 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc, bb, bb]
        by_cases h : i ∈ S <;> simp [h]
      · rw [hl, bb, bb]
        simp
    have h3 : ∑ i, ∑ j, (if i < j then (blowB B (blowD D S i) (blowD D S j) : ℚ) else 0)
        = (∑ i, ∑ j, (if i < j then (B (D i) (D j) : ℚ) else 0)) + 1 := by
      have expand : ∑ i, ∑ j, (if i < j then (blowB B (blowD D S i) (blowD D S j) : ℚ) else 0)
          = (∑ i : Fin n, ∑ j : Fin n, (if i < j then
              ((B (D i) (D j) : ℚ) - (if i ∈ S then 1 else 0) * (if j ∈ S then 1 else 0)) else 0))
            + ∑ i : Fin n, (if i ∈ S then (1 : ℚ) else 0) := by
        rw [Fin.sum_univ_castSucc]
        have last0 : ∑ j, (if Fin.last n < j then
            (blowB B (blowD D S (Fin.last n)) (blowD D S j) : ℚ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg (not_lt.2 (Fin.le_last j))
        rw [last0, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.castSucc_lt_castSucc_iff]
          refine if_congr Iff.rfl ?_ rfl
          rw [hc, hc, bb]
          by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
        · rw [if_pos (Fin.castSucc_lt_last i), hc, hl, bb]
          by_cases hi : i ∈ S <;> simp [hi]
      have count : ∑ i : Fin n, (if i ∈ S then (1 : ℚ) else 0) = S.card := by
        rw [Finset.sum_ite_mem]; simp
      have pairs : (∑ i : Fin n, ∑ j : Fin n, (if i < j then
          (if i ∈ S then (1 : ℚ) else 0) * (if j ∈ S then 1 else 0) else 0)) = (S.card : ℚ) - 1 := by
        have restrict : (∑ i : Fin n, ∑ j : Fin n, (if i < j then
            (if i ∈ S then (1 : ℚ) else 0) * (if j ∈ S then 1 else 0) else 0))
            = ∑ i ∈ S, ∑ j ∈ S, (if i < j then (1 : ℚ) else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · exact Finset.sum_congr rfl fun j hj => by simp [hi, hj]
            · intro j _ hj; simp [hj]
          · intro i _ hi; simp [hi]
        rw [restrict]
        rcases hS with h | h
        · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
          simp
        · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h
          rw [Finset.card_pair hpq]
          rcases lt_or_gt_of_ne hpq with h' | h'
          · simp [Finset.sum_pair hpq, h', not_lt.2 h'.le]
            norm_num
          · simp [Finset.sum_pair hpq, h', not_lt.2 h'.le]
            norm_num
      have split : (∑ i : Fin n, ∑ j : Fin n, (if i < j then
            ((B (D i) (D j) : ℚ) - (if i ∈ S then 1 else 0) * (if j ∈ S then 1 else 0)) else 0))
          = (∑ i : Fin n, ∑ j : Fin n, (if i < j then (B (D i) (D j) : ℚ) else 0))
            - ∑ i : Fin n, ∑ j : Fin n, (if i < j then
                (if i ∈ S then (1 : ℚ) else 0) * (if j ∈ S then 1 else 0) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split <;> simp
      rw [expand, split, pairs, count]
      ring
    unfold chiRen
    rw [h1, h3, hsum]
    simp only [bb, ite_self]
    push_cast
    ring
  constructor
  · intro L _ B hB K z n D S hS
    constructor
    · rw [key L B hB K z n D S 2 0 0 hS]
      push_cast; ring
    · have hs : (∑ i, blowD D S i).1 = ∑ i, D i := by
        rw [Prod.fst_sum, Fin.sum_univ_castSucc]
        simp [blowD]
      rw [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, hs]
  · intro a b c h
    let B : ℤ →+ ℤ →+ ℤ := AddMonoidHom.mul
    have hB : ∀ x y : ℤ, B x y = B y x := fun x y => mul_comm x y
    have h1 := h ℤ B hB (-3) 1 1 (fun _ => 1) {0} (Or.inl rfl)
    have h2 := h ℤ B hB (-3) 1 2 (fun _ => 1) {0, 1} (Or.inr rfl)
    rw [key ℤ B hB _ _ _ _ _ _ _ _ (Or.inl rfl)] at h1
    rw [key ℤ B hB _ _ _ _ _ _ _ _ (Or.inr rfl)] at h2
    have c2 : ({0, 1} : Finset (Fin 2)).card = 2 := rfl
    rw [Finset.card_singleton] at h1
    rw [c2] at h2
    norm_num at h1 h2
    have e1 : (a : ℚ) + c = 2 := by linear_combination h1
    have e2 : (b : ℚ) = 0 := by linear_combination h1 - h2
    exact ⟨by exact_mod_cast e2, by exact_mod_cast e1⟩
