import OMAStatements.S_mo_428578

open OMA.S_mo_428578

def OMA.mo428578Eval {n : ℕ} (b : Fin n → ℝ) : (Fin n → ℤ) →+ ℝ where
  toFun z := ∑ j, b j * (z j : ℝ)
  map_zero' := by
    change (∑ j, b j * ((0 : Fin n → ℤ) j : ℝ)) = 0
    simp
  map_add' x y := by
    change (∑ j, b j * ((x j + y j : ℤ) : ℝ)) =
      (∑ j, b j * (x j : ℝ)) + (∑ j, b j * (y j : ℝ))
    simp only [Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_428578.main := by
  classical
  intro m n a _ hhalf hatomic
  obtain ⟨ℓ, hℓ⟩ := hhalf
  let row (i : Fin m) : (Fin n → ℤ) →+ ℝ := OMA.mo428578Eval (a i)
  have row_nonneg {u : Fin n → ℤ} (hu : u ∈ H a) (i : Fin m) :
      0 ≤ row i u := by
    change ∀ k, 0 ≤ row k u at hu
    exact hu i
  have some_row_pos (u : Fin n → ℤ) (hu : u ∈ H a) (hne : u ≠ 0) :
      ∃ i, 0 < row i u := by
    by_contra h
    have hz (i : Fin m) : row i u = 0 :=
      le_antisymm (le_of_not_gt (fun hi => h ⟨i, hi⟩)) (row_nonneg hu i)
    have hneg : -u ∈ H a := by
      change ∀ i, 0 ≤ row i (-u)
      intro i
      simp only [map_neg, hz i, neg_zero, le_refl]
    have hp : 0 < OMA.mo428578Eval ℓ u := hℓ u hu hne
    have hn : 0 < OMA.mo428578Eval ℓ (-u) :=
      hℓ (-u) hneg (neg_ne_zero.mpr hne)
    rw [map_neg] at hn
    exact (not_lt_of_ge hp.le) (neg_pos.mp hn)
  let support (u : Fin n → ℤ) : Finset (Fin m) :=
    Finset.univ.filter (fun i => 0 < row i u)
  have mem_support (u : Fin n → ℤ) (i : Fin m) :
      i ∈ support u ↔ 0 < row i u := by
    simp [support]
  let representative (s : Finset (Fin m)) : Fin n → ℤ :=
    if h : ∃ v, OMA.S_mo_428578.IsAtom a v ∧ support v = s then
      Classical.choose h
    else 0
  have representative_spec (s : Finset (Fin m))
      (h : ∃ v, OMA.S_mo_428578.IsAtom a v ∧ support v = s) :
      OMA.S_mo_428578.IsAtom a (representative s) ∧ support (representative s) = s := by
    simpa only [representative, dif_pos h] using Classical.choose_spec h
  have representative_mem (s : Finset (Fin m)) : representative s ∈ H a := by
    by_cases h : ∃ v, OMA.S_mo_428578.IsAtom a v ∧ support v = s
    · exact (representative_spec s h).1.1
    · have hzero : representative s = 0 := by
        simp only [representative, dif_neg h]
      rw [hzero]
      change ∀ i, 0 ≤ row i 0
      intro i
      simp only [map_zero, le_refl]
  have compare_rows (u : Fin n → ℤ) (hu : OMA.S_mo_428578.IsAtom a u) :
      ∃ i, 0 < row i (representative (support u)) ∧
        row i (representative (support u)) ≤ row i u := by
    let v := representative (support u)
    change ∃ i, 0 < row i v ∧ row i v ≤ row i u
    have hs := representative_spec (support u) ⟨u, hu, rfl⟩
    have hv : OMA.S_mo_428578.IsAtom a v := hs.1
    have heq : support v = support u := hs.2
    by_cases h : v = u
    · rw [h]
      obtain ⟨i, hi⟩ := some_row_pos u hu.1 hu.2.1
      exact ⟨i, hi, le_rfl⟩
    · by_contra hex
      have hle (i : Fin m) : row i u ≤ row i v := by
        by_contra hn
        have hi : row i v < row i u := lt_of_not_ge hn
        have hiu : i ∈ support u :=
          (mem_support u i).mpr (lt_of_le_of_lt (row_nonneg hv.1 i) hi)
        have hiv : i ∈ support v := by
          simpa only [heq] using hiu
        exact hex ⟨i, (mem_support v i).mp hiv, hi.le⟩
      have hsub : v - u ∈ H a := by
        change ∀ i, 0 ≤ row i (v - u)
        intro i
        rw [map_sub]
        exact sub_nonneg.mpr (hle i)
      have hsplit : v = u + (v - u) := by
        calc
          v = (v - u) + u := (sub_add_cancel v u).symm
          _ = u + (v - u) := add_comm _ _
      rcases hv.2.2 u hu.1 (v - u) hsub hsplit with hzero | hzero
      · exact hu.2.1 hzero
      · exact h (sub_eq_zero.mp hzero)
  let weight (s : Finset (Fin m)) (i : Fin m) : ℝ :=
    (row i (representative s))⁻¹
  let measure (u : Fin n → ℤ) : ℝ :=
    ∑ s : Finset (Fin m), ∑ i : Fin m, weight s i * row i u
  have measure_add (u v : Fin n → ℤ) : measure (u + v) = measure u + measure v := by
    simp only [measure, map_add, mul_add, Finset.sum_add_distrib]
  have measure_atom (u : Fin n → ℤ) (hu : OMA.S_mo_428578.IsAtom a u) :
      1 ≤ measure u := by
    obtain ⟨i, hp, hle⟩ := compare_rows u hu
    have weight_nonneg (s : Finset (Fin m)) (j : Fin m) : 0 ≤ weight s j :=
      inv_nonneg.mpr (row_nonneg (representative_mem s) j)
    have term_nonneg (s : Finset (Fin m)) (j : Fin m) :
        0 ≤ weight s j * row j u :=
      mul_nonneg (weight_nonneg s j) (row_nonneg hu.1 j)
    calc
      1 = weight (support u) i * row i (representative (support u)) :=
        (inv_mul_cancel₀ hp.ne').symm
      _ ≤ weight (support u) i * row i u :=
        mul_le_mul_of_nonneg_left hle (weight_nonneg (support u) i)
      _ ≤ ∑ j : Fin m, weight (support u) j * row j u :=
        Finset.single_le_sum (fun j _ => term_nonneg (support u) j) (Finset.mem_univ i)
      _ ≤ measure u := by
        change (∑ j : Fin m, weight (support u) j * row j u) ≤
          ∑ s : Finset (Fin m), ∑ j : Fin m, weight s j * row j u
        exact Finset.single_le_sum
          (fun s _ => Finset.sum_nonneg (fun j _ => term_nonneg s j))
          (Finset.mem_univ (support u))
  have length_bound : ∀ l : List (Fin n → ℤ),
      (∀ x ∈ l, OMA.S_mo_428578.IsAtom a x) → (l.length : ℝ) ≤ measure l.sum := by
    intro l
    induction l with
    | nil =>
        intro _
        simp [measure]
    | cons x xs ih =>
        intro hl
        have hx := measure_atom x (hl x (by simp))
        have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
        rw [List.length_cons, List.sum_cons, measure_add]
        change ((xs.length + 1 : ℕ) : ℝ) ≤ measure x + measure xs.sum
        rw [Nat.cast_add, Nat.cast_one, add_comm (xs.length : ℝ) 1]
        exact add_le_add hx hxs
  refine ⟨hatomic, ?_⟩
  intro z _
  obtain ⟨N, hN⟩ := exists_nat_ge (measure z)
  refine ⟨N, ?_⟩
  intro l hl hsum
  have hcast : (l.length : ℝ) ≤ (N : ℝ) := calc
    _ ≤ measure l.sum := length_bound l hl
    _ = measure z := congrArg measure hsum
    _ ≤ _ := hN
  exact_mod_cast hcast
