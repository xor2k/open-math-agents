import OMAStatements.S_mo_413429

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_413429.main := by
  classical
  intro G _ _ h a b
  by_contra hab
  let Z := Subgroup.center G
  have hZ : Z ≠ ⊤ := by
    intro ht
    have ha : a ∈ Subgroup.center G := by
      change a ∈ Z
      rw [ht]
      exact Subgroup.mem_top a
    exact hab ((Subgroup.mem_center_iff.mp ha b).symm)
  -- A nonabelian group has center of index at least four.
  have hi : 4 ≤ Z.index := by
    have hgt := Z.one_lt_index_of_ne_top hZ
    by_contra! hlt
    have hp : Z.index = 2 ∨ Z.index = 3 := by omega
    have : Fact (Nat.Prime Z.index) :=
      ⟨by
        rcases hp with h₂ | h₃
        · exact h₂ ▸ Nat.prime_two
        · exact h₃ ▸ Nat.prime_three⟩
    have : IsCyclic (G ⧸ Z) :=
      isCyclic_of_prime_card (show Nat.card (G ⧸ Z) = Z.index from rfl)
    exact hab ((isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm a b)
  have hz : 4 * Nat.card Z ≤ Nat.card G := calc
    4 * Nat.card Z ≤ Z.index * Nat.card Z := Nat.mul_le_mul_right _ hi
    _ = Nat.card G := by rw [mul_comm, Z.card_mul_index]
  let C (x : G) := Subgroup.centralizer ({x} : Set G)
  have : Fintype G := Fintype.ofFinite G
  have (x : G) : Fintype (C x) := Fintype.ofFinite (C x)
  have : Fintype Z := Fintype.ofFinite Z
  have hc (x : G) : 2 * Nat.card (C x) ≤ Nat.card G + if x ∈ Z then Nat.card G else 0 := by
    by_cases hx : x ∈ Z
    · have hle : Nat.card (C x) ≤ Nat.card G := Finite.card_subtype_le _
      simpa only [if_pos hx, two_mul] using Nat.add_le_add hle hle
    · have hproper : C x ≠ ⊤ := by
        intro ht
        apply hx
        apply Subgroup.mem_center_iff.mpr
        intro y
        have hy : y ∈ C x := by rw [ht]; exact Subgroup.mem_top y
        exact Subgroup.mem_centralizer_singleton_iff.mp hy
      have hindex : 2 ≤ (C x).index := (C x).one_lt_index_of_ne_top hproper
      rw [if_neg hx, add_zero, ← (C x).card_mul_index, mul_comm (Nat.card (C x))]
      exact Nat.mul_le_mul_right _ hindex
  -- Count commuting pairs by their first coordinate.
  let e : {p : G × G // Commute p.1 p.2} ≃ Σ x : G, C x :=
    { toFun := fun p => ⟨p.1.1, p.1.2, Subgroup.mem_centralizer_singleton_iff.mpr p.2.symm⟩
      invFun := fun p => ⟨(p.1, p.2), (Subgroup.mem_centralizer_singleton_iff.mp p.2.2).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : Nat.card {p : G × G // Commute p.1 p.2} = ∑ x : G, Nat.card (C x) := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Nat.card_eq_fintype_card]
  have hfilter : (Finset.univ.filter fun x : G => x ∈ Z).card = Nat.card Z := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ (fun x => by simp)).symm
  have hcount : 2 * Nat.card {p : G × G // Commute p.1 p.2} ≤
      Nat.card G * Nat.card G + Nat.card Z * Nat.card G := calc
    _ = ∑ x : G, 2 * Nat.card (C x) := by rw [hsum, Finset.mul_sum]
    _ ≤ ∑ x : G, (Nat.card G + if x ∈ Z then Nat.card G else 0) :=
      Finset.sum_le_sum fun x _ => hc x
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, hfilter]
      rfl
  rw [commProb_def, lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr Nat.card_pos) 2)] at h
  have hbound := Nat.mul_le_mul_right (Nat.card G) hz
  qify at hcount hbound
  nlinarith only [h, hcount, hbound]
