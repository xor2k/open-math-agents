import OMAStatements.S_mo_87770
open OMA.S_mo_87770

noncomputable def monomial87770 (z : ℤ) : Laurent 1 :=
  AddMonoidAlgebra.single (fun _ : Fin 1 => z) 1

lemma monomial87770_mul (z w : ℤ) :
    monomial87770 z * monomial87770 w = monomial87770 (z + w) := by
  simp [monomial87770, AddMonoidAlgebra.single_mul_single]
  rfl

lemma monomial87770_zero : monomial87770 0 = 1 := by
  rw [monomial87770, AddMonoidAlgebra.one_def]
  rfl

lemma powerSum87770 (r : ℕ+) :
    powerSum 1 r = monomial87770 (r.val : ℤ) + monomial87770 (-(r.val : ℤ)) := by
  classical
  rw [powerSum, Fin.sum_univ_one]
  have h (z : ℤ) : Pi.single (0 : Fin 1) z = fun _ : Fin 1 => z := by
    funext i
    fin_cases i
    simp
  simp only [h, monomial87770]

lemma powerProduct87770_relation :
    powerProduct 1 ((1 : ℕ+) ::ₘ (1 : ℕ+) ::ₘ (0 : Partition)) =
      powerProduct 1 ((2 : ℕ+) ::ₘ (0 : Partition)) +
        (2 : ℚ) • powerProduct 1 (0 : Partition) := by
  simp only [powerProduct, Multiset.map_cons, Multiset.map_zero,
    Multiset.prod_cons, Multiset.prod_zero, mul_one, powerSum87770]
  change (monomial87770 1 + monomial87770 (-1)) *
      (monomial87770 1 + monomial87770 (-1)) =
    monomial87770 2 + monomial87770 (-2) + (2 : ℚ) • (1 : Laurent 1)
  simp only [add_mul, mul_add, monomial87770_mul]
  norm_num [monomial87770_zero]
  module

lemma powerProduct87770_dependent : ¬ LinearIndependent ℚ (powerProduct 1) := by
  classical
  intro hi
  let p : Partition := (1 : ℕ+) ::ₘ (1 : ℕ+) ::ₘ (0 : Partition)
  let q : Partition := (2 : ℕ+) ::ₘ (0 : Partition)
  have hpq : p ≠ q := by
    intro he
    have hc := congrArg Multiset.card he
    simp [p, q] at hc
  have hp0 : p ≠ 0 := by
    intro he
    have hc := congrArg Multiset.card he
    simp [p] at hc
  let c : Partition →₀ ℚ :=
    Finsupp.single p 1 - (Finsupp.single q 1 + Finsupp.single 0 2)
  have hc : Finsupp.linearCombination ℚ (powerProduct 1) c = 0 := by
    simp only [c, map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    exact sub_eq_zero.mpr powerProduct87770_relation
  have hz : c = 0 := (linearIndependent_iff.mp hi) c hc
  have he := congrArg (fun l : Partition →₀ ℚ => l p) hz
  simpa [c, Finsupp.single_apply, hpq, hp0, Ne.symm hpq, Ne.symm hp0] using he

theorem OMA.solution : type_of% @OMA.S_mo_87770.main := by
  constructor
  · intro h
    exact powerProduct87770_dependent (h 1 Nat.zero_lt_one).1
  · intro h
    exact powerProduct87770_dependent (h 1 Nat.zero_lt_one).1
