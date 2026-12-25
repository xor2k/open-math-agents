import OMAStatements.S_mo_345758

theorem OMA.solution : type_of% @OMA.S_mo_345758.main := by
  intro R _ σ E u v huv hvu hu hv hE _ h2
  have h1 : ∀ y : R, u * (v * y) = y := fun y => by rw [← mul_assoc, huv, one_mul]
  have h3 : ∀ y : R, v * (u * y) = y := fun y => by rw [← mul_assoc, hvu, one_mul]
  refine ⟨fun x => ⟨?_, ?_⟩, ?_, fun a b ha hb => ⟨?_, ?_⟩⟩
  · apply h2
    calc E x + u * E (v * x) + (E x + u * E (v * x))
        = (E x + E x) + u * (E (v * x) + E (v * x)) := by rw [mul_add]; abel
      _ = x + x := by
        rw [hE, hE, map_mul, hv, neg_mul, mul_add, mul_neg, h1, h1]; abel
  · apply h2
    calc E x + E (x * u) * v + (E x + E (x * u) * v)
        = (E x + E x) + (E (x * u) + E (x * u)) * v := by rw [add_mul]; abel
      _ = x + x := by
        rw [hE, hE, map_mul, hu, mul_neg, add_mul, neg_mul, mul_assoc, mul_assoc, huv,
          mul_one, mul_one]; abel
  · rw [huv, one_add_one_eq_two]
  · apply h2
    rw [hE, map_add, map_mul, ha, hb, hu, neg_mul]; abel
  · apply h2
    rw [hE, map_mul, map_add, map_mul, ha, hb, hu, hv, mul_add, h3, neg_mul, neg_mul, mul_add,
      mul_neg, h3]; abel
