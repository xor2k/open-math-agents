import OMAStatements.S_mo_436506

namespace OMA.S_mo_436506.Sol7

open OMA.S_mo_436506

open scoped Classical in
theorem card_eq_sum (W : Type) [Group W] [Fintype W] (w v : W) :
    springerTrace W w v = ∑ y : W, if w * y = y * v then 1 else 0 := by
  classical
  unfold springerTrace
  rw [Fintype.card_subtype, Finset.card_filter]

open scoped Classical in
theorem symm (W : Type) [Group W] [Fintype W] (w v : W) :
    springerTrace W w v = springerTrace W v w := by
  classical
  unfold springerTrace
  refine Fintype.card_congr ?_
  exact {
    toFun := fun y => ⟨y.1⁻¹, by
      have h := y.2
      calc v * y.1⁻¹ = y.1⁻¹ * (y.1 * v) * y.1⁻¹ := by group
        _ = y.1⁻¹ * (w * y.1) * y.1⁻¹ := by rw [h]
        _ = y.1⁻¹ * w := by group⟩
    invFun := fun y => ⟨y.1⁻¹, by
      have h := y.2
      calc w * y.1⁻¹ = y.1⁻¹ * (y.1 * w) * y.1⁻¹ := by group
        _ = y.1⁻¹ * (v * y.1) * y.1⁻¹ := by rw [h]
        _ = y.1⁻¹ * v := by group⟩
    left_inv := fun y => by simp
    right_inv := fun y => by simp }

open scoped Classical in
theorem part1 (W : Type) [Group W] [Fintype W] (K : Type) [CommRing K] (w v : W) :
    LinearMap.trace K (W → K) (springerOp K W w v) = (springerTrace W w v : K) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K W), Matrix.trace, card_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_apply, Pi.basisFun_repr]
  show Pi.single (M := fun _ => K) y (1:K) (w⁻¹ * y * v) = _
  rw [Pi.single_apply]
  congr 1
  apply propext
  constructor
  · intro h
    calc w * y = w * (w⁻¹ * y * v) := by rw [h]
      _ = y * v := by group
  · intro h
    calc w⁻¹ * y * v = w⁻¹ * (y * v) := by group
      _ = w⁻¹ * (w * y) := by rw [h]
      _ = y := by group

open scoped Classical in
theorem part2 (W : Type) [Group W] [Fintype W] (w v : W) :
    springerTrace W w v =
      if IsConj w v then Fintype.card (Subgroup.centralizer ({w} : Set W)) else 0 := by
  classical
  unfold springerTrace
  split_ifs with hc
  · obtain ⟨c, hc⟩ := isConj_iff.mp hc
    refine Fintype.card_congr ?_
    exact {
      toFun := fun y => ⟨y.1 * c, by
        rw [Subgroup.mem_centralizer_singleton_iff]
        have h := y.2
        exact (calc w * (y.1 * c) = (w * y.1) * c := by group
          _ = y.1 * v * c := by rw [h]
          _ = y.1 * (c * w * c⁻¹) * c := by rw [hc]
          _ = y.1 * c * w := by group).symm⟩
      invFun := fun z => ⟨z.1 * c⁻¹, by
        have h := Subgroup.mem_centralizer_singleton_iff.mp z.2
        rw [← hc]
        calc w * (z.1 * c⁻¹) = (w * z.1) * c⁻¹ := by group
          _ = z.1 * w * c⁻¹ := by rw [h]
          _ = z.1 * c⁻¹ * (c * w * c⁻¹) := by group⟩
      left_inv := fun y => by ext; simp
      right_inv := fun z => by ext; simp }
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun y => hc ?_⟩
    refine isConj_iff.mpr ⟨y.1⁻¹, ?_⟩
    have h := y.2
    calc y.1⁻¹ * w * y.1⁻¹⁻¹ = y.1⁻¹ * (w * y.1) := by group
      _ = y.1⁻¹ * (y.1 * v) := by rw [h]
      _ = v := by group

open scoped Classical in
theorem part4 (W : Type) [Group W] [Fintype W] (K : Type) [Field K] [CharZero K]
    (χ : W → K) (hχ : ∀ g x : W, χ (g * x * g⁻¹) = χ x) (v : W) :
    ∑ w : W, χ w * (springerTrace W w v : K) = (Fintype.card W : K) * χ v := by
  classical
  simp_rw [card_eq_sum]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ y : W, (∑ w : W, χ w * (if w * y = y * v then (1:K) else 0)) = χ v := by
    intro y
    have hiff : ∀ w : W, (w * y = y * v ↔ w = y * v * y⁻¹) := by
      intro w
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [h]; group
    simp_rw [hiff, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [hχ]
  simp_rw [this]
  simp [Finset.sum_const, nsmul_eq_mul]

open scoped Classical in
theorem part3 (W : Type) [Group W] [Fintype W] (w w' : W) :
    ∑ v : W, springerTrace W w v * springerTrace W w' v =
      Fintype.card W * springerTrace W w w' := by
  classical
  have key : ∀ v : W, springerTrace W w v * springerTrace W w' v =
      ∑ y : W, ∑ z : W, if w * y = y * v ∧ w' * z = z * v then 1 else 0 := by
    intro v
    rw [card_eq_sum, card_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp_all
  simp_rw [key]
  rw [Finset.sum_comm]
  have inner : ∀ y : W, (∑ v : W, ∑ z : W,
      if w * y = y * v ∧ w' * z = z * v then 1 else 0) = springerTrace W w w' := by
    intro y
    rw [Finset.sum_comm]
    have hiff : ∀ z v : W, (w * y = y * v ∧ w' * z = z * v) ↔
        (v = y⁻¹ * w * y ∧ w' * (z * y⁻¹) = (z * y⁻¹) * w) := by
      intro z v
      constructor
      · rintro ⟨h1, h2⟩
        have hv : v = y⁻¹ * w * y := by
          calc v = y⁻¹ * (y * v) := by group
            _ = y⁻¹ * (w * y) := by rw [h1]
            _ = y⁻¹ * w * y := by group
        refine ⟨hv, ?_⟩
        subst hv
        calc w' * (z * y⁻¹) = (w' * z) * y⁻¹ := by group
          _ = z * (y⁻¹ * w * y) * y⁻¹ := by rw [h2]
          _ = z * y⁻¹ * w := by group
      · rintro ⟨hv, h2⟩
        subst hv
        refine ⟨by group, ?_⟩
        calc w' * z = w' * (z * y⁻¹) * y := by group
          _ = z * y⁻¹ * w * y := by rw [h2]
          _ = z * (y⁻¹ * w * y) := by group
    simp_rw [hiff, ite_and]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [symm W w w', card_eq_sum]
    exact Fintype.sum_equiv (Equiv.mulRight y⁻¹) _ _ (fun z => rfl)
  simp_rw [inner]
  simp

end OMA.S_mo_436506.Sol7

open OMA.S_mo_436506.Sol7 in
theorem OMA.solution : type_of% @OMA.S_mo_436506.main := by
  refine ⟨part1, part2, part3, part4, ?_⟩
  intro K _ n d hd σ τ h
  ext i
  exact congrArg Fin.val (hd (congrFun h i))
