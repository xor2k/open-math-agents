import OMAStatements.S_mo_337999

/-!
Source: https://mathoverflow.net/questions/337999
Credit: @Kay0k1

Products of functionals separate the points of tensor powers of a free module, so every identity
for star products is equivalent to the dual identity for the coproduct.
-/

namespace OMA.P_mo_337999

open TensorProduct OMA.S_mo_337999

section
variable {K : Type} [CommRing K] {M N P : Type} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [AddCommGroup P] [Module K P]

@[simp] lemma ext_tmul (f : Module.Dual K M) (g : Module.Dual K N) (x : M) (y : N) :
    extP f g (x ⊗ₜ y) = f x * g y := by simp [extP]

lemma coord_eq {ι κ : Type*} (b : Module.Basis ι K M) (c : Module.Basis κ K N) (i : ι) (j : κ) :
    (b.tensorProduct c).coord (i, j) = extP (b.coord i) (c.coord j) := by
  apply TensorProduct.ext'
  intro x y
  simp [mul_comm]

lemma sep1 [Module.Free K M] {x y : M} (h : ∀ f : Module.Dual K M, f x = f y) : x = y := by
  refine (Module.Free.chooseBasis K M).ext_elem fun i => ?_
  exact h ((Module.Free.chooseBasis K M).coord i)

lemma sep2 [Module.Free K M] [Module.Free K N] {x y : M ⊗[K] N}
    (h : ∀ (f : Module.Dual K M) (g : Module.Dual K N), extP f g x = extP f g y) : x = y := by
  let b := Module.Free.chooseBasis K M
  let c := Module.Free.chooseBasis K N
  refine (b.tensorProduct c).ext_elem fun ⟨i, j⟩ => ?_
  have := h (b.coord i) (c.coord j)
  rw [← coord_eq] at this
  exact this

lemma sep3 [Module.Free K M] [Module.Free K N] [Module.Free K P] {x y : M ⊗[K] (N ⊗[K] P)}
    (h : ∀ (f : Module.Dual K M) (g : Module.Dual K N) (k : Module.Dual K P),
      extP f (extP g k) x = extP f (extP g k) y) : x = y := by
  let b := Module.Free.chooseBasis K M
  let c := Module.Free.chooseBasis K N
  let d := Module.Free.chooseBasis K P
  refine (b.tensorProduct (c.tensorProduct d)).ext_elem fun ⟨i, j, k⟩ => ?_
  have := h (b.coord i) (c.coord j) (d.coord k)
  rw [← coord_eq, ← coord_eq] at this
  exact this
end

variable {K H : Type} [CommRing K] [Ring H] [Algebra K H]

lemma left_eq (A B : H →ₗ[K] H ⊗[K] H) (f g h : Module.Dual K H) :
    starP B (starP A f g) h = extP f (extP g h) ∘ₗ
      ((TensorProduct.assoc K H H H).toLinearMap ∘ₗ A.rTensor H ∘ₗ B) := by
  have key : extP (starP A f g) h = extP f (extP g h) ∘ₗ
      ((TensorProduct.assoc K H H H).toLinearMap ∘ₗ A.rTensor H) := by
    apply TensorProduct.ext'
    intro x y
    simp only [ext_tmul, starP, LinearMap.comp_apply, LinearMap.rTensor_tmul]
    induction A x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_assoc]
    | add a b ha hb => simp only [map_add, add_mul, ha, hb, TensorProduct.add_tmul]
  rw [starP, key]; rfl

lemma right_eq (A B : H →ₗ[K] H ⊗[K] H) (f g h : Module.Dual K H) :
    starP B f (starP A g h) = extP f (extP g h) ∘ₗ (A.lTensor H ∘ₗ B) := by
  have key : extP f (starP A g h) = extP f (extP g h) ∘ₗ A.lTensor H := by
    apply TensorProduct.ext'
    intro x y
    simp [starP]
  rw [starP, key]; rfl

lemma assoc_iff [Module.Free K H] (Δ : H →ₗ[K] H ⊗[K] H) :
    (∀ f g h, starP Δ (starP Δ f g) h = starP Δ f (starP Δ g h)) ↔ assocr Δ Δ = 0 := by
  have e : assocr Δ Δ = 0 ↔ (TensorProduct.assoc K H H H).toLinearMap ∘ₗ Δ.rTensor H ∘ₗ Δ =
      Δ.lTensor H ∘ₗ Δ := by
    constructor
    · intro h
      apply LinearMap.ext
      intro x
      have := LinearMap.congr_fun h x
      rw [assocr, LinearMap.sub_apply] at this
      exact eq_of_sub_eq_zero this
    · intro h
      apply LinearMap.ext
      intro x
      rw [assocr, LinearMap.sub_apply, h]
      exact sub_self _
  rw [e]
  constructor
  · intro H'
    ext x
    refine sep3 fun f g h => ?_
    have := LinearMap.congr_fun (H' f g h) x
    rw [left_eq, right_eq] at this
    exact this
  · intro e f g h
    rw [left_eq, right_eq, e]

lemma assocr_add (Δ m : H →ₗ[K] H ⊗[K] H) :
    assocr (Δ + m) (Δ + m) = assocr Δ Δ + ((assocr Δ m + assocr m Δ) + assocr m m) := by
  simp only [assocr, LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.comp_add,
    LinearMap.add_comp]
  abel

lemma counit_l (ε f : Module.Dual K H) (t : H ⊗[K] H) :
    extP ε f t = f (TensorProduct.lid K H (ε.rTensor H t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

lemma counit_r (ε f : Module.Dual K H) (t : H ⊗[K] H) :
    extP f ε t = f (TensorProduct.rid K H (ε.lTensor H t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

lemma ext_pull (f g : Module.Dual K H) (s t : H ⊗[K] H) :
    extP (pull f) (pull g) (TensorProduct.tensorTensorTensorComm K H H H H (s ⊗ₜ t)) =
      extP f g (s * t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, add_mul, ha, hb]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, mul_add, hc, hd]
    | tmul c d => simp [pull]

lemma ext_map (f g : Module.Dual K H) (T : H →ₗ[K] H) :
    extP f g ∘ₗ TensorProduct.map T T = extP (f ∘ₗ T) (g ∘ₗ T) := by
  apply TensorProduct.ext'
  intro x y
  simp

end OMA.P_mo_337999

open TensorProduct OMA.S_mo_337999 OMA.P_mo_337999 in
theorem OMA.solution : type_of% @OMA.S_mo_337999.main := by
  intro K H _ _ _ _ Δ
  refine ⟨?_, assoc_iff Δ, ?_, ?_, ?_, ?_⟩
  · intro Δ' h
    apply LinearMap.ext
    intro x
    exact sep2 fun f g => LinearMap.congr_fun (h f g) x
  · intro ε
    constructor
    · intro h x
      constructor
      · refine sep1 (K := K) fun f => ?_
        rw [← counit_l]
        exact LinearMap.congr_fun (h f).1 x
      · refine sep1 (K := K) fun f => ?_
        rw [← counit_r]
        exact LinearMap.congr_fun (h f).2 x
    · intro h f
      constructor
      · ext x
        change extP ε f (Δ x) = f x
        rw [counit_l, (h x).1]
      · ext x
        change extP f ε (Δ x) = f x
        rw [counit_r, (h x).2]
  · constructor
    · intro h x y
      refine sep2 fun f g => ?_
      rw [← ext_pull]
      exact LinearMap.congr_fun (h f g) (x ⊗ₜ y)
    · intro h f g
      apply TensorProduct.ext'
      intro x y
      change extP f g (Δ (x * y)) = extP (pull f) (pull g)
        (TensorProduct.tensorTensorTensorComm K H H H H (Δ x ⊗ₜ Δ y))
      rw [ext_pull, h]
  · intro Δ' T
    constructor
    · constructor
      · intro h
        apply LinearMap.ext
        intro x
        refine sep2 fun f g => ?_
        have := LinearMap.congr_fun (h f g) x
        rw [starP, starP, ← ext_map] at this
        exact this.symm
      · intro h f g
        rw [starP, starP, ← ext_map, LinearMap.comp_assoc, LinearMap.comp_assoc, h]
    · constructor
      · intro h x y
        refine sep1 (K := K) fun f => ?_
        exact (LinearMap.congr_fun (h f) (x ⊗ₜ y)).symm
      · intro h f
        apply TensorProduct.ext'
        intro x y
        exact (congrArg f (h x y)).symm
  · intro h0 m
    rw [assoc_iff, assocr_add, h0, zero_add]
