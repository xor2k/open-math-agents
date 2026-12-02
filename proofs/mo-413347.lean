import OMAStatements.S_mo_413347

namespace OMA.Mo413347

universe u

private def SquareZeroKernel {R S : Type*} [Ring R] [Ring S] (f : R →+* S) : Prop :=
  ∀ x y, f x = 0 → f y = 0 → x * y = 0

/-- Units lift across a square-zero kernel, so maximal ideals of the commutative
quotient pull back to completely prime ideals covering the nonunits. -/
private theorem propertyP {R S : Type*} [Ring R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hker : SquareZeroKernel f) : S_mo_413347.PropertyP R := by
  intro a ha
  have liftUnit (x : R) (hx : f x = 1) : IsUnit x := by
    have hz : f (x - 1) = 0 := by simp [hx]
    have hn : IsNilpotent (x - 1) := ⟨2, by rw [pow_two]; exact hker _ _ hz hz⟩
    simpa using hn.isUnit_add_one
  have hfa : ¬ IsUnit (f a) := by
    intro hu
    obtain ⟨b, hab, hba⟩ := isUnit_iff_exists.mp hu
    obtain ⟨c, hc⟩ := hf b
    have h₁ : IsUnit (a * c) := liftUnit _ (by simpa [hc] using hab)
    have h₂ : IsUnit (c * a) := liftUnit _ (by simpa [hc] using hba)
    obtain ⟨e, he, _⟩ := isUnit_iff_exists.mp h₁
    obtain ⟨d, _, hd⟩ := isUnit_iff_exists.mp h₂
    exact ha (isUnit_iff_exists_and_exists.mpr
      ⟨⟨c * e, by rwa [← mul_assoc]⟩, ⟨d * c, by rwa [mul_assoc]⟩⟩)
  obtain ⟨M, hM, haM⟩ := exists_max_ideal_of_mem_nonunits hfa
  refine ⟨M.toTwoSided.comap f, by simpa [TwoSidedIdeal.mem_comap], ?_, ?_⟩
  · simpa [TwoSidedIdeal.mem_comap, Ideal.ne_top_iff_one] using hM.ne_top
  · intro x y hxy
    simpa [TwoSidedIdeal.mem_comap] using
      hM.isPrime.mem_or_mem (show f x * f y ∈ M by
        simpa [TwoSidedIdeal.mem_comap] using hxy)

private theorem squareZeroKernel_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hker : SquareZeroKernel f) : SquareZeroKernel (Polynomial.mapRingHom f) := by
  intro p q hp hq
  have coeff_zero (r : Polynomial R) (hr : Polynomial.mapRingHom f r = 0) (n : ℕ) :
      f (r.coeff n) = 0 := by
    simpa [Polynomial.coeff_map] using congrArg (fun s : Polynomial S => s.coeff n) hr
  ext n
  rw [Polynomial.coeff_mul, Polynomial.coeff_zero]
  exact Finset.sum_eq_zero fun ij _ => hker _ _ (coeff_zero p hp _) (coeff_zero q hq _)

private def triangular (A : Type u) [Ring A] : Subring (Matrix (Fin 2) (Fin 2) A) where
  carrier := {M | M 1 0 = 0}
  zero_mem' := rfl
  one_mem' := by simp
  add_mem' {M N} hM hN := show M 1 0 + N 1 0 = 0 by rw [hM, hN, add_zero]
  neg_mem' {M} hM := show -(M 1 0) = 0 by rw [hM, neg_zero]
  mul_mem' {M N} hM hN := show (M * N) 1 0 = 0 by
    change M 1 0 = 0 at hM
    change N 1 0 = 0 at hN
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]

private theorem lowerLeft_zero {A : Type u} [Ring A] (M : triangular A) :
    M.val 1 0 = 0 :=
  M.property

private def diagonalMap (A : Type u) [Ring A] : triangular A →+* A × A where
  toFun M := (M.val 0 0, M.val 1 1)
  map_zero' := rfl
  map_one' := by simp
  map_add' _ _ := rfl
  map_mul' M N := by
    change ((M.val * N.val) 0 0, (M.val * N.val) 1 1) =
      (M.val 0 0 * N.val 0 0, M.val 1 1 * N.val 1 1)
    simp [Matrix.mul_apply, Fin.sum_univ_two, lowerLeft_zero]

private theorem diagonalMap_surjective (A : Type u) [Ring A] :
    Function.Surjective (diagonalMap A) := by
  rintro ⟨a, b⟩
  refine ⟨⟨Matrix.diagonal ![a, b], ?_⟩, ?_⟩
  · change Matrix.diagonal ![a, b] 1 0 = 0
    simp [Matrix.diagonal_apply_ne]
  · change (Matrix.diagonal ![a, b] 0 0, Matrix.diagonal ![a, b] 1 1) = (a, b)
    simp

private theorem diagonalMap_squareZero (A : Type u) [Ring A] :
    SquareZeroKernel (diagonalMap A) := by
  intro M N hM hN
  have hM₀ : M.val 0 0 = 0 := congrArg Prod.fst hM
  have hM₁ : M.val 1 1 = 0 := congrArg Prod.snd hM
  have hN₀ : N.val 0 0 = 0 := congrArg Prod.fst hN
  have hN₁ : N.val 1 1 = 0 := congrArg Prod.snd hN
  apply Subtype.ext
  change M.val * N.val = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, lowerLeft_zero, hM₀, hM₁, hN₀, hN₁]

private theorem triangular_noncommutative (A : Type u) [Ring A] [Nontrivial A] :
    ∃ x y : triangular A, x * y ≠ y * x := by
  let x : triangular A := ⟨Matrix.single 0 0 1, by
    change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : A) 1 0 = 0
    simp⟩
  let y : triangular A := ⟨Matrix.single 0 1 1, by
    change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : A) 1 0 = 0
    simp⟩
  refine ⟨x, y, fun h => ?_⟩
  have h' := congrArg (fun M : triangular A => M.val 0 1) h
  change (x.val * y.val) 0 1 = (y.val * x.val) 0 1 at h'
  simp [x, y, Matrix.mul_apply, Matrix.single_apply] at h'

private def Eligible (R : RingCat.{u}) : Prop :=
  (∃ x y : R, x * y ≠ y * x) ∧
    ∃ (S : CommRingCat.{u}) (f : R →+* S), Function.Surjective f ∧ SquareZeroKernel f

end OMA.Mo413347

open OMA.Mo413347 in
theorem OMA.solution : type_of% @OMA.S_mo_413347.main := by
  refine ⟨{R | Eligible R}, ?_, ?_⟩
  · refine ⟨RingCat.of (triangular (ULift ℤ)), ?_⟩
    exact ⟨triangular_noncommutative _,
      CommRingCat.of (ULift ℤ × ULift ℤ), diagonalMap _, diagonalMap_surjective _,
      diagonalMap_squareZero _⟩
  · rintro R ⟨⟨x, y, hxy⟩, S, f, hf, hker⟩
    refine ⟨⟨x, y, hxy⟩, propertyP f hf hker, ?_⟩
    refine ⟨⟨Polynomial.C x, Polynomial.C y, ?_⟩,
      CommRingCat.of (Polynomial S), Polynomial.mapRingHom f,
      Polynomial.map_surjective f hf, squareZeroKernel_map f hker⟩
    intro h
    apply hxy
    apply Polynomial.C_injective
    simpa only [map_mul] using h
