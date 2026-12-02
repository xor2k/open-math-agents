import OMAStatements.S_mo_348760
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Abel

open scoped BigOperators

namespace Mo348760

/- In Mare's functional-quiver example (MathOverflow 348760), the arrows
   from i to f i generate the socles. Use instead one degree-one arrow
   for each ordered pair. All length-two paths from i to f i represent
   the same degree-two element, and all other products of two arrows vanish. -/
private structure Graded (K : Type) {n : ℕ} (_f : Fin n → Fin n) where
  diag : Fin n → K
  arrows : Fin n → Fin n → K
  socle : Fin n → K

variable {K : Type} {n : ℕ} {f : Fin n → Fin n}

private def toProduct : Graded K f ≃
    (Fin n → K) × (Fin n → Fin n → K) × (Fin n → K) where
  toFun x := (x.diag, x.arrows, x.socle)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem coordinates {x y : Graded K f}
    (hd : ∀ i, x.diag i = y.diag i) (ha : ∀ i j, x.arrows i j = y.arrows i j)
    (hs : ∀ i, x.socle i = y.socle i) : x = y :=
  toProduct.injective
    (Prod.ext (funext hd) (Prod.ext (funext fun i => funext (ha i)) (funext hs)))

variable [Field K]

private instance : AddCommGroup (Graded K f) :=
  (toProduct (K := K) (f := f)).addCommGroup

private instance : Module K (Graded K f) :=
  (toProduct (K := K) (f := f)).module K

private theorem graded_zero : (0 : Graded K f) = ⟨0, 0, 0⟩ := rfl

private theorem graded_add (x y : Graded K f) :
    x + y = ⟨x.diag + y.diag, x.arrows + y.arrows, x.socle + y.socle⟩ := rfl

private theorem graded_smul (c : K) (x : Graded K f) :
    c • x = ⟨c • x.diag, c • x.arrows, c • x.socle⟩ := rfl

private def gradedOne : Graded K f := ⟨1, 0, 0⟩

private def gradedMul (x y : Graded K f) : Graded K f :=
  ⟨fun i => x.diag i * y.diag i,
   fun i j => x.diag i * y.arrows i j + x.arrows i j * y.diag j,
   fun i => x.diag i * y.socle i + (∑ j, x.arrows i j * y.arrows j (f i)) +
     x.socle i * y.diag (f i)⟩

private instance : Ring (Graded K f) where
  __ := (inferInstance : AddCommGroup (Graded K f))
  one := gradedOne
  mul := gradedMul
  one_mul x := by
    change gradedMul gradedOne x = x
    refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;>
      simp [gradedOne, gradedMul]
  mul_one x := by
    change gradedMul x gradedOne = x
    refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;>
      simp [gradedOne, gradedMul]
  zero_mul x := by
    change gradedMul 0 x = 0
    refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;>
      simp [gradedMul, graded_zero]
  mul_zero x := by
    change gradedMul x 0 = 0
    refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;>
      simp [gradedMul, graded_zero]
  mul_assoc x y z := by
    change gradedMul (gradedMul x y) z = gradedMul x (gradedMul y z)
    refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;>
      simp only [gradedMul, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_add_distrib, mul_assoc] <;> abel
  left_distrib x y z := by
    change gradedMul x (y + z) = gradedMul x y + gradedMul x z
    refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;>
      simp only [gradedMul, graded_add, Pi.add_apply, mul_add,
        Finset.sum_add_distrib] <;> ac_rfl
  right_distrib x y z := by
    change gradedMul (x + y) z = gradedMul x z + gradedMul y z
    refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;>
      simp only [gradedMul, graded_add, Pi.add_apply, add_mul,
        Finset.sum_add_distrib] <;> ac_rfl

private theorem graded_mul (x y : Graded K f) : x * y = gradedMul x y := rfl

private instance : Algebra K (Graded K f) :=
  Algebra.ofModule'
    (fun c x => by
      change gradedMul (c • gradedOne) x = c • x
      refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;>
        simp [gradedMul, gradedOne, graded_smul, smul_eq_mul])
    (fun c x => by
      change gradedMul x (c • gradedOne) = c • x
      refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;>
        simp [gradedMul, gradedOne, graded_smul, smul_eq_mul, mul_comm])

private instance : Module.Finite K (Graded K f) :=
  Module.Finite.equiv ((toProduct (K := K) (f := f)).linearEquiv K).symm

private def diagonal : (Fin n → K) →+* Graded K f where
  toFun d := ⟨d, 0, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' d d' := by
    change (⟨d + d', 0, 0⟩ : Graded K f) = ⟨d, 0, 0⟩ + ⟨d', 0, 0⟩
    refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;> simp [graded_add]
  map_mul' d d' := by
    change (⟨d * d', 0, 0⟩ : Graded K f) = gradedMul ⟨d, 0, 0⟩ ⟨d', 0, 0⟩
    refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;> simp [gradedMul]

private def quotient : Graded K f →ₐ[K] (Fin n → K) where
  toFun x := x.diag
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' c := by
    change (c • (gradedOne : Graded K f)).diag = algebraMap K (Fin n → K) c
    funext i
    simp [graded_smul, gradedOne, smul_eq_mul]

private theorem quotient_apply (x : Graded K f) (i : Fin n) : quotient x i = x.diag i := rfl

private def vertex (i : Fin n) : Graded K f :=
  ⟨Pi.single i 1, 0, 0⟩

private def arrowBasis (i j : Fin n) : Graded K f :=
  ⟨0, Pi.single i (Pi.single j 1), 0⟩

private def socleBasis (i : Fin n) : Graded K f :=
  ⟨0, 0, Pi.single i 1⟩

private lemma kernel_cube_zero (x : Graded K f) (hx : quotient x = 0) : x ^ 3 = 0 := by
  have hd (i : Fin n) : x.diag i = 0 := by simpa [quotient_apply] using congrFun hx i
  rw [pow_succ, pow_two]
  refine coordinates (fun i => ?_) (fun i j => ?_) (fun i => ?_) <;>
    simp [graded_mul, gradedMul, graded_zero, hd]

private lemma socleBasis_mul (i : Fin n) (x : Graded K f) :
    socleBasis i * x = quotient x (f i) • socleBasis i := by
  refine coordinates (fun k => ?_) (fun k l => ?_) (fun k => ?_)
  · simp [graded_mul, gradedMul, socleBasis, graded_smul]
  · simp [graded_mul, gradedMul, socleBasis, graded_smul]
  · by_cases h : k = i
    · subst k
      simp [graded_mul, gradedMul, quotient_apply, socleBasis, graded_smul, smul_eq_mul]
    · simp [graded_mul, gradedMul, socleBasis, graded_smul, smul_eq_mul, Pi.single_apply, h]

private lemma annihilates_kernel_iff (i : Fin n) (x : Graded K f) (hx : vertex i * x = x) :
    (∀ y : Graded K f, quotient y = 0 → x * y = 0) ↔ ∃ c : K, x = c • socleBasis i := by
  constructor
  · intro h
    -- Right multiplication by an arrow detects a diagonal coefficient or an arrow coefficient.
    have hd (k : Fin n) : x.diag k = 0 := by
      have he := congrArg (fun z : Graded K f => z.arrows k k) (h (arrowBasis k k) rfl)
      simpa [graded_mul, gradedMul, arrowBasis, graded_zero] using he
    have ha (k l : Fin n) : x.arrows k l = 0 := by
      have he := congrArg (fun z : Graded K f => z.socle k) (h (arrowBasis l (f k)) rfl)
      simpa [graded_mul, gradedMul, arrowBasis, graded_zero, Pi.single_apply, ite_apply, mul_ite]
        using he
    refine ⟨x.socle i, coordinates (fun k => ?_) (fun k l => ?_) (fun k => ?_)⟩
    · simp [socleBasis, graded_smul, hd]
    · simp [socleBasis, graded_smul, ha]
    · by_cases hki : k = i
      · subst k
        simp [socleBasis, graded_smul, smul_eq_mul]
      · have he := congrArg (fun z : Graded K f => z.socle k) hx.symm
        have hs : x.socle k = 0 := by
          simpa [graded_mul, gradedMul, vertex, hki] using he
        simp [socleBasis, graded_smul, hki, hs]
  · rintro ⟨c, rfl⟩ y hy
    rw [smul_mul_assoc, socleBasis_mul, hy]
    simp

private theorem realizes_graded :
    OMA.S_mo_348760.realizes f (vertex (K := K) (f := f)) quotient := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (CompleteOrthogonalIdempotents.single (fun _ : Fin n => K)).map diagonal
  · intro d
    exact ⟨diagonal d, rfl⟩
  · exact fun x hx => ⟨3, kernel_cube_zero x hx⟩
  · intro i j
    change Pi.single (M := fun _ : Fin n => K) i 1 j = _
    simp [Pi.single_apply, eq_comm]
  · intro i j
    refine .rel i j ⟨arrowBasis i j, ?_⟩
    intro h
    have he := congrArg (fun x : Graded K f => x.arrows i j) h
    simp [graded_mul, gradedMul, vertex, arrowBasis, graded_zero] at he
  · intro i
    refine ⟨socleBasis i, ?_, ?_, socleBasis_mul i, annihilates_kernel_iff i⟩
    · intro h
      have he := congrArg (fun x : Graded K f => x.socle i) h
      simp [socleBasis, graded_zero] at he
    · refine coordinates (fun k => ?_) (fun k l => ?_) (fun k => ?_)
      · simp [graded_mul, gradedMul, socleBasis]
      · simp [graded_mul, gradedMul, vertex, socleBasis]
      · by_cases hki : k = i
        · subst k
          simp [graded_mul, gradedMul, vertex, socleBasis]
        · simp [graded_mul, gradedMul, vertex, socleBasis, hki]

end Mo348760

open Mo348760 in
theorem OMA.solution : type_of% @OMA.S_mo_348760.main := by
  intro K _ n _ f
  exact ⟨Graded K f, inferInstance, inferInstance, inferInstance, vertex, quotient, realizes_graded⟩
