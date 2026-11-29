import OMAStatements.S_mo_282938
import Mathlib

/-!
Proof for mo-282938 (an example exists).

`G = ℤˣ` (two elements) acts trivially on everything. `A` is the additive group `ℕ → ℤ` written
multiplicatively, `B = A ⋊ ℤˣ` with `-1` acting by negation, `C = ℤˣ`. With a trivial action a
cocycle is a homomorphism and classes are conjugacy classes. `A` is torsion free, so `H^1(G,A)`
is a point; `H^1(G,C)` is a quotient of a finite set; and the class of the value at `-1` of a
cocycle into `B`, read modulo 2 in the `A`-coordinate, is a conjugation invariant that separates
the cocycles `-1 ↦ (e_n, -1)`.
-/

namespace OMA.P_mo_282938

open OMA.S_mo_282938

abbrev M : Type := ℕ → ℤ
abbrev A : Type := Multiplicative M

/-- `ℤˣ` acting on `A` by sign. -/
def φ : ℤˣ →* MulAut A :=
  (MulAutMultiplicative M).symm.toMonoidHom.comp (DistribMulAction.toAddAut ℤˣ M)

abbrev B : Type := A ⋊[φ] ℤˣ

/-- The trivial action. -/
abbrev triv (G X : Type) [Group G] [Group X] : MulDistribMulAction G X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

theorem φ_apply (u : ℤˣ) (a : A) (k : ℕ) :
    Multiplicative.toAdd (φ u a) k = u • (Multiplicative.toAdd a k) := rfl

theorem cast_smul (u : ℤˣ) (x : ℤ) : ((u • x : ℤ) : ZMod 2) = (x : ZMod 2) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Units.smul_def, ZMod.neg_eq_self_mod_two]

/-- The invariant: the `A`-coordinate modulo 2. -/
def inv2 (b : B) : ℕ → ZMod 2 := fun k => ((Multiplicative.toAdd b.left k : ℤ) : ZMod 2)

theorem inv2_conj (c b : B) : inv2 (c⁻¹ * b * c) = inv2 b := by
  funext k
  simp only [inv2, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.mul_right, SemidirectProduct.inv_right, toAdd_mul, Pi.add_apply,
    φ_apply, Int.cast_add, cast_smul, toAdd_inv, Pi.neg_apply, Int.cast_neg]
  ring

/-- The element `(e_n, -1)` of `B`. -/
def elt (n : ℕ) : B := ⟨Multiplicative.ofAdd (Pi.single n 1), -1⟩

theorem elt_sq (n : ℕ) : elt n * elt n = 1 := by
  ext : 1
  · apply Multiplicative.toAdd.injective
    funext k
    simp only [elt, SemidirectProduct.mul_left, toAdd_mul, Pi.add_apply, φ_apply,
      SemidirectProduct.one_left, toAdd_one, Pi.zero_apply, toAdd_ofAdd, Units.smul_def]
    simp
  · simp [elt]

/-- The cocycle `1 ↦ 1`, `-1 ↦ (e_n, -1)`. -/
def coc (n : ℕ) : @Z1 ℤˣ B _ _ (triv _ _) :=
  ⟨fun u => if u = 1 then 1 else elt n, by
    intro g h
    have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
    show (if g * h = 1 then 1 else elt n)
      = (if g = 1 then 1 else elt n) * (if h = 1 then 1 else elt n)
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      rcases Int.units_eq_one_or h with rfl | rfl <;>
      simp [hne, elt_sq]⟩

/-- The invariant on classes. -/
def J : @H1 ℤˣ B _ _ (triv _ _) → (ℕ → ZMod 2) :=
  Quot.lift (fun f => inv2 (f.1 (-1))) (by
    rintro f f' ⟨a, ha⟩
    show inv2 (f.1 (-1)) = inv2 (f'.1 (-1))
    have h := ha (-1)
    have h' : f'.1 (-1) = a⁻¹ * f.1 (-1) * a := h
    rw [h', inv2_conj])

theorem hB : Infinite (@H1 ℤˣ B _ _ (triv _ _)) := by
  refine Infinite.of_injective (fun n : ℕ => Quot.mk _ (coc n)) ?_
  intro n m hnm
  have h1 : J (Quot.mk _ (coc n)) = J (Quot.mk _ (coc m)) := congrArg J hnm
  have h2 : inv2 (elt n) n = inv2 (elt m) n := by
    have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
    have := congrFun h1 n
    simpa [J, coc, hne] using this
  by_contra hne
  have h3 : (Pi.single m (1 : ℤ) : ℕ → ℤ) n = 0 := Pi.single_eq_of_ne hne 1
  simp [inv2, elt, h3] at h2

theorem hA : Finite (@H1 ℤˣ A _ _ (triv _ _)) := by
  have hsub : Subsingleton (@Z1 ℤˣ A _ _ (triv _ _)) := by
    have key : ∀ f : @Z1 ℤˣ A _ _ (triv _ _), ∀ u : ℤˣ, f.1 u = 1 := by
      intro f u
      have h11 : f.1 1 = f.1 1 * f.1 1 := by
        have := f.2 1 1
        rw [mul_one] at this
        exact this
      have h1 : f.1 1 = 1 := by simpa using h11
      have hm : f.1 (-1) * f.1 (-1) = 1 := by
        have := f.2 (-1) (-1)
        rw [show ((-1 : ℤˣ) * -1) = 1 by decide, h1] at this
        exact this.symm
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact h1
      · apply Multiplicative.toAdd.injective
        funext k
        have := congrFun (congrArg Multiplicative.toAdd hm) k
        simp only [toAdd_mul, Pi.add_apply, toAdd_one, Pi.zero_apply] at this
        simp only [toAdd_one, Pi.zero_apply]
        omega
    refine ⟨fun f f' => Subtype.ext ?_⟩
    funext u
    rw [key f u, key f' u]
  exact Finite.of_surjective (Quot.mk _) Quot.mk_surjective

theorem hC : Finite (@H1 ℤˣ ℤˣ _ _ (triv _ _)) := by
  have hfin : Finite (@Z1 ℤˣ ℤˣ _ _ (triv _ _)) := by
    unfold Z1
    infer_instance
  exact Finite.of_surjective (Quot.mk _) Quot.mk_surjective

end OMA.P_mo_282938

open OMA.P_mo_282938 in
theorem OMA.solution : type_of% @OMA.S_mo_282938.main :=
  ⟨ℤˣ, inferInstance, inferInstance, A, B, ℤˣ, inferInstance, inferInstance, inferInstance,
    triv _ _, triv _ _, triv _ _, SemidirectProduct.inl, SemidirectProduct.rightHom,
    fun _ _ => rfl, fun _ _ => rfl, SemidirectProduct.inl_injective,
    SemidirectProduct.range_inl_eq_ker_rightHom, SemidirectProduct.rightHom_surjective,
    hA, hC, hB⟩
