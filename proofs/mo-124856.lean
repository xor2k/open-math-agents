import OMAStatements.S_mo_124856

open OMA.S_mo_124856
open scoped BigOperators

namespace MoritaCounterexample

abbrev K := ZMod 2
abbrev I := Fin 2
abbrev L := I × I
abbrev W := FreeMonoid L
abbrev A := MonoidAlgebra K W

noncomputable def letter (i : L) : A := MonoidAlgebra.single (FreeMonoid.of i) 1

noncomputable def tail (i : L) (a : A) : A :=
  MonoidAlgebra.ofCoeff (Finsupp.comapDomain (FreeMonoid.of i * ·) a.coeff
    (mul_right_injective _).injOn)

lemma left_absent (u v : W) (h : ∀ w : W, u * w ≠ v) (a : A) :
    (MonoidAlgebra.single u (1 : K) * a).coeff v = 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of w =>
    change (MonoidAlgebra.single u (1 : K) * MonoidAlgebra.single w 1).coeff v = 0
    simp [MonoidAlgebra.single_mul_single, Finsupp.single_eq_of_ne, Ne.symm (h w)]
  | add x y hx hy => simp [mul_add, hx, hy]
  | smul r x hx => simp [hx]

lemma right_absent (u v : W) (h : ∀ w : W, w * u ≠ v) (a : A) :
    (a * MonoidAlgebra.single u (1 : K)).coeff v = 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of w =>
    change (MonoidAlgebra.single w (1 : K) * MonoidAlgebra.single u 1).coeff v = 0
    simp [MonoidAlgebra.single_mul_single, Finsupp.single_eq_of_ne, Ne.symm (h w)]
  | add x y hx hy => simp [add_mul, hx, hy]
  | smul r x hx => simp [hx]

@[simp] lemma left_coeff (i j : L) (a : A) (w : W) :
    (letter i * a).coeff (FreeMonoid.of j * w) =
      if i = j then a.coeff w else 0 := by
  split_ifs with h
  · subst j
    simp [letter]
  · apply left_absent
    intro v hv
    have hh := congrArg (fun x : W => x.toList.head?) hv
    simp at hh
    exact h hh

@[simp] lemma right_coeff (i j : L) (a : A) (w : W) :
    (a * letter i).coeff (w * FreeMonoid.of j) =
      if i = j then a.coeff w else 0 := by
  split_ifs with h
  · subst j
    simp [letter]
  · apply right_absent
    intro v hv
    have hh := congrArg (fun x : W => x.toList.reverse.head?) hv
    simp at hh
    exact h hh

@[simp] lemma left_const (i : L) (a : A) : (letter i * a).coeff 1 = 0 := by
  apply left_absent
  intro v hv
  simpa [FreeMonoid.toList_of_mul] using congrArg FreeMonoid.toList hv

@[simp] lemma coeff_tail (i : L) (a : A) (w : W) :
    (tail i a).coeff w = a.coeff (FreeMonoid.of i * w) := rfl

lemma expand (a : A) :
    a = a.coeff 1 • (1 : A) + ∑ i : L, letter i * tail i a := by
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [← FreeMonoid.ofList_toList w]
  generalize w.toList = l
  cases l with
  | nil => simp
  | cons i l =>
    have hn : FreeMonoid.of i * FreeMonoid.ofList l ≠ (1 : W) := by
      intro h
      simpa [FreeMonoid.toList_of_mul] using congrArg FreeMonoid.toList h
    have hz : (1 : A).coeff (FreeMonoid.of i * FreeMonoid.ofList l) = 0 := by
      change Finsupp.single (1 : W) (1 : K) (FreeMonoid.of i * FreeMonoid.ofList l) = 0
      exact Finsupp.single_eq_of_ne hn
    simp [hz, eq_comm]

lemma tail_mul (i : L) (c a : A) :
    tail i (c * a) = c.coeff 1 • tail i a + tail i c * a := by
  apply MonoidAlgebra.coeff_injective
  ext w
  conv_lhs => rw [coeff_tail, expand c, add_mul, Finset.sum_mul]
  simp [mul_assoc, eq_comm]

noncomputable abbrev J (a : A) : Ideal A := Ideal.span {a}
abbrev Q (a : A) := A ⧸ (J a : Submodule A A)
abbrev M := ∀ a : A, Q a

noncomputable def q (a : A) : A →ₗ[A] Q a := (J a : Submodule A A).mkQ

@[simp] lemma q_zero_iff (a b : A) : q a b = 0 ↔ b ∈ J a :=
  Submodule.Quotient.mk_eq_zero _

@[simp] lemma q_mul_self (a b : A) : q a (b * a) = 0 :=
  (q_zero_iff a _).2 (Ideal.mem_span_singleton'.2 ⟨b, rfl⟩)

lemma tail_row (i i' j : I) (b : I → A) :
    tail (i', j) (∑ k, letter (i,k) * b k) = if i = i' then b j else 0 := by
  apply MonoidAlgebra.coeff_injective
  ext w
  by_cases h : i = i' <;> fin_cases j <;> simp [h]

lemma bit (x : K) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma left_quotient (a : A) (v : I → Q a)
    (h : ∀ i, ∑ j, letter (i,j) • v j = 0) : ∀ j, v j = 0 := by
  classical
  have hs : Function.Surjective (q a) := Submodule.Quotient.mk_surjective _
  choose b hb using fun j => hs (v j)
  have he (i : I) : ∑ j, letter (i,j) * b j ∈ J a := by
    apply (q_zero_iff a _).1
    simpa [map_sum, ← smul_eq_mul, hb] using h i
  choose c hc using fun i => Ideal.mem_span_singleton'.1 (he i)
  have eqn (i i' j : I) :
      q a (if i = i' then b j else 0) =
        q a ((c i).coeff 1 • tail (i',j) a) := by
    have hh := congrArg (fun x => q a (tail (i',j) x)) (hc i).symm
    change q a (tail (i',j) (∑ k, letter (i,k) * b k)) = q a (tail (i',j) (c i * a)) at hh
    rw [tail_row, tail_mul] at hh
    simpa using hh
  intro j
  by_cases h0 : ∃ i : I, (c i).coeff 1 = 0
  · obtain ⟨i, hi⟩ := h0
    simpa [hi, hb] using eqn i i j
  · have hh (i : I) : (c i).coeff 1 = 1 :=
      (bit _).resolve_left (fun h => h0 ⟨i,h⟩)
    have h1 : q a (tail (0,j) a) = 0 := by
      simpa [hh] using (eqn 1 0 j).symm
    simpa [hh, h1, hb] using eqn 0 0 j

lemma left_base (b : I → A) (h : ∀ i, ∑ j, letter (i,j) * b j = 0) :
    ∀ j, b j = 0 := by
  have hh (i : I) : ∑ j, letter (i,j) • q 0 (b j) = 0 := by
    simpa [map_sum, ← smul_eq_mul] using congrArg (q 0) (h i)
  intro j
  simpa using (q_zero_iff 0 _).1 (left_quotient 0 _ hh j)

lemma right_base (b : I → A) (h : ∀ j, ∑ i, b i * letter (i,j) = 0) :
    ∀ i, b i = 0 := by
  intro i
  apply MonoidAlgebra.coeff_injective
  ext w
  have hh := congrArg (fun a : A => a.coeff (w * FreeMonoid.of (i,0))) (h 0)
  change (∑ j, b j * letter (j,0)).coeff (w * FreeMonoid.of (i,0)) = 0 at hh
  fin_cases i <;> simpa using hh

noncomputable def evaluation (f : L → K) : A →+* K :=
  (MonoidAlgebra.lift K K W (FreeMonoid.lift f)).toRingHom

@[simp] lemma evaluation_letter (f : L → K) (i : L) : evaluation f (letter i) = f i := by
  simp [evaluation, letter, MonoidAlgebra.lift_single]

noncomputable def rightScalar : Aᵐᵒᵖ →+* K where
  toFun x := evaluation (fun i => if i.1 = i.2 then 1 else 0) x.unop
  map_one' := map_one _
  map_zero' := map_zero _
  map_mul' x y := by simp [mul_comm]
  map_add' x y := by simp

noncomputable instance : Module Aᵐᵒᵖ M := Module.compHom M rightScalar

instance : SMulCommClass A Aᵐᵒᵖ M where
  smul_comm a b m := by
    change a • (rightScalar b • m) = rightScalar b • (a • m)
    exact smul_comm a (rightScalar b) m

abbrev R := TrivSqZeroExt A M

open TrivSqZeroExt

set_option maxHeartbeats 1000000 in
lemma classical_R : IsClassical R := by
  classical
  intro x hx
  let m : M := Pi.single x.fst (q x.fst 1)
  have hm : x.fst • m = 0 := by
    funext a
    by_cases h : a = x.fst
    · subst a
      change x.fst • m x.fst = 0
      simp only [m, Pi.single_eq_same]
      rw [← map_smul, smul_eq_mul, mul_one]
      exact (q_zero_iff _ _).2 (Ideal.mem_span_singleton_self _)
    · change x.fst • m a = 0
      simp [m, Pi.single_eq_of_ne h]
  have hz : x * (inr m : R) = 0 := by
    apply TrivSqZeroExt.ext
    · simp
    · simp [hm]
      change rightScalar (0 : Aᵐᵒᵖ) • x.snd = 0
      rw [map_zero]
      exact zero_smul K (x.snd : M)
  have hm0 : m = 0 := by
    simpa using congrArg TrivSqZeroExt.snd (hx.2 _ hz)
  have hq : q x.fst 1 = 0 := by
    simpa [m] using congrFun hm0 x.fst
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 ((q_zero_iff _ _).1 hq)
  have hu : IsUnit ((inl y : R) * x) := by
    refine (isUnit_iff_isUnit_fst (R := A) (M := M) (x := (inl y : R) * x)).2 ?_
    rw [fst_mul, fst_inl, hy]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hu
  let z : R := (↑(u⁻¹) : R) * (inl y : R)
  have hz1 : z * x = 1 := calc
    z * x = (↑(u⁻¹) : R) * ((inl y : R) * x) := mul_assoc _ _ _
    _ = 1 := by rw [← hu]; exact u.inv_mul
  have hz2 : x * z = 1 := by
    have hh : (x * z - 1) * x = 0 := calc
      (x * z - 1) * x = (x * z) * x - 1 * x := sub_mul (x * z) 1 x
      _ = (x * (z * x)) - 1 * x := congrArg (fun r : R => r - 1 * x) (mul_assoc x z x)
      _ = 0 := by simp [hz1]
    exact sub_eq_zero.mp (hx.1 _ hh)
  exact ⟨⟨x, z, hz2, hz1⟩, rfl⟩

abbrev S := Matrix I I R

noncomputable def X : S := fun i j => inl (letter (i,j))

@[simp] lemma right_letter_smul (i j : I) (m : M) :
    MulOpposite.op (letter (i,j)) • m = if i = j then m else 0 := by
  change rightScalar (MulOpposite.op (letter (i,j))) • m = _
  by_cases h : i = j <;> simp [rightScalar, h]
  exact zero_smul K m

lemma regular_left (B : S) (h : X * B = 0) : B = 0 := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · apply left_base (fun k => (B k j).fst) _ i
    intro k
    simpa [Matrix.mul_apply, X, fst_sum] using
      congrArg (fun C : S => (C k j).fst) h
  · funext a
    apply left_quotient a (fun k => (B k j).snd a) _ i
    intro k
    have hh : ∑ l, letter (k,l) • (B l j).snd = 0 := by
      simpa [Matrix.mul_apply, X, snd_sum, zero_smul] using
        congrArg (fun C : S => (C k j).snd) h
    simpa [Finset.sum_apply] using congrFun hh a

lemma regular_right (B : S) (h : B * X = 0) : B = 0 := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · apply right_base (fun k => (B i k).fst) _ j
    intro k
    simpa [Matrix.mul_apply, X, fst_sum] using
      congrArg (fun C : S => (C i k).fst) h
  · have hh : ∑ l, (if l = j then (B i l).snd else 0) = 0 := by
      simpa only [Matrix.mul_apply, X, snd_sum, snd_mul, snd_inl, smul_zero, zero_add,
        fst_inl, right_letter_smul, Matrix.zero_apply, snd_zero] using
        congrArg (fun C : S => (C i j).snd) h
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.zero_apply, snd_zero] using hh

lemma X_nonunit : ¬ IsUnit X := by
  rintro ⟨u, hu⟩
  have h : X * (↑u⁻¹ : S) = 1 := hu ▸ u.mul_inv
  have hh := congrArg (fun C : S => evaluation (fun _ => 0) (C 0 0).fst) h
  simp [Matrix.mul_apply, X] at hh

end MoritaCounterexample

open MoritaCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124856.main) := by
  intro h
  have he : Nonempty (ModuleCat.{0} R ≌ ModuleCat.{0} S) :=
    ⟨ModuleCat.matrixEquivalence R (0 : I)⟩
  exact X_nonunit ((h R S he).1 classical_R X ⟨regular_right, regular_left⟩)
