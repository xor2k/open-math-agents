import OMAStatements.S_mo_405008
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.SkewMonoidAlgebra.Support
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Tactic.Abel

namespace OMA.P405008

open MulOpposite OMA.S_mo_405008

section Stabilizer

variable {S : Type} [Ring S] (a : S)

/-- The subring of elements preserving the principal right ideal `aS`
under left multiplication. -/
private def stabilizer : Subring S where
  carrier := {r | ∃ y, r * a = a * y}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro r s ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y + z, by rw [add_mul, mul_add, hy, hz]⟩
  neg_mem' := by
    rintro r ⟨y, hy⟩
    exact ⟨-y, by rw [neg_mul, mul_neg, hy]⟩
  mul_mem' := by
    rintro r s ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y * z, by rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]⟩

universe u v

private abbrev LiftedStabilizer := ULift.{u} (stabilizer a)

private def principalElement (x : S) : LiftedStabilizer.{u} a :=
  ⟨⟨a * x, ⟨x * a, mul_assoc _ _ _⟩⟩⟩

private def principalIdeal : Ideal (LiftedStabilizer.{u} a) where
  carrier := {r | ∃ x, (r.down : S) = a * x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro r s ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y + z, by change (r.down : S) + s.down = _; rw [hy, hz, mul_add]⟩
  smul_mem' := by
    rintro r s ⟨y, hy⟩
    obtain ⟨z, hz⟩ := r.down.property
    exact ⟨z * y, by change (r.down : S) * s.down = _; rw [hy, ← mul_assoc, hz, mul_assoc]⟩

/-- The identity `b * a * c - a = 1` splits a free module of rank two and gives
`S = S(aS)` over the stabilizer. -/
private theorem counterexample [IsDomain S] (b c : S)
    (hproper : ∀ x : S, a * x ≠ 1) (hfull : b * a * c - a = 1)
    (h : type_of% @OMA.S_mo_405008.main.{u,v}) : False := by
  let R := LiftedStabilizer.{u} a
  let N := ULift.{v} S
  let I := principalIdeal.{u} a
  let f : R →+* N :=
    ULift.ringEquiv.symm.toRingHom.comp ((stabilizer a).subtype.comp ULift.ringEquiv.toRingHom)
  let : IsDomain R := ULift.ringEquiv.toMulEquiv.isDomain_iff.mpr inferInstance
  let : Module Rᵐᵒᵖ N := Module.compHom N (RingHom.op f)
  have he (x : S) : b * (a * (c * x)) - a * x = x := calc
    b * (a * (c * x)) - a * x = (b * a * c - a) * x := by simp [sub_mul, mul_assoc]
    _ = x := by rw [hfull, one_mul]
  let embed : N →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ × Rᵐᵒᵖ :=
    { toFun := fun x => (op (principalElement a (c * x.down)), op (principalElement a x.down))
      map_add' := by
        intro x y
        apply Prod.ext
        all_goals
          apply unop_injective
          apply ULift.ext
          apply Subtype.ext
        · change a * (c * (x.down + y.down)) = a * (c * x.down) + a * (c * y.down)
          simp only [mul_add]
        · exact mul_add a x.down y.down
      map_smul' := by
        intro r x
        apply Prod.ext
        all_goals
          apply unop_injective
          apply ULift.ext
          apply Subtype.ext
        · change a * (c * (x.down * (r.unop.down : S))) = (a * (c * x.down)) * (r.unop.down : S)
          simp only [mul_assoc]
        · exact (mul_assoc a x.down (r.unop.down : S)).symm }
  let project : Rᵐᵒᵖ × Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] N :=
    { toFun := fun p => ⟨b * (p.1.unop.down : S) - (p.2.unop.down : S)⟩
      map_add' := by
        intro x y
        apply ULift.ext
        change b * ((x.1.unop.down : S) + y.1.unop.down) -
          ((x.2.unop.down : S) + y.2.unop.down) = _
        rw [mul_add]
        change _ = (b * (x.1.unop.down : S) - x.2.unop.down) +
          (b * (y.1.unop.down : S) - y.2.unop.down)
        abel
      map_smul' := by
        intro r x
        apply ULift.ext
        change b * ((x.1.unop.down : S) * r.unop.down) - (x.2.unop.down : S) * r.unop.down =
          (b * (x.1.unop.down : S) - x.2.unop.down) * r.unop.down
        rw [sub_mul, mul_assoc] }
  have split : project.comp embed = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact ULift.ext _ _ (he x.down)
  let : Module.Projective Rᵐᵒᵖ N := Module.Projective.of_split embed project split
  have hI : I ≠ ⊤ := by
    intro ht
    have hm : (1 : R) ∈ I := ht.symm ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ := hm
    exact hproper x hx.symm
  apply h R N I hI
  apply top_unique
  intro x _
  have memProduct (y z : S) : ULift.up (y * (a * z)) ∈ rightProducts (N := N) I :=
    AddSubgroup.subset_closure ⟨⟨y⟩, principalElement a z, ⟨z, rfl⟩, rfl⟩
  have hx := (rightProducts (N := N) I).sub_mem (memProduct b (c * x.down)) (memProduct 1 x.down)
  change ULift.up (b * (a * (c * x.down)) - 1 * (a * x.down)) ∈ _ at hx
  rwa [one_mul, he] at hx

end Stabilizer

section Laurent

open Multiplicative SkewMonoidAlgebra
open scoped Polynomial

private noncomputable instance : MulSemiringAction (Multiplicative ℤ) ℤ[X] where
  smul n p := Polynomial.taylor n.toAdd p
  one_smul := Polynomial.taylor_zero
  mul_smul m n p := (Polynomial.taylor_taylor p m.toAdd n.toAdd).symm
  smul_zero n := map_zero (Polynomial.taylor n.toAdd)
  smul_add n := map_add (Polynomial.taylor n.toAdd)
  smul_one n := (Polynomial.taylorAlgHom n.toAdd).map_one
  smul_mul n := Polynomial.taylor_mul n.toAdd

/-- Skew Laurent polynomials with the relation `t * X = (X + 1) * t`. -/
private abbrev Laurent := SkewMonoidAlgebra ℤ[X] (Multiplicative ℤ)

private instance : IsDomain Laurent := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  refine ⟨⟨?_⟩, inferInstance⟩
  intro f g hfg
  classical
  by_contra! h
  have hf : f.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun hf => h.1 (support_eq_empty.mp hf))
  have hg : g.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun hg => h.2 (support_eq_empty.mp hg))
  let m := f.support.max' hf
  let n := g.support.max' hg
  have hm : m ∈ f.support := Finset.max'_mem _ _
  have hn : n ∈ g.support := Finset.max'_mem _ _
  -- Only the two highest terms contribute at the sum of their exponents.
  have hcoeff : (f * g).coeff (m * n) = f.coeff m * m • g.coeff n := by
    rw [coeff_mul_left, sum_def', Finset.sum_eq_single m]
    · rw [inv_mul_cancel_left]
    · intro i hi him
      have him' : i < m := lt_of_le_of_ne (Finset.le_max' _ _ hi) him
      have hnot : i⁻¹ * (m * n) ∉ g.support := by
        intro hj
        have hj' : i⁻¹ * (m * n) ≤ n := Finset.le_max' _ _ hj
        change i.toAdd < m.toAdd at him'
        change -i.toAdd + (m.toAdd + n.toAdd) ≤ n.toAdd at hj'
        omega
      have hz : g.coeff (i⁻¹ * (m * n)) = 0 := by
        by_contra hc
        exact hnot (mem_support_iff.mpr hc)
      rw [hz, smul_zero, mul_zero]
    · exact fun h => (h hm).elim
  rw [hfg] at hcoeff
  have htwisted : m • g.coeff n ≠ 0 := by
    intro hz
    exact (mem_support_iff.mp hn) ((Polynomial.taylor_eq_zero m.toAdd (g.coeff n)).mp hz)
  exact mul_ne_zero (mem_support_iff.mp hm) htwisted hcoeff.symm

private noncomputable def coordinate : Laurent := single 1 Polynomial.X

private noncomputable def shift : Laurent := single (ofAdd 1) 1

private noncomputable def shiftInverse : Laurent := single (ofAdd (-1)) 1

private theorem principal_proper (x : Laurent) : coordinate * x ≠ 1 := by
  intro e
  have hc := congrArg (fun p : Laurent => Polynomial.eval 0 (p.coeff 1)) e
  rw [coordinate, coeff_single_one_mul, coeff_one] at hc
  simp at hc

private theorem full_relation : shift * coordinate * shiftInverse - coordinate = 1 := by
  have hshift : (ofAdd (1 : ℤ)) • (Polynomial.X : ℤ[X]) = Polynomial.X + 1 := by
    change Polynomial.taylor (1 : ℤ) Polynomial.X = _
    rw [Polynomial.taylor_X, map_one]
  have hdegree : ofAdd (1 : ℤ) * ofAdd (-1) = 1 := by rfl
  rw [shift, coordinate, shiftInverse, single_mul_single, mul_one, one_mul, hshift,
    single_mul_single, hdegree, smul_one, mul_one,
    ← map_one (singleOneRingHom (k := ℤ[X]) (G := Multiplicative ℤ))]
  change single (1 : Multiplicative ℤ) ((Polynomial.X : ℤ[X]) + 1) - single 1 Polynomial.X = single 1 1
  simpa only [singleAddHom_apply, add_sub_cancel_left] using
    (map_sub (singleAddHom (k := ℤ[X]) (1 : Multiplicative ℤ))
      (Polynomial.X + 1) Polynomial.X).symm

end Laurent

end OMA.P405008

open OMA.P405008 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405008.main) := by
  intro h
  exact counterexample coordinate shift shiftInverse principal_proper full_relation h
