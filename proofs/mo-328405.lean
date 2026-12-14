import OMAStatements.S_mo_328405
import Mathlib.Tactic.Abel

open scoped TensorProduct
open OMA.S_mo_328405 UniversalEnvelopingAlgebra

namespace Diagonal
variable {R : Type} [CommRing R] {L : Type} [LieRing L] [LieAlgebra R L]
  {A : Type} [Ring A] [Algebra R A]

abbrev U := UniversalEnvelopingAlgebra

lemma extU {g k : U R L →ₐ[R] A} (h : ∀ x : L, g (ι R x) = k (ι R x)) : g = k := by
  let _ : LieRing A := LieRing.ofAssociativeRing
  apply UniversalEnvelopingAlgebra.hom_ext
  exact LieHom.ext h

lemma generate (S : Subalgebra R (U R L)) (h : ∀ x : L, ι R x ∈ S) (u : U R L) :
    u ∈ S := by
  let _ : LieRing (U R L) := LieRing.ofAssociativeRing
  let _ : LieRing S := LieRing.ofAssociativeRing
  let f : L →ₗ⁅R⁆ S :=
    { toFun := fun x => ⟨ι R x, h x⟩
      map_add' := fun x y => Subtype.ext (map_add (ι R) x y)
      map_smul' := fun r x => Subtype.ext (map_smul (ι R) r x)
      map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie (ι R) x y) }
  have eq : S.val.comp (lift R f) = AlgHom.id R (U R L) := by
    apply extU
    intro x
    rw [AlgHom.comp_apply, lift_ι_apply]
    rfl
  change AlgHom.id R (U R L) u ∈ S
  rw [← eq]
  exact (lift R f u).property

lemma extend (g : U R L →ₐ[R] A) (z : A)
    (h : ∀ x : L, g (ι R x) * z = z * g (ι R x)) (u : U R L) :
    g u * z = z * g u := by
  let S := (Subalgebra.centralizer R ({z} : Set A)).comap g
  have hh : ∀ x : L, ι R x ∈ S := by
    intro x
    apply (Subalgebra.mem_centralizer_iff R).mpr
    rintro _ rfl
    exact (h x).symm
  exact ((Subalgebra.mem_centralizer_iff R).mp
    (show g u ∈ Subalgebra.centralizer R ({z} : Set A) from generate S hh u) z rfl).symm

lemma delta (x : L) :
    diagCoproduct R L (ι R x) = ι R x ⊗ₜ[R] (1 : U R L) + (1 : U R L) ⊗ₜ[R] ι R x := by
  unfold diagCoproduct
  rw [lift_ι_apply]
  rfl

lemma mem (z : U R L ⊗[R] U R L) :
    z ∈ diagCentralizer R L ↔ ∀ x : L,
      diagCoproduct R L (ι R x) * z = z * diagCoproduct R L (ι R x) := by
  simp only [diagCentralizer, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  exact ⟨fun h x => h _, extend _ _⟩

lemma bracket (x y : L) : ι R ⁅x, y⁆ = ι R x * ι R y - ι R y * ι R x := by
  let _ : LieRing (U R L) := LieRing.ofAssociativeRing
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]

lemma action (x y z : L) :
    diagCoproduct R L (ι R x) * (ι R y ⊗ₜ[R] ι R z) -
    (ι R y ⊗ₜ[R] ι R z) * diagCoproduct R L (ι R x) =
    ι R ⁅x,y⁆ ⊗ₜ[R] ι R z + ι R y ⊗ₜ[R] ι R ⁅x,z⁆ := by
  simp only [delta, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, bracket, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

lemma polar (x y : L) :
    diagCoproduct R L (ι R x * ι R y) =
      Algebra.TensorProduct.includeLeft (S := R) (ι R x * ι R y) +
      Algebra.TensorProduct.includeRight (ι R x * ι R y) +
      ι R x ⊗ₜ[R] ι R y + ι R y ⊗ₜ[R] ι R x := by
  simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    map_mul, delta, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

lemma invariant (g : U R L →ₐ[R] A) (B : L →ₗ[R] L →ₗ[R] A)
    (act : ∀ x y z : L, g (ι R x) * B y z - B y z * g (ι R x) =
      B ⁅x,y⁆ z + B y ⁅x,z⁆)
    (h e f : L) (he : ⁅h,e⁆ = (2:R) • e) (hf : ⁅h,f⁆ = -((2:R) • f))
    (ef : ⁅e,f⁆ = h) (span : ∀ x : L, ∃ a b c : R, x = a • h + b • e + c • f)
    (x : L) :
    g (ι R x) * (B h h + (2:R) • B e f + (2:R) • B f e) =
      (B h h + (2:R) • B e f + (2:R) • B f e) * g (ι R x) := by
  let t := B h h + (2:R) • B e f + (2:R) • B f e
  have eq (y : L) :
      g (ι R y) * t - t * g (ι R y) =
      (B ⁅y,h⁆ h + B h ⁅y,h⁆) +
      (2:R) • (B ⁅y,e⁆ f + B e ⁅y,f⁆) +
      (2:R) • (B ⁅y,f⁆ e + B f ⁅y,e⁆) := by
    simp only [← act, t, two_smul, add_mul, mul_add]
    abel
  have eh : ⁅e,h⁆ = -((2:R) • e) := by rw [← he, lie_skew]
  have fh : ⁅f,h⁆ = (2:R) • f := by rw [← lie_skew, hf, neg_neg]
  have fe : ⁅f,e⁆ = -h := by rw [← lie_skew, ef]
  have base : ∀ y : L, y = h ∨ y = e ∨ y = f → g (ι R y) * t = t * g (ι R y) := by
    intro y hy
    apply sub_eq_zero.mp
    rw [eq]
    rcases hy with rfl | rfl | rfl <;>
      simp only [lie_self, he, hf, ef, eh, fh, fe, two_smul, map_add, map_neg,
        map_zero, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.zero_apply] <;> abel
  obtain ⟨a,b,c,rfl⟩ := span x
  change _ * t = t * _
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    base h (by simp), base e (by simp), base f (by simp)]

lemma central (c d : A) (hc : ∀ a, a * c = c * a) (hd : ∀ a, a * d = d * a) :
    c ⊗ₜ[R] d ∈ Subalgebra.center R (A ⊗[R] A) := by
  rw [Subalgebra.mem_center_iff]
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [Algebra.TensorProduct.tmul_mul_tmul, hc a, hd b]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

lemma subset {z : U R L ⊗[R] U R L}
    (hz : z ∈ Subalgebra.center R (U R L ⊗[R] U R L)) : z ∈ diagCentralizer R L := by
  rw [Subalgebra.mem_center_iff] at hz
  exact (mem z).mpr fun _ => hz _

end Diagonal

open Diagonal

theorem OMA.solution : type_of% @OMA.S_mo_328405.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ L _ _
    apply SetLike.ext
    intro z
    rw [mem, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  · intro R _ L _ _
    let τ := Algebra.TensorProduct.comm R (U R L) (U R L)
    have flip : τ.toAlgHom.comp (diagCoproduct R L) = diagCoproduct R L := by
      apply extU
      intro x
      rw [AlgHom.comp_apply, delta]
      simp [τ, add_comm]
    have eps (x : L) : counit R L (ι R x) = 0 := by
      unfold counit
      rw [lift_ι_apply]
      rfl
    refine ⟨flip, extU ?_, extU ?_, ?_⟩
    · intro x
      rw [AlgHom.comp_apply, AlgHom.comp_apply, delta, map_add,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, eps]
      simp
    · intro x
      rw [AlgHom.comp_apply, AlgHom.comp_apply, delta, map_add,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, eps]
      simp
    · intro z
      rw [mem, mem]
      have fix (u : U R L) : τ (diagCoproduct R L u) = diagCoproduct R L u :=
        DFunLike.congr_fun flip u
      apply forall_congr'
      intro x
      rw [← τ.injective.eq_iff, map_mul, map_mul, fix]
  · intro R _ L _ _ c hc
    rw [Subalgebra.mem_center_iff] at hc
    have l := central (R := R) c 1 hc (by simp)
    have r := central (R := R) 1 c (by simp) hc
    refine ⟨l, r, subset l, subset r, (mem _).mpr ?_⟩
    intro x
    rw [← map_mul, ← map_mul, hc]
  · intro R _ L _ _ n e f hyp
    constructor
    · apply (mem _).mpr
      intro x
      apply sub_eq_zero.mp
      simp only [splitCasimir, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        action]
      exact hyp x
    · simp only [quadraticCasimir, splitCasimir, map_sum, polar, Finset.sum_add_distrib]
  · intro R _ L _ _ h e f he hf ef span
    let _ : LieRing (U R L) := LieRing.ofAssociativeRing
    let j := (ι R (L := L)).toLinearMap
    refine ⟨(mem _).mpr ?_, ?_, ?_, ?_⟩
    · exact invariant (diagCoproduct R L)
        ((TensorProduct.mk R (U R L) (U R L)).compl₁₂ j j) (action (R := R) (L := L)) h e f he hf ef span
    · simp only [sl2SplitCasimir, map_add, map_smul, Algebra.TensorProduct.comm_tmul]
      abel
    · rw [Subalgebra.mem_center_iff]
      apply extend (AlgHom.id R (U R L))
      apply invariant (AlgHom.id R (U R L)) ((LinearMap.mul R (U R L)).compl₁₂ j j)
        _ h e f he hf ef span
      intro x y z
      change ι R x * (ι R y * ι R z) - ι R y * ι R z * ι R x =
        ι R ⁅x,y⁆ * ι R z + ι R y * ι R ⁅x,z⁆
      simp only [bracket, sub_mul, mul_sub, mul_assoc]
      abel
    · simp only [sl2QuadraticCasimir, sl2SplitCasimir, map_add, map_smul, polar, two_smul]
      abel
  · intro R _ L _ _ hyp
    apply top_unique
    intro z _
    apply (mem z).mpr
    intro x
    have hc : ι R x ∈ Subalgebra.center R (U R L) := by
      rw [Subalgebra.mem_center_iff]
      apply extend (AlgHom.id R (U R L))
      intro y
      apply sub_eq_zero.mp
      change ι R y * ι R x - ι R x * ι R y = 0
      rw [← bracket, hyp, map_zero]
    rw [Subalgebra.mem_center_iff] at hc
    have l := central (R := R) (ι R x) 1 hc (by simp)
    have r := central (R := R) 1 (ι R x) (by simp) hc
    have s := add_mem l r
    rw [Subalgebra.mem_center_iff] at s
    rw [delta]
    exact (s z).symm
