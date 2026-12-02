import OMAStatements.S_mo_214979
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.RingTheory.TensorProduct.Basic

open CategoryTheory CategoryTheory.Limits ModuleCat OMA.S_mo_214979
open scoped ModuleCat.Algebra TensorProduct

namespace OMA.MoritaCoproduct

variable {K A R : Type} [CommRing K] [Ring A] [Algebra K A] [Ring R] [Algebra K R]

private noncomputable def fromRegular {S : Type} [Ring S] {M : ModuleCat S} (x : M) :
    ModuleCat.of S S ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton S M x)

private lemma algebraMap_injective (e : MoritaEquivalence K R K) :
    Function.Injective (algebraMap K R) := by
  apply (injective_iff_map_eq_zero (algebraMap K R)).2
  intro k hk
  let U := ModuleCat.of K K
  let V := e.eqv.inverse.obj U
  have : e.eqv.inverse.Linear K := e.eqv.inverseLinear K
  have he : e.eqv.inverse.map (k • 𝟙 U) = e.eqv.inverse.map 0 := by
    simp only [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (algebraMap K R k) • x = (0 : V)
    rw [hk, zero_smul]
  have h := e.eqv.inverse.map_injective he
  simpa using congrArg (fun f : U ⟶ U => f.hom (1 : U)) h

-- An algebra map out of a ring Morita equivalent to the base is injective
-- if its codomain admits an algebra map back.
private lemma fold_injective (e : MoritaEquivalence K R K)
    (f : R →ₐ[K] A) (i : A →ₐ[K] R) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).2
  intro r hr
  let U := ModuleCat.of K K
  let P := e.eqv.inverse.obj U
  let M := (ModuleCat.restrictScalars f.toRingHom).obj (ModuleCat.of A A)
  let F := e.eqv.functor
  let c : F.obj P ≅ U := e.eqv.counitIso.app U
  -- The restricted regular A-module corresponds to a faithful K-module.
  have hM : ∀ k : K, (∀ x : F.obj M, k • x = 0) → k = 0 := by
    intro k hk
    have hz : F.map (k • 𝟙 M) = F.map 0 := by
      simp only [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero]
      apply ModuleCat.hom_ext
      ext x
      exact hk x
    have h := F.map_injective hz
    have hA : algebraMap K A k = 0 := by
      have hh := congrArg (fun g : M ⟶ M => g.hom (1 : A)) h
      change f (algebraMap K R k) * 1 = 0 at hh
      simpa only [f.commutes, mul_one] using hh
    apply algebraMap_injective e
    simpa only [i.commutes, map_zero] using congrArg i hA
  -- Maps from the regular K-module to a faithful module separate its elements.
  have hP : ∀ p : P, r • p = 0 := by
    intro p
    let g : ModuleCat.of R R ⟶ P := fromRegular (r • p)
    have hg : ∀ h : P ⟶ M, g ≫ h = 0 := by
      intro h
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change h.hom (s • (r • p)) = 0
      rw [h.hom.map_smul, h.hom.map_smul]
      have hrp : r • h.hom p = 0 := by
        change (f r * (show A from h.hom p) : A) = (0 : A)
        rw [hr, zero_mul]
      rw [hrp, smul_zero]
    have hv (y : F.obj M) : F.map g ≫ c.hom ≫ fromRegular y = 0 := by
      let h : P ⟶ M := F.preimage (c.hom ≫ fromRegular y)
      have hh := congrArg (fun a => F.map a) (hg h)
      simpa only [Functor.map_comp, Functor.map_zero, h, Functor.map_preimage] using hh
    have hz : F.map g = 0 := by
      apply ModuleCat.hom_ext
      ext x
      have hk : c.hom.hom ((F.map g).hom x) = 0 := by
        apply hM
        intro y
        have hh := congrArg (fun h => h.hom x) (hv y)
        change c.hom.hom ((F.map g).hom x) • y = 0 at hh
        exact hh
      exact c.toLinearEquiv.injective (by simpa using hk)
    have hg0 : g = 0 := F.map_injective (by simpa using hz)
    have hh := congrArg (fun h => h.hom (1 : R)) hg0
    change (1 : R) • (r • p) = 0 at hh
    simpa using hh
  -- Every map from the generator P to the regular R-module lands in N.
  let N : Submodule R R :=
    { carrier := {x | ∀ s : R, r * (s * x) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy s
        change ∀ t : R, r * (t * x) = 0 at hx
        change ∀ t : R, r * (t * y) = 0 at hy
        change r * (s * (x + y)) = 0
        rw [mul_add, mul_add, hx, hy, add_zero]
      smul_mem' := by
        intro t x hx s
        change r * (s * (t * x)) = 0
        rw [← mul_assoc s t x]
        exact hx (s * t) }
  let q : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ N) := ModuleCat.ofHom N.mkQ
  have hU : IsSeparator U := by
    apply (isSeparator_def U).2
    intro X Y a b h
    apply ModuleCat.hom_ext
    ext x
    have hh := congrArg (fun g => g.hom (1 : U)) (h (fromRegular x))
    change a.hom ((1 : K) • x) = b.hom ((1 : K) • x) at hh
    simpa using hh
  have hsep : IsSeparator P := hU.of_equivalence e.eqv.symm
  have hq : q = 0 := by
    apply hsep.def
    intro h
    rw [comp_zero]
    apply ModuleCat.hom_ext
    ext p
    change N.mkQ (h.hom p) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro s
    change r • (s • h.hom p) = 0
    rw [← h.hom.map_smul, ← h.hom.map_smul, hP, map_zero]
  have h1 : (1 : R) ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    exact congrArg (fun g => g.hom (1 : R)) hq
  simpa using h1 1

-- A central element acts on the regular base module by a scalar.
private lemma central_mem_range (e : MoritaEquivalence K R K) (r : R)
    (hr : ∀ s : R, r * s = s * r) : r ∈ Set.range (algebraMap K R) := by
  let U := ModuleCat.of K K
  let P := e.eqv.inverse.obj U
  let Q := ModuleCat.of R R
  let F := e.eqv.functor
  let c : F.obj P ≅ U := e.eqv.counitIso.app U
  let t (M : ModuleCat R) : M ⟶ M := ModuleCat.ofHom
    { toFun := fun x => r • x
      map_add' := smul_add r
      map_smul' := fun s x => by
        change r • (s • x) = s • (r • x)
        rw [smul_smul, smul_smul, hr s] }
  let u : F.obj P := c.inv.hom (1 : U)
  let k : K := c.hom.hom ((F.map (t P)).hom u)
  have hc : c.hom.hom u = (1 : U) := by
    exact ModuleCat.hom_inv_apply c (1 : U)
  let scalar (M : ModuleCat R) : M ⟶ M := k • 𝟙 M
  have hb (M : ModuleCat R) : F.map (scalar M) = k • 𝟙 (F.obj M) := by
    simp only [scalar, Functor.map_smul, CategoryTheory.Functor.map_id]
  have h : F.map (t Q) = F.map (scalar Q) := by
    rw [hb]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let g : P ⟶ Q := F.preimage (c.hom ≫ fromRegular x)
    have hn : g ≫ t Q = t P ≫ g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      exact (g.hom.map_smul r p).symm
    have hh := congrArg (fun a => (F.map a).hom u) hn
    simp only [Functor.map_comp, g, Functor.map_preimage, ModuleCat.hom_comp,
      LinearMap.comp_apply] at hh
    change (F.map (t Q)).hom ((c.hom.hom u : K) • x) = k • x at hh
    rw [hc, one_smul] at hh
    exact hh
  have hh := congrArg (fun a : Q ⟶ Q => a.hom (1 : R)) (F.map_injective h)
  change r * (1 : R) = (algebraMap K R k) * (1 : R) at hh
  exact ⟨k, by simpa using hh.symm⟩

end OMA.MoritaCoproduct

open OMA.MoritaCoproduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214979.main) := by
  rintro ⟨K, _, A, _, _, R, _, _, i₁, i₂, hne, hcop, ⟨⟨morita⟩⟩⟩
  let e := morita.symm K
  obtain ⟨f, hf, _⟩ := hcop A (AlgHom.id K A) (AlgHom.id K A)
  have hf₁ (a : A) : f (i₁ a) = a := DFunLike.congr_fun hf.1 a
  have hf₂ (a : A) : f (i₂ a) = a := DFunLike.congr_fun hf.2 a
  have hinj := fold_injective e f i₁
  have hi : Function.Surjective i₁ := fun r => ⟨f r, hinj (hf₁ (f r))⟩
  have hi₁₂ : i₁ = i₂ := by
    ext a
    exact hinj ((hf₁ a).trans (hf₂ a).symm)
  have uniqueMaps (B : Type) [Ring B] [Algebra K B] (g h : R →ₐ[K] B) : g = h := by
    obtain ⟨ψ, hψ, _⟩ := hcop B (g.comp i₁) (h.comp i₂)
    ext r
    obtain ⟨a, rfl⟩ := hi r
    have h₁ := DFunLike.congr_fun hψ.1 a
    rw [← hi₁₂] at hψ
    exact h₁.symm.trans (DFunLike.congr_fun hψ.2 a)
  let left : R →ₐ[K] R ⊗[K] R := Algebra.TensorProduct.includeLeft
  let right : R →ₐ[K] R ⊗[K] R := Algebra.TensorProduct.includeRight
  have hTensor : left = right := uniqueMaps _ left right
  have hc (r s : R) : r * s = s * r := by
    have ht : left r * right s = right s * left r := by
      change ((r ⊗ₜ[K] (1 : R)) * ((1 : R) ⊗ₜ[K] s) : R ⊗[K] R) =
        ((1 : R) ⊗ₜ[K] s) * (r ⊗ₜ[K] (1 : R))
      simp
    rw [← hTensor, ← map_mul, ← map_mul] at ht
    change (r * s) ⊗ₜ[K] (1 : R) = (s * r) ⊗ₜ[K] (1 : R) at ht
    simpa using congrArg (LinearMap.mul' K R) ht
  have hbase : Function.Bijective (Algebra.ofId K R) :=
    ⟨algebraMap_injective e, fun r => central_mem_range e r (hc r)⟩
  let ea : R ≃ₐ[K] A := AlgEquiv.ofBijective f ⟨hinj, fun a => ⟨i₁ a, hf₁ a⟩⟩
  exact hne.false (ea.symm.trans (AlgEquiv.ofBijective (Algebra.ofId K R) hbase).symm)
