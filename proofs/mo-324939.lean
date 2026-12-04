import OMAStatements.S_mo_324939
open OMA.S_mo_324939

namespace OMA.Mo324939

variable {k A V : Type*} [Field k] [AddCommGroup V] [Module k V]

abbrev G (A : Type*) := FreeGroup A

abbrev R (k A : Type*) [Field k] := MonoidAlgebra k (G A)

noncomputable abbrev basisElt : G A →* R k A := MonoidAlgebra.of k (G A)

def autToEnd : (V ≃ₗ[k] V) →* Module.End k V where
  toFun e := e.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def action {W : Submodule k V} (e : A → W ≃ₗ[k] W) :
    R k A →ₐ[k] Module.End k W :=
  MonoidAlgebra.lift k (Module.End k W) (G A) (autToEnd.comp (FreeGroup.lift e))

lemma action_basis {W : Submodule k V} (e : A → W ≃ₗ[k] W) (g : G A) :
    action e (basisElt g : R k A) = autToEnd (FreeGroup.lift e g) := by
  exact MonoidAlgebra.lift_of _ _

lemma action_gen {W : Submodule k V} (e : A → W ≃ₗ[k] W) (i : A) (x : W) :
    action e (basisElt (FreeGroup.of i)) x = e i x := by
  rw [action_basis, FreeGroup.lift_apply_of]
  rfl

lemma extend_equiv [FiniteDimensional k V] (U P : Submodule k V)
    (e : U ≃ₗ[k] P) :
    ∃ E : V ≃ₗ[k] V, ∀ x : U, E x = (e x : V) := by
  classical
  obtain ⟨U', hU⟩ := U.exists_isCompl
  obtain ⟨P', hP⟩ := P.exists_isCompl
  have hh := Submodule.finrank_add_eq_of_isCompl hU
  have hh' := Submodule.finrank_add_eq_of_isCompl hP
  have he := e.finrank_eq
  let e' : U' ≃ₗ[k] P' := LinearEquiv.ofFinrankEq U' P' (by omega)
  let d := Submodule.prodEquivOfIsCompl U U' hU
  let c := Submodule.prodEquivOfIsCompl P P' hP
  let E := (d.symm.trans (e.prodCongr e')).trans c
  refine ⟨E, fun x => ?_⟩
  have hd : d (x, 0) = x := by
    change (x : V) + 0 = x
    simp
  have hc : c (e x, 0) = (e x : V) := by
    change (e x : V) + 0 = e x
    simp
  rw [← hd]
  simpa [E] using hc

lemma extend_partial (W : Submodule k V) [FiniteDimensional k W]
    (f : Module.End k V) (hf : Function.Injective f) :
    ∃ E : W ≃ₗ[k] W, ∀ (x : W), f x ∈ W → ↑(E x) = f x := by
  let D : Submodule k W := W.comap (f.comp W.subtype)
  let L : D →ₗ[k] W :=
    ((f.comp W.subtype).comp D.subtype).codRestrict W (fun x => x.property)
  have hL : Function.Injective L := fun x y h =>
    Subtype.ext (Subtype.ext (hf (congrArg (fun z : W => (z : V)) h)))
  let e := LinearEquiv.ofInjective L hL
  obtain ⟨E, hE⟩ := extend_equiv D L.range e
  exact ⟨E, fun x hx => congrArg (fun z : W => (z : V)) (hE ⟨x, hx⟩)⟩

def Fits (T : R k A →ₐ[k] Module.End k V) (W : Submodule k V)
    (e : A → W ≃ₗ[k] W) : Prop :=
  ∀ (i : A) (x : W), T (basisElt (FreeGroup.of i)) x ∈ W →
    ↑(e i x) = T (basisElt (FreeGroup.of i)) x

lemma exists_fits (T : R k A →ₐ[k] Module.End k V) (W : Submodule k V)
    [FiniteDimensional k W] : ∃ e, Fits T W e := by
  have h (i : A) : Function.Injective (T (basisElt (FreeGroup.of i))) := by
    let g : G A := FreeGroup.of i
    have hm : T (basisElt g⁻¹) * T (basisElt g) = 1 := by
      rw [← map_mul]
      change T (MonoidAlgebra.of k (G A) g⁻¹ * MonoidAlgebra.of k (G A) g) = 1
      rw [← map_mul, inv_mul_cancel, map_one, map_one]
    have hl : Function.LeftInverse (T (basisElt g⁻¹)) (T (basisElt g)) := by
      intro x
      exact LinearMap.congr_fun hm x
    exact hl.injective
  choose e he using fun i => extend_partial W _ (h i)
  exact ⟨e, he⟩

def Tracks (T : R k A →ₐ[k] Module.End k V) (r : R k A)
    (x : V) (S : Submodule k V) : Prop :=
  x ∈ S ∧ T r x ∈ S ∧
    ∀ (W : Submodule k V), S ≤ W → ∀ e, Fits T W e →
      ∀ y : W, (y : V) = x → ↑(action e r y) = T r x

lemma tracks_group (T : R k A →ₐ[k] Module.End k V) (g : G A) :
    ∀ x : V, ∃ S : Submodule k V, FiniteDimensional k S ∧ Tracks T (basisElt g) x S := by
  classical
  induction g using FreeGroup.induction_on with
  | C1 =>
    intro x
    have hx : x ∈ Submodule.span k {x} := Submodule.subset_span (by simp)
    refine ⟨Submodule.span k {x}, FiniteDimensional.span_of_finite k (Set.finite_singleton x),
      hx, ?_, ?_⟩
    · simpa only [map_one, Module.End.one_apply] using hx
    · intro W hW e he y hy
      simpa only [map_one, Module.End.one_apply] using hy
  | of i =>
    intro x
    let r : R k A := basisElt (FreeGroup.of i)
    let S := Submodule.span k {x, T r x}
    have hx : x ∈ S := Submodule.subset_span (by simp)
    have hr : T r x ∈ S := Submodule.subset_span (by simp)
    refine ⟨S, FiniteDimensional.span_of_finite k (Set.finite_singleton _ |>.insert _),
      hx, hr, ?_⟩
    intro W hW e he y hy
    rw [action_gen]
    have hmem : T r (y : V) ∈ W := by rw [hy]; exact hW hr
    simpa only [hy] using he i y hmem
  | inv_of i _ =>
    intro x
    let g : G A := FreeGroup.of i
    let r : R k A := basisElt g⁻¹
    let z := T r x
    let S := Submodule.span k {x, z}
    have hx : x ∈ S := Submodule.subset_span (by simp)
    have hz : z ∈ S := Submodule.subset_span (by simp)
    refine ⟨S, FiniteDimensional.span_of_finite k (Set.finite_singleton _ |>.insert _),
      hx, hz, ?_⟩
    intro W hW e he y hy
    let w : W := ⟨z, hW hz⟩
    have hh : T (basisElt g) (w : V) = x := by
      have h : T (basisElt g) * T r = 1 := by
        rw [← map_mul]
        change T (basisElt g * basisElt g⁻¹) = 1
        rw [← map_mul, mul_inv_cancel, map_one, map_one]
      exact LinearMap.congr_fun h x
    have hw : e i w = y := by
      apply Subtype.ext
      rw [he i w (hh ▸ hW hx), hh, hy]
    have h : action e r * action e (basisElt g) = 1 := by
      rw [← map_mul]
      change action e (basisElt g⁻¹ * basisElt g) = 1
      rw [← map_mul, inv_mul_cancel, map_one, map_one]
    have hh' : action e r (e i w) = w := by
      rw [← action_gen e i w]
      exact LinearMap.congr_fun h w
    rw [hw] at hh'
    exact congrArg (fun a : W => (a : V)) hh'
  | mul g h hg hh =>
    intro x
    obtain ⟨S, hS, hx, hhx, hS'⟩ := hh x
    obtain ⟨P, hP, hp, hhp, hP'⟩ := hg (T (basisElt h) x)
    refine ⟨S ⊔ P, Submodule.finiteDimensional_sup S P, (le_sup_left : S ≤ S ⊔ P) hx, ?_, ?_⟩
    · rw [map_mul, map_mul]
      exact (le_sup_right : P ≤ S ⊔ P) hhp
    · intro W hW e he y hy
      rw [map_mul, map_mul, map_mul]
      exact hP' W (le_trans le_sup_right hW) e he _
        (hS' W (le_trans le_sup_left hW) e he y hy)

lemma tracks_algebra (T : R k A →ₐ[k] Module.End k V) (r : R k A) :
    ∀ x : V, ∃ S : Submodule k V, FiniteDimensional k S ∧ Tracks T r x S := by
  induction r using MonoidAlgebra.induction_on with
  | of g => exact tracks_group T g
  | add r s hr hs =>
    intro x
    obtain ⟨S, hS, hx, hrx, hS'⟩ := hr x
    obtain ⟨P, hP, _, hsx, hP'⟩ := hs x
    refine ⟨S ⊔ P, Submodule.finiteDimensional_sup S P, (le_sup_left : S ≤ S ⊔ P) hx, ?_, ?_⟩
    · rw [map_add, LinearMap.add_apply]
      exact (S ⊔ P).add_mem ((le_sup_left : S ≤ S ⊔ P) hrx) ((le_sup_right : P ≤ S ⊔ P) hsx)
    · intro W hW e he y hy
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add,
        hS' W (le_trans le_sup_left hW) e he y hy,
        hP' W (le_trans le_sup_right hW) e he y hy]
  | smul a r hr =>
    intro x
    obtain ⟨S, hS, hx, hrx, hS'⟩ := hr x
    refine ⟨S, hS, hx, ?_, ?_⟩
    · simpa only [map_smul, LinearMap.smul_apply] using S.smul_mem a hrx
    · intro W hW e he y hy
      simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
        hS' W hW e he y hy]

lemma tracks_finset (T : R k A →ₐ[k] Module.End k V) (x : V)
    (s : Finset (R k A)) :
    ∃ S : Submodule k V, FiniteDimensional k S ∧ x ∈ S ∧
      ∀ r ∈ s, ∃ P ≤ S, Tracks T r x P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Submodule.span k {x}, FiniteDimensional.span_of_finite k (Set.finite_singleton x),
      Submodule.subset_span (by simp), by simp⟩
  | insert r s hrs ih =>
    obtain ⟨S, hS, hx, ht⟩ := ih
    obtain ⟨P, hP, hp⟩ := tracks_algebra T r x
    refine ⟨S ⊔ P, Submodule.finiteDimensional_sup S P,
      (le_sup_left : S ≤ S ⊔ P) hx, ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨P, le_sup_right, hp⟩
    · obtain ⟨Q, hQ, htrack⟩ := ht a ha
      exact ⟨Q, hQ.trans le_sup_left, htrack⟩

lemma free_group_not_finite [Finite (G (Fin 2))] : False := by
  let f : G (Fin 2) →* Multiplicative ℤ := FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
  let g : G (Fin 2) := FreeGroup.of 0
  have hfg : f g = Multiplicative.ofAdd 1 := FreeGroup.lift_apply_of
  have hi : Function.Injective (fun n : ℕ => g ^ n) := by
    intro n m h
    have hh := congrArg f h
    change f (g ^ n) = f (g ^ m) at hh
    rw [map_pow, map_pow, hfg] at hh
    have h' := congrArg Multiplicative.toAdd hh
    change n • (1 : ℤ) = m • (1 : ℤ) at h'
    simpa using h'
  let := Finite.of_injective _ hi
  exact not_finite ℕ

end OMA.Mo324939

open OMA.Mo324939

theorem OMA.solution : type_of% @OMA.S_mo_324939.main := by
  classical
  intro k hk
  let B := R k (Fin 2)
  change ¬ ∃ M : ModuleCat B, FaithfulSMul B M ∧ IsSimpleModule B M ∧
    Module.FinitePresentation B M
  rintro ⟨M, hfaith, hsimple, hpres⟩
  let : Module k M := Module.compHom M (algebraMap k B)
  let : IsScalarTower k B M := IsScalarTower.of_compHom k B M
  let : SMulCommClass k B M := IsScalarTower.to_smulCommClass
  let : SMulCommClass B k M := SMulCommClass.symm _ _ _
  let T : B →ₐ[k] Module.End k M := Algebra.lsmul k k M
  have hn : Nontrivial M := by
    rcases subsingleton_or_nontrivial M with h | h
    · have h01 : (0 : B) = 1 :=
        eq_of_smul_eq_smul (fun z : M => Subsingleton.elim _ _)
      exact (zero_ne_one h01).elim
    · exact h
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let p := LinearMap.toSpanSingleton B M x
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton]
    exact IsSimpleModule.span_singleton_eq_top B hx
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp (Module.FinitePresentation.fg_ker p hp)
  obtain ⟨W, hW, hxW, htrack⟩ := tracks_finset T x hs.toFinset
  obtain ⟨e, he⟩ := exists_fits T W
  let y : W := ⟨x, hxW⟩
  let : Module B W := Module.compHom W (action e).toRingHom
  have sm (r : B) (z : W) : r • z = action e r z := rfl
  let q := LinearMap.toSpanSingleton B W y
  have hker : p.ker ≤ q.ker := by
    rw [← hspan, Submodule.span_le]
    intro r hr
    have hrp : p r = 0 := LinearMap.mem_ker.mp (hspan ▸ Submodule.subset_span hr)
    obtain ⟨P, hPW, _, _, hP⟩ := htrack r (hs.mem_toFinset.mpr hr)
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change (↑(r • y) : M) = 0
    rw [sm]
    exact (hP W hPW e he y rfl).trans hrp
  let ep := p.quotKerEquivOfSurjective hp
  let F : M →ₗ[B] W := (p.ker.liftQ q hker).comp ep.symm.toLinearMap
  have hF (r : B) : F (p r) = q r := by
    change (p.ker.liftQ q hker) (ep.symm (p r)) = q r
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hFi : Function.Injective F := by
    rcases F.injective_or_eq_zero with h | h
    · exact h
    · exfalso
      have hh := hF 1
      rw [h, LinearMap.zero_apply] at hh
      apply hx
      have hy : y = 0 := by
        simpa [q, LinearMap.toSpanSingleton_apply] using hh.symm
      exact congrArg (fun z : W => (z : M)) hy
  have hinj : Function.Injective (action e) := by
    intro a b hab
    apply eq_of_smul_eq_smul (α := M)
    intro z
    apply hFi
    rw [map_smul, map_smul, sm, sm, hab]
  let : FiniteDimensional k B := FiniteDimensional.of_injective (action e).toLinearMap hinj
  let : Finite (G (Fin 2)) := Module.Finite.finite_basis (MonoidAlgebra.basis (G (Fin 2)) k)
  exact free_group_not_finite
