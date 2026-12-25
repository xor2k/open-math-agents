import OMAStatements.S_mo_363253
import Mathlib

namespace OMA.P_mo_363253

open OMA.S_mo_363253

private noncomputable def tensorBasisEquiv {k M V ι : Type u} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]
    (b : Module.Basis ι k V) :
    TensorProduct k M V ≃ₗ[k] (ι →₀ M) := by
  classical
  let toF : TensorProduct k M V →ₗ[k] (ι →₀ M) :=
    TensorProduct.lift
      { toFun := fun m =>
          { toFun := fun v => (b.repr v).mapRange (fun r => r • m) (zero_smul k m)
            map_add' := fun v₁ v₂ => by
              ext i
              change (b.repr (v₁ + v₂) i) • m = (b.repr v₁ i) • m + (b.repr v₂ i) • m
              rw [map_add, Finsupp.add_apply, add_smul]
            map_smul' := fun c v => by
              ext i
              change (b.repr (c • v) i) • m = c • ((b.repr v i) • m)
              rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul] }
        map_add' := fun m₁ m₂ => by
          apply LinearMap.ext; intro v; ext i
          change (b.repr v i) • (m₁ + m₂) = (b.repr v i) • m₁ + (b.repr v i) • m₂
          exact smul_add _ _ _
        map_smul' := fun c m => by
          apply LinearMap.ext; intro v; ext i
          change (b.repr v i) • (c • m) = c • ((b.repr v i) • m)
          exact smul_comm _ _ _ }
  let elemMap : ι → (M →ₗ[k] TensorProduct k M V) := fun i =>
    { toFun := fun m => m ⊗ₜ[k] b i
      map_add' := fun m₁ m₂ => TensorProduct.add_tmul m₁ m₂ (b i)
      map_smul' := fun c m => (TensorProduct.smul_tmul' c m (b i)).symm }
  let invF : (ι →₀ M) →ₗ[k] TensorProduct k M V := Finsupp.lsum k elemMap
  exact LinearEquiv.ofLinearMap toF invF
    (by
      apply Finsupp.lhom_ext'
      intro i
      apply LinearMap.ext
      intro m
      change toF (invF (Finsupp.single i m)) = Finsupp.single i m
      rw [show invF (Finsupp.single i m) = m ⊗ₜ[k] b i from by simp [invF, elemMap]]
      change (b.repr (b i)).mapRange (fun r => r • m) (zero_smul k m) = Finsupp.single i m
      ext j
      rw [Finsupp.mapRange_apply, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : i = j <;> simp [h])
    (by
      apply TensorProduct.ext'
      intro m v
      change invF ((b.repr v).mapRange (fun r => r • m) (zero_smul k m)) = m ⊗ₜ[k] v
      have hsum : ∀ f : ι →₀ k,
          invF (f.mapRange (fun r => r • m) (zero_smul k m)) =
            m ⊗ₜ[k] (Finsupp.linearCombination k b f) := fun f => by
        refine Finsupp.induction_linear f ?_ ?_ ?_
        · simp
        · intro a c ha hb
          have hm : (a + c).mapRange (fun r => r • m) (zero_smul k m) =
              a.mapRange (fun r => r • m) (zero_smul k m) +
              c.mapRange (fun r => r • m) (zero_smul k m) := by
            ext i; exact add_smul _ _ _
          rw [hm, map_add, ha, hb, map_add, TensorProduct.tmul_add]
        · intro i r
          rw [Finsupp.mapRange_single, Finsupp.linearCombination_single,
            show invF (Finsupp.single i (r • m)) = (r • m) ⊗ₜ[k] b i from by simp [invF, elemMap]]
          exact TensorProduct.smul_tmul r m (b i)
      rw [hsum, b.linearCombination_repr v])

private lemma tensorBasisEquiv_tmul {k M V ι : Type u} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]
    (b : Module.Basis ι k V) (m : M) (v : V) (i : ι) :
    tensorBasisEquiv b (m ⊗ₜ[k] v) i = b.repr v i • m := by
  simp [tensorBasisEquiv, Finsupp.mapRange_apply]

private lemma tensorBasisEquiv_rTensor {k M N V ι : Type u} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup V] [Module k V] (b : Module.Basis ι k V)
    (f : M →ₗ[k] N) (x : TensorProduct k M V) :
    tensorBasisEquiv b (f.rTensor V x) = Finsupp.mapRange.linearMap f (tensorBasisEquiv b x) := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro m v
    ext i
    simp [tensorBasisEquiv_tmul, map_smul]
  · intro a c ha hc
    simp [map_add, ha, hc]

private noncomputable def cohom_rTensor {k : Type u} [Field k]
    (C : ℕ → Type u) [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)]
    (d : ∀ p : ℕ, C p →ₗ[k] C (p + 1)) (hd : ∀ p x, d (p + 1) (d p x) = 0)
    (V : Type u) [AddCommGroup V] [Module k V] (p : ℕ) :
    cohom (fun q => TensorProduct k (C q) V) (tensorDiff d V) p ≃ₗ[k]
      TensorProduct k (cohom C d p) V := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  let ι := Module.Basis.ofVectorSpaceIndex k V
  let e := fun q => tensorBasisEquiv (M := C q) b
  let kerMap : LinearMap.ker (tensorDiff d V p) →ₗ[k] (ι →₀ LinearMap.ker (d p)) :=
    { toFun := fun z =>
        Finsupp.onFinset (e p z.1).support
          (fun i => ⟨e p z.1 i, by
            have h0 := congrArg (fun f => f i)
              ((tensorBasisEquiv_rTensor b (d p) z.1).symm.trans (by
                change e (p + 1) (tensorDiff d V p z.1) = 0
                rw [z.2, map_zero]))
            simpa using h0⟩)
          (fun i hi => by
            apply Finsupp.mem_support_iff.mpr
            intro h0; exact hi (Subtype.ext h0))
      map_add' := fun a c => by ext i; simp
      map_smul' := fun r a => by ext i; simp }
  let qMap : (ι →₀ LinearMap.ker (d p)) →ₗ[k] (ι →₀ cohom C d p) :=
    Finsupp.mapRange.linearMap (Submodule.mkQ ((prevRange d p).submoduleOf (LinearMap.ker (d p))))
  let Φ : LinearMap.ker (tensorDiff d V p) →ₗ[k] (ι →₀ cohom C d p) := qMap.comp kerMap
  have hΦ_surj : Function.Surjective Φ := by
    intro f
    let hpick : ι → LinearMap.ker (d p) := fun i =>
      if f i = 0 then 0 else (Submodule.Quotient.mk_surjective _ (f i)).choose
    let g' : ι →₀ LinearMap.ker (d p) := Finsupp.onFinset f.support hpick (fun i hi => by
      apply Finsupp.mem_support_iff.mpr
      intro h0; exact hi (by simp [hpick, h0]))
    let z0 : TensorProduct k (C p) V := (e p).symm (g'.mapRange Subtype.val rfl)
    have hz0 : z0 ∈ LinearMap.ker (tensorDiff d V p) := by
      change tensorDiff d V p z0 = 0
      apply (e (p + 1)).injective
      rw [map_zero, show tensorDiff d V p z0 = (d p).rTensor V z0 from rfl,
        tensorBasisEquiv_rTensor, (e p).apply_symm_apply]
      ext i
      simp [g', hpick]
    refine ⟨⟨z0, hz0⟩, ?_⟩
    ext i
    simp [Φ, qMap, kerMap, z0, (e p).apply_symm_apply, g', hpick]
    by_cases h0 : f i = 0
    · simp [h0]
    · simp [h0, (Submodule.Quotient.mk_surjective _ (f i)).choose_spec]
  have hΦ_ker : LinearMap.ker Φ = (prevRange (tensorDiff d V) p).submoduleOf (LinearMap.ker (tensorDiff d V p)) := by
    ext ⟨z, hz⟩
    constructor
    · intro hker
      have hker' : ∀ i, qMap (kerMap ⟨z, hz⟩) i = 0 := fun i => congrArg (fun g => g i) hker
      change z ∈ prevRange (tensorDiff d V) p
      cases p with
      | zero =>
        change z = 0
        apply (e 0).injective; rw [map_zero]; ext i
        have hi := hker' i
        change ((prevRange d 0).submoduleOf (LinearMap.ker (d 0))).mkQ
          ⟨e 0 z i, _⟩ = 0 at hi
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hi
        exact hi
      | succ q =>
        change z ∈ LinearMap.range (tensorDiff d V q)
        have hmem : ∀ i, e (q + 1) z i ∈ LinearMap.range (d q) := fun i => by
          have hi := hker' i
          change ((prevRange d (q + 1)).submoduleOf (LinearMap.ker (d (q + 1)))).mkQ
            ⟨e (q + 1) z i, _⟩ = 0 at hi
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hi
          exact hi
        let pre : ι → C q := fun i => if e (q + 1) z i = 0 then 0 else (hmem i).choose
        let w : ι →₀ C q := Finsupp.onFinset (e (q + 1) z).support pre (fun i hi => by
          apply Finsupp.mem_support_iff.mpr
          intro h0; exact hi (by simp [pre, h0]))
        refine ⟨(e q).symm w, ?_⟩
        apply (e (q + 1)).injective
        rw [show tensorDiff d V q ((e q).symm w) = (d q).rTensor V ((e q).symm w) from rfl,
          tensorBasisEquiv_rTensor, (e q).apply_symm_apply]
        ext i
        simp [w, pre]
        by_cases h0 : e (q + 1) z i = 0
        · simp [h0]
        · simp [h0, (hmem i).choose_spec]
    · intro hmem
      change z ∈ prevRange (tensorDiff d V) p at hmem
      ext i
      simp [Φ, qMap, kerMap, Submodule.Quotient.mk_eq_zero]
      cases p with
      | zero =>
        change z = 0 at hmem
        change (d 0).ker.subtype ⟨e 0 z i, _⟩ ∈ prevRange d 0
        change e 0 z i ∈ prevRange d 0
        rw [hmem, map_zero, Finsupp.zero_apply]
        exact Submodule.zero_mem _
      | succ q =>
        obtain ⟨w, rfl⟩ := hmem
        change e (q + 1) ((d q).rTensor V w) i ∈ LinearMap.range (d q)
        rw [tensorBasisEquiv_rTensor]
        exact ⟨e q w i, rfl⟩
  let iso1 : cohom (fun q => TensorProduct k (C q) V) (tensorDiff d V) p ≃ₗ[k] (ι →₀ cohom C d p) :=
    (Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj)
  exact iso1.trans (tensorBasisEquiv (M := cohom C d p) b).symm

private noncomputable def cohom_congr {k : Type u} [Field k]
    {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    {d₁ : ∀ p : ℕ, C₁ p →ₗ[k] C₁ (p + 1)}
    {d₂ : ∀ p : ℕ, C₂ p →ₗ[k] C₂ (p + 1)}
    (e : ∀ p : ℕ, C₁ p ≃ₗ[k] C₂ p)
    (hcomm : ∀ p x, e (p + 1) (d₁ p x) = d₂ p (e p x)) (p : ℕ) :
    cohom C₁ d₁ p ≃ₗ[k] cohom C₂ d₂ p := by
  let kEquiv : LinearMap.ker (d₁ p) ≃ₗ[k] LinearMap.ker (d₂ p) :=
    { toFun := fun x => ⟨e p x.1, by change d₂ p (e p x.1) = 0; rw [← hcomm, x.2, map_zero]⟩
      invFun := fun y => ⟨(e p).symm y.1, by
        change d₁ p ((e p).symm y.1) = 0
        apply (e (p + 1)).injective
        rw [map_zero, hcomm, (e p).apply_symm_apply, y.2]⟩
      left_inv := fun x => Subtype.ext ((e p).symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext ((e p).apply_symm_apply y.1)
      map_add' := fun a b => Subtype.ext (map_add (e p) a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul (e p) r a.1) }
  have hmap : Submodule.map kEquiv.toLinearMap ((prevRange d₁ p).submoduleOf (LinearMap.ker (d₁ p))) =
      (prevRange d₂ p).submoduleOf (LinearMap.ker (d₂ p)) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨⟨x, hx⟩, hxm, hxy⟩
      have heq : e p x = y := congrArg Subtype.val hxy
      change y ∈ prevRange d₂ p
      cases p with
      | zero =>
        change x = 0 at hxm; change y = 0; rw [← heq, hxm, map_zero]
      | succ q =>
        obtain ⟨w, rfl⟩ := hxm
        exact ⟨e q w, by rw [← heq, hcomm]⟩
    · intro hym
      refine ⟨kEquiv.symm ⟨y, hy⟩, ?_, kEquiv.apply_symm_apply ⟨y, hy⟩⟩
      change (e p).symm y ∈ prevRange d₁ p
      cases p with
      | zero =>
        change y = 0 at hym; change (e 0).symm y = 0; rw [hym, map_zero]
      | succ q =>
        obtain ⟨w, hw⟩ := hym
        exact ⟨(e q).symm w, by
          apply (e (q + 1)).injective
          rw [hcomm, (e q).apply_symm_apply, (e (q + 1)).apply_symm_apply, hw]; rfl⟩
  let fEquiv : cohom C₁ d₁ p →ₗ[k] cohom C₂ d₂ p :=
    Submodule.liftQ ((prevRange d₁ p).submoduleOf (LinearMap.ker (d₁ p)))
      ((Submodule.mkQ ((prevRange d₂ p).submoduleOf (LinearMap.ker (d₂ p)))).comp kEquiv.toLinearMap)
      (fun x hx => by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have hx' : kEquiv x ∈ Submodule.map kEquiv.toLinearMap
            ((prevRange d₁ p).submoduleOf (LinearMap.ker (d₁ p))) := ⟨x, hx, rfl⟩
        rwa [hmap] at hx')
  let gEquiv : cohom C₂ d₂ p →ₗ[k] cohom C₁ d₁ p :=
    Submodule.liftQ ((prevRange d₂ p).submoduleOf (LinearMap.ker (d₂ p)))
      ((Submodule.mkQ ((prevRange d₁ p).submoduleOf (LinearMap.ker (d₁ p)))).comp kEquiv.symm.toLinearMap)
      (fun y hy => by
        rw [← hmap] at hy
        obtain ⟨x, hx, hxy⟩ := hy
        have : kEquiv.symm y = x := by rw [← hxy]; exact kEquiv.symm_apply_apply x
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rw [this]; exact hx)
  exact LinearEquiv.ofLinearMap fEquiv gEquiv
    (by
      apply Submodule.linearMap_qext; apply LinearMap.ext; intro y
      change Submodule.Quotient.mk (kEquiv (kEquiv.symm y)) = Submodule.Quotient.mk y
      rw [kEquiv.apply_symm_apply])
    (by
      apply Submodule.linearMap_qext; apply LinearMap.ext; intro x
      change Submodule.Quotient.mk (kEquiv.symm (kEquiv x)) = Submodule.Quotient.mk x
      rw [kEquiv.symm_apply_apply])

private lemma coeffTensorMap_comm {k : Type u} [Field k]
    {Ch : ℕ → Type u} [∀ p, AddCommGroup (Ch p)] [∀ p, Module k (Ch p)]
    (bd : ∀ p : ℕ, Ch (p + 1) →ₗ[k] Ch p) (V : Type u) [AddCommGroup V] [Module k V]
    (p : ℕ) (x : TensorProduct k (Ch p →ₗ[k] k) V) :
    coeffTensorMap (Ch (p + 1)) V (tensorDiff (dualDiff bd k) V p x) =
      dualDiff bd V p (coeffTensorMap (Ch p) V x) := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro φ v; ext y; simp [coeffTensorMap, tensorDiff, dualDiff]
  · intro a b ha hb; simp [map_add, ha, hb]

private lemma coeffTensorMap_bij_of_finDim_right {k M V : Type u} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    Function.Bijective (coeffTensorMap (k := k) M V) := by
  let b := Module.finBasis k V
  let n := Module.finrank k V
  let inv : (M →ₗ[k] V) →ₗ[k] TensorProduct k (M →ₗ[k] k) V :=
    { toFun := fun f => ∑ i : Fin n, ((b.coord i).comp f) ⊗ₜ[k] b i
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.add_tmul]; congr 1; ext m; simp
      map_smul' := fun c f => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (RingHom.id k) c = c from rfl, TensorProduct.smul_tmul']; congr 1; ext m; simp }
  have hli : Function.LeftInverse inv (coeffTensorMap (k := k) M V) := fun x => by
    have hlin : inv.comp (coeffTensorMap (k := k) M V) = LinearMap.id := by
      apply TensorProduct.ext'
      intro φ v
      change ∑ i : Fin n, ((b.coord i).comp (φ.smulRight v)) ⊗ₜ[k] b i = φ ⊗ₜ[k] v
      have hterm : ∀ i : Fin n,
          ((b.coord i).comp (φ.smulRight v)) = b.repr v i • φ := fun i => by
        ext m; simp [Module.Basis.coord_apply, mul_comm]
      simp_rw [hterm, TensorProduct.smul_tmul]
      rw [← TensorProduct.tmul_sum, b.sum_repr v]
    exact congrArg (fun f => f x) hlin
  have hri : Function.RightInverse inv (coeffTensorMap (k := k) M V) := fun f => by
    ext m
    change (coeffTensorMap M V (∑ i : Fin n, ((b.coord i).comp f) ⊗ₜ[k] b i)) m = f m
    rw [map_sum, LinearMap.sum_apply]
    simp [coeffTensorMap, Module.Basis.coord_apply]
  exact ⟨hli.injective, hri.surjective⟩

private lemma coeffTensorMap_bij_of_finDim_left {k M V : Type u} [Field k]
    [AddCommGroup M] [Module k M] [FiniteDimensional k M] [AddCommGroup V] [Module k V] :
    Function.Bijective (coeffTensorMap (k := k) M V) := by
  let b := Module.finBasis k M
  let n := Module.finrank k M
  let inv : (M →ₗ[k] V) →ₗ[k] TensorProduct k (M →ₗ[k] k) V :=
    { toFun := fun f => ∑ i : Fin n, b.coord i ⊗ₜ[k] f (b i)
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [← TensorProduct.tmul_add]; rfl
      map_smul' := fun c f => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← TensorProduct.tmul_smul]; rfl }
  have hli : Function.LeftInverse inv (coeffTensorMap (k := k) M V) := fun x => by
    have hlin : inv.comp (coeffTensorMap (k := k) M V) = LinearMap.id := by
      apply TensorProduct.ext'
      intro φ v
      change ∑ i : Fin n, b.coord i ⊗ₜ[k] (φ (b i) • v) = φ ⊗ₜ[k] v
      have hsum : ∑ i : Fin n, φ (b i) • b.coord i = φ := by
        ext m
        rw [LinearMap.sum_apply]
        have := congrArg φ (b.sum_repr m)
        rw [map_sum] at this
        simpa [Module.Basis.coord_apply, mul_comm] using this
      calc ∑ i : Fin n, b.coord i ⊗ₜ[k] (φ (b i) • v)
          = ∑ i : Fin n, (φ (b i) • b.coord i) ⊗ₜ[k] v :=
            Finset.sum_congr rfl fun i _ => TensorProduct.tmul_smul _ _ _
        _ = (∑ i : Fin n, φ (b i) • b.coord i) ⊗ₜ[k] v := (TensorProduct.sum_tmul _ _ _).symm
        _ = φ ⊗ₜ[k] v := by rw [hsum]
    exact congrArg (fun f => f x) hlin
  have hri : Function.RightInverse inv (coeffTensorMap (k := k) M V) := fun f => by
    ext m
    change (coeffTensorMap M V (∑ i : Fin n, b.coord i ⊗ₜ[k] f (b i))) m = f m
    rw [map_sum, LinearMap.sum_apply]
    have := congrArg f (b.sum_repr m)
    rw [map_sum] at this
    simpa [coeffTensorMap, Module.Basis.coord_apply] using this
  exact ⟨hli.injective, hri.surjective⟩

end OMA.P_mo_363253

theorem OMA.solution : type_of% @OMA.S_mo_363253.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ _ d hd V _ _ p
    exact ⟨OMA.P_mo_363253.cohom_rTensor C d hd V p⟩
  · intro Ch _ _ bd hbd V _ _ _ p
    have hd : ∀ q (φ : Ch q →ₗ[k] k),
        OMA.S_mo_363253.dualDiff bd k (q + 1) (OMA.S_mo_363253.dualDiff bd k q φ) = 0 := by
      intro q φ; ext x; change φ (bd q (bd (q + 1) x)) = 0; rw [hbd q x, map_zero]
    let e := fun q => LinearEquiv.ofBijective
      (OMA.S_mo_363253.coeffTensorMap (k := k) (Ch q) V)
      OMA.P_mo_363253.coeffTensorMap_bij_of_finDim_right
    have e1 := OMA.P_mo_363253.cohom_congr
      (d₁ := OMA.S_mo_363253.tensorDiff (OMA.S_mo_363253.dualDiff bd k) V)
      (d₂ := OMA.S_mo_363253.dualDiff bd V) e (OMA.P_mo_363253.coeffTensorMap_comm bd V) p
    have e2 := OMA.P_mo_363253.cohom_rTensor (fun q => Ch q →ₗ[k] k)
      (OMA.S_mo_363253.dualDiff bd k) hd V p
    exact ⟨e1.symm.trans e2⟩
  · intro Ch _ _ _ bd hbd V _ _ p
    have hd : ∀ q (φ : Ch q →ₗ[k] k),
        OMA.S_mo_363253.dualDiff bd k (q + 1) (OMA.S_mo_363253.dualDiff bd k q φ) = 0 := by
      intro q φ; ext x; change φ (bd q (bd (q + 1) x)) = 0; rw [hbd q x, map_zero]
    let e := fun q => LinearEquiv.ofBijective
      (OMA.S_mo_363253.coeffTensorMap (k := k) (Ch q) V)
      OMA.P_mo_363253.coeffTensorMap_bij_of_finDim_left
    have e1 := OMA.P_mo_363253.cohom_congr
      (d₁ := OMA.S_mo_363253.tensorDiff (OMA.S_mo_363253.dualDiff bd k) V)
      (d₂ := OMA.S_mo_363253.dualDiff bd V) e (OMA.P_mo_363253.coeffTensorMap_comm bd V) p
    have e2 := OMA.P_mo_363253.cohom_rTensor (fun q => Ch q →ₗ[k] k)
      (OMA.S_mo_363253.dualDiff bd k) hd V p
    exact ⟨e1.symm.trans e2⟩
  · dsimp only
    intro hsurj
    obtain ⟨t, ht⟩ := hsurj (LinearMap.id)
    have hfin : ∀ {M : Type _} [AddCommGroup M] [Module k M] (x : TensorProduct k (M →ₗ[k] k) M),
        Module.Finite k (LinearMap.range (OMA.S_mo_363253.coeffTensorMap (k := k) M M x)) := by
      intro M _ _ x
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · rw [map_zero]; exact ⟨⟨∅, by
          ext x
          simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot,
            Submodule.mem_top, iff_true]
          exact Subtype.ext (by rcases x with ⟨y, hy⟩; simpa using hy)⟩⟩
      · intro φ v
        have hsub : LinearMap.range (OMA.S_mo_363253.coeffTensorMap (k := k) M M (φ ⊗ₜ[k] v)) ≤
            Submodule.span k {v} := by
          rintro _ ⟨m, rfl⟩
          change φ m • v ∈ Submodule.span k {v}
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
        haveI : Module.Finite k (Submodule.span k {v}) := Module.Finite.span_singleton k v
        exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
      · intro a b ha hb
        rw [map_add]
        have hsub : LinearMap.range (OMA.S_mo_363253.coeffTensorMap (k := k) M M a +
            OMA.S_mo_363253.coeffTensorMap (k := k) M M b) ≤
            LinearMap.range (OMA.S_mo_363253.coeffTensorMap (k := k) M M a) ⊔
            LinearMap.range (OMA.S_mo_363253.coeffTensorMap (k := k) M M b) := by
          rintro _ ⟨m, rfl⟩
          exact Submodule.add_mem_sup ⟨m, rfl⟩ ⟨m, rfl⟩
        haveI := ha; haveI := hb
        haveI : Module.Finite k (LinearMap.range (OMA.S_mo_363253.coeffTensorMap (k := k) M M a) ⊔
            LinearMap.range (OMA.S_mo_363253.coeffTensorMap (k := k) M M b) : Submodule k M) :=
          inferInstance
        exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
    have hft := hfin t
    rw [ht] at hft
    have htop : Module.Finite k (ULift ℕ →₀ k) := by
      have e : LinearMap.range (LinearMap.id : (ULift ℕ →₀ k) →ₗ[k] (ULift ℕ →₀ k)) ≃ₗ[k]
          (ULift ℕ →₀ k) :=
        (LinearEquiv.ofEq _ _ LinearMap.range_id).trans Submodule.topEquiv
      exact Module.Finite.equiv e
    haveI : Finite (ULift ℕ) :=
      Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis (ULift ℕ) k (ULift ℕ →₀ k))
    haveI : Finite ℕ := Finite.of_injective ULift.up (fun _ _ h => congrArg ULift.down h)
    exact not_finite ℕ
