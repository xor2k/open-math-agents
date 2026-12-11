import OMAStatements.S_mo_474425

namespace OMA.Helper

open OMA.S_mo_474425
open scoped unitInterval
open WeakDual

noncomputable section

private def homeoFG {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) where
  toFun := FundamentalGroup.map (e : C(X, Y)) x
  invFun := (FundamentalGroup.mapOfEq (ContinuousMap.id X) (e.symm_apply_apply x)).comp
    (FundamentalGroup.map (e.symm : C(Y, X)) (e x))
  left_inv p := by
    induction p using Quotient.ind with
    | _ γ =>
      erw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
        FundamentalGroup.map_apply, FundamentalGroup.map_apply]
      change (⟦(((γ.map e.continuous).map e.symm.continuous).map continuous_id).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm⟧ :
        Path.Homotopic.Quotient x x) = ⟦γ⟧
      apply congrArg Quotient.mk''
      apply DFunLike.ext
      intro t
      exact e.symm_apply_apply (γ t)
  right_inv p := by
    induction p using Quotient.ind with
    | _ γ =>
      erw [FundamentalGroup.map_apply, MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
        FundamentalGroup.map_apply]
      change (⟦((((γ.map e.symm.continuous).map continuous_id).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm).map e.continuous)⟧ :
        Path.Homotopic.Quotient (e x) (e x)) = ⟦γ⟧
      apply congrArg Quotient.mk''
      apply DFunLike.ext
      intro t
      exact e.apply_symm_apply (γ t)
  map_mul' := (FundamentalGroup.map (e : C(X, Y)) x).map_mul

private def homeoFGAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y := by
  subst y
  exact homeoFG e x

private def circleMap : C(I, Circle) :=
  ⟨fun t => Circle.exp (2 * Real.pi * (t : ℝ)), by fun_prop⟩

private lemma circleMap_zero : circleMap 0 = 1 := by simp [circleMap]
private lemma circleMap_one : circleMap 1 = 1 := by simp [circleMap]

private lemma circleMap_surjective : Function.Surjective circleMap := by
  intro z
  let a := Complex.arg (z : ℂ)
  have hlo : -Real.pi < a := Complex.neg_pi_lt_arg _
  have hhi : a ≤ Real.pi := Complex.arg_le_pi _
  have hpi : 0 < 2 * Real.pi := by positivity
  by_cases ha : 0 ≤ a
  · have hb : a ≤ 2 * Real.pi := by linarith
    refine ⟨⟨a / (2 * Real.pi), div_nonneg ha hpi.le, (div_le_one hpi).2 hb⟩, ?_⟩
    change Circle.exp (2 * Real.pi * (a / (2 * Real.pi))) = z
    rw [mul_div_cancel₀ _ hpi.ne', Circle.exp_arg]
  · have hb : 0 ≤ a + 2 * Real.pi := by linarith
    have hc : a + 2 * Real.pi ≤ 2 * Real.pi := by linarith
    refine ⟨⟨(a + 2 * Real.pi) / (2 * Real.pi), div_nonneg hb hpi.le,
      (div_le_one hpi).2 hc⟩, ?_⟩
    change Circle.exp (2 * Real.pi * ((a + 2 * Real.pi) / (2 * Real.pi))) = z
    rw [mul_div_cancel₀ _ hpi.ne', Circle.periodic_exp a, Circle.exp_arg]

private lemma circleMap_eq {t u : I} (h : circleMap t = circleMap u) :
    t = u ∨ (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0) := by
  change Circle.exp (2 * Real.pi * (t : ℝ)) = Circle.exp (2 * Real.pi * (u : ℝ)) at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hd : (t : ℝ) - u = m := by
    apply mul_left_cancel₀ hp
    linarith
  have hl : (-1 : ℝ) ≤ m := by linarith [t.2.1, u.2.2]
  have hu : (m : ℝ) ≤ 1 := by linarith [t.2.2, u.2.1]
  have hl' : -1 ≤ m := by exact_mod_cast hl
  have hu' : m ≤ 1 := by exact_mod_cast hu
  interval_cases m
  · right; left
    have hd' : (t : ℝ) - u = -1 := by exact_mod_cast hd
    exact ⟨Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1, u.2.2]),
      Subtype.ext (show (u : ℝ) = 1 by linarith [t.2.1, u.2.2])⟩
  · left
    exact Subtype.ext (by push_cast at hd; linarith)
  · right; right
    have hd' : (t : ℝ) - u = 1 := by exact_mod_cast hd
    exact ⟨Subtype.ext (show (t : ℝ) = 1 by linarith [t.2.2, u.2.1]),
      Subtype.ext (show (u : ℝ) = 0 by linarith [t.2.2, u.2.1])⟩

private lemma quotientMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] (f : C(X, Y)) (h : Function.Surjective f) :
    Topology.IsQuotientMap f :=
  f.continuous.isClosedMap.isQuotientMap f.continuous h

private def cylinderMap : C(I × I, I × Circle) :=
  (ContinuousMap.id I).prodMap circleMap

private lemma charExt {A : Type*} [CStarAlgebra A] {a b : characterSpace ℂ A}
    (h : ∀ x : A, a x = b x) : a = b :=
  CharacterSpace.equivAlgHom.injective (AlgHom.ext h)

private lemma continuousChar {A Y : Type*} [CStarAlgebra A] [TopologicalSpace Y]
    {f : Y → characterSpace ℂ A} (h : ∀ b : A, Continuous fun y => f y b) :
    Continuous f :=
  continuous_induced_rng.mpr (WeakDual.continuous_of_continuous_eval h)

private lemma charEvalContinuous {A : Type*} [CStarAlgebra A] (b : A) :
    Continuous fun a : characterSpace ℂ A => a b :=
  (WeakDual.eval_continuous b).comp continuous_subtype_val

private def evalHom {A Y : Type*} [CStarAlgebra A] [TopologicalSpace Y]
    (φ : A →⋆ₐ[ℂ] C(Y, ℂ)) (y : Y) : A →ₐ[ℂ] ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ y).comp φ.toAlgHom

private def charMap {A Y : Type*} [CStarAlgebra A] [TopologicalSpace Y]
    (φ : A →⋆ₐ[ℂ] C(Y, ℂ)) : C(Y, characterSpace ℂ A) where
  toFun y := CharacterSpace.equivAlgHom.symm (evalHom φ y)
  continuous_toFun := continuousChar fun b => (φ b).continuous

private lemma charMap_apply {A Y : Type*} [CStarAlgebra A] [TopologicalSpace Y]
    (φ : A →⋆ₐ[ℂ] C(Y, ℂ)) (y : Y) (b : A) :
    charMap φ y b = φ b y := rfl

private def homOfCharMap {A Y : Type*} [CStarAlgebra A] [TopologicalSpace Y]
    (f : C(Y, characterSpace ℂ A)) : A →⋆ₐ[ℂ] C(Y, ℂ) where
  toFun b := ⟨fun y => f y b, (charEvalContinuous b).comp f.continuous⟩
  map_one' := ContinuousMap.ext fun y => map_one (f y)
  map_mul' a b := ContinuousMap.ext fun y => map_mul (f y) a b
  map_zero' := ContinuousMap.ext fun y => map_zero (f y)
  map_add' a b := ContinuousMap.ext fun y => map_add (f y) a b
  commutes' c := ContinuousMap.ext fun y => (CharacterSpace.equivAlgHom (f y)).commutes c
  map_star' b := ContinuousMap.ext fun y => map_star (f y) b

private def basedPath {A : Type*} [CStarAlgebra A] {a : characterSpace ℂ A}
    (φ : BasedHom a (1 : Circle)) : Path a a where
  toContinuousMap := (charMap φ.val).comp circleMap
  source' := charExt fun b => by
    change φ.val b (circleMap 0) = a b
    rw [circleMap_zero, φ.prop b]
  target' := charExt fun b => by
    change φ.val b (circleMap 1) = a b
    rw [circleMap_one, φ.prop b]

private lemma part2 (A : Type*) [CStarAlgebra A] (a : characterSpace ℂ A) :
    ∃ encode : BasedHom a (1 : Circle) → AlgebraFundamentalGroup a,
      Function.Surjective encode ∧
      ∀ φ ψ, encode φ = encode ψ ↔ BasedHomotopic φ ψ := by
  let q := quotientMap circleMap circleMap_surjective
  refine ⟨fun φ => ⟦basedPath φ⟧, ?_, ?_⟩
  · intro p
    induction p using Quotient.ind with
    | _ γ =>
      have hcompat (t u : I) (h : circleMap t = circleMap u) : γ t = γ u := by
        rcases circleMap_eq h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [γ.source, γ.target]
        · rw [γ.target, γ.source]
      let f := q.lift γ.toContinuousMap hcompat
      have hf (t : I) : f (circleMap t) = γ t :=
        DFunLike.congr_fun (q.lift_comp γ.toContinuousMap hcompat) t
      have hf1 : f 1 = a := by rw [← circleMap_zero, hf, γ.source]
      refine ⟨⟨homOfCharMap f, fun b => ?_⟩, ?_⟩
      · change f 1 b = a b
        rw [hf1]
      · apply congrArg Quotient.mk''
        apply DFunLike.ext
        intro t
        apply charExt
        intro b
        change f (circleMap t) b = γ t b
        rw [hf]
  · intro φ ψ
    constructor
    · intro heq
      obtain ⟨F⟩ := Quotient.exact heq
      have hs : Function.Surjective cylinderMap := by
        rintro ⟨s, z⟩
        obtain ⟨t, rfl⟩ := circleMap_surjective z
        exact ⟨(s, t), rfl⟩
      have hcompat (p p' : I × I) (h : cylinderMap p = cylinderMap p') :
          F.toContinuousMap p = F.toContinuousMap p' := by
        obtain ⟨s, t⟩ := p
        obtain ⟨s', u⟩ := p'
        change (s, circleMap t) = (s', circleMap u) at h
        obtain ⟨rfl, htu⟩ := Prod.mk.inj h
        rcases circleMap_eq htu with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (F.source s).trans (F.target s).symm
        · exact (F.target s).trans (F.source s).symm
      let qc := quotientMap cylinderMap hs
      let G := qc.lift F.toContinuousMap hcompat
      have hG (s t : I) : G (s, circleMap t) = F (s, t) :=
        DFunLike.congr_fun (qc.lift_comp F.toContinuousMap hcompat) (s, t)
      refine ⟨homOfCharMap G, ?_, ?_, ?_⟩
      · intro b z
        obtain ⟨t, rfl⟩ := circleMap_surjective z
        change G (0, circleMap t) b = φ.val b (circleMap t)
        rw [hG, F.apply_zero]
        rfl
      · intro b z
        obtain ⟨t, rfl⟩ := circleMap_surjective z
        change G (1, circleMap t) b = ψ.val b (circleMap t)
        rw [hG, F.apply_one]
        rfl
      · intro b s
        change G (s, 1) b = a b
        rw [← circleMap_zero, hG, F.source]
    · rintro ⟨H, h0, h1, ha⟩
      apply Quotient.sound
      refine ⟨{
        toContinuousMap := (charMap H).comp cylinderMap
        map_zero_left := fun t => charExt fun b => h0 b (circleMap t)
        map_one_left := fun t => charExt fun b => h1 b (circleMap t)
        prop' := ?_ }⟩
      intro s t ht
      have hb : t = 0 ∨ t = 1 := by simpa using ht
      apply charExt
      intro b
      change H b (s, circleMap t) = φ.val b (circleMap t)
      have ht' : circleMap t = 1 := by
        rcases hb with rfl | rfl
        · exact circleMap_zero
        · exact circleMap_one
      rw [ht', ha, φ.prop]

private lemma example_subsingleton : Subsingleton (FundamentalGroup ExampleSpace examplePoint) := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  suffices h : ∀ p : FundamentalGroup ExampleSpace examplePoint, p = 1 by
    exact ⟨fun p q => (h p).trans (h q).symm⟩
  intro p
  induction p using Quotient.ind with
  | _ γ =>
    have hc : IsClopen (γ ⁻¹' Set.range (Sum.inl : I → ExampleSpace)) :=
      ⟨isClosed_range_inl.preimage γ.continuous, isOpen_range_inl.preimage γ.continuous⟩
    have hu := hc.eq_univ ⟨0, 0, γ.source.symm⟩
    let proj : ExampleSpace → I := Sum.elim id fun _ => 0
    have hp : Continuous proj := continuous_id.sumElim continuous_const
    let δ : Path (0 : I) 0 :=
      ⟨⟨fun t => proj (γ t), hp.comp γ.continuous⟩,
        by change proj (γ 0) = 0; rw [γ.source]; rfl,
        by change proj (γ 1) = 0; rw [γ.target]; rfl⟩
    let j : C(I, ExampleSpace) := ⟨Sum.inl, continuous_inl⟩
    have hγ : δ.map j.continuous = γ := by
      apply DFunLike.ext
      intro t
      have ht : t ∈ γ ⁻¹' Set.range (Sum.inl : I → ExampleSpace) := by rw [hu]; trivial
      obtain ⟨s, hs⟩ := ht
      change Sum.inl (proj (γ t)) = γ t
      rw [← hs]
      rfl
    have hr : (Path.refl (0 : I)).map j.continuous = Path.refl examplePoint := by
      apply DFunLike.ext
      intro t
      rfl
    apply Quotient.sound
    rw [← hγ, ← hr]
    exact (SimplyConnectedSpace.paths_homotopic δ (Path.refl 0)).map j

private lemma noCircleSection (g : C(Circle, ℝ)) (hg : ∀ z, Circle.exp (g z) = z) :
    False := by
  let u := g.comp circleMap
  let v : C(I, ℝ) := ⟨fun t => 2 * Real.pi * (t : ℝ) + g 1, by fun_prop⟩
  have huv : Circle.exp ∘ u = Circle.exp ∘ v := by
    funext t
    change Circle.exp (g (circleMap t)) = Circle.exp (2 * Real.pi * (t : ℝ) + g 1)
    rw [hg, Circle.exp_add, hg, mul_one]
    rfl
  have h0 : u 0 = v 0 := by
    change g (circleMap 0) = 2 * Real.pi * ((0 : I) : ℝ) + g 1
    simp [circleMap_zero]
  have h := Circle.isCoveringMap_exp.eq_of_comp_eq u.continuous v.continuous huv (0 : I) h0
  have h1 := congr_fun h (1 : I)
  change g (circleMap 1) = 2 * Real.pi * ((1 : I) : ℝ) + g 1 at h1
  simp [circleMap_one] at h1

private lemma noCircleHomotopy (K : C(I × Circle, Circle))
    (h0 : ∀ z, K (0, z) = 1) (h1 : ∀ z, K (1, z) = z) : False := by
  let f : C(Circle, ℝ) := ContinuousMap.const Circle 0
  have hK (z : Circle) : K (0, z) = Circle.exp (f z) := by simpa [f] using h0 z
  let L := Circle.isCoveringMap_exp.liftHomotopy K f hK
  let g : C(Circle, ℝ) := ⟨fun z => L (1, z), by fun_prop⟩
  apply noCircleSection g
  intro z
  exact (congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts K f hK) (1, z)).trans (h1 z)

private lemma part3 :
    Subsingleton (AlgebraFundamentalGroup (CharacterSpace.homeoEval ExampleSpace ℂ examplePoint)) ∧
    ∃ φ ψ : BasedHom (CharacterSpace.homeoEval Circle ℂ 1) examplePoint,
      ¬ BasedHomotopic φ ψ := by
  constructor
  · let e := homeoFG (CharacterSpace.homeoEval ExampleSpace ℂ) examplePoint
    exact ⟨fun p q => e.symm.injective (example_subsingleton.elim _ _)⟩
  · let f₀ : C(ExampleSpace, Circle) := ContinuousMap.const ExampleSpace 1
    let f₁ : C(ExampleSpace, Circle) :=
      ⟨Sum.elim (fun _ => 1) id, continuous_const.sumElim continuous_id⟩
    let φ : BasedHom (CharacterSpace.homeoEval Circle ℂ 1) examplePoint :=
      ⟨ContinuousMap.compStarAlgHom' ℂ ℂ f₀, fun b => rfl⟩
    let ψ : BasedHom (CharacterSpace.homeoEval Circle ℂ 1) examplePoint :=
      ⟨ContinuousMap.compStarAlgHom' ℂ ℂ f₁, fun b => rfl⟩
    refine ⟨φ, ψ, ?_⟩
    rintro ⟨H, h0, h1, _⟩
    let e := CharacterSpace.homeoEval Circle ℂ
    let j : C(I × Circle, I × ExampleSpace) :=
      (ContinuousMap.id I).prodMap ⟨Sum.inr, continuous_inr⟩
    let K := (e.symm : C(characterSpace ℂ C(Circle, ℂ), Circle)).comp ((charMap H).comp j)
    apply noCircleHomotopy K
    · intro z
      apply e.injective
      change e (e.symm (charMap H (0, Sum.inr z))) = e 1
      rw [e.apply_symm_apply]
      exact charExt fun b => h0 b (Sum.inr z)
    · intro z
      apply e.injective
      change e (e.symm (charMap H (1, Sum.inr z))) = e z
      rw [e.apply_symm_apply]
      exact charExt fun b => h1 b (Sum.inr z)

private lemma commutator_le_ker {A : Type*} [CStarAlgebra A]
    (a : characterSpace ℂ A) :
    (closedCommutatorIdeal A).asIdeal ≤ RingHom.ker (CharacterSpace.equivAlgHom a).toRingHom := by
  let f := CharacterSpace.equivAlgHom a
  let J := TwoSidedIdeal.ker f.toRingHom
  have hJ : IsClosed (J : Set A) := by
    have hs : (J : Set A) = (fun x => a x) ⁻¹' {0} := by
      ext x
      exact TwoSidedIdeal.mem_ker f.toRingHom
    rw [hs]
    exact isClosed_singleton.preimage (show Continuous (fun x => a x) from a.val.continuous)
  have hc : ∀ x y : A, x * y - y * x ∈ J := by
    intro x y
    apply (TwoSidedIdeal.mem_ker f.toRingHom).mpr
    change f (x * y - y * x) = 0
    simp [mul_comm]
  have hle : closedCommutatorIdeal A ≤ J := sInf_le ⟨hJ, hc⟩
  intro x hx
  exact (TwoSidedIdeal.mem_ker f.toRingHom).mp (hle (TwoSidedIdeal.mem_asIdeal.mp hx))

private def quotientChar {A : Type*} [CStarAlgebra A] (a : characterSpace ℂ A) :
    AbelianizationCharacter A :=
  ⟨Ideal.Quotient.liftₐ (closedCommutatorIdeal A).asIdeal
    (CharacterSpace.equivAlgHom a) (commutator_le_ker a)⟩

private lemma quotientChar_apply {A : Type*} [CStarAlgebra A]
    (a : characterSpace ℂ A) (x : A) :
    (quotientChar a).toAlgHom (abelianizationMap A x) = a x := by
  exact DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (closedCommutatorIdeal A).asIdeal
    (CharacterSpace.equivAlgHom a) (commutator_le_ker a)) x

private def pullQuotientChar {A : Type*} [CStarAlgebra A]
    (χ : AbelianizationCharacter A) : characterSpace ℂ A :=
  CharacterSpace.equivAlgHom.symm (χ.toAlgHom.comp (abelianizationMap A))

private lemma pullQuotientChar_apply {A : Type*} [CStarAlgebra A]
    (χ : AbelianizationCharacter A) (x : A) :
    pullQuotientChar χ x = χ.toAlgHom (abelianizationMap A x) := rfl

private def quotientCharHomeo (A : Type*) [CStarAlgebra A] :
    AbelianizationCharacter A ≃ₜ characterSpace ℂ A where
  toFun := pullQuotientChar
  invFun := quotientChar
  left_inv χ := by
    suffices h : (quotientChar (pullQuotientChar χ)).toAlgHom = χ.toAlgHom by
      exact congrArg AbelianizationCharacter.mk h
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change (quotientChar (pullQuotientChar χ)).toAlgHom (abelianizationMap A x) =
      χ.toAlgHom (abelianizationMap A x)
    rw [quotientChar_apply, pullQuotientChar_apply]
  right_inv a := charExt fun x => (pullQuotientChar_apply _ _).trans (quotientChar_apply a x)
  continuous_toFun := continuousChar fun x => by
    change Continuous fun χ : AbelianizationCharacter A => χ.toAlgHom (abelianizationMap A x)
    exact (continuous_apply (abelianizationMap A x)).comp continuous_induced_dom
  continuous_invFun := by
    refine continuous_induced_rng.mpr (continuous_pi fun y => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Continuous fun a : characterSpace ℂ A => (quotientChar a).toAlgHom (abelianizationMap A x)
    simp only [quotientChar_apply]
    exact charEvalContinuous x

private lemma part4 (A : Type*) [CStarAlgebra A] :
    IsClosed (closedCommutatorIdeal A : Set A) ∧
    (∀ x y : Abelianization A, x * y = y * x) ∧
    (∃ e : AbelianizationCharacter A ≃ₜ characterSpace ℂ A,
      (∀ χ x, e χ x = χ.toAlgHom (abelianizationMap A x)) ∧
      ∀ a : characterSpace ℂ A, ∃ a₀ : AbelianizationCharacter A,
        e a₀ = a ∧ Nonempty (FundamentalGroup (AbelianizationCharacter A) a₀ ≃*
          AlgebraFundamentalGroup a)) ∧
    (Subsingleton (Abelianization A) → IsEmpty (characterSpace ℂ A)) := by
  let S : Set (TwoSidedIdeal A) :=
    {J | IsClosed (J : Set A) ∧ ∀ x y : A, x * y - y * x ∈ J}
  let e := quotientCharHomeo A
  refine ⟨?_, ?_, ⟨e, pullQuotientChar_apply, ?_⟩, ?_⟩
  · have hs : (closedCommutatorIdeal A : Set A) = ⋂ J ∈ S, (J : Set A) := by
      ext x
      simp only [Set.mem_iInter]
      exact TwoSidedIdeal.mem_sInf A
    rw [hs]
    exact isClosed_biInter fun J hJ => hJ.1
  · intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    change abelianizationMap A x * abelianizationMap A y =
      abelianizationMap A y * abelianizationMap A x
    rw [← map_mul, ← map_mul]
    apply Ideal.Quotient.eq.mpr
    apply TwoSidedIdeal.mem_asIdeal.mpr
    exact (TwoSidedIdeal.mem_sInf A).mpr fun J hJ => hJ.2 x y
  · intro a
    exact ⟨e.symm a, e.apply_symm_apply a, ⟨homeoFGAt e (e.apply_symm_apply a)⟩⟩
  · intro h
    refine ⟨fun a => one_ne_zero (show (1 : ℂ) = 0 from ?_)⟩
    let f := (e.symm a).toAlgHom
    rw [← map_one f, ← map_zero f, h.elim (1 : Abelianization A) 0]

private lemma part5 (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] (q : A →⋆ₐ[ℂ] B)
    (hq : Function.Surjective q)
    (hk : RingHom.ker q.toAlgHom.toRingHom = (closedCommutatorIdeal A).asIdeal) :
    ∃ e : characterSpace ℂ B ≃ₜ characterSpace ℂ A,
      (∀ χ x, e χ x = χ (q x)) ∧
      ∀ b : characterSpace ℂ B,
        ∃ E : AlgebraFundamentalGroup b ≃* AlgebraFundamentalGroup (e b),
          ∀ p : AlgebraFundamentalGroup b,
            E p = FundamentalGroup.map (e : C(characterSpace ℂ B, characterSpace ℂ A)) b p := by
  let f (χ : characterSpace ℂ B) :=
    CharacterSpace.equivAlgHom.symm ((CharacterSpace.equivAlgHom χ).comp q.toAlgHom)
  have hf (χ : characterSpace ℂ B) (x : A) : f χ x = χ (q x) := rfl
  have hinj : Function.Injective f := by
    intro χ ψ h
    apply charExt
    intro y
    obtain ⟨x, rfl⟩ := hq y
    rw [← hf χ x, ← hf ψ x, h]
  have hsurj : Function.Surjective f := by
    intro a
    let J := RingHom.ker q.toAlgHom.toRingHom
    let g := CharacterSpace.equivAlgHom a
    have hj : J ≤ RingHom.ker g.toRingHom := by
      change RingHom.ker q.toAlgHom.toRingHom ≤ _
      rw [hk]
      exact commutator_le_ker a
    let l := Ideal.Quotient.liftₐ J g hj
    let ek := Ideal.quotientKerAlgEquivOfSurjective (f := q.toAlgHom) hq
    refine ⟨CharacterSpace.equivAlgHom.symm (l.comp ek.symm.toAlgHom), charExt fun x => ?_⟩
    change l (ek.symm (q x)) = a x
    have he : ek (Ideal.Quotient.mk J x) = q x :=
      Ideal.quotientKerAlgEquivOfSurjective_mk hq x
    have hs : ek.symm (q x) = Ideal.Quotient.mk J x :=
      ek.symm_apply_eq.mpr he.symm
    exact (congrArg (fun y : A ⧸ J => l y) hs).trans
      (DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J g hj) x)
  have hc : Continuous f := continuousChar fun x => by
    simp only [hf]
    exact charEvalContinuous (q x)
  let e := hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)
  exact ⟨e, hf, fun b => ⟨homeoFG e b, fun _ => rfl⟩⟩

end

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_474425.main :=
  ⟨fun X _ _ _ x => ⟨OMA.Helper.homeoFG (WeakDual.CharacterSpace.homeoEval X ℂ) x⟩,
   OMA.Helper.part2, OMA.Helper.part3, OMA.Helper.part4, OMA.Helper.part5⟩
