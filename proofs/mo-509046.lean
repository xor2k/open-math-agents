import OMAStatements.S_mo_509046

open CategoryTheory Topology Topology.Homotopy Set
open scoped unitInterval
open OMA.S_mo_509046

universe u v

namespace Counterexample

private abbrev S := AddSubgroup.zmultiples (1 : ℝ)
private abbrev G := ULift.{u} (Multiplicative S)
private abbrev E := ULift.{u} ℝ
private abbrev B := ULift.{u} (AddCircle (1 : ℝ))

scoped instance : MulAction (G.{u}) (E.{u}) where
  smul g x := ⟨(g.down.toAdd : ℝ) + x.down⟩
  one_smul _ := ULift.ext _ _ (zero_add _)
  mul_smul _ _ _ := ULift.ext _ _ (add_assoc _ _ _)

scoped instance : ContinuousSMul (G.{u}) (E.{u}) where
  continuous_smul := continuous_uliftUp.comp
    (((continuous_of_discreteTopology : Continuous (fun g : G.{u} => (g.down.toAdd : ℝ))).comp
      continuous_fst).add (continuous_uliftDown.comp continuous_snd))

private def value (g : G.{u}) : ℝ := g.down.toAdd

private theorem value_inducing : IsInducing (value : G.{u} → ℝ) := by
  have ha : IsInducing (Multiplicative.toAdd : Multiplicative S → S) :=
    (IsInducing.id (X := S))
  exact IsInducing.subtypeVal.comp (ha.comp Homeomorph.ulift.isInducing)

private theorem value_injective : Function.Injective (value : G.{u} → ℝ) :=
  fun _ _ h => ULift.ext _ _ (Subtype.ext h)

private def zeroE : E.{u} := ⟨0⟩

private def pG : C(E.{u}, B.{u}) :=
  ⟨fun x => ⟨(x.down : AddCircle (1 : ℝ))⟩,
    continuous_uliftUp.comp
      ((AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.continuous.comp continuous_uliftDown)⟩

private theorem p_eq {x y : E.{u}} : pG x = pG y ↔ x.down - y.down ∈ S := by
  change (ULift.up (x.down : AddCircle (1 : ℝ)) : B.{u}) = ULift.up (y.down : AddCircle (1 : ℝ)) ↔ _
  rw [ULift.up.injEq]
  exact QuotientAddGroup.eq_iff_sub_mem

private theorem p_smul (g : G.{u}) (x : E.{u}) : pG (g • x) = pG x := by
  apply p_eq.mpr
  change value g + x.down - x.down ∈ S
  rw [add_sub_cancel_right]
  exact g.down.toAdd.property

private noncomputable def coordinate (x y : E.{u}) : G.{u} :=
  if h : pG x = pG y then ⟨Multiplicative.ofAdd ⟨x.down - y.down, p_eq.mp h⟩⟩ else 1

private theorem value_coordinate {x y : E.{u}} (h : pG x = pG y) :
    value (coordinate x y) = x.down - y.down := by
  simp [coordinate, h, value]

private noncomputable def chart (V : Set (B.{u})) (ho : IsOpen V) (s : B.{u} → E.{u})
    (hs : ContinuousOn s V) (hps : ∀ b ∈ V, pG (s b) = b) :
    Bundle.Trivialization (G.{u}) (pG : E.{u} → B.{u}) where
  toFun x := (pG x, coordinate x (s (pG x)))
  invFun bg := bg.2 • s bg.1
  source := pG ⁻¹' V
  target := V ×ˢ univ
  map_source' _ hx := ⟨hx, trivial⟩
  map_target' bg hb := by
    change pG (bg.2 • s bg.1) ∈ V
    rw [p_smul, hps _ hb.1]
    exact hb.1
  left_inv' x hx := by
    have h := value_coordinate ((hps _ hx).symm : pG x = pG (s (pG x)))
    apply ULift.ext
    change value (coordinate x (s (pG x))) + (s (pG x)).down = x.down
    rw [h, sub_add_cancel]
  right_inv' bg hb := by
    have h : pG (bg.2 • s bg.1) = bg.1 := (p_smul _ _).trans (hps _ hb.1)
    change (pG (bg.2 • s bg.1), coordinate (bg.2 • s bg.1) (s (pG (bg.2 • s bg.1)))) = bg
    rw [h]
    refine Prod.ext ?_ ?_
    · rfl
    · apply value_injective
      rw [value_coordinate (h.trans (hps _ hb.1).symm)]
      change value bg.2 + (s bg.1).down - (s bg.1).down = value bg.2
      exact add_sub_cancel_right _ _
  open_source := ho.preimage pG.continuous
  open_target := ho.prod isOpen_univ
  continuousOn_toFun := by
    refine pG.continuous.continuousOn.prodMk ?_
    apply value_inducing.continuousOn_iff.mpr
    change ContinuousOn (fun x => value (coordinate x (s (pG x)))) (pG ⁻¹' V)
    apply (continuous_uliftDown.continuousOn.sub
      (continuous_uliftDown.comp_continuousOn (hs.comp pG.continuous.continuousOn fun _ hx => hx))).congr
    intro x hx
    exact value_coordinate (hps _ hx).symm
  continuousOn_invFun :=
    continuous_snd.continuousOn.smul (hs.comp continuous_fst.continuousOn fun _ hx => hx.1)
  baseSet := V
  open_baseSet := ho
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

private theorem chart_equivariant (V : Set (B.{u})) (ho : IsOpen V) (s : B.{u} → E.{u})
    (hs : ContinuousOn s V) (hps : ∀ b ∈ V, pG (s b) = b) :
    IsEquivariantTrivialization (chart V ho s hs hps) := by
  intro g x hx
  change pG x ∈ V at hx
  change coordinate (g • x) (s (pG (g • x))) = g * coordinate x (s (pG x))
  rw [p_smul]
  apply value_injective
  rw [value_coordinate ((p_smul g x).trans (hps _ hx).symm)]
  change value g + x.down - (s (pG x)).down =
    value g + value (coordinate x (s (pG x)))
  rw [value_coordinate (hps _ hx).symm]
  ring

private theorem local_chart (b : B.{u}) :
    ∃ e : Bundle.Trivialization (G.{u}) (pG : E.{u} → B.{u}),
      b ∈ e.baseSet ∧ IsEquivariantTrivialization e := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (x : AddCircle (1 : ℝ)) = b.down := Quotient.exists_rep b.down
  obtain ⟨e, he, hp⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph x
  let V : Set (B.{u}) := ULift.down ⁻¹' e.target
  let s : B.{u} → E.{u} := fun a => ⟨e.symm a.down⟩
  have ho : IsOpen V := e.open_target.preimage continuous_uliftDown
  have hs : ContinuousOn s V :=
    continuous_uliftUp.comp_continuousOn (e.continuousOn_symm.comp
      continuous_uliftDown.continuousOn fun _ h => h)
  have hps : ∀ a ∈ V, pG (s a) = a := by
    intro a ha
    apply ULift.ext
    change ((e.symm a.down : ℝ) : AddCircle (1 : ℝ)) = a.down
    exact (congrFun hp _).trans (e.right_inv ha)
  refine ⟨chart V ho s hs hps, ?_, chart_equivariant V ho s hs hps⟩
  change b.down ∈ e.target
  rw [← hx, congrFun hp x]
  exact e.map_source he

private theorem universal : IsUniversalPrincipalBundle (G.{u}) (pG : C(E.{u}, B.{u})) := by
  classical
  refine ⟨inferInstance, ⟨p_smul, local_chart⟩, B.{u}, (fun b => (local_chart b).choose), ?_⟩
  let e : B.{u} → Bundle.Trivialization (G.{u}) (pG : E.{u} → B.{u}) :=
    fun b => (local_chart b).choose
  have hcover : (univ : Set (B.{u})) ⊆ ⋃ b, (e b).baseSet :=
    fun b _ => mem_iUnion.mpr ⟨b, (local_chart b).choose_spec.1⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun b => (e b).baseSet) (fun b => (e b).open_baseSet) hcover
  exact ⟨ρ, fun b => (local_chart b).choose_spec.2, hρ⟩

private abbrev O := OrbitSpace (G.{u}) (G.{u})

local instance : Subsingleton (O.{u}) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      apply Quotient.sound
      exact ⟨x * y⁻¹, by change x * y⁻¹ * y = x; group⟩

private def o : O.{u} := orbitProjection G G 1

private def orbitChart : Bundle.Trivialization (G.{u}) (orbitProjection G G : G.{u} → O.{u}) where
  toOpenPartialHomeomorph := (show G.{u} ≃ₜ O.{u} × G.{u} from
    { toFun := fun g => (orbitProjection G G g, g)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      continuous_toFun := (orbitProjection G G).continuous.prodMk continuous_id
      continuous_invFun := continuous_snd }).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by simp
  proj_toFun _ _ := rfl

private theorem principal : IsPrincipalBundle (G.{u}) (orbitProjection G G) :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ => ⟨orbitChart, trivial, fun _ _ _ => rfl⟩⟩

private def c : C(O.{u}, B.{u}) := ContinuousMap.const _ (pG zeroE)

private noncomputable def fiber : G.{u} ≃ₜ {y : E.{u} // pG y = pG zeroE} where
  toFun g := ⟨g • zeroE, p_smul _ _⟩
  invFun y := coordinate y.val zeroE
  left_inv g := by
    apply value_injective
    rw [value_coordinate (p_smul g zeroE)]
    change value g + 0 - 0 = value g
    simp
  right_inv y := by
    apply Subtype.ext
    apply ULift.ext
    change value (coordinate y.val zeroE) + 0 = y.val.down
    rw [value_coordinate y.property]
    simp [zeroE]
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := by
    apply value_inducing.continuous_iff.mpr
    change Continuous (fun y : {y : E.{u} // pG y = pG zeroE} => value (coordinate y.val zeroE))
    have he (y : {y : E.{u} // pG y = pG zeroE}) :
        value (coordinate y.val zeroE) = y.val.down := by
      rw [value_coordinate y.property]
      exact sub_zero _
    simp only [he]
    exact continuous_uliftDown.comp continuous_subtype_val

private theorem classifying : IsClassifyingMap (G.{u}) pG c := by
  refine ⟨{
    toFun := fun g => ⟨(orbitProjection G G g, (fiber g).val), (fiber g).property.symm⟩
    invFun := fun z => fiber.symm ⟨z.val.2, z.property.symm⟩
    left_inv := fun g => fiber.symm_apply_apply g
    right_inv := fun z => ?_
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := fiber.symm.continuous.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    }, fun _ => rfl, fun g x => ?_⟩
  · apply Subtype.ext
    exact Prod.ext (Subsingleton.elim _ _)
      (congrArg Subtype.val (fiber.apply_symm_apply ⟨z.val.2, z.property.symm⟩))
  · exact mul_smul g x zeroE

private theorem lifting : IsHurewiczFibration (pG : C(E.{u}, B.{u})) := by
  intro T _ f H h
  let Hd : C(I × T, AddCircle (1 : ℝ)) :=
    ⟨fun z => (H z).down, continuous_uliftDown.comp H.continuous⟩
  let fd : C(T, ℝ) := ⟨fun z => (f z).down, continuous_uliftDown.comp f.continuous⟩
  have hd : ∀ a, Hd (0, a) = (fd a : AddCircle (1 : ℝ)) :=
    fun a => congrArg ULift.down (h a)
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let F := cov.liftHomotopy Hd fd hd
  refine ⟨⟨fun z => ⟨F z⟩, continuous_uliftUp.comp F.continuous⟩, ?_, ?_⟩
  · intro a
    apply ULift.ext
    exact cov.liftHomotopy_zero Hd fd hd a
  · intro z
    apply ULift.ext
    exact congrFun (cov.liftHomotopy_lifts Hd fd hd) z

private theorem components_discrete : Function.Bijective (ZerothHomotopy.mk (X := G.{u})) := by
  refine ⟨?_, ZerothHomotopy.mk_surjective⟩
  intro x y heq
  obtain ⟨a⟩ : Joined x y := Quotient.exact heq
  have h := (isPreconnected_range a.continuous).subsingleton
  exact h ⟨0, a.source⟩ ⟨1, a.target⟩

private def w : C(E.{u}, O.{u}) := ContinuousMap.const _ o

private theorem pi_real_subsingleton (n : ℕ) (x : E.{u}) :
    Subsingleton (HomotopyGroup.Pi n E x) := by
  change Subsingleton (HomotopyGroup (Fin n) E x)
  constructor
  intro a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      apply Quotient.sound
      refine ⟨{
        toFun := fun z => ⟨(1 - (z.1 : ℝ)) * (a.1 z.2).down + (z.1 : ℝ) * (b.1 z.2).down⟩
        continuous_toFun := continuous_uliftUp.comp (by fun_prop)
        map_zero_left := ?_
        map_one_left := ?_
        prop' := ?_ }⟩
      · intro t
        apply ULift.ext
        simp
      · intro t
        apply ULift.ext
        simp
      · intro t z hz
        change (⟨(1 - (t : ℝ)) * (a.1 z).down + (t : ℝ) * (b.1 z).down⟩ : E.{u}) = a.1 z
        rw [a.2 z hz, b.2 z hz]
        apply ULift.ext
        change (1 - (t : ℝ)) * x.down + (t : ℝ) * x.down = x.down
        ring

private theorem weak : IsWeakHomotopyEquivalence (w : C(E.{u}, O.{u})) := by
  have bij {A B : Type u} [Subsingleton A] [Nonempty A] [Subsingleton B] (f : A → B) :
      Function.Bijective f :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun b =>
      let ⟨a⟩ := ‹Nonempty A›
      ⟨a, Subsingleton.elim _ _⟩⟩
  constructor
  · have : Subsingleton (ZerothHomotopy (O.{u})) := by
      change Subsingleton (Quotient _)
      exact ⟨fun a b => by
        obtain ⟨a, rfl⟩ := Quotient.exists_rep a
        obtain ⟨b, rfl⟩ := Quotient.exists_rep b
        exact congrArg Quotient.mk'' (Subsingleton.elim a b)⟩
    exact bij _
  · intro x n
    have := pi_real_subsingleton (n + 1) x
    have : Subsingleton (HomotopyGroup.Pi (n + 1) O (w x)) := by
      change Subsingleton (HomotopyGroup (Fin (n + 1)) O (w x))
      have : Subsingleton (GenLoop (Fin (n + 1)) O (w x)) :=
        ⟨fun a b => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩
      change Subsingleton (Quotient _)
      exact ⟨fun a b => by
        obtain ⟨a, rfl⟩ := Quotient.exists_rep a
        obtain ⟨b, rfl⟩ := Quotient.exists_rep b
        exact congrArg Quotient.mk'' (Subsingleton.elim a b)⟩
    exact bij _

private theorem left_square :
    (w.comp (fiberInclusion fiber)).Homotopic (orbitProjection G G) := by
  have h : w.comp (fiberInclusion fiber) = orbitProjection G G :=
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  rw [h]

private theorem right_square : (c.comp w).Homotopic (pG : C(E.{u}, B.{u})) := by
  refine ⟨{
    toFun := fun z => pG ⟨(z.1 : ℝ) * z.2.down⟩
    continuous_toFun := pG.continuous.comp (continuous_uliftUp.comp (by fun_prop))
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    change pG ⟨((0 : I) : ℝ) * x.down⟩ = pG zeroE
    simp [zeroE]
  · intro x
    change pG ⟨((1 : I) : ℝ) * x.down⟩ = pG x
    simp

private def g : G.{u} :=
  ⟨Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩⟩⟩

private theorem value_g : value (g : G.{u}) = 1 := rfl

private theorem value_ginv : value ((g : G.{u})⁻¹) = -1 := rfl

private def liftedLoop : Path (zeroE : E.{u}) ((g : G.{u})⁻¹ • zeroE) where
  toFun t := ⟨-(t : ℝ)⟩
  continuous_toFun := continuous_uliftUp.comp continuous_subtype_val.neg
  source' := by apply ULift.ext; norm_num [zeroE]
  target' := by
    apply ULift.ext
    change -((1 : I) : ℝ) = value ((g : G.{u})⁻¹) + 0
    simp [value_ginv]

private def loop : Path (pG (zeroE : E.{u})) (pG zeroE) :=
  (liftedLoop.map pG.continuous).cast rfl (p_smul _ _).symm

private def L : C(I × G.{u}, E.{u}) :=
  ⟨fun z => z.2 • liftedLoop z.1, (continuous_snd.smul (liftedLoop.continuous.comp continuous_fst))⟩

private theorem L_zero (x : G.{u}) : L (0, x) = fiberInclusion fiber x := by
  change x • liftedLoop 0 = x • zeroE
  rw [liftedLoop.source]

private theorem L_project (t : I) (x : G.{u}) : pG (L (t, x)) = loop t :=
  p_smul x (liftedLoop t)

private theorem L_one (x : G.{u}) :
    L (1, x) = fiberInclusion fiber (actionMap g⁻¹ x) := by
  change x • liftedLoop 1 = ((g⁻¹ : G.{u}) * x) • zeroE
  rw [liftedLoop.target, smul_smul, mul_comm x]

open CategoryTheory.Limits HomologicalComplex

private theorem component_eq_of_homology_eq {C : Type*} [Category C] [HasCoproducts C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (hR : 𝟙 R ≠ 0)
    {A D : SSet.{u}} {f k : A ⟶ D} (h : SSet.homologyMap f R 0 = SSet.homologyMap k R 0)
    (x : A.obj (Opposite.op (SimplexCategory.mk 0))) :
    SSet.π₀.mk (f.app _ x) = SSet.π₀.mk (k.app _ x) := by
  classical
  let a := (A.chainComplex R).liftCycles (A.ιChainComplex x) 0 (by simp) (by simp)
  have he (f : A ⟶ D) :
      a ≫ (A.chainComplex R).homologyπ 0 ≫ SSet.homologyMap f R 0 ≫ (D.homology₀Iso R).hom =
      Sigma.ι (fun _ : D.π₀ => R) (SSet.π₀.mk (f.app _ x)) := by
    change a ≫ (A.chainComplex R).homologyπ 0 ≫
      homologyMap (SSet.chainComplexMap f R) 0 ≫ (D.homology₀Iso R).hom = _
    rw [homologyπ_naturality_assoc, ← Category.assoc a]
    dsimp only [a]
    rw [liftCycles_comp_cyclesMap]
    simp only [SSet.ι_chainComplexMap_f]
    exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom D R _
  have hh := (he f).symm.trans (h ▸ he k)
  by_contra hn
  let proj : (∐ fun _ : D.π₀ => R) ⟶ R :=
    Limits.Sigma.desc (fun j => if j = SSet.π₀.mk (f.app _ x) then 𝟙 R else 0)
  have hh' := congrArg (fun m => m ≫ proj) hh
  exact hR (by simpa [proj, Ne.symm hn] using hh')

private theorem shifts_differ :
    (singularCohomology (ULift.{v} ℤ) 0).map
        (TopCat.ofHom (actionMap (g : G.{u}) : C(G.{u}, G.{u}))) ≠
    (singularCohomology (ULift.{v} ℤ) 0).map
        (TopCat.ofHom (actionMap (g : G.{u})⁻¹ : C(G.{u}, G.{u}))) := by
  intro h
  let R : (ModuleCat.{max u v} (ULift.{v} ℤ))ᵒᵖ :=
    Opposite.op (ModuleCat.of (ULift.{v} ℤ) (ULift.{u} (ULift.{v} ℤ)))
  have hR : 𝟙 R ≠ 0 := by
    intro hz
    have hz' := congrArg (fun m : R ⟶ R => m.unop) hz
    have he := congrArg (fun m : R.unop ⟶ R.unop =>
      m.hom (1 : ULift.{u} (ULift.{v} ℤ))) hz'
    exact one_ne_zero he
  let X := TopCat.of (G.{u})
  let a : X ⟶ X := TopCat.ofHom (actionMap (g : G.{u}) : C(G.{u}, G.{u}))
  let b : X ⟶ X := TopCat.ofHom (actionMap (g : G.{u})⁻¹ : C(G.{u}, G.{u}))
  have he : SSet.homologyMap (TopCat.toSSet.map a) R 0 =
      SSet.homologyMap (TopCat.toSSet.map b) R 0 := h
  let x := TopCat.toSSetObj₀Equiv.symm (1 : X)
  have hh := component_eq_of_homology_eq R hR he x
  have hc := congrArg (TopCat.zerothHomotopyEquiv (X := X)).symm hh
  have hd := components_discrete.1 hc
  change (g : G.{u}) * 1 = g⁻¹ * 1 at hd
  have hf := congrArg value hd
  rw [mul_one, mul_one, value_g, value_ginv] at hf
  norm_num at hf

end Counterexample

open Counterexample in
open scoped Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509046.main) := by
  intro h
  exact shifts_differ (h G G E B E components_discrete principal pG universal c
    classifying zeroE pG lifting fiber w weak left_square right_square (ULift ℤ) 0 g
    loop liftedLoop (fun _ => rfl) L L_zero L_project (actionMap g⁻¹) L_one)
