import OMAStatements.S_mo_477263

/-!
The additive real group acts on the plane by shears. The horizontal axis is invariant,
and projection onto the second coordinate is its quotient with trivial action. A vector with
second coordinate one and its image under the unit shear differ by a nonzero horizontal vector,
so an invariant complement cannot contain such a vector.
-/

open scoped Manifold ContDiff

noncomputable section

open Bundle OMA.S_mo_477263

private abbrev B := (Fin 0 → ℝ)
private abbrev G := Multiplicative ℝ
private abbrev V := (ℝ × ℝ)
private abbrev E := Bundle.Trivial B V
private abbrev Q := Bundle.Trivial B ℝ
private abbrev TE := Bundle.TotalSpace V E
private abbrev TQ := Bundle.TotalSpace ℝ Q
private abbrev IB := 𝓘(ℝ, B)
private abbrev IR := 𝓘(ℝ, ℝ)
private abbrev IE := (IB.prod 𝓘(ℝ, V))
private abbrev IQ := (IB.prod IR)

local instance : TopologicalSpace TE := Bundle.Trivial.topologicalSpace B V
local instance : FiberBundle V E := Bundle.Trivial.fiberBundle B V

local instance : ChartedSpace ℝ G := inferInstanceAs (ChartedSpace ℝ ℝ)
local instance : ConnectedSpace G := inferInstanceAs (ConnectedSpace ℝ)

local instance : LieGroup IR ∞ G where
  toIsManifold := inferInstanceAs (IsManifold IR ∞ ℝ)
  contMDiff_mul := by
    change ContMDiff (IR.prod IR) IR ∞ (fun p : ℝ × ℝ => p.1 + p.2)
    exact contMDiff_fst.add contMDiff_snd
  contMDiff_inv := by
    change ContMDiff IR IR ∞ (fun t : ℝ => -t)
    exact contMDiff_id.neg

private abbrev trivialAction (X : Type) : MulAction G X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance baseAction : MulAction G B := trivialAction B
local instance : SMul G B := baseAction.toSMul

local instance : ContMDiffSMul IR IB ∞ G B where
  contMDiff_smul := by
    change ContMDiff (IR.prod IB) IB ∞ (Prod.snd : G × B → B)
    exact contMDiff_snd

private theorem contMDiff_trivial_snd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ (TotalSpace.trivialSnd B F) := by
  intro p
  exact (contMDiffAt_totalSpace.mp (contMDiffAt_id (x := p))).2

private theorem contMDiff_trivial_mk {X H L F : Type} [TopologicalSpace H] [TopologicalSpace X]
    [ChartedSpace H X] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : ModelWithCorners ℝ L H}
    {f : X → B} {v : X → F} (hf : ContMDiff I IB ∞ f)
    (hv : ContMDiff I 𝓘(ℝ, F) ∞ v) :
    ContMDiff I (IB.prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨f x, v x⟩ : TotalSpace F (Bundle.Trivial B F))) := by
  intro x
  exact contMDiffAt_totalSpace.mpr ⟨hf x, hv x⟩

private def shear (t : ℝ) (v : V) : V := (v.1 + t * v.2, v.2)

private def shearLinear (t : ℝ) : V →ₗ[ℝ] V where
  toFun := shear t
  map_add' u v := by
    apply Prod.ext
    · simp [shear, mul_add]; ring
    · rfl
  map_smul' c v := by
    apply Prod.ext
    · simp [shear]; ring
    · rfl

private abbrev shearAction : MulAction G TE where
  smul t p := ⟨p.proj, shear t.toAdd p.snd⟩
  one_smul := by
    rintro ⟨x, ⟨a, b⟩⟩
    change TotalSpace.mk' (E := E) V x (shear 0 (a, b)) = ⟨x, (a, b)⟩
    apply congrArg (TotalSpace.mk' (E := E) V x)
    simp [shear]
  mul_smul := by
    rintro t u ⟨x, ⟨a, b⟩⟩
    change TotalSpace.mk' (E := E) V x (shear (t.toAdd + u.toAdd) (a, b)) =
      ⟨x, shear t.toAdd (shear u.toAdd (a, b))⟩
    apply congrArg (TotalSpace.mk' (E := E) V x)
    apply Prod.ext
    · simp [shear, add_mul]; ring
    · rfl

private theorem contMDiff_second : ContMDiff 𝓘(ℝ, V) IR ∞ (Prod.snd : V → ℝ) :=
  contDiff_snd.contMDiff

private def shears : SmoothGVectorBundle (EM := B) (EG := ℝ) (G := G) V E where
  toMulAction := shearAction
  proj_smul _ _ := rfl
  fiberLinear t _ := ⟨shearLinear t.toAdd, fun _ => rfl⟩
  contMDiff_smul := by
    change ContMDiff (IR.prod IE) IE ∞ (fun p : G × TE =>
      (⟨p.2.proj, shear p.1.toAdd p.2.snd⟩ : TE))
    apply contMDiff_trivial_mk (I := IR.prod IE) ((Bundle.contMDiff_proj E).comp contMDiff_snd)
    have ht : ContMDiff (IR.prod IE) IR ∞ (fun p : G × TE => p.1.toAdd) := contMDiff_fst
    have hv : ContMDiff (IR.prod IE) 𝓘(ℝ, V) ∞ (fun p : G × TE => p.2.snd) :=
      contMDiff_trivial_snd.comp contMDiff_snd
    have hfst : ContMDiff 𝓘(ℝ, V) IR ∞ (Prod.fst : V → ℝ) := contDiff_fst.contMDiff
    have ha := hfst.comp hv
    have hb := contMDiff_second.comp hv
    exact (ha.add (ht.mul hb)).prodMk_space hb

private def quotientAction : SmoothGVectorBundle (EM := B) (EG := ℝ) (G := G) ℝ Q where
  toMulAction := trivialAction TQ
  proj_smul _ _ := rfl
  fiberLinear _ _ := ⟨LinearMap.id, fun _ => rfl⟩
  contMDiff_smul := contMDiff_snd

private def horizontal : Submodule ℝ V := (LinearMap.snd ℝ ℝ ℝ).ker

private theorem horizontal_smooth : IsSmoothGSubbundle shears (fun _ => horizontal) := by
  refine ⟨⟨horizontal, ?_⟩, ?_⟩
  · intro x
    refine ⟨Set.univ, trivializationAt V E x, inferInstance,
      fun _ => ContinuousLinearMap.id ℝ V, fun _ => ContinuousLinearMap.id ℝ V,
      isOpen_univ, Set.mem_univ _, ?_, contMDiff_const.contMDiffOn,
      contMDiff_const.contMDiffOn, ?_, ?_⟩
    · exact Set.Subset.rfl
    · intro _ _
      exact ⟨rfl, rfl⟩
    · intro _ _ _
      rfl
  · intro t x v hv w hw
    have hw' : shear t.toAdd v = w := TotalSpace.mk_injective x hw
    rw [← hw']
    exact hv

private def projection : SmoothGBundleHom shears quotientAction where
  toFun p := ⟨p.proj, p.snd.2⟩
  proj_toFun _ := rfl
  fiberLinear _ := ⟨LinearMap.snd ℝ ℝ ℝ, fun _ => rfl⟩
  equivariant _ _ := rfl
  contMDiff := contMDiff_trivial_mk (Bundle.contMDiff_proj E)
    (contMDiff_second.comp contMDiff_trivial_snd)

private def liftPoint (q : TQ) : TE := ⟨q.proj, (0, q.snd)⟩

private theorem liftPoint_smooth : ContMDiff IQ IE ∞ liftPoint :=
  contMDiff_trivial_mk (Bundle.contMDiff_proj Q)
    (contMDiff_const.prodMk_space contMDiff_trivial_snd)

private theorem projection_isQuotient :
    IsSmoothGQuotient shears (fun _ => horizontal) quotientAction projection := by
  refine ⟨?_, ?_, ?_⟩
  · intro x v
    exact TotalSpace.mk_inj
  · intro x q
    exact ⟨(0, q), rfl⟩
  · intro FW _ _ _ W _ _ _ _ _ _ _ actW φ hφ
    have factor (p : TE) : φ.toFun (liftPoint (projection.toFun p)) = φ.toFun p := by
      rcases p with ⟨x, ⟨a, b⟩⟩
      obtain ⟨L, hL⟩ := φ.fiberLinear x
      have hzero : L (a, 0) = 0 := by
        apply TotalSpace.mk_injective (F := FW) x
        exact (hL (a, 0)).symm.trans (hφ x (a, 0) rfl)
      change φ.toFun ⟨x, (0, b)⟩ = φ.toFun ⟨x, (a, b)⟩
      rw [hL, hL]
      congr 1
      calc
        L (0, b) = L (a, 0) + L (0, b) := by rw [hzero, zero_add]
        _ = L ((a, 0) + (0, b)) := (map_add L _ _).symm
        _ = L (a, b) := by rw [Prod.mk_add_mk, add_zero, zero_add]
    let ψ : SmoothGBundleHom quotientAction actW :=
      { toFun := fun q => φ.toFun (liftPoint q)
        proj_toFun := fun q => φ.proj_toFun (liftPoint q)
        fiberLinear := by
          intro x
          obtain ⟨L, hL⟩ := φ.fiberLinear x
          exact ⟨L.comp (LinearMap.inr ℝ ℝ ℝ), fun q => hL (0, q)⟩
        equivariant := by
          intro t q
          change φ.toFun (liftPoint q) = actW.toMulAction.smul t (φ.toFun (liftPoint q))
          rw [← φ.equivariant]
          exact factor (shearAction.smul t (liftPoint q))
        contMDiff := φ.contMDiff.comp liftPoint_smooth }
    refine ⟨ψ, factor, ?_⟩
    intro ψ' hψ'
    have extHom (f g : SmoothGBundleHom quotientAction actW) (hfg : f.toFun = g.toFun) :
        f = g := by
      cases f
      cases g
      cases hfg
      rfl
    exact extHom ψ' ψ (funext fun q => hψ' (liftPoint q))

private theorem no_invariant_complement (T : ∀ x : B, Submodule ℝ (E x))
    (hT : IsSmoothGSubbundle shears T) (hcomp : ∀ x, IsCompl horizontal (T x)) : False := by
  let x : B := 0
  have hmem : (0, 1) ∈ horizontal ⊔ T x := by
    rw [(hcomp x).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
  have ha0 : a.2 = 0 := ha
  have hb1 : b.2 = 1 := by
    simpa [ha0] using congrArg Prod.snd hab
  have hshear : shear 1 b ∈ T x :=
    hT.2 (Multiplicative.ofAdd 1) x b hb _ rfl
  have hdiff : shear 1 b - b ∈ T x := (T x).sub_mem hshear hb
  have hdiff_eq : shear 1 b - b = (1, 0) := by ext <;> simp [shear, hb1]
  have hzero : (1, 0) = (0 : V) :=
    Submodule.disjoint_def.mp (hcomp x).disjoint _ (show (1, 0) ∈ horizontal from rfl)
      (hdiff_eq ▸ hdiff)
  exact one_ne_zero (congrArg Prod.fst hzero)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477263.main) := by
  intro h
  have h' := h B ℝ V B G E shears (fun _ => horizontal) horizontal_smooth
  obtain ⟨T, hT, hcomp⟩ := h'
    ⟨ℝ, inferInstance, inferInstance, inferInstance, Q,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, quotientAction, projection, projection_isQuotient⟩
  exact no_invariant_complement T hT hcomp

end
