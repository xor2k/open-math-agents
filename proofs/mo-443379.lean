import OMAStatements.S_mo_443379
open OMA.S_mo_443379
open CategoryTheory CartesianMonoidalCategory MonoidalCategory Simplicial
open scoped unitInterval

universe u v

abbrev MoWalking : SSet.{u} := OMA.S_mo_443379.WalkingIso
abbrev MoOrder := ULift.{u} (Fin 2)
abbrev MoX : SSet.{u} := nerve (Discrete (MoOrder.{u}))
abbrev MoY : SSet.{u} := nerve (MoOrder.{u})
abbrev moP : MoX.{u} ⟶ MoY.{u} := nerveMap (Discrete.functor id)

lemma mo_nerve_ext {C : Type u} [Category.{v} C] [Quiver.IsThin C]
    {n : SimplexCategoryᵒᵖ} {a b : (nerve C).obj n}
    (h : ∀ i, a.obj i = b.obj i) : a = b :=
  ComposableArrows.ext h (fun _ _ => Subsingleton.elim _ _)

abbrev moFace (n : SimplexCategoryᵒᵖ) (i : Fin (n.unop.len + 1)) :
    n ⟶ Opposite.op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop i).op

lemma mo_vertex {C : Type u} [Category.{v} C] {n : SimplexCategoryᵒᵖ}
    (x : (nerve C).obj n) (i : Fin (n.unop.len + 1)) :
    ((nerve C).map (moFace n i) x).obj 0 = x.obj i := rfl

lemma mo_const_obj {T : SSet.{max u v}} {C : Type u} [Category.{v} C]
    (y : (nerve C) _⦋0⦌) (n : SimplexCategoryᵒᵖ) (t : T.obj n)
    (i : Fin (n.unop.len + 1)) : ((SSet.const y).app n t).obj i = y.obj 0 := rfl

lemma mo_end_app (i : Fin 2) (T : SSet.{u}) (n : SimplexCategoryᵒᵖ) (t : T.obj n) :
    (isoEndpoint i T).app n t =
      ((SSet.const (X := T) (ComposableArrows.mk₀ (Codiscrete.mk (ULift.up i)))).app n t, t) := by
  let a : T ⟶ MoWalking := SSet.const (ComposableArrows.mk₀ (Codiscrete.mk (ULift.up i)))
  have h₁ : isoEndpoint i T ≫ fst MoWalking T = a := lift_fst a (𝟙 T)
  have h₂ : isoEndpoint i T ≫ snd MoWalking T = 𝟙 T := lift_snd a (𝟙 T)
  refine Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) t) ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) t
  exact h

lemma mo_tensor_map {A T : SSet.{u}} {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (a : A.obj n) (t : T.obj n) :
    (A ⊗ T).map f (a,t) = (A.map f a, T.map f t) := rfl

lemma mo_natural {X Y : SSet.{u}} (f : X ⟶ Y)
    {n m : SimplexCategoryᵒᵖ} (d : n ⟶ m) (x : X.obj n) :
    f.app m (X.map d x) = Y.map d (f.app n x) :=
  ConcreteCategory.congr_hom (f.naturality d) x

lemma mo_zero_ext {C : Type u} [Category.{v} C] [Quiver.IsThin C]
    {a b : (nerve C) _⦋0⦌} (h : a.obj 0 = b.obj 0) : a = b :=
  mo_nerve_ext (fun i => by
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rw [hi]
    exact h)

lemma mo_edge_le {T : SSet.{u}} (f : MoWalking ⊗ T ⟶ MoY.{u})
    (t : T _⦋0⦌) (a b : Codiscrete (MoOrder.{u})) :
    (f.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ a, t)).obj 0 ≤
      (f.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ b, t)).obj 0 := by
  let e : MoWalking.{u} _⦋1⦌ := ComposableArrows.mk₁ (show a ⟶ b from default)
  let d : Opposite.op ⦋0⦌ ⟶ Opposite.op ⦋1⦌ := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  let s := T.map d t
  let z := f.app (Opposite.op ⦋1⦌) (e, s)
  have ht (i : Fin 2) : T.map (moFace (Opposite.op ⦋1⦌) i) s = t := by
    change T.map (moFace (Opposite.op ⦋1⦌) i) (T.map d t) = t
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have hd : d ≫ moFace (Opposite.op ⦋1⦌) i = 𝟙 _ := by
      apply Quiver.Hom.unop_inj
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext j
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [hd]
    exact ConcreteCategory.congr_hom (T.map_id _) t
  have he (i : Fin 2) :
      z.obj i = (f.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (e.obj i), t)).obj 0 := by
    have h := mo_natural f (moFace (Opposite.op ⦋1⦌) i) (e,s)
    change f.app _ ((MoWalking ⊗ T).map (moFace _ i) (e,s)) =
      (nerve (MoOrder.{u})).map (moFace _ i) z at h
    erw [mo_tensor_map, ht] at h
    have hw : MoWalking.{u}.map (moFace (Opposite.op ⦋1⦌) i) e =
        ComposableArrows.mk₀ (e.obj i) := mo_zero_ext (mo_vertex e i)
    rw [hw] at h
    exact (mo_vertex z i).symm.trans (congrArg (fun x => x.obj 0) h.symm)
  rw [← show e.obj 0 = a from rfl, ← show e.obj 1 = b from rfl, ← he 0, ← he 1]
  exact leOfHom (z.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

lemma mo_path_const {T : SSet.{u}} (f : MoWalking ⊗ T ⟶ MoY.{u})
    (y : MoY.{u} _⦋0⦌) (hy : isoEndpoint 1 T ≫ f = SSet.const y) :
    f = SSet.const y := by
  have hz (t : T _⦋0⦌) (w : MoWalking.{u} _⦋0⦌) :
      (f.app (Opposite.op ⦋0⦌) (w,t)).obj 0 = y.obj 0 := by
    let b : Codiscrete (MoOrder.{u}) := Codiscrete.mk (ULift.up 1)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hy (Opposite.op ⦋0⦌)) t
    change f.app (Opposite.op ⦋0⦌) ((isoEndpoint 1 T).app _ t) = (SSet.const y).app _ t at h
    rw [mo_end_app] at h
    have hb : (f.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ b,t)).obj 0 = y.obj 0 := by
      exact congrArg (fun x => x.obj 0) h
    have hw : w = ComposableArrows.mk₀ (w.obj 0) := mo_zero_ext (C := Codiscrete MoOrder) rfl
    rw [hw, ← hb]
    exact le_antisymm (mo_edge_le f t (w.obj 0) b) (mo_edge_le f t b (w.obj 0))
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨w,t⟩
  apply mo_nerve_ext
  intro i
  erw [mo_const_obj (T := MoWalking ⊗ T) y n (w,t) i, ← mo_vertex (f.app n (w,t)) i]
  have h := mo_natural f (moFace n i) (w,t)
  change f.app _ ((MoWalking ⊗ T).map (moFace n i) (w,t)) =
    (nerve (MoOrder.{u})).map (moFace n i) (f.app n (w,t)) at h
  erw [← h, mo_tensor_map]
  apply hz

lemma mo_P_inj (T : SSet.{u}) : Function.Injective (fun f : T ⟶ MoX.{u} => f ≫ moP) := by
  intro f g h
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro t
  apply mo_nerve_ext
  intro i
  apply Discrete.ext
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h n) t
  exact congrArg (fun x => x.obj i) e

abbrev mo_fiber_unique (y : MoY.{u} _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Unique ((joyalFiber moP y).obj n) := by
  let x : MoX.{u} _⦋0⦌ := ComposableArrows.mk₀ (Discrete.mk (y.obj 0))
  have hp (T : SSet.{u}) : SSet.const (X := T) x ≫ moP = SSet.const y := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro t
    apply mo_nerve_ext
    intro i
    rfl
  refine ⟨⟨⟨⟨SSet.const x, SSet.const y⟩, ?_, ?_⟩⟩, ?_⟩
  · rw [hp, SSet.comp_const]
  · apply SSet.comp_const
  · intro q
    apply Subtype.ext
    have h := mo_path_const q.val.2 y q.property.2
    apply Prod.ext
    · apply mo_P_inj
      change q.val.1 ≫ moP = SSet.const x ≫ moP
      rw [← q.property.1, h, SSet.comp_const, hp]
    · exact h

lemma mo_zero_sub (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((SSet.stdSimplex : SimplexCategory ⥤ SSet.{u}).obj ⦋0⦌).obj n) := by
  exact SSet.stdSimplex.objEquiv.injective.subsingleton

noncomputable def mo_fiber_iso (y : MoY.{u} _⦋0⦌) :
    joyalFiber moP y ≅ Δ[0] := by
  refine NatIso.ofComponents (fun n => ?_) ?_
  · letI := mo_fiber_unique y n
    letI := mo_zero_sub.{u} n
    letI : Unique ((Δ[0] : SSet.{u}).obj n) :=
      ⟨⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)⟩,
        fun _ => Subsingleton.elim _ _⟩
    exact (Equiv.ofUnique _ _).toIso
  · intro n m f
    let := mo_zero_sub.{u} m
    apply ConcreteCategory.hom_ext
    intro x
    apply Subsingleton.elim

lemma mo_standard_zero_sub :
    Subsingleton (SimplexCategory.toTop.{u}.obj ⦋0⦌ : Type u) := by
  constructor
  intro a b
  apply ULift.down_injective
  apply Subtype.ext
  funext i
  have ha := a.down.property.2
  have hb := b.down.property.2
  change (∑ j : Fin 1, a.down.val j) = 1 at ha
  change (∑ j : Fin 1, b.down.val j) = 1 at hb
  rw [Fin.sum_univ_one] at ha hb
  have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [hi]
  exact ha.trans hb.symm

lemma mo_weak (y : MoY.{u} _⦋0⦌) :
    weaklyContractible (|joyalFiber moP y| : Type u) := by
  let e := TopCat.homeoOfIso
    ((SSet.toTop.mapIso (mo_fiber_iso y)).trans (SSet.toTopSimplex.app ⦋0⦌))
  let := mo_standard_zero_sub.{u}
  let : Subsingleton (|joyalFiber moP y| : Type u) := e.injective.subsingleton
  let : Nonempty (|joyalFiber moP y| : Type u) := ⟨e.symm (SSet.toTopSimplex.hom.app ⦋0⦌
    (default : |(Δ[0] : SSet.{u})|))⟩
  refine ⟨inferInstance, fun t n => ?_⟩
  constructor
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x z
  congr 1
  apply Subtype.ext
  ext
  apply Subsingleton.elim

abbrev MoLabels : TopCat.{u} := @TopCat.of (MoOrder.{u}) ⊥

abbrev moXVert (i : Fin 2) : MoX.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (Discrete.mk (ULift.up i))

abbrev moYVert (i : Fin 2) : MoY.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (ULift.up i)

noncomputable def mo_sing_const (n : SimplexCategoryᵒᵖ) (i : MoOrder.{u}) :
    (TopCat.toSSet.obj MoLabels).obj n := by
  letI : TopologicalSpace (MoOrder.{u}) := ⊥
  exact (ULift.up (TopCat.ofHom (ContinuousMap.const
    (SimplexCategory.toTop.obj n.unop : Type u) (show MoLabels.{u} from i))) :
    ULift.{0} (SimplexCategory.toTop.obj n.unop ⟶ MoLabels))

noncomputable def mo_sing : MoX.{u} ⟶ TopCat.toSSet.obj MoLabels where
  app n := ↾fun x => mo_sing_const n (x.obj 0).as
  naturality {n m} d := by
    apply ConcreteCategory.hom_ext
    intro x
    have h : (((nerve (Discrete (MoOrder.{u}))).map d x).obj 0).as = (x.obj 0).as := by
      change (x.obj (SimplexCategory.Hom.toOrderHom d.unop 0)).as = (x.obj 0).as
      exact (Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le _)))).symm
    change mo_sing_const m (((nerve (Discrete (MoOrder.{u}))).map d x).obj 0).as =
      (TopCat.toSSet.obj MoLabels).map d (mo_sing_const n (x.obj 0).as)
    rw [h]
    apply ULift.down_injective
    apply ConcreteCategory.hom_ext
    intro z
    rfl

noncomputable def mo_detect : SSet.toTop.obj MoX.{u} ⟶ MoLabels.{u} :=
  (sSetTopAdj.homEquiv _ _).symm mo_sing

lemma mo_detect_vertex (i : Fin 2) :
    mo_detect.{u} (realizedVertex (moXVert i)) = ULift.up i := by
  let : TopologicalSpace (MoOrder.{u}) := ⊥
  let c : (Δ[0] : SSet.{u}) ⟶ MoX := SSet.const (moXVert i)
  let k : SSet.toTop.obj (Δ[0] : SSet.{u}) ⟶ MoLabels :=
    TopCat.ofHom (ContinuousMap.const _ (show MoLabels from ULift.up i))
  have hs : (sSetTopAdj.homEquiv _ _) (SSet.toTop.map c ≫ mo_detect) = c ≫ mo_sing := by
    rw [Adjunction.homEquiv_naturality_left]
    exact congrArg (fun f => c ≫ f) ((sSetTopAdj.homEquiv _ _).apply_symm_apply mo_sing)
  have hk : (sSetTopAdj.homEquiv _ _) k = c ≫ mo_sing := by
    rw [Adjunction.homEquiv_unit]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro t
    apply ULift.down_injective
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  have he := (sSetTopAdj.homEquiv _ _).injective (hs.trans hk.symm)
  exact ConcreteCategory.congr_hom he (default : |(Δ[0] : SSet.{u})|)

lemma mo_realized_map {X Y : SSet.{u}} (p : X ⟶ Y) (x : X _⦋0⦌) :
    SSet.toTop.map p (realizedVertex x) = realizedVertex (p.app _ x) := by
  have h : SSet.const (X := Δ[0]) x ≫ p = SSet.const (p.app _ x) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have hx : SSet.yonedaEquiv.symm x = SSet.const (X := Δ[0]) x :=
      SSet.yonedaEquiv.symm_apply_eq.mpr (SSet.yonedaEquiv_const x).symm
    rw [← hx, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  have e := congrArg (fun f => SSet.toTop.map f) h
  rw [Functor.map_comp] at e
  exact ConcreteCategory.congr_hom e (default : |(Δ[0] : SSet.{u})|)

lemma mo_edge_path :
    Nonempty (Path (realizedVertex (moYVert.{u} 0)) (realizedVertex (moYVert.{u} 1))) := by
  let e : MoY.{u} _⦋1⦌ := ComposableArrows.mk₁
    (homOfLE (show (ULift.up 0 : MoOrder.{u}) ≤ ULift.up 1 from (by decide : (0 : Fin 2) ≤ 1)))
  let f : (Δ[1] : SSet.{u}) ⟶ MoY := SSet.yonedaEquiv.symm e
  let v (i : Fin 2) : |(Δ[1] : SSet.{u})| :=
    SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
      (default : |(Δ[0] : SSet.{u})|)
  have hv (i : Fin 2) : SSet.toTop.map f (v i) = realizedVertex (moYVert i) := by
    let d := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
    have h : SSet.stdSimplex.map d ≫ f = SSet.const (moYVert i) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, ← SSet.yonedaEquiv_naturality]
      change (nerve (MoOrder.{u})).map d.op (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e)) =
        moYVert i
      rw [Equiv.apply_symm_apply]
      apply mo_zero_ext
      change e.obj i = ULift.up i
      fin_cases i <;> rfl
    have h' := congrArg (fun g => SSet.toTop.map g) h
    rw [Functor.map_comp] at h'
    exact ConcreteCategory.congr_hom h' (default : |(Δ[0] : SSet.{u})|)
  let E := TopCat.homeoOfIso (SSet.toTopSimplex.{u}.app ⦋1⦌)
  let : PathConnectedSpace (|(Δ[1] : SSet.{u})| : Type u) :=
    E.symm.surjective.pathConnectedSpace E.symm.continuous
  have p := (PathConnectedSpace.somePath (v 0) (v 1)).map
    (SSet.toTop.map f).hom.continuous
  rw [hv 0, hv 1] at p
  exact ⟨p⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443379.main) := by
  intro h
  have hc := (h MoX MoY moP mo_weak (moYVert 1)).1
  let : PathConnectedSpace (quillenFiber moP (moYVert 1)) := hc
  obtain ⟨p⟩ := mo_edge_path
  have hv (i : Fin 2) : SSet.toTop.map moP (realizedVertex (moXVert i)) =
      realizedVertex (moYVert i) := by
    rw [mo_realized_map]
    congr 1
  let q₀ : quillenFiber moP (moYVert 1) :=
    ⟨(realizedVertex (moXVert 0), p.toContinuousMap), p.source.trans (hv 0).symm, p.target⟩
  let q₁ : quillenFiber moP (moYVert 1) :=
    ⟨(realizedVertex (moXVert 1), ContinuousMap.const _ (realizedVertex (moYVert 1))),
      (hv 1).symm, rfl⟩
  let γ := PathConnectedSpace.somePath q₀ q₁
  let : TopologicalSpace (MoLabels : Type _) := ⊥
  let : DiscreteTopology (MoLabels : Type _) := discreteTopology_bot _
  let f : I → MoLabels := fun t => mo_detect (γ t).val.1
  have hf : Continuous f :=
    mo_detect.hom.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp γ.continuous))
  have hs := (isConnected_range hf).isPreconnected.subsingleton
  have he : f 0 = f 1 := hs ⟨0, rfl⟩ ⟨1, rfl⟩
  have h₀ : f 0 = ULift.up 0 := by
    change mo_detect (γ 0).val.1 = _
    rw [γ.source]
    exact mo_detect_vertex 0
  have h₁ : f 1 = ULift.up 1 := by
    change mo_detect (γ 1).val.1 = _
    rw [γ.target]
    exact mo_detect_vertex 1
  have hn := congrArg ULift.down (h₀.symm.trans (he.trans h₁))
  exact (by decide : (0 : Fin 2) ≠ 1) hn
