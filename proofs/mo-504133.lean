import OMAStatements.S_mo_504133

universe v

namespace OMA.S_mo_504133

open CategoryTheory PreGaloisCategory

variable {C : Type v} [Category.{v} C] [GaloisCategory C]

theorem exists_surj (F G : C ⥤ FintypeCat.{v}) [FiberFunctor F] [FiberFunctor G] :
    ∃ η : ∀ X : C, F.obj X → G.obj X,
      (∀ (X Y : C) (f : X ⟶ Y) (x : F.obj X), η Y (F.map f x) = G.map f (η X x)) ∧
      ∀ X, Function.Surjective (η X) := by
  let Φ : PointedGaloisObject F ⥤ Type v :=
    { obj := fun A => (G.obj A.obj : Type v)
      map := fun f => TypeCat.ofHom (fun y => G.map f.val y)
      map_id := fun A => by
        ext y
        change G.map (𝟙 A.obj) y = y
        simp
      map_comp := fun f g => by
        ext y
        change G.map (f.val ≫ g.val) y = G.map g.val (G.map f.val y)
        simp }
  have : ∀ A : PointedGaloisObject F, Finite (Φ.obj A) := fun A =>
    inferInstanceAs (Finite (G.obj A.obj))
  have : ∀ A : PointedGaloisObject F, Nonempty (Φ.obj A) := fun A => by
    have := A.isGalois
    exact nonempty_fiber_of_isConnected G A.obj
  obtain ⟨b, hb⟩ := nonempty_sections_of_finite_cofiltered_system Φ
  have compat : ∀ {A B : PointedGaloisObject F} (f : A ⟶ B), G.map f.val (b A) = b B :=
    fun f => hb f
  have rep : ∀ (X : C) (x : F.obj X), ∃ (A : PointedGaloisObject F) (v : A.obj ⟶ X),
      F.map v A.pt = x := by
    intro X x
    obtain ⟨A, v, a, hA, h⟩ := exists_hom_from_galois_of_fiber F X x
    exact ⟨⟨A, a, hA⟩, v, h⟩
  choose A v hv using rep
  have key : ∀ (X : C) (B : PointedGaloisObject F) (w : B.obj ⟶ X),
      G.map (v X (F.map w B.pt)) (b (A X (F.map w B.pt))) = G.map w (b B) := by
    intro X B w
    set A' := A X (F.map w B.pt) with hA'
    set v' := v X (F.map w B.pt) with hv'
    have h' : F.map v' A'.pt = F.map w B.pt := hv X _
    obtain ⟨Z, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs A' B
    have := Z.isGalois
    have e : p.val ≫ v' = q.val ≫ w := by
      apply evaluation_injective_of_isConnected F Z.obj X Z.pt
      change F.map (p.val ≫ v') Z.pt = F.map (q.val ≫ w) Z.pt
      simp only [Functor.map_comp, FintypeCat.comp_apply]
      have hp : F.map p.val Z.pt = A'.pt := p.comp
      have hq : F.map q.val Z.pt = B.pt := q.comp
      rw [hp, hq, h']
    rw [← compat p, ← compat q, ← FintypeCat.comp_apply, ← FintypeCat.comp_apply,
      ← G.map_comp, ← G.map_comp, e]
  refine ⟨fun X x => G.map (v X x) (b (A X x)), ?_, ?_⟩
  · intro X Y f x
    have h : F.map f x = F.map (v X x ≫ f) (A X x).pt := by
      rw [F.map_comp, FintypeCat.comp_apply, hv]
    change G.map (v Y (F.map f x)) (b (A Y (F.map f x))) = _
    rw [h, key, G.map_comp, FintypeCat.comp_apply]
  · intro X y
    obtain ⟨B, w, β, hB, h⟩ := exists_hom_from_galois_of_fiber G X y
    have := nonempty_fiber_of_isConnected F B
    obtain ⟨c⟩ := this
    let P : PointedGaloisObject F := ⟨B, c, hB⟩
    have := isPretransitive_of_isGalois G B
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut B) (show G.obj B from b P) β
    refine ⟨F.map (σ.hom ≫ w) c, ?_⟩
    change G.map (v X _) (b (A X _)) = y
    rw [key X P (σ.hom ≫ w), G.map_comp, FintypeCat.comp_apply]
    have : G.map σ.hom (b P) = β := hσ
    rw [this, h]

theorem exists_iso (F G : C ⥤ FintypeCat.{v}) [FiberFunctor F] [FiberFunctor G] :
    Nonempty (F ≅ G) := by
  obtain ⟨η, hn, hs⟩ := exists_surj F G
  obtain ⟨θ, -, ht⟩ := exists_surj G F
  have hb : ∀ X, Function.Bijective (η X) := by
    intro X
    have : Fintype (F.obj X) := Fintype.ofFinite _
    have : Fintype (G.obj X) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hs X, le_antisymm (Fintype.card_le_of_surjective _ (ht X))
      (Fintype.card_le_of_surjective _ (hs X))⟩
  refine ⟨NatIso.ofComponents
    (fun X => FintypeCat.equivEquivIso (Equiv.ofBijective _ (hb X))) ?_⟩
  intro X Y f
  ext x
  exact hn X Y f x

end OMA.S_mo_504133

open CategoryTheory PreGaloisCategory OMA.S_mo_504133
open scoped FintypeCatDiscrete in
theorem OMA.solution : type_of% @OMA.S_mo_504133.main := by
  intro C _ _
  have conn : ∀ P Q : Point C, Nonempty (P ⟶ Q) := by
    intro P Q
    have := P.isFib
    have := Q.isFib
    exact exists_iso P.fib Q.fib
  let P0 : Point C := ⟨GaloisCategory.getFiberFunctor C, inferInstance⟩
  have := P0.isFib
  have faith : (ev C).Faithful := ⟨fun {X Y} f g h =>
    P0.fib.map_injective (congrArg (fun t => t.app P0) h)⟩
  have full : (ev C).Full := ⟨fun {X Y} α => by
    have eq : ∀ (σ : Aut P0.fib) (x : P0.fib.obj X),
        α.app P0 (σ.hom.app X x) = σ.hom.app Y (α.app P0 x) := fun σ x =>
      ConcreteCategory.congr_hom (α.naturality (show P0 ⟶ P0 from σ)) x
    let m : (functorToContAction P0.fib).obj X ⟶ (functorToContAction P0.fib).obj Y :=
      ObjectProperty.homMk ⟨α.app P0, fun σ => by
        ext x
        exact eq σ x⟩
    obtain ⟨f, hf⟩ := (functorToContAction P0.fib).map_surjective m
    have h0 : P0.fib.map f = α.app P0 := congrArg (fun t => t.hom.hom) hf
    refine ⟨f, ?_⟩
    apply NatTrans.ext
    funext Q
    obtain ⟨e⟩ := conn P0 Q
    have h1 := α.naturality e
    have h2 := ((ev C).map f).naturality e
    change (ev C |>.obj X).map e ≫ α.app Q = α.app P0 ≫ (ev C |>.obj Y).map e at h1
    change (ev C |>.obj X).map e ≫ ((ev C).map f).app Q = P0.fib.map f ≫ (ev C |>.obj Y).map e at h2
    rw [h0] at h2
    have : IsIso ((ev C |>.obj X).map e) :=
      inferInstanceAs (IsIso ((show P0.fib ≅ Q.fib from e).hom.app X))
    exact (cancel_epi _).mp (h2.trans h1.symm)⟩
  refine ⟨conn, faith, full, ?_, ?_⟩
  · intro C' P x
    have := P.isFib
    exact stabilizer_isOpen (Aut P.fib) (X := P.fib.obj C') x
  · intro V hV
    let ρ : Aut P0.fib →* End (V.obj P0) :=
      { toFun := fun σ => V.map (show P0 ⟶ P0 from σ)
        map_one' := V.map_id P0
        map_mul' := fun σ τ => V.map_comp (show P0 ⟶ P0 from τ) (show P0 ⟶ P0 from σ) }
    let W : Action FintypeCat (Aut P0.fib) := ⟨V.obj P0, ρ⟩
    have hc : Action.IsContinuous W := by
      rw [Action.isContinuous_def]
      let : TopologicalSpace W.V := ⊥
      have : DiscreteTopology W.V := ⟨rfl⟩
      let : MulAction (Aut P0.fib) (V.obj P0) :=
        { smul := fun σ x => V.map (show P0 ⟶ P0 from σ) x
          one_smul := fun x => ConcreteCategory.congr_hom (V.map_id P0) x
          mul_smul := fun σ τ x => ConcreteCategory.congr_hom
            (V.map_comp (show P0 ⟶ P0 from τ) (show P0 ⟶ P0 from σ)) x }
      let : TopologicalSpace (V.obj P0) := ⊥
      have : DiscreteTopology (V.obj P0) := ⟨rfl⟩
      have : ContinuousSMul (Aut P0.fib) (V.obj P0) :=
        continuousSMul_iff_stabilizer_isOpen.mpr (fun x => hV P0 x)
      exact this.continuous_smul
    obtain ⟨X, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := functorToContAction P0.fib) ⟨W, hc⟩
    let j : ((ev C).obj X).obj P0 ≅ V.obj P0 :=
      (Action.forget _ _).mapIso ((ObjectProperty.ι _).mapIso i)
    have hj : ∀ h : P0 ⟶ P0, ((ev C).obj X).map h ≫ j.hom = j.hom ≫ V.map h :=
      fun σ => i.hom.hom.comm σ
    have e : ∀ Q : Point C, P0 ≅ Q := fun Q =>
      let p : P0 ⟶ Q := Classical.choice (conn P0 Q)
      { hom := p
        inv := Iso.symm (show P0.fib ≅ Q.fib from p)
        hom_inv_id := Iso.self_symm_id (show P0.fib ≅ Q.fib from p)
        inv_hom_id := Iso.symm_self_id (show P0.fib ≅ Q.fib from p) }
    let k : ∀ Q : Point C, ((ev C).obj X).obj Q ≅ V.obj Q := fun Q =>
      (((ev C).obj X).mapIso (e Q)).symm ≪≫ j ≪≫ V.mapIso (e Q)
    refine ⟨X, ⟨NatIso.ofComponents k ?_⟩⟩
    intro Q R g
    let h : P0 ⟶ P0 := (e Q).hom ≫ g ≫ (e R).inv
    have hg : h ≫ (e R).hom = (e Q).hom ≫ g := by
      simp only [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hg' : g ≫ (e R).inv = (e Q).inv ≫ h := by
      simp only [h, Iso.inv_hom_id_assoc]
    ext x
    have h1 : (((ev C).obj X).map (e R).inv) ((((ev C).obj X).map g) x) =
        ((ev C).obj X).map h ((((ev C).obj X).map (e Q).inv) x) := by
      have := ConcreteCategory.congr_hom (congrArg (((ev C).obj X).map) hg') x
      simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using this
    have h2 : j.hom (((ev C).obj X).map h ((((ev C).obj X).map (e Q).inv) x)) =
        V.map h (j.hom ((((ev C).obj X).map (e Q).inv) x)) :=
      ConcreteCategory.congr_hom (hj h) ((((ev C).obj X).map (e Q).inv) x)
    have h3 : ∀ z, V.map (e R).hom (V.map h z) = V.map g (V.map (e Q).hom z) := by
      intro z
      have := ConcreteCategory.congr_hom (congrArg V.map hg) z
      simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using this
    change V.map (e R).hom (j.hom (((ev C).obj X).map (e R).inv (((ev C).obj X).map g x))) =
      V.map g (V.map (e Q).hom (j.hom (((ev C).obj X).map (e Q).inv x)))
    rw [h1, h2, h3]
