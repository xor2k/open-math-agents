import OMAStatements.S_mo_507650

namespace OMA_Helpers
open CategoryTheory Limits Opposite OMA.S_mo_507650
universe u v u' w t

section basic
variable {P : Type u} [Category.{v} P]

theorem res_res (X : Pᵒᵖ ⥤ Type w) {S S' S'' : P} (f : S' ⟶ S) (g : S'' ⟶ S') (x : X.obj (op S)) :
    res X g (res X f x) = res X (g ≫ f) x := by
  simp [res]

theorem res_id (X : Pᵒᵖ ⥤ Type w) {S : P} (x : X.obj (op S)) : res X (𝟙 S) x = x := by
  simp [res]

variable [HasFiniteProducts P]

theorem res_pt (X : Pᵒᵖ ⥤ Type w) (f : ⊤_ P ⟶ ⊤_ P) (x : X.obj (op (⊤_ P))) : res X f x = x := by
  rw [Subsingleton.elim f (𝟙 _), res_id]

/-- pull back to S from the point -/
noncomputable abbrev up (X : Pᵒᵖ ⥤ Type w) (S : P) (x : X.obj (op (⊤_ P))) : X.obj (op S) :=
  res X (terminal.from S) x

theorem res_up (X : Pᵒᵖ ⥤ Type w) {S S' : P} (f : S' ⟶ S) (x : X.obj (op (⊤_ P))) :
    res X f (res X (terminal.from S) x) = up X S' x := by
  rw [up, res_res, Subsingleton.elim (f ≫ _) (terminal.from S')]

theorem res_bij (X : Pᵒᵖ ⥤ Type w) (S : P) :
    Function.Bijective (res X (prod.lift (terminal.from S) (𝟙 S))) := by
  have h : prod.lift (terminal.from S) (𝟙 S) ≫ prod.snd = 𝟙 S := prod.lift_snd _ _
  have h' : (prod.snd : (⊤_ P) ⨯ S ⟶ S) ≫ prod.lift (terminal.from S) (𝟙 S) = 𝟙 _ :=
    Limits.prod.hom_ext (Subsingleton.elim _ _) (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp])
  exact Function.bijective_iff_has_inverse.2 ⟨res X prod.snd, fun x => by rw [res_res, h', res_id],
    fun x => by rw [res_res, h, res_id]⟩

abbrev H (P : Type u) [Category.{v} P] {C : Type u'} [Enriched.{u, v, u', w} P C] (A B : C) : Pᵒᵖ ⥤ Type w :=
  Enriched.Hom (P := P) A B

variable {C : Type u'} [Enriched.{u, v, u', w} P C]

theorem pow_pt {B : C} {S : P} {E : C} {e : (H P E B).obj (op S)} (h : IsPower P B S E e) (A : C) :
    Function.Bijective fun k : (H P A E).obj (op (⊤_ P)) =>
      (Enriched.comp (up (H P A E) S k) e : (H P A B).obj (op S)) := by
  have h1 := (res_bij (H P A B) S).comp (h A (⊤_ P))
  convert h1 using 1
  funext k
  simp only [Function.comp]
  rw [Enriched.res_comp, res_res, res_res, prod.lift_fst, prod.lift_snd, res_id]

theorem pres_pt {F : PresheafFunctor.{u, v, u', w, t} P C} (hF : PreservesPowers P C F)
    {B : C} {S : P} {E : C} {e : (H P E B).obj (op S)} (h : IsPower P B S E e) :
    Function.Bijective fun k : (F.obj E).obj (op (⊤_ P)) =>
      (F.act e (up (F.obj E) S k) : (F.obj B).obj (op S)) := by
  have h1 := (res_bij (F.obj B) S).comp (hF B S E e h (⊤_ P))
  convert h1 using 1
  funext k
  simp only [Function.comp]
  rw [F.res_act, res_res, res_res, prod.lift_fst, prod.lift_snd, res_id]

theorem gen (hC : HasPowers P C) {F : PresheafFunctor.{u, v, u', w, t} P C} (hF : PreservesPowers P C F)
    (B : C) (S : P) (y : (F.obj B).obj (op S)) : ∃ (A : C) (a : (H P A B).obj (op S))
      (x : (F.obj A).obj (op (⊤_ P))), F.act a (up (F.obj A) S x) = y := by
  obtain ⟨E, e, h⟩ := hC B S
  obtain ⟨x0, hx0⟩ := (pres_pt hF h).2 y
  exact ⟨E, e, x0, hx0⟩

theorem ex_ext (hC : HasPowers P C) {F G : PresheafFunctor.{u, v, u', w, t} P C} (hF : PreservesPowers P C F)
    (τ : ∀ A : C, (F.obj A).obj (op (⊤_ P)) → (G.obj A).obj (op (⊤_ P)))
    (hτ : ∀ (A B : C) (k : (H P A B).obj (op (⊤_ P))) (x : (F.obj A).obj (op (⊤_ P))), τ B (F.act k x) = G.act k (τ A x))
    (B : C) (S : P) (y : (F.obj B).obj (op S)) :
    ∃ z : (G.obj B).obj (op S), ∀ (A : C) (a : (H P A B).obj (op S)) (x : (F.obj A).obj (op (⊤_ P))),
      F.act a (up (F.obj A) S x) = y → z = G.act a (up (G.obj A) S (τ A x)) := by
  obtain ⟨E, e, h⟩ := hC B S
  obtain ⟨x0, hx0⟩ := (pres_pt hF h).2 y
  refine ⟨G.act e (up (G.obj E) S (τ E x0)), ?_⟩
  intro A a x hx
  obtain ⟨k, hk⟩ := (pow_pt h A).2 a
  simp only at hk hx0
  have h2 : F.act k x = x0 := by
    apply (pres_pt hF h).1
    simp only
    rw [hx0, ← hx, ← hk, F.comp_act, up, F.res_act]
  rw [← h2, hτ, ← hk, G.comp_act, up, G.res_act]

theorem full_aux (hC : HasPowers P C) {F G : PresheafFunctor.{u, v, u', w, t} P C} (hF : PreservesPowers P C F)
    (τ : ∀ A : C, (F.obj A).obj (op (⊤_ P)) → (G.obj A).obj (op (⊤_ P)))
    (hτ : ∀ (A B : C) (k : (H P A B).obj (op (⊤_ P))) (x : (F.obj A).obj (op (⊤_ P))), τ B (F.act k x) = G.act k (τ A x)) :
    ∃ σ : PresheafNatTrans P C F G, ∀ (A : C) (x : (F.obj A).obj (op (⊤_ P))), σ.app x = τ A x := by
  choose f hf using ex_ext hC hF τ hτ
  have K : ∀ {A B : C} {S : P} (a : (H P A B).obj (op S)) (x : (F.obj A).obj (op (⊤_ P))),
    f B S (F.act a (up (F.obj A) S x)) = G.act a (up (G.obj A) S (τ A x)) := fun a x => hf _ _ _ _ a x rfl
  refine ⟨⟨fun {A S} x => f A S x, ?_, ?_⟩, ?_⟩
  · intro B S S' g y
    obtain ⟨A, a, x, rfl⟩ := gen hC hF B S y
    rw [K, F.res_act, G.res_act, res_up, res_up, K]
  · intro B D S b y
    obtain ⟨A, a, x, rfl⟩ := gen hC hF B S y
    rw [K, ← F.comp_act, ← G.comp_act, K]
  · intro A x
    show f A (⊤_ P) x = τ A x
    have := K (Enriched.one A (⊤_ P)) x
    rw [F.one_act, G.one_act, up, up, res_pt, res_pt] at this
    exact this

theorem nt_ext {F G : PresheafFunctor.{u, v, u', w, t} P C} (σ τ : PresheafNatTrans P C F G)
    (h : ∀ (A : C) (S : P) (x : (F.obj A).obj (op S)), σ.app x = τ.app x) : σ = τ := by
  cases σ; cases τ
  congr 1
  funext A S x
  exact h A S x

theorem faithful_aux (hC : HasPowers P C) {F G : PresheafFunctor.{u, v, u', w, t} P C} (hF : PreservesPowers P C F)
    (σ τ : PresheafNatTrans P C F G) (h : ∀ (A : C) (x : (F.obj A).obj (op (⊤_ P))), σ.app x = τ.app x) : σ = τ := by
  apply nt_ext
  intro B S y
  obtain ⟨A, a, x, rfl⟩ := gen hC hF B S y
  rw [σ.act_app, τ.act_app, up, ← σ.res_app, ← τ.res_app, h]

/-! essential surjectivity -/

variable (P C) in
structure Dat where
  g : C → Type t
  m : ∀ {A B : C}, (H P A B).obj (op (⊤_ P)) → g A → g B
  m_one : ∀ {A : C} (x : g A), m (Enriched.one A (⊤_ P)) x = x
  m_comp : ∀ {A B D : C} (a : (H P A B).obj (op (⊤_ P))) (b : (H P B D).obj (op (⊤_ P))) (x : g A),
    m (Enriched.comp a b) x = m b (m a x)

variable (hC : HasPowers P C)

noncomputable def pw (B : C) (S : P) : C := (hC B S).choose
noncomputable def ep (B : C) (S : P) : (H P (pw hC B S) B).obj (op S) := (hC B S).choose_spec.choose
theorem pw_spec (B : C) (S : P) : IsPower P B S (pw hC B S) (ep hC B S) := (hC B S).choose_spec.choose_spec

noncomputable def lift {A B : C} {S : P} (b : (H P A B).obj (op S)) : (H P A (pw hC B S)).obj (op (⊤_ P)) :=
  ((pow_pt (pw_spec hC B S) A).2 b).choose

theorem lift_spec {A B : C} {S : P} (b : (H P A B).obj (op S)) :
    Enriched.comp (up (H P A (pw hC B S)) S (lift hC b)) (ep hC B S) = b :=
  ((pow_pt (pw_spec hC B S) A).2 b).choose_spec

theorem lift_uniq {A B : C} {S : P} (b : (H P A B).obj (op S)) (k : (H P A (pw hC B S)).obj (op (⊤_ P)))
    (h : Enriched.comp (up (H P A (pw hC B S)) S k) (ep hC B S) = b) : lift hC b = k :=
  (pow_pt (pw_spec hC B S) A).1 ((lift_spec hC b).trans h.symm)

variable (D : Dat.{u, v, u', w, t} P C)

noncomputable def mk {A B : C} {S : P} (b : (H P A B).obj (op S)) (x : D.g A) : D.g (pw hC B S) := D.m (lift hC b) x

theorem mk_pre {A A' B : C} {S : P} (k : (H P A' A).obj (op (⊤_ P))) (b : (H P A B).obj (op S)) (x : D.g A') :
    mk hC D (Enriched.comp (up (H P A' A) S k) b) x = mk hC D b (D.m k x) := by
  unfold mk
  rw [← D.m_comp]
  congr 1
  apply lift_uniq
  rw [up, Enriched.res_comp, Enriched.assoc, lift_spec]

theorem mk_ep {B : C} {S : P} (y : D.g (pw hC B S)) : mk hC D (ep hC B S) y = y := by
  unfold mk
  rw [lift_uniq hC (ep hC B S) (Enriched.one _ _) (by rw [up, Enriched.res_one, Enriched.one_comp]), D.m_one]

theorem res_mk {A B : C} {S S' : P} (f : S' ⟶ S) (b : (H P A B).obj (op S)) (x : D.g A) :
    mk hC D (res (H P (pw hC B S) B) f (ep hC B S)) (mk hC D b x) = mk hC D (res (H P A B) f b) x := by
  conv_lhs => rw [mk.eq_1 hC D b x]
  rw [← mk_pre]
  congr 1
  conv_rhs => rw [← lift_spec hC b, Enriched.res_comp, res_up]

theorem act_mk {A B B' : C} {S : P} (a : (H P B B').obj (op S)) (b : (H P A B).obj (op S)) (x : D.g A) :
    mk hC D (Enriched.comp (ep hC B S) a) (mk hC D b x) = mk hC D (Enriched.comp b a) x := by
  conv_lhs => rw [mk.eq_1 hC D b x]
  rw [← mk_pre]
  congr 1
  conv_rhs => rw [← lift_spec hC b, Enriched.assoc]

noncomputable def extObj (B : C) : Pᵒᵖ ⥤ Type t where
  obj S := D.g (pw hC B S.unop)
  map {S S'} f := TypeCat.ofHom fun y => mk hC D (res (H P (pw hC B S.unop) B) f.unop (ep hC B S.unop)) y
  map_id S := by
    ext y
    show mk hC D (res (H P (pw hC B S.unop) B) (𝟙 _) (ep hC B S.unop)) y = y
    rw [res_id, mk_ep]
  map_comp {S S' S''} f g := by
    ext y
    show mk hC D (res (H P (pw hC B S.unop) B) (g.unop ≫ f.unop) (ep hC B S.unop)) y =
      mk hC D (res (H P (pw hC B S'.unop) B) g.unop (ep hC B S'.unop))
        (mk hC D (res (H P (pw hC B S.unop) B) f.unop (ep hC B S.unop)) y)
    rw [res_mk, res_res]

theorem ext_res {A B : C} {S S' : P} (f : S' ⟶ S) (b : (H P A B).obj (op S)) (x : D.g A) :
    res (extObj hC D B) f (mk hC D b x : D.g (pw hC B S)) = (mk hC D (res (H P A B) f b) x : D.g (pw hC B S')) :=
  res_mk hC D f b x

noncomputable def extF : PresheafFunctor.{u, v, u', w, t} P C where
  obj B := extObj hC D B
  act {A B S} a x := (mk hC D (Enriched.comp (ep hC A S) a) x : D.g (pw hC B S))
  res_act {A B S S'} f a x := by
    obtain ⟨x, rfl⟩ : ∃ z : D.g (pw hC A S), mk hC D (ep hC A S) z = x := ⟨x, mk_ep hC D x⟩
    rw [act_mk, ext_res, ext_res, act_mk, Enriched.res_comp]
  one_act {A S} x := by
    rw [Enriched.comp_one]; exact mk_ep hC D x
  comp_act {A B E S} a b x := by
    have h : ∀ z : D.g (pw hC A S), mk hC D (Enriched.comp (ep hC A S) (Enriched.comp a b)) z =
        mk hC D (Enriched.comp (ep hC B S) b) (mk hC D (Enriched.comp (ep hC A S) a) z) := fun z => by
      rw [act_mk, Enriched.assoc]
    exact h x

theorem ext_act {A B B' : C} {S : P} (a : (H P B B').obj (op S)) (b : (H P A B).obj (op S)) (x : D.g A) :
    (extF hC D).act a (mk hC D b x : D.g (pw hC B S)) = (mk hC D (Enriched.comp b a) x : D.g (pw hC B' S)) :=
  act_mk hC D a b x

theorem ext_pres : PreservesPowers P C (extF hC D) := by
  intro B S E e h T
  have key : ∀ {A : C} (b : (H P A E).obj (op T)) (z : D.g A),
      (extF hC D).act (res (Enriched.Hom E B) (prod.snd : T ⨯ S ⟶ S) e)
        (res ((extF hC D).obj E) (prod.fst : T ⨯ S ⟶ T) (mk hC D b z : D.g (pw hC E T))) =
      (mk hC D (Enriched.comp (res (H P A E) (prod.fst : T ⨯ S ⟶ T) b) (res (H P E B) (prod.snd : T ⨯ S ⟶ S) e)) z :
        D.g (pw hC B (T ⨯ S))) := by
    intro A b z
    rw [← ext_act]
    congr 1
    exact ext_res hC D _ b z
  obtain ⟨k, hk⟩ := (h (pw hC B (T ⨯ S)) T).2 (ep hC B (T ⨯ S))
  simp only at hk
  refine Function.bijective_iff_has_inverse.2 ⟨fun y => (mk hC D k (y : D.g (pw hC B (T ⨯ S))) : D.g (pw hC E T)), ?_, ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ : ∃ z : D.g (pw hC E T), mk hC D (ep hC E T) z = x := ⟨x, mk_ep hC D x⟩
    simp only
    rw [key]
    conv_lhs => rw [mk.eq_1 hC D (Enriched.comp _ _)]
    rw [← mk_pre]
    congr 1
    apply (h _ T).1
    simp only
    rw [Enriched.res_comp, Enriched.assoc, hk, res_up, lift_spec]
  · intro y
    exact (key k y).trans ((congrArg (fun q => mk hC D q (y : D.g (pw hC B (T ⨯ S)))) hk).trans (mk_ep hC D y))

theorem ess_aux : ∃ i : ∀ A : C, ((extF hC D).obj A).obj (op (⊤_ P)) ≃ D.g A,
    ∀ (A B : C) (a : (H P A B).obj (op (⊤_ P))) (x : ((extF hC D).obj A).obj (op (⊤_ P))),
      i B ((extF hC D).act a x) = D.m a (i A x) := by
  have h0 : ∀ {A B : C} (b : (H P A B).obj (op (⊤_ P))) (x : D.g A),
      D.m (ep hC B (⊤_ P)) (mk hC D b x) = D.m b x := by
    intro A B b x
    unfold mk
    rw [← D.m_comp]
    congr 1
    conv_rhs => rw [← lift_spec hC b, up, res_pt]
  have h1 : ∀ (A : C) (x : D.g (pw hC A (⊤_ P))),
      mk hC D (Enriched.one A (⊤_ P)) (D.m (ep hC A (⊤_ P)) x) = x := by
    intro A x
    rw [← mk_pre, up, res_pt, Enriched.comp_one, mk_ep]
  have h2 : ∀ (A B : C) (a : (H P A B).obj (op (⊤_ P))) (x : D.g (pw hC A (⊤_ P))),
      D.m (ep hC B (⊤_ P)) (mk hC D (Enriched.comp (ep hC A (⊤_ P)) a) x) = D.m a (D.m (ep hC A (⊤_ P)) x) := by
    intro A B a x
    rw [h0, D.m_comp]
  exact ⟨fun A => ⟨fun y => D.m (ep hC A (⊤_ P)) y, fun x => mk hC D (Enriched.one A (⊤_ P)) x, fun x => h1 A x,
    fun x => (h0 _ x).trans (D.m_one x)⟩, fun A B a x => h2 A B a x⟩

include hC in
theorem first : ((PreservesPowers.{u, v, u', w, t} P C).ι ⋙ restriction P C).IsEquivalence := by
  have hf : ((PreservesPowers.{u, v, u', w, t} P C).ι ⋙ restriction P C).Faithful := by
    refine ⟨fun {F G} σ τ h => ?_⟩
    apply (PreservesPowers.{u, v, u', w, t} P C).ι.map_injective
    apply faithful_aux hC F.2
    intro A x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h A) x
  have hfu : ((PreservesPowers.{u, v, u', w, t} P C).ι ⋙ restriction P C).Full := by
    refine ⟨fun {F G} τ => ?_⟩
    obtain ⟨σ, hσ⟩ := full_aux (G := G.1) hC F.2 (fun A x => τ.app A x)
      (fun A B k x => ConcreteCategory.congr_hom (τ.naturality (X := A) (Y := B) k) x)
    refine ⟨(PreservesPowers.{u, v, u', w, t} P C).ι.preimage σ, ?_⟩
    rw [Functor.comp_map, Functor.map_preimage]
    apply NatTrans.ext
    funext A
    ext x
    exact hσ A x
  have he : ((PreservesPowers.{u, v, u', w, t} P C).ι ⋙ restriction P C).EssSurj := by
    refine ⟨fun G => ?_⟩
    let D : Dat.{u, v, u', w, t} P C :=
      { g := fun A => G.obj A
        m := fun {A B} a x => G.map (X := A) (Y := B) a x
        m_one := fun {A} x => ConcreteCategory.congr_hom (G.map_id A) x
        m_comp := fun {A B E} a b x => ConcreteCategory.congr_hom (G.map_comp (X := A) (Y := B) (Z := E) a b) x }
    obtain ⟨i, hi⟩ := ess_aux hC D
    refine ⟨⟨extF hC D, ext_pres hC D⟩, ⟨NatIso.ofComponents (fun A => Equiv.toIso (i A)) ?_⟩⟩
    intro A B a
    ext x
    exact hi A B a x
  exact { }

end basic

section rings
variable {P : Type u} [Category.{v} P]

theorem fam_ext {A B : Pᵒᵖ ⥤ CommRingCat.{w}} {S : P} (a b : Family A B S)
    (h : ∀ (T : P) (s : T ⟶ S), a.app s = b.app s) : a = b := by
  cases a; cases b; congr 1; funext T s; exact h T s

theorem bm (B : Pᵒᵖ ⥤ CommRingCat.{w}) {X Y Z : P} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h) :
    B.map g.op ≫ B.map f.op = B.map h.op := by
  rw [← B.map_comp, ← op_comp, e]

variable [HasFiniteProducts P]

noncomputable abbrev pb (B : Pᵒᵖ ⥤ CommRingCat.{w}) (S : P) : Pᵒᵖ ⥤ CommRingCat.{w} :=
  (prod.functor.flip.obj S).op ⋙ B

theorem lm {U T S : P} (r : U ⟶ T) (s : U ⟶ S) {V : P} (t : T ⟶ V) :
    prod.lift r s ≫ prod.map t (𝟙 S) = prod.lift (r ≫ t) s := by
  rw [prod.lift_map, Category.comp_id]

noncomputable def pe (B : Pᵒᵖ ⥤ CommRingCat.{w}) (S : P) : Family (pb B S) B S where
  app {T} s := B.map (prod.lift (𝟙 T) s).op
  nat {T T'} g s := (bm B (prod.lift (𝟙 T') (g ≫ s)) (prod.map g (𝟙 S)) (prod.lift g (g ≫ s))
      (by rw [lm, Category.id_comp])).trans
    (bm B g (prod.lift (𝟙 T) s) _ (by rw [prod.comp_lift, Category.comp_id])).symm

theorem fam_inj {A B : Pᵒᵖ ⥤ CommRingCat.{w}} {S T : P} (h h' : Family A (pb B S) T)
    (hh : ∀ (U : P) (s : U ⟶ T ⨯ S), h.app (s ≫ prod.fst) ≫ (pe B S).app (s ≫ prod.snd)
        = h'.app (s ≫ prod.fst) ≫ (pe B S).app (s ≫ prod.snd)) : h = h' := by
  have key : ∀ (k : Family A (pb B S) T) (U : P) (t : U ⟶ T),
      k.app t = A.map (prod.fst : U ⨯ S ⟶ U).op ≫ k.app (prod.map t (𝟙 S) ≫ prod.fst) ≫
        (pe B S).app (prod.map t (𝟙 S) ≫ prod.snd) := by
    intro k U t
    have h1 := k.nat (prod.fst : U ⨯ S ⟶ U) t
    have h2 : (pb B S).map (prod.fst : U ⨯ S ⟶ U).op ≫ (pe B S).app (prod.map t (𝟙 S) ≫ prod.snd) = 𝟙 _ := by
      refine (bm B (prod.lift (𝟙 (U ⨯ S)) (prod.map t (𝟙 S) ≫ prod.snd)) (prod.map (prod.fst : U ⨯ S ⟶ U) (𝟙 S)) (𝟙 _) ?_).trans
        (B.map_id _)
      rw [lm, Category.id_comp, prod.map_snd, Category.comp_id]
      exact Limits.prod.hom_ext (by rw [prod.lift_fst, Category.id_comp]) (by rw [prod.lift_snd, Category.id_comp])
    rw [prod.map_fst, ← Category.assoc, h1, Category.assoc, h2]
    exact (Category.comp_id _).symm
  apply fam_ext
  intro U t
  rw [key h, key h', hh]

theorem fam_surj {A B : Pᵒᵖ ⥤ CommRingCat.{w}} {S T : P} (g : Family A B (T ⨯ S)) :
    ∃ h : Family A (pb B S) T, ∀ (U : P) (s : U ⟶ T ⨯ S),
      h.app (s ≫ prod.fst) ≫ (pe B S).app (s ≫ prod.snd) = g.app s := by
  refine ⟨⟨fun {U} t => (A.map (prod.fst : U ⨯ S ⟶ U).op ≫ g.app (prod.map t (𝟙 S)) : A.obj (op U) ⟶ B.obj (op (U ⨯ S))), ?_⟩, ?_⟩
  · intro U U' k t
    show A.map k.op ≫ A.map (prod.fst : U' ⨯ S ⟶ U').op ≫ g.app (prod.map (k ≫ t) (𝟙 S)) =
      (A.map (prod.fst : U ⨯ S ⟶ U).op ≫ g.app (prod.map t (𝟙 S))) ≫ B.map (prod.map k (𝟙 S)).op
    have h1 := g.nat (prod.map k (𝟙 S)) (prod.map t (𝟙 S))
    have h2 : prod.map k (𝟙 S) ≫ prod.map t (𝟙 S) = prod.map (k ≫ t) (𝟙 S) := by
      rw [prod.map_map, Category.comp_id]
    rw [Category.assoc, ← h1, h2, ← Category.assoc, ← Category.assoc, bm A _ _ _ rfl, bm A _ _ _ rfl, prod.map_fst]
  · intro U s
    show (A.map (prod.fst : U ⨯ S ⟶ U).op ≫ g.app (prod.map (s ≫ prod.fst) (𝟙 S))) ≫
      B.map (prod.lift (𝟙 U) (s ≫ prod.snd)).op = g.app s
    have h1 := g.nat (prod.lift (𝟙 U) (s ≫ prod.snd)) (prod.map (s ≫ prod.fst) (𝟙 S))
    have h2 : prod.lift (𝟙 U) (s ≫ prod.snd) ≫ prod.map (s ≫ prod.fst) (𝟙 S) = s := by
      rw [lm, Category.id_comp]
      exact Limits.prod.hom_ext (by rw [prod.lift_fst]) (by rw [prod.lift_snd])
    rw [Category.assoc, ← h1, h2, ← Category.assoc, bm A _ _ _ (prod.lift_fst _ _), op_id, A.map_id, Category.id_comp]

theorem ring_powers (Q : (Pᵒᵖ ⥤ CommRingCat.{w}) → Prop)
    (hQ : ∀ (B : Pᵒᵖ ⥤ CommRingCat.{w}) (S : P), Q B → Q ((prod.functor.flip.obj S).op ⋙ B)) :
    HasPowers P (RingObj P Q) := by
  intro B S
  refine ⟨⟨_, hQ B.1 S B.2⟩, pe B.1 S, ?_⟩
  intro A T
  constructor
  · intro h h' hh
    exact fam_inj h h' fun U s => congrArg (fun k : Family A.1 B.1 (T ⨯ S) => k.app s) hh
  · intro g
    obtain ⟨h, hh⟩ := fam_surj (A := A.1) (B := B.1) g
    exact ⟨h, fam_ext _ _ hh⟩

end rings

/-- the trivial enriched category -/
abbrev triv : Enriched.{1, 0, 0, 0} Type PUnit.{1} where
  Hom _ _ := (Functor.const _).obj PUnit.{1}
  one _ _ := PUnit.unit
  comp _ _ := PUnit.unit
  res_one _ _ _ _ := rfl
  res_comp _ _ _ := rfl
  one_comp _ := rfl
  comp_one _ := rfl
  assoc _ _ _ := rfl

/-- a presheaf is a functor on the trivial category -/
def ofPsh (X : Typeᵒᵖ ⥤ Type) : @PresheafFunctor.{1, 0, 0, 0, 0} Type _ PUnit.{1} triv :=
  letI := triv
  { obj := fun _ => X
    act := fun _ x => x
    res_act := fun _ _ _ => rfl
    one_act := fun _ => rfl
    comp_act := fun _ _ _ => rfl }

/-- reflexive relations -/
def Rel : Typeᵒᵖ ⥤ Type where
  obj S := {r : S.unop → S.unop → Prop // ∀ s, r s s}
  map f := TypeCat.ofHom fun r => ⟨fun a b => r.1 (f.unop a) (f.unop b), fun s => r.2 _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem third : ∃ (P : Type 1) (_ : Category.{0} P) (_ : HasFiniteProducts P) (C : Type) (_ : Enriched.{1, 0, 0, 0} P C)
      (F G : PresheafFunctor.{1, 0, 0, 0, 0} P C), HasPowers P C ∧
      Nonempty ((restriction P C).obj F ≅ (restriction P C).obj G) ∧ IsEmpty (F ≅ G) := by
  letI := triv
  refine ⟨Type, inferInstance, inferInstance, PUnit.{1}, triv, ofPsh ((Functor.const _).obj PUnit.{1}), ofPsh Rel, ?_, ?_, ?_⟩
  · intro B S
    refine ⟨B, PUnit.unit, fun A T => ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩⟩
  · have hs : ∀ a b : (⊤_ Type), a = b := by
      intro a b
      exact (Types.isTerminalEquivUnique _ terminalIsTerminal).instSubsingleton.elim a b
    have hR : ∀ a b : Rel.obj (op (⊤_ Type)), a = b := by
      intro a b
      apply Subtype.ext
      funext x y
      obtain rfl := hs x y
      exact propext ⟨fun _ => b.2 _, fun _ => a.2 _⟩
    let r0 : Rel.obj (op (⊤_ Type)) := ⟨fun _ _ => True, fun _ => trivial⟩
    refine ⟨NatIso.ofComponents (fun A => Equiv.toIso (X := PUnit.{1}) (Y := Rel.obj (op (⊤_ Type)))
      ⟨fun _ => r0, fun _ => PUnit.unit, fun _ => rfl, fun _ => hR _ _⟩) ?_⟩
    intro A B f
    ext x
    exact hR _ _
  · refine ⟨fun i => ?_⟩
    have h1 : ∀ x : Rel.obj (op Bool), PresheafNatTrans.app i.hom (A := PUnit.unit) (S := Bool)
        (PresheafNatTrans.app i.inv (A := PUnit.unit) (S := Bool) x) = x := by
      intro x
      have := i.inv_hom_id
      exact congrArg (fun k : PresheafNatTrans _ _ (ofPsh Rel) (ofPsh Rel) => k.app (A := PUnit.unit) (S := Bool) x) this
    have h2 := (h1 ⟨fun _ _ => True, fun _ => trivial⟩).symm.trans (h1 ⟨fun a b => a = b, fun _ => rfl⟩)
    have h3 := congrFun (congrFun (congrArg Subtype.val h2) true) false
    simp at h3

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_507650.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro P _ _ C _ hC
    exact OMA_Helpers.first hC
  · intro P _ _ Q hQ
    exact OMA_Helpers.ring_powers Q hQ
  · exact OMA_Helpers.third
