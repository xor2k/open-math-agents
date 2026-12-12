import OMAStatements.S_mo_313236
open CategoryTheory CategoryTheory.Limits Topology OMA.S_mo_313236
universe u
namespace Construction
noncomputable section
open Set
open TopologicalSpace
universe v
variable {A : Type u} [t : TopologicalSpace A]

lemma probe (K : CompHaus.{u}) (g : C(K,A)) :
    Continuous[inferInstance, compactlyGenerated.{u} A] g := by
  unfold compactlyGenerated
  have hh := @Continuous.comp _ _ _ _ _ (compactlyGenerated.{u} A) _ _ (continuous_coinduced_rng (f := fun q : Σ i : (Σ S : CompHaus.{u}, C(S,A)), ↥i.1 => q.1.2 q.2)) (continuous_sigmaMk (σ := fun i : Σ S : CompHaus.{u}, C(S,A) => ↥i.1) (i := (⟨K,g⟩ : Σ S : CompHaus.{u}, C(S,A))))
  exact hh

lemma forgetK : Continuous[compactlyGenerated.{u} A,t] (id : A → A) :=
  continuous_from_compactlyGenerated _ (fun _ g => g.continuous)

lemma closedK (s : Set A) (h : ∀ (K : CompHaus.{u}) (g : C(K,A)), IsClosed (g ⁻¹' s)) :
    IsClosed[compactlyGenerated.{u} A] s := by
  rw [compactlyGenerated, isClosed_coinduced, isClosed_sigma_iff]
  exact fun i => h i.1 i.2

lemma genK : @CompactlyGeneratedSpace A (compactlyGenerated.{u} A) := by
  refine @uCompactlyGeneratedSpace_of_isClosed A (compactlyGenerated.{u} A) ?_
  exact fun s h => closedK s fun K g => h K (@ContinuousMap.mk K A _ (compactlyGenerated.{u} A) g (probe K g))

lemma whClosed (X : BasedCGWH.{u}) (K : CompHaus.{u}) (f : C(K,X.toTop)) :
    IsClosedMap f := by
  intro s hs
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs.isCompact
  rw [← Subtype.range_coe (s := s), ← range_comp]
  exact X.isWeakHausdorff (CompHaus.of s) ⟨_, f.continuous.comp continuous_subtype_val⟩

lemma reg (B : Type u) [TopologicalSpace B] [CompactSpace B] [T2Space B] : RegularSpace B := inferInstance

lemma graph (X : BasedCGWH.{u}) (K : CompHaus.{u}) (f : C(K,X.toTop)) :
    IsClosed {p : K × X.toTop | f p.1 = p.2} := by
  have ht (x : X.toTop) : IsClosed ({x} : Set X.toTop) := by
    rw [← Set.range_const (ι := ULift.{u} Unit)]
    exact X.isWeakHausdorff (CompHaus.of (ULift.{u} Unit)) (ContinuousMap.const _ x)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨k,x⟩ (hx : f k ≠ x)
  have : RegularSpace K := reg K
  obtain ⟨s,hs,hc,he⟩ := exists_mem_nhds_isClosed_subset
    (((ht x).preimage f.continuous).isOpen_compl.mem_nhds hx)
  have hn : x ∈ (f '' s)ᶜ := fun ⟨a,ha,e⟩ => he ha e
  exact Filter.mem_of_superset (prod_mem_nhds hs
    (((whClosed X K f) s hc).isOpen_compl.mem_nhds hn))
    (fun p hp e => hp.2 ⟨p.1,hp.1,e⟩)

lemma wh {I : Type v} (X : I → BasedCGWH.{u}) (p : ∀ i, A → (X i).toTop)
    (hp : ∀ i, Continuous (p i)) (inj : ∀ a b, (∀ i, p i a = p i b) → a = b)
    (K : CompHaus.{u}) (f : C(K,A)) : IsClosed (range f) := by
  have h : IsClosed (⋂ i, {q : K × A | p i (f q.1) = p i q.2}) :=
    isClosed_iInter fun i => (graph (X i) K ⟨_, (hp i).comp f.continuous⟩).preimage
      (continuous_fst.prodMk ((hp i).comp continuous_snd))
  convert isClosedMap_snd_of_compactSpace _ h using 1
  ext a
  exact ⟨fun ⟨k,e⟩ => ⟨(k,a),mem_iInter.mpr fun i => congrArg (p i) e,rfl⟩,
    fun ⟨q,hq,e⟩ => ⟨q.1,(inj _ _ (mem_iInter.mp hq)).trans e⟩⟩

section
variable {I : Type v} {B : Type u} (X : I → BasedCGWH.{u}) (p : ∀ i, B → (X i).toTop)
abbrev raw := induced (fun b i => p i b) inferInstance

abbrev top : TopologicalSpace B :=
  let := raw X p
  compactlyGenerated.{u} B

lemma coord (i : I) : Continuous[top X p, inferInstance] (p i) := by
  let := raw X p
  have h : Continuous (p i) := (continuous_apply i).comp
    (continuous_induced_dom (f := fun b i => p i b))
  exact @Continuous.comp _ B _ (top X p) (raw X p) _ id (p i) h forgetK

lemma into [CompactlyGeneratedSpace A] (f : A → B) (h : ∀ i, Continuous (p i ∘ f)) :
    Continuous[inferInstance,top X p] f := by
  let := raw X p
  have hf : Continuous f := continuous_induced_rng.mpr (continuous_pi h)
  have hp := fun (K : CompHaus.{u}) (g : C(K,A)) => probe K (⟨_,hf.comp g.continuous⟩ : C(K,B))
  let := top X p
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro K g
  exact hp K g

def space (b : B) (inj : ∀ a b, (∀ i, p i a = p i b) → a = b) : BasedCGWH.{u} :=
  let := top X p
  { toTop := TopCat.of B
    basepoint := b
    isCompactlyGenerated := @genK B (raw X p)
    isWeakHausdorff := wh X p (coord X p) inj }
end

abbrev IP := InclusionPrespectrum.{u}
abbrev L (X : IP.{u}) (n : ℕ) := (X.obj.level n).toTop
def d (X : IP.{u}) (n : ℕ) (x : L X n) (z : Circle) : L X (n+1) :=
  (X.obj.adjointMap n x).eval z

lemma lext {X : BasedCGWH.{u}} {a b : LoopSpace X} (h : ∀ z, a.eval z = b.eval z) :
    a = b := Subtype.ext (ContinuousMap.ext h)

lemma dinj (X : IP.{u}) (n : ℕ) {x y : L X n} (h : ∀ z, d X n x z = d X n y z) : x = y :=
  (X.property n).injective (lext h)

lemma ev {X : BasedCGWH.{u}} {f : A → LoopSpace X} (h : Continuous f) :
    Continuous (fun q : A × Circle => (f q.1).eval q.2) := by
  have hh : Continuous (fun a => (f a).val) := by
    have hg : Continuous (fun a => (show {g : C(Circle,X.toTop) // g 1 = X.basepoint} from f a)) :=
      @Continuous.comp _ _ _ _ (compactlyGenerated.{u} {g : C(Circle,X.toTop) // g 1 = X.basepoint}) _ f id (forgetK (A := {g : C(Circle,X.toTop) // g 1 = X.basepoint})) h
    exact continuous_subtype_val.comp hg
  exact (hh.comp continuous_fst).eval continuous_snd

lemma loopCont {X : BasedCGWH.{u}} (K : CompHaus.{u}) (f : K → LoopSpace X)
    (h : Continuous (fun q : K × Circle => (f q.1).eval q.2)) : Continuous f := by
  have hh : Continuous (fun a => (show {g : C(Circle,X.toTop) // g 1 = X.basepoint} from f a)) :=
    (ContinuousMap.curry (⟨_,h⟩ : C(K × Circle,X.toTop))).continuous.subtype_mk _
  exact probe K ⟨_,hh⟩

lemma cg (B : Type u) [TopologicalSpace B] [CompactSpace B] [T2Space B] :
    CompactlyGeneratedSpace B := by
  apply uCompactlyGeneratedSpace_of_isClosed
  exact fun s h => h (CompHaus.of B) (ContinuousMap.id _)

lemma cgprod (B : Type u) [TopologicalSpace B] [CompactSpace B] [T2Space B] :
    CompactlyGeneratedSpace (B × Circle) := cg _

variable {I : Type v} {X : I → IP.{u}}
abbrev Vec (X : I → IP.{u}) (n : ℕ) := ∀ i, L (X i) n
def step (n : ℕ) (x : Vec X n) (z : Circle) : Vec X (n+1) := fun i => d (X i) n (x i) z
def base (X : I → IP.{u}) (n : ℕ) : Vec X n := fun i => ((X i).obj.level n).basepoint

structure Sys (X : I → IP.{u}) where
  S : ∀ n, Set (Vec X n)
  sm : ∀ n, Small.{u} (S n)
  b : ∀ n, base X n ∈ S n
  fw : ∀ n x, x ∈ S n → ∀ z, step n x z ∈ S (n+1)
  bw : ∀ n x, (∀ z, step n x z ∈ S (n+1)) → x ∈ S n

namespace Sys
variable (D : Sys X)
abbrev B (n : ℕ) := @Shrink.{u} (D.S n) (D.sm n)
def e (n : ℕ) : D.B n ≃ D.S n := (@equivShrink.{u} (D.S n) (D.sm n)).symm
def p (n : ℕ) (i : I) (a : D.B n) : L (X i) n := (D.e n a).val i
lemma ext (n : ℕ) (a b : D.B n) (h : ∀ i, D.p n i a = D.p n i b) : a = b :=
  (D.e n).injective (Subtype.ext (funext h))
def pack (n : ℕ) (x : Vec X n) (h : x ∈ D.S n) : D.B n := (D.e n).symm ⟨x,h⟩
lemma proj (n : ℕ) (x : Vec X n) (h : x ∈ D.S n) (i : I) :
    D.p n i (D.pack n x h) = x i := by unfold p pack; rw [Equiv.apply_symm_apply]
def Y (n : ℕ) := space (fun i => (X i).obj.level n) (D.p n)
  (D.pack n _ (D.b n)) (D.ext n)
abbrev T (n : ℕ) := (D.Y n).toTop
lemma pc (n : ℕ) (i : I) : @Continuous (D.T n) (L (X i) n) (D.T n).str _ (D.p n i) :=
  coord (fun i => (X i).obj.level n) (D.p n) i
lemma ic [CompactlyGeneratedSpace A] (n : ℕ) (f : A → D.T n)
    (h : ∀ i, Continuous (fun a => D.p n i (f a))) : Continuous f :=
  into (fun i => (X i).obj.level n) (D.p n) f h

def act (n : ℕ) (a : D.T n) (z : Circle) : D.T (n+1) :=
  D.pack _ _ (D.fw n _ (D.e n a).property z)
lemma pa (n : ℕ) (a : D.T n) (z : Circle) (i : I) :
    D.p (n+1) i (D.act n a z) = d (X i) n (D.p n i a) z :=
  D.proj _ _ _ _
lemma pb (n : ℕ) (i : I) : D.p n i (D.Y n).basepoint = ((X i).obj.level n).basepoint :=
  D.proj _ _ _ _

lemma ac (n : ℕ) (K : CompHaus.{u}) (g : C(K,D.T n)) :
    Continuous (fun q : K × Circle => D.act n (g q.1) q.2) := by
  have := cgprod K
  apply D.ic
  intro i
  simp only [pa]
  exact ev (((X i).obj.adjointMap n).continuous.comp ((D.pc n i).comp g.continuous))

def adj (n : ℕ) : C(D.T n, LoopSpace (D.Y (n+1))) := by
  have ha (a : D.T n) : Continuous (D.act n a) := by
    let K := CompHaus.of (ULift.{u} Unit)
    exact (D.ac n K (ContinuousMap.const _ a)).comp
      ((continuous_const (y := (⟨()⟩ : ULift.{u} Unit))).prodMk continuous_id)
  have ho (a : D.T n) : D.act n a 1 = (D.Y (n+1)).basepoint := by
    apply D.ext
    intro i
    rw [pa,pb]
    exact ((X i).obj.adjointMap n _).property
  refine ⟨fun a => ⟨⟨_,ha a⟩,ho a⟩,?_⟩
  have := (D.Y n).isCompactlyGenerated
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  exact fun K g => loopCont K _ (D.ac n K g)

def spec : Prespectrum.{u} where
  level := D.Y
  adjointMap := D.adj
  adjointMap_basepoint n z := by
    change D.act n _ _ = _
    apply D.ext
    intro i
    rw [pa,pb,pb]
    exact (X i).obj.adjointMap_basepoint n z

def post (n : ℕ) (i : I) (l : LoopSpace (D.Y n)) : LoopSpace ((X i).obj.level n) :=
  ⟨⟨fun z => D.p n i (l.eval z), (D.pc n i).comp l.val.continuous⟩,
    (congrArg (D.p n i) l.property).trans (D.pb n i)⟩

lemma test (n : ℕ) (l : LoopSpace (D.Y (n+1))) :
    l ∈ range (D.adj n) ↔ ∀ i, D.post (n+1) i l ∈ range ((X i).obj.adjointMap n) := by
  constructor
  · rintro ⟨a,rfl⟩ i
    exact ⟨D.p n i a,lext fun z => (D.pa n a z i).symm⟩
  · intro h
    choose x hx using h
    have he (z : Circle) : step (X := X) n x z = (D.e _ (l.eval z)).val :=
      funext fun i => congrArg (fun w : LoopSpace ((X i).obj.level (n+1)) => w.eval z) (hx i)
    have hm := D.bw n x fun z => he z ▸ (D.e _ (l.eval z)).property
    refine ⟨D.pack n x hm,lext fun z => D.ext _ _ _ fun i => ?_⟩
    change D.p _ i (D.act n _ z) = _
    erw [pa,proj]
    exact congrFun (he z) i

lemma pull (n : ℕ) (K : CompHaus.{u}) (g : C(K,LoopSpace (D.Y (n+1)))) :
    IsClosed (g ⁻¹' range (D.adj n)) := by
  have hc (i : I) : Continuous (D.post (n+1) i ∘ g) :=
    loopCont K _ ((D.pc _ i).comp (ev g.continuous))
  have he : g ⁻¹' range (D.adj n) =
      ⋂ i, (D.post (n+1) i ∘ g) ⁻¹' range ((X i).obj.adjointMap n) := by
    ext k
    rw [mem_iInter]
    exact D.test n (g k)
  rw [he]
  exact isClosed_iInter fun i => ((X i).property n).isClosed_range.preimage (hc i)

lemma inverse (n : ℕ) (K : CompHaus.{u}) (f : K → D.T n)
    (h : Continuous (D.adj n ∘ f)) : Continuous f := by
  have := cg K
  apply D.ic
  intro i
  apply ((X i).property n).isEmbedding.continuous_iff.mpr
  apply loopCont K
  change Continuous (fun q : K × Circle => d (X i) n (D.p n i (f q.1)) q.2)
  simp_rw [← pa]
  exact (D.pc _ i).comp (ev h)

lemma emb (n : ℕ) : IsClosedEmbedding (D.adj n) := by
  have hi : Function.Injective (D.adj n) := by
    intro a b h
    apply D.ext
    intro i
    apply dinj
    intro z
    rw [← pa,← pa]
    exact congrArg (fun w : LoopSpace (D.Y (n+1)) => D.p _ i (w.eval z)) h
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (D.adj n).continuous hi ?_
  intro s hs
  apply closedK (A := {g : C(Circle,(D.Y (n+1)).toTop) // g 1 = (D.Y (n+1)).basepoint})
  intro K g
  let G : C(K,LoopSpace (D.Y (n+1))) := ⟨_,probe K g⟩
  let R := G ⁻¹' range (D.adj n)
  have hr : IsClosed R := D.pull n K G
  have : CompactSpace R := isCompact_iff_compactSpace.mp hr.isCompact
  have hex (r : R) : ∃ a, D.adj n a = G r := r.property
  choose f hf using hex
  have hc : Continuous f := D.inverse n (CompHaus.of R) f (by
    rw [show D.adj n ∘ f = G ∘ Subtype.val from funext hf]
    exact G.continuous.comp continuous_subtype_val)
  convert hr.isClosedMap_subtype_val _ (hs.preimage hc) using 1
  ext k
  constructor
  · rintro ⟨a,ha,he⟩
    let r : R := ⟨k,a,he⟩
    exact ⟨r,show f r ∈ s from (hi ((hf r).trans he.symm)).symm ▸ ha,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨f r,hr,hf r⟩

def obj : IP.{u} := ⟨D.spec,D.emb⟩

end Sys
def app {U V : IP.{u}} (f : U ⟶ V) (n : ℕ) : C(L U n,L V n) :=
  Prespectrum.Hom.component f.hom n
lemma appb {U V : IP.{u}} (f : U ⟶ V) (n : ℕ) :
    app f n (U.obj.level n).basepoint = (V.obj.level n).basepoint :=
  Prespectrum.Hom.component_basepoint f.hom n
lemma appd {U V : IP.{u}} (f : U ⟶ V) (n : ℕ) (x : L U n) (z : Circle) :
    app f (n+1) (d U n x z) = d V n (app f n x) z :=
  Prespectrum.Hom.commutes f.hom n x z
lemma homext {U V : IP.{u}} {f g : U ⟶ V} (h : ∀ n x, app f n x = app g n x) : f = g := by
  have he : (fun n => app f n) = (fun n => app g n) := funext fun n => ContinuousMap.ext (h n)
  apply ObjectProperty.hom_ext
  suffices ∀ a b : Prespectrum.Hom U.obj V.obj, a.component = b.component → a = b from
    this f.hom g.hom he
  rintro ⟨a,_,_⟩ ⟨b,_,_⟩ (h : a = b)
  cases h
  rfl

namespace Sys
variable (D : Sys X)
def π (i : I) : D.obj ⟶ X i := ObjectProperty.homMk
  (show Prespectrum.Hom D.spec (X i).obj from
    ⟨fun n => ⟨D.p n i,D.pc n i⟩,fun n => D.pb n i,fun n a z => D.pa n a z i⟩)

def lift (U : IP.{u}) (f : ∀ i, U ⟶ X i)
    (h : ∀ n x, (fun i => app (f i) n x) ∈ D.S n) : U ⟶ D.obj := by
  let g (n : ℕ) (x : L U n) : D.T n := D.pack n _ (h n x)
  have he (n : ℕ) (x : L U n) (i : I) : D.p n i (g n x) = app (f i) n x :=
    D.proj n _ _ i
  have hc (n : ℕ) : Continuous (g n) := by
    have := (U.obj.level n).isCompactlyGenerated
    apply D.ic
    intro i
    simp only [he]
    exact (app (f i) n).continuous
  apply ObjectProperty.homMk
  refine (show Prespectrum.Hom U.obj D.spec from ⟨fun n => ⟨_,hc n⟩,?_,?_⟩)
  · intro n
    apply D.ext
    intro i
    exact (he n _ i).trans ((appb _ _).trans (D.pb n i).symm)
  · intro n x z
    apply D.ext
    intro i
    change D.p _ i (g _ (d U n x z)) = D.p _ i (D.act n (g n x) z)
    rw [he,appd,pa,he]

lemma fac (U : IP.{u}) (f : ∀ i, U ⟶ X i)
    (h : ∀ n x, (fun i => app (f i) n x) ∈ D.S n) (i : I) :
    D.lift U f h ≫ D.π i = f i :=
  homext fun n x => D.proj n _ (h n x) i

lemma joint {U : IP.{u}} {f g : U ⟶ D.obj} (h : ∀ i, f ≫ D.π i = g ≫ D.π i) : f = g :=
  homext fun n x => D.ext n _ _ fun i => congrArg (fun k => app k n x) (h i)
end Sys

variable {J : Type u} [SmallCategory J] (F : J ⥤ IP.{u})
def limSys : Sys F.obj where
  S n := {x | ∀ (i j : J) (f : i ⟶ j), app (F.map f) n (x i) = x j}
  sm _ := inferInstance
  b n _ _ f := appb (F.map f) n
  fw n x h z i j f := (appd (F.map f) n (x i) z).trans
    (congrArg (fun a => d (F.obj j) n a z) (h i j f))
  bw n x h i j f := dinj _ _ fun z => (appd (F.map f) n (x i) z).symm.trans (h z i j f)

def cone : Cone F where
  pt := (limSys F).obj
  π :=
    { app := (limSys F).π
      naturality := by
        intro i j f
        rw [Functor.const_obj_map]
        exact homext fun n x => (((limSys F).e n x).property i j f).symm }

lemma lim : HasLimit F := by
  let D := limSys F
  have h (s : Cone F) (n : ℕ) (x : L s.pt n) : (fun i => app (s.π.app i) n x) ∈ D.S n :=
    fun i j f => congrArg (fun k => app k n x) (s.w f)
  refine ⟨⟨cone F,⟨fun s => D.lift _ s.π.app (h s),fun s i => D.fac _ _ (h s) i,?_⟩⟩⟩
  intro s m hm
  exact D.joint fun i => (hm i).trans (D.fac _ _ (h s) i).symm

abbrev targets (F : J ⥤ IP.{u}) (c : Cocone F) := c.pt
abbrev V (n : ℕ) := Vec (targets F) n
abbrev Gen (n : ℕ) := Option (Σ j, L (F.obj j) n)
def gen (n : ℕ) (a : Gen F n) : V F n := match a with
  | none => base _ n
  | some a => fun c => app (c.ι.app a.1) n a.2

def Span (n : ℕ) (x : V F n) : Prop :=
  ∀ P : ∀ m, V F m → Prop,
    (∀ m a, P m (gen F m a)) →
    (∀ m y, (∀ z, P (m+1) (step m y z)) → P m y) → P n x

lemma leaf (n : ℕ) (a : Gen F n) : Span F n (gen F n a) := fun _ h _ => h n a
lemma branch (n : ℕ) (x : V F n) (h : ∀ z, Span F (n+1) (step n x z)) :
    Span F n x := fun P a b => b n x fun z => h z P a b

lemma nextGen (n : ℕ) (a : Gen F n) (z : Circle) :
    ∃ b, step n (gen F n a) z = gen F (n+1) b := by
  cases a with
  | none => exact ⟨none, funext fun c => c.pt.obj.adjointMap_basepoint n z⟩
  | some a => exact ⟨some ⟨a.1,d (F.obj a.1) n a.2 z⟩,
      funext fun c => (appd (c.ι.app a.1) n a.2 z).symm⟩

lemma forward (n : ℕ) (x : V F n) (h : Span F n x) :
    ∀ z, Span F (n+1) (step n x z) := by
  apply h (fun m y => ∀ z, Span F (m+1) (step m y z))
  · intro m a z
    obtain ⟨b,e⟩ := nextGen F m a z
    rw [e]
    exact leaf F _ b
  · intro m y ih z
    exact branch F _ _ (ih z)

def code : List Circle → ∀ n, V F n → (Σ m, Gen F m) → Prop
  | [], n, x, a => (⟨n,x⟩ : Σ m, V F m) = ⟨a.1,gen F a.1 a.2⟩
  | z :: zs, n, x, a => code zs (n+1) (step n x z) a

lemma size (n : ℕ) : Small.{u} {x : V F n // Span F n x} := by
  let enc := fun (x : {x : V F n // Span F n x}) l => code F l n x.val
  apply small_of_injective (f := enc)
  intro x y he
  apply Subtype.ext
  refine x.property (fun m a => ∀ b, (∀ l, code F l m a = code F l m b) → a = b)
    ?_ ?_ y.val (congrFun he)
  · intro m a b hb
    have e : code F [] m b ⟨m,a⟩ := (hb []) ▸ (show code F [] m (gen F m a) ⟨m,a⟩ from rfl)
    change (⟨m,b⟩ : Σ k, V F k) = ⟨m,gen F m a⟩ at e
    exact (Sigma.mk.inj e).2.symm.eq
  · intro m a ih b hb
    funext c
    exact dinj c.pt m fun z => congrFun (ih z (step m b z) fun l => hb (z :: l)) c

def colSys : Sys (targets F) where
  S n := {x | Span F n x}
  sm := size F
  b n := leaf F n none
  fw := forward F
  bw := branch F

def inc (j : J) : F.obj j ⟶ (colSys F).obj :=
  (colSys F).lift _ (fun c => c.ι.app j) (fun n x => leaf F n (some ⟨j,x⟩))

lemma incFac (j : J) (c : Cocone F) : inc F j ≫ (colSys F).π c = c.ι.app j :=
  (colSys F).fac _ (fun c => c.ι.app j) (fun n x => leaf F n (some ⟨j,x⟩)) c

def cocone : Cocone F where
  pt := (colSys F).obj
  ι :=
    { app := inc F
      naturality := by
        intro i j f
        change F.map f ≫ inc F j = inc F i ≫ 𝟙 (colSys F).obj
        rw [Category.comp_id]
        apply (colSys F).joint
        intro c
        rw [Category.assoc,incFac,incFac,c.w] }

lemma unique (c : Cocone F) (f : (colSys F).obj ⟶ c.pt)
    (h : ∀ j, inc F j ≫ f = c.ι.app j) : f = (colSys F).π c := by
  let D := colSys F
  let P (n : ℕ) (a : V F n) := ∀ x : L D.obj n, (D.e n x).val = a → app f n x = a c
  have hg (n : ℕ) (a : Gen F n) : P n (gen F n a) := by
    intro x hx
    cases a with
    | none =>
      have he : x = (D.obj.obj.level n).basepoint :=
        D.ext n _ _ fun i => (congrFun hx i).trans (D.pb n i).symm
      rw [he]
      exact appb f n
    | some a =>
      have he : x = app (inc F a.1) n a.2 :=
        D.ext n _ _ fun i => (congrFun hx i).trans
          (congrArg (fun k => app k n a.2) (incFac F a.1 i)).symm
      rw [he]
      exact congrArg (fun k => app k n a.2) (h a.1)
  have hb (n : ℕ) (a : V F n) (ih : ∀ z, P (n+1) (step n a z)) : P n a := by
    intro x hx
    apply dinj c.pt n
    intro z
    rw [← appd]
    apply ih z
    funext i
    exact (D.pa n x z i).trans (congrArg (fun b => d (targets F i) n b z) (congrFun hx i))
  apply homext
  intro n x
  have hs : Span F n (D.e n x).val := (D.e n x).property
  exact hs P hg hb x rfl

lemma colim : HasColimit F := by
  refine ⟨⟨cocone F,⟨fun c => (colSys F).π c,fun c j => incFac F j c,?_⟩⟩⟩
  exact fun c f h => unique F c f h

end
end Construction

theorem OMA.solution : type_of% @OMA.S_mo_313236.main := by
  constructor
  · exact ⟨fun _ _ => ⟨fun F => Construction.lim F⟩⟩
  · exact ⟨fun _ _ => ⟨fun F => Construction.colim F⟩⟩
