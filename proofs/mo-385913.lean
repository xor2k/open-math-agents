import OMAStatements.S_mo_385913
import Mathlib

open CategoryTheory Opposite

namespace OMA_Helpers
open OMA.S_mo_385913

variable {C : Type 1} [Category.{0} C] {K : GrothendieckTopology C} {G : Cᵒᵖ ⥤ CommGrpCat.{1}}

theorem iso_ext {P Q : Torsor K G} {T : C} {x y : IsoOver P Q T}
    (h : ∀ U f p, x.app U f p = y.app U f p) : x = y := by
  have h' : x.app = y.app := by funext U f p; exact h U f p
  rcases x with ⟨_, _, _, _⟩
  rcases y with ⟨_, _, _, _⟩
  cases h'
  rfl

theorem act_inj (Q : Torsor K G) {U : C} {g h : G.obj (op U)} {p : Q.sec.obj (op U)}
    (e : Q.act g p = Q.act h p) : g = h :=
  (Q.simplyTransitive p (Q.act h p)).unique e rfl

theorem map_comp' (F : Cᵒᵖ ⥤ Type 1) {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (p : F.obj (op U)) :
    F.map g.op (F.map f.op p) = F.map (g ≫ f).op p := by
  simp

theorem sep {F : Cᵒᵖ ⥤ Type 1} (hF : Presieve.IsSheaf K F) {U : C} {R : Sieve U} (hR : R ∈ K U)
    {a b : F.obj (op U)} (h : ∀ (V : C) (k : V ⟶ U), R k → F.map k.op a = F.map k.op b) : a = b :=
  (hF R hR).isSeparatedFor.ext (fun V k hk => h V k hk)

theorem bij {P Q : Torsor K G} {T : C}
    (app : ∀ U : C, (U ⟶ T) → P.sec.obj (op U) → Q.sec.obj (op U))
    (map_app : ∀ (U V : C) (h : V ⟶ U) (f : U ⟶ T) (p : P.sec.obj (op U)),
      Q.sec.map h.op (app U f p) = app V (h ≫ f) (P.sec.map h.op p))
    (app_act : ∀ (U : C) (f : U ⟶ T) (g : G.obj (op U)) (p : P.sec.obj (op U)),
      app U f (P.act g p) = Q.act g (app U f p)) (U : C) (f : U ⟶ T) :
    Function.Bijective (app U f) := by
  have inj : ∀ (U : C) (f : U ⟶ T), Function.Injective (app U f) := by
    intro U f p p' h
    obtain ⟨g, hg, _⟩ := P.simplyTransitive p p'
    subst hg
    rw [app_act] at h
    have : g = 1 := act_inj Q (h.symm.trans (Q.one_act _).symm)
    rw [this, P.one_act]
  refine ⟨inj U f, fun q => ?_⟩
  obtain ⟨R, hR, hne⟩ := P.locallyNonempty U
  have hs : ∀ (V : C) (k : V ⟶ U), R k → ∃ p, app V (k ≫ f) p = Q.sec.map k.op q := by
    intro V k hk
    obtain ⟨p0⟩ := hne k hk
    obtain ⟨g, hg, _⟩ := Q.simplyTransitive (app V (k ≫ f) p0) (Q.sec.map k.op q)
    exact ⟨P.act g p0, by rw [app_act]; exact hg⟩
  choose s hs using hs
  obtain ⟨p, hp, _⟩ := P.isSheaf R hR (fun V k hk => s V k hk) (by
    intro Y1 Y2 Z g1 g2 f1 f2 h1 h2 e
    apply inj Z (g1 ≫ f1 ≫ f)
    have e' : g1 ≫ f1 ≫ f = g2 ≫ f2 ≫ f := by rw [← Category.assoc, e, Category.assoc]
    rw [← map_app, hs]
    rw [e', ← map_app, hs, map_comp', map_comp', e])
  refine ⟨p, sep Q.isSheaf hR fun V k hk => ?_⟩
  rw [map_app, ← hs V k hk]
  exact congrArg _ (hp k hk)

/-- constructor without bijectivity -/
def mkIso {P Q : Torsor K G} {T : C}
    (app : ∀ U : C, (U ⟶ T) → P.sec.obj (op U) → Q.sec.obj (op U))
    (map_app : ∀ (U V : C) (h : V ⟶ U) (f : U ⟶ T) (p : P.sec.obj (op U)),
      Q.sec.map h.op (app U f p) = app V (h ≫ f) (P.sec.map h.op p))
    (app_act : ∀ (U : C) (f : U ⟶ T) (g : G.obj (op U)) (p : P.sec.obj (op U)),
      app U f (P.act g p) = Q.act g (app U f p)) : IsoOver P Q T :=
  ⟨app, bij app map_app app_act, map_app, app_act⟩

theorem act_comm (Q : Torsor K G) {U : C} (g h : G.obj (op U)) (p : Q.sec.obj (op U)) :
    Q.act g (Q.act h p) = Q.act h (Q.act g p) := by
  rw [← Q.mul_act, mul_comm, Q.mul_act]

theorem gmap_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (p : G.obj (op U)) :
    G.map g.op (G.map f.op p) = G.map (g ≫ f).op p := by
  simp

/-- the action on isomorphisms -/
def actIso (P Q : Torsor K G) {T : C} (g : G.obj (op T)) (φ : IsoOver P Q T) : IsoOver P Q T :=
  mkIso (fun U f p => Q.act (G.map f.op g) (φ.app U f p))
    (by intro U V h f p; rw [Q.map_act, φ.map_app, gmap_comp])
    (by intro U f g' p; rw [φ.app_act, act_comm])

theorem isom_sheaf (P Q : Torsor K G) : Presieve.IsSheaf K (isom P Q) := by
  intro T R hR x hx
  let a : ∀ (V : C) (f : V ⟶ T), R f → P.sec.obj (op V) → Q.sec.obj (op V) :=
    fun V f hf p => IsoOver.app (x f hf) V (𝟙 V) p
  have a_congr : ∀ (V : C) (f f' : V ⟶ T) (hf : R f) (hf' : R f') (p p' : P.sec.obj (op V)),
      f = f' → p = p' → a V f hf p = a V f' hf' p' := by
    intro V f f' hf hf' p p' h h'; subst h; subst h'; rfl
  have hxa : ∀ (U V : C) (f : U ⟶ T) (hf : R f) (k : V ⟶ U) (p : P.sec.obj (op V)),
      IsoOver.app (x f hf) V k p = a V (k ≫ f) (R.downward_closed hf k) p := by
    intro U V f hf k p
    have h := hx k (𝟙 V) hf (R.downward_closed hf k) (by simp)
    have h2 := congrArg (fun z : IsoOver P Q V => z.app V (𝟙 V) p) h
    have h3 : IsoOver.app (x f hf) V (𝟙 V ≫ k) p =
      IsoOver.app (x (k ≫ f) (R.downward_closed hf k)) V (𝟙 V ≫ 𝟙 V) p := h2
    rw [Category.id_comp, Category.id_comp] at h3
    exact h3
  have a_map : ∀ (U V : C) (f : U ⟶ T) (hf : R f) (k : V ⟶ U) (p : P.sec.obj (op U)),
      Q.sec.map k.op (a U f hf p) = a V (k ≫ f) (R.downward_closed hf k) (P.sec.map k.op p) := by
    intro U V f hf k p
    rw [← hxa]
    refine (IsoOver.map_app (x f hf) U V k (𝟙 U) p).trans ?_
    rw [Category.comp_id]
  have a_act : ∀ (U : C) (f : U ⟶ T) (hf : R f) (g : G.obj (op U)) (p : P.sec.obj (op U)),
      a U f hf (P.act g p) = Q.act g (a U f hf p) := fun U f hf g p =>
    IsoOver.app_act (x f hf) U (𝟙 U) g p
  have ex : ∀ (U : C) (h : U ⟶ T) (p : P.sec.obj (op U)), ∃ q : Q.sec.obj (op U),
      ∀ (V : C) (k : V ⟶ U) (hk : R (k ≫ h)),
        Q.sec.map k.op q = a V (k ≫ h) hk (P.sec.map k.op p) := by
    intro U h p
    obtain ⟨q, hq, _⟩ := Q.isSheaf (R.pullback h) (K.pullback_stable h hR)
      (fun V k hk => a V (k ≫ h) hk (P.sec.map k.op p)) (by
        intro Y1 Y2 Z g1 g2 f1 f2 h1 h2 e
        refine (a_map _ _ (f1 ≫ h) h1 g1 _).trans
          (Eq.trans ?_ (a_map _ _ (f2 ≫ h) h2 g2 _).symm)
        apply a_congr
        · rw [← Category.assoc, e, Category.assoc]
        · rw [map_comp', map_comp', e])
    exact ⟨q, fun V k hk => hq k hk⟩
  choose F hF using ex
  have hFa : ∀ (U : C) (f : U ⟶ T) (hf : R f) (p), F U f p = a U f hf p := by
    intro U f hf p
    have h := hF U f p U (𝟙 U) (by simpa using hf)
    have h1 : Q.sec.map (𝟙 U).op (F U f p) = F U f p := by simp
    rw [← h1, h]
    apply a_congr <;> simp
  refine ⟨mkIso F ?_ ?_, ?_, ?_⟩
  · intro U V h f p
    refine sep Q.isSheaf (K.pullback_stable (h ≫ f) hR) fun W k hk => ?_
    have hk' : R (k ≫ h ≫ f) := hk
    rw [map_comp', hF V (h ≫ f) _ W k hk', hF U f p W (k ≫ h) (by simpa using hk')]
    apply a_congr
    · simp
    · rw [map_comp']
  · intro U f g p
    refine sep Q.isSheaf (K.pullback_stable f hR) fun W k hk => ?_
    have hk' : R (k ≫ f) := hk
    rw [hF U f _ W k hk', Q.map_act, P.map_act, a_act, hF U f _ W k hk']
  · intro U f hf
    refine iso_ext fun V k p => ?_
    exact (hFa V (k ≫ f) (R.downward_closed hf k) p).trans (hxa U V f hf k p).symm
  · intro t ht
    refine iso_ext (P := P) (Q := Q) fun U f p => ?_
    refine sep Q.isSheaf (K.pullback_stable f hR) fun W k hk => ?_
    refine Eq.trans ?_ (hF U f p W k hk).symm
    refine (IsoOver.map_app t U W k f p).trans ?_
    have h := congrArg (fun z : IsoOver P Q W => z.app W (𝟙 W) (P.sec.map k.op p)) (ht (k ≫ f) hk)
    have h3 : IsoOver.app t W (𝟙 W ≫ k ≫ f) (P.sec.map k.op p) = a W (k ≫ f) hk (P.sec.map k.op p) := h
    rw [Category.id_comp] at h3
    exact h3

theorem isom_trans (hG : Presieve.IsSheaf K (G ⋙ forget CommGrpCat.{1})) (P Q : Torsor K G) {T : C}
    (φ ψ : IsoOver P Q T) : ∃! g, actIso P Q g φ = ψ := by
  obtain ⟨R, hR, hne⟩ := P.locallyNonempty T
  have hs : ∀ (V : C) (f : V ⟶ T), R f → ∃ g : G.obj (op V), ∀ p,
      Q.act g (φ.app V f p) = ψ.app V f p := by
    intro V f hf
    obtain ⟨p0⟩ := hne f hf
    obtain ⟨g, hg, _⟩ := Q.simplyTransitive (φ.app V f p0) (ψ.app V f p0)
    refine ⟨g, fun p => ?_⟩
    obtain ⟨h, rfl, _⟩ := P.simplyTransitive p0 p
    rw [φ.app_act, ψ.app_act, act_comm, hg]
  choose s hs using hs
  obtain ⟨g, hg, _⟩ := hG R hR (fun V k hk => s V k hk) (by
    intro Y1 Y2 Z g1 g2 f1 f2 h1 h2 e
    obtain ⟨p1⟩ := hne f1 h1
    obtain ⟨p2⟩ := hne f2 h2
    have c : ∀ (Y : C) (f : Y ⟶ T) (hf : R f) (k : Z ⟶ Y) (p1 : P.sec.obj (op Y)),
        G.map k.op (s Y f hf) = s Z (k ≫ f) (R.downward_closed hf k) := by
      intro Y f hf k p1
      apply act_inj Q (p := φ.app Z (k ≫ f) (P.sec.map k.op p1))
      rw [hs, ← φ.map_app, ← Q.map_act, hs, ψ.map_app]
    have c1 := c _ f1 h1 g1 p1
    have c2 := c _ f2 h2 g2 p2
    refine c1.trans (Eq.trans ?_ c2.symm)
    congr 1)
  have hg' : ∀ (V : C) (k : V ⟶ T) (hk : R k), G.map k.op g = s V k hk := fun V k hk => hg k hk
  refine ⟨g, iso_ext fun U f p => ?_, fun g' h' => ?_⟩
  · refine sep Q.isSheaf (K.pullback_stable f hR) fun W k hk => ?_
    refine (Q.map_act _ _ _).trans ?_
    rw [gmap_comp, hg' _ _ hk, φ.map_app, ψ.map_app]
    exact hs W (k ≫ f) hk _
  · refine sep hG hR fun V k hk => ?_
    obtain ⟨p⟩ := hne k hk
    refine act_inj Q (p := φ.app V k p) ?_
    have h1 : Q.act (G.map k.op g') (φ.app V k p) = ψ.app V k p :=
      congrArg (fun z : IsoOver P Q T => z.app V k p) h'
    refine h1.trans ?_
    refine (hs V k hk p).symm.trans ?_
    exact congrArg (fun z => Q.act z (φ.app V k p)) (hg' V k hk).symm

theorem iso_of_sections (P Q : Torsor K G) {T : C} (p0 : P.sec.obj (op T)) (q0 : Q.sec.obj (op T)) :
    Nonempty (IsoOver P Q T) := by
  have hd : ∀ (U : C) (f : U ⟶ T) (p : P.sec.obj (op U)), ∃ g, P.act g (P.sec.map f.op p0) = p :=
    fun U f p => (P.simplyTransitive _ p).exists
  choose d hd using hd
  refine ⟨mkIso (fun U f p => Q.act (d U f p) (Q.sec.map f.op q0)) ?_ ?_⟩
  · intro U V h f p
    rw [Q.map_act, map_comp']
    congr 1
    apply act_inj P (p := P.sec.map (h ≫ f).op p0)
    rw [hd, ← map_comp', ← P.map_act, hd]
  · intro U f g p
    rw [← Q.mul_act]
    congr 1
    apply act_inj P (p := P.sec.map f.op p0)
    rw [hd, P.mul_act, hd]

/-- the torsor of isomorphisms -/
def isomTorsor (hG : Presieve.IsSheaf K (G ⋙ forget CommGrpCat.{1})) (P Q : Torsor K G) :
    Torsor K G where
  sec := isom P Q
  isSheaf := isom_sheaf P Q
  act g φ := actIso P Q g φ
  one_act φ := iso_ext (P := P) (Q := Q) fun U f p => by
    change Q.act (G.map f.op 1) _ = _
    rw [map_one, Q.one_act]
  mul_act g h φ := iso_ext (P := P) (Q := Q) fun U f p => by
    change Q.act (G.map f.op (g * h)) _ = Q.act _ (Q.act _ _)
    rw [map_mul, Q.mul_act]
  map_act k g φ := iso_ext (P := P) (Q := Q) fun U f p => by
    change Q.act (G.map (f ≫ k).op g) _ = Q.act (G.map f.op (G.map k.op g)) _
    rw [gmap_comp]
    rfl
  simplyTransitive φ ψ := isom_trans hG P Q φ ψ
  locallyNonempty U := by
    obtain ⟨R, hR, h⟩ := P.locallyNonempty U
    obtain ⟨R', hR', h'⟩ := Q.locallyNonempty U
    refine ⟨R ⊓ R', K.intersection_covering hR hR', fun V f hf => ?_⟩
    obtain ⟨p⟩ := h f hf.1
    obtain ⟨q⟩ := h' f hf.2
    exact iso_of_sections P Q p q

/-- the trivial torsor -/
def triv (hG : Presieve.IsSheaf K (G ⋙ forget CommGrpCat.{1})) : Torsor K G where
  sec := G ⋙ forget CommGrpCat.{1}
  isSheaf := hG
  act {U} g p := (g * (show G.obj (op U) from p) : G.obj (op U))
  one_act {U} p := one_mul (show G.obj (op U) from p)
  mul_act {U} g h p := mul_assoc g h (show G.obj (op U) from p)
  map_act {U V} f g p := map_mul (G.map f.op).hom g (show G.obj (op U) from p)
  simplyTransitive {U} p q :=
    ⟨(show G.obj (op U) from q) * (show G.obj (op U) from p)⁻¹,
      inv_mul_cancel_right (show G.obj (op U) from q) (show G.obj (op U) from p),
      fun g hg => eq_mul_inv_of_mul_eq hg⟩
  locallyNonempty U := ⟨⊤, K.top_mem U, fun V _ _ => ⟨(1 : G.obj (op V))⟩⟩

theorem rep_of {F F' : Cᵒᵖ ⥤ Type 1} (e : ∀ T : C, F.obj (op T) → F'.obj (op T))
    (he : ∀ T, Function.Bijective (e T))
    (nat : ∀ (T T' : C) (f : T' ⟶ T) (x : F.obj (op T)), F'.map f.op (e T x) = e T' (F.map f.op x)) :
    Representable F ↔ Representable F' := by
  constructor
  · rintro ⟨X, x, h⟩
    refine ⟨X, e X x, fun T y => ?_⟩
    obtain ⟨y, rfl⟩ := (he T).2 y
    simpa only [nat, (he T).1.eq_iff] using h T y
  · rintro ⟨X, x, h⟩
    obtain ⟨x, rfl⟩ := (he X).2 x
    refine ⟨X, x, fun T y => ?_⟩
    simpa only [nat, (he T).1.eq_iff] using h T (e T y)

theorem triv_rep (hG : Presieve.IsSheaf K (G ⋙ forget CommGrpCat.{1})) (P : Torsor K G) :
    Representable P.sec ↔ Representable (isom (triv hG) P) := by
  let e : ∀ T : C, P.sec.obj (op T) → IsoOver (triv hG) P T := fun T p =>
    mkIso (P := triv hG) (Q := P) (fun U f g => P.act (show G.obj (op U) from g) (P.sec.map f.op p))
      (by intro U V h f g; rw [P.map_act, map_comp']; rfl)
      (by intro U f g g'; exact P.mul_act _ _ _)
  have he : ∀ (T : C) p U f g, (e T p).app U f g = P.act (show G.obj (op U) from g) (P.sec.map f.op p) :=
    fun _ _ _ _ _ => rfl
  refine rep_of (F' := isom (triv hG) P) e (fun T => ⟨fun p q h => ?_, fun φ => ?_⟩) ?_
  · have h1 := congrArg (fun z : IsoOver (triv hG) P T => z.app T (𝟙 T) (1 : G.obj (op T))) h
    have h2 : P.act 1 (P.sec.map (𝟙 T).op p) = P.act 1 (P.sec.map (𝟙 T).op q) := h1
    simpa [P.one_act] using h2
  · let φ' : IsoOver (triv hG) P T := φ
    refine ⟨φ'.app T (𝟙 T) (1 : G.obj (op T)), iso_ext (P := triv hG) (Q := P) fun U f g => ?_⟩
    refine (congrArg (P.act (show G.obj (op U) from g)) (φ'.map_app T U f (𝟙 T) _)).trans ?_
    refine (φ'.app_act U (f ≫ 𝟙 T) g _).symm.trans ?_
    rw [Category.comp_id]
    refine congrArg (φ'.app U f) ?_
    change (show G.obj (op U) from g) * (G.map f.op 1) = g
    rw [map_one, mul_one]
  · intro T T' f p
    refine iso_ext (P := triv hG) (Q := P) fun U k g => ?_
    rw [he, map_comp']
    rfl

theorem over_sheaf (J : GrothendieckTopology AlgebraicGeometry.Scheme.{0})
    (G : AlgebraicGeometry.Scheme.{0}ᵒᵖ ⥤ CommGrpCat.{1})
    (hG : Presieve.IsSheaf J (G ⋙ forget CommGrpCat.{1})) (S : AlgebraicGeometry.Scheme.{0}) :
    Presieve.IsSheaf (J.over S) (restrict G S ⋙ forget CommGrpCat.{1}) :=
  (Over.forget S).op_comp_isSheaf_of_types (J.over S) J ⟨_, (isSheaf_iff_isSheaf_of_type _ _).2 hG⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_385913.main := by
  intro J G hG
  have key := fun S => triv_rep (over_sheaf J G hG S)
  refine ⟨fun S => ⟨triv (over_sheaf J G hG S), rfl, key S⟩, fun h S P => ?_, fun h S P Q => ?_⟩
  · exact (key S P).2 (h S _ P)
  · exact h S (isomTorsor (over_sheaf J G hG S) P Q)
