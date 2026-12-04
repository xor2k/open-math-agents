import OMAStatements.S_mo_406365
open OMA.S_mo_406365
open CategoryTheory Opposite Simplicial MonoidalCategory Limits
universe u

namespace Counterexample

structure Site : Type u where
  size : ℕ
  positive : 0 < size

abbrev carrier (U : Site.{u}) := ULift.{u} (Fin U.size)

def arrow (U V : Site.{u}) := {f : carrier U → carrier V // Function.Surjective f}

instance : SmallCategory Site.{u} where
  Hom := arrow
  id U := ⟨id, Function.surjective_id⟩
  comp f g := ⟨g.val ∘ f.val, g.property.comp f.property⟩

def run {U V : Site} (f : U ⟶ V) : carrier U → carrier V := f.val

lemma onto {U V : Site} (f : U ⟶ V) : Function.Surjective (run f) := f.property

lemma arr_ext {U V : Site} {f g : U ⟶ V} (h : ∀ x, run f x = run g x) : f = g :=
  Subtype.ext (funext h)

noncomputable def model (T : Type u) [Fintype T] [Nonempty T] : Site.{u} :=
  ⟨Fintype.card T, Fintype.card_pos⟩

noncomputable def modelEquiv (T : Type u) [Fintype T] [Nonempty T] :
    carrier (model T) ≃ T := Equiv.ulift.trans (Fintype.equivFin T).symm

lemma common {U V W : Site} (f : V ⟶ U) (g : W ⟶ U) :
    ∃ (T : Site) (p : T ⟶ V) (q : T ⟶ W), p ≫ f = q ≫ g ∧
      ∀ v w, run f v = run g w → ∃ t, run p t = v ∧ run q t = w := by
  classical
  let R := {z : carrier V × carrier W // run f z.1 = run g z.2}
  let : Nonempty R := by
    let v : carrier V := ⟨⟨0, V.positive⟩⟩
    obtain ⟨w, hw⟩ := onto g (run f v)
    exact ⟨⟨(v, w), hw.symm⟩⟩
  let : Fintype R := by
    dsimp [R, carrier]
    infer_instance
  let e := modelEquiv R
  let p : model R ⟶ V := ⟨fun t => (e t).val.1, by
    intro v
    obtain ⟨w, hw⟩ := onto g (run f v)
    exact ⟨e.symm ⟨(v, w), hw.symm⟩, by simp⟩⟩
  let q : model R ⟶ W := ⟨fun t => (e t).val.2, by
    intro w
    obtain ⟨v, hv⟩ := onto f (run g w)
    exact ⟨e.symm ⟨(v, w), hv⟩, by simp⟩⟩
  refine ⟨model R, p, q, arr_ext (fun t => (e t).property), ?_⟩
  intro v w h
  refine ⟨e.symm ⟨(v, w), h⟩, ?_, ?_⟩
  · change (e (e.symm _)).val.1 = _
    simp
  · change (e (e.symm _)).val.2 = _
    simp

def topology : GrothendieckTopology Site where
  sieves U := {S | ∃ (V : Site) (f : V ⟶ U), S f}
  top_mem' U := ⟨U, 𝟙 U, trivial⟩
  pullback_stable' := by
    rintro U V S f ⟨W, g, hg⟩
    obtain ⟨T, p, q, eq, _⟩ := common f g
    refine ⟨T, p, ?_⟩
    change S (p ≫ f)
    rw [eq]
    exact Sieve.downward_closed _ hg q
  transitive' := by
    rintro U S ⟨V, f, hf⟩ R h
    obtain ⟨W, g, hg⟩ := h hf
    exact ⟨W, g ≫ f, hg⟩

def codisc (A : Type u) : SSet.{u} where
  obj d := Fin (d.unop.len + 1) → A
  map f := ↾fun a j => a (f.unop.toOrderHom j)
  map_id := by intros; rfl
  map_comp := by intros; rfl

def vertex {d : SimplexCategoryᵒᵖ} (j : Fin (d.unop.len + 1)) :
    d ⟶ op ⦋0⦌ := Quiver.Hom.op (show ⦋0⦌ ⟶ d.unop from SimplexCategory.Hom.mk (OrderHom.const _ j))

lemma extend {A : Type u} {X Y : SSet.{u}} (m : X ⟶ Y)
    (inj : Function.Injective (m.app (op ⦋0⦌))) (a : X ⟶ codisc A) (z : A) :
    ∃ b : Y ⟶ codisc A, m ≫ b = a := by
  classical
  let value : Y.obj (op ⦋0⦌) → A := fun y =>
    if h : ∃ x, m.app (op ⦋0⦌) x = y then
      a.app (op ⦋0⦌) h.choose 0 else z
  have hv (x : X.obj (op ⦋0⦌)) : value (m.app (op ⦋0⦌) x) = a.app (op ⦋0⦌) x 0 := by
    have h : ∃ x', m.app (op ⦋0⦌) x' = m.app (op ⦋0⦌) x := ⟨x, rfl⟩
    simp only [value, dif_pos h]
    rw [inj h.choose_spec]
  refine ⟨{ app := fun d => ↾fun y j => value (Y.map (vertex j) y)
            naturality := ?_ }, ?_⟩
  · intro d e f
    ext y
    funext j
    change value (Y.map (vertex j) (Y.map f y)) =
      value (Y.map (vertex (f.unop.toOrderHom j)) y)
    have he : f ≫ vertex j = vertex (f.unop.toOrderHom j) := rfl
    rw [← types_comp_apply, ← Y.map_comp, he]
  · ext d x
    funext j
    change value (Y.map (vertex j) (m.app d x)) = a.app d x j
    calc
      _ = value (m.app (op ⦋0⦌) (X.map (vertex j) x)) :=
        congrArg value (m.naturality_apply (vertex j) x).symm
      _ = a.app (op ⦋0⦌) (X.map (vertex j) x) 0 := hv _
      _ = _ := congrFun (a.naturality_apply (vertex j) x) 0

lemma codisc_kan (A : Type u) : SSet.KanComplex (codisc A) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨a, ha⟩ := hf.exists_desc
  obtain ⟨j, hj⟩ := exists_ne i
  let z : A := (SSet.yonedaEquiv (f j hj)) 0
  obtain ⟨b, hb⟩ := extend (SSet.horn (n + 1) i).ι Subtype.val_injective a z
  refine ⟨b, fun k hk => ?_⟩
  rw [← SSet.horn.ι_ι i k hk, Category.assoc, hb]
  exact ha k hk

def codiscMap {A B : Type u} (f : A → B) : codisc A ⟶ codisc B where
  app d := ↾fun a j => f (a j)
  naturality := by intros; rfl

def pres (L : Site.{u}) : Site.{u}ᵒᵖ ⥤ SSet.{u} where
  obj U := codisc (U.unop ⟶ L)
  map g := codiscMap (fun x => g.unop ≫ x)
  map_id := by intros; rfl
  map_comp := by intros; rfl

lemma descend {U V L : Site} (f : V ⟶ U) (x : V ⟶ L)
    (h : ∀ v w, run f v = run f w → run x v = run x w) :
    ∃ c : U ⟶ L, ∀ v, run c (run f v) = run x v := by
  classical
  let s := fun u => (onto f u).choose
  have hs (u : carrier U) : run f (s u) = u := (onto f u).choose_spec
  refine ⟨⟨fun u => run x (s u), ?_⟩, ?_⟩
  · intro l
    obtain ⟨v, hv⟩ := onto x l
    exact ⟨run f v, (h _ _ (hs _)).trans hv⟩
  · exact fun v => h _ _ (hs _)

lemma pres_sheaf (L : Site) : DegreewiseSheaf topology (pres L) := by
  intro d E U S hS
  obtain ⟨V, f, hf⟩ := hS
  intro a ha
  change ∃! c : (E ⟶ (Fin (d.unop.len + 1) → (U ⟶ L))), _
  change (∀ ⦃W : Site⦄ (g : W ⟶ U), S g → (E ⟶ (Fin (d.unop.len + 1) → (W ⟶ L)))) at a
  have compat {V₁ V₂ T : Site} {g₁ : V₁ ⟶ U} {g₂ : V₂ ⟶ U}
      (p : T ⟶ V₁) (q : T ⟶ V₂) (h₁ : S g₁) (h₂ : S g₂)
      (hpq : p ≫ g₁ = q ≫ g₂) (e : E) (j : Fin (d.unop.len + 1)) (t : carrier T) :
      run (a g₁ h₁ e j) (run p t) = run (a g₂ h₂ e j) (run q t) := by
    have hh := ha p q h₁ h₂ hpq
    exact congrArg (fun k : E ⟶ (Fin (d.unop.len + 1) → (T ⟶ L)) => run (k e j) t) hh
  have hd (e : E) (j : Fin (d.unop.len + 1)) :
      ∃ c : U ⟶ L, ∀ v, run c (run f v) = run (a f hf e j) v := by
    apply descend
    intro v w h
    obtain ⟨T, p, q, hpq, ht⟩ := common f f
    obtain ⟨t, h₁, h₂⟩ := ht v w h
    simpa only [h₁, h₂] using compat p q hf hf hpq e j t
  classical
  let c := fun e j => (hd e j).choose
  have hc (e j v) := (hd e j).choose_spec v
  refine ⟨↾c, ?_, ?_⟩
  · intro W g hg
    change (↾fun e j => g ≫ c e j) = a g hg
    ext e j
    apply arr_ext
    intro w
    obtain ⟨v, hv⟩ := onto f (run g w)
    obtain ⟨T, p, q, hpq, ht⟩ := common f g
    obtain ⟨t, h₁, h₂⟩ := ht v w hv
    have hh := compat p q hf hg hpq e j t
    rw [h₁, h₂] at hh
    exact (congrArg (run (c e j)) hv.symm).trans ((hc e j v).trans hh)
  · intro b hb
    have hh := hb f hf
    change (↾fun e j => f ≫ b e j) = a f hf at hh
    ext e j
    apply arr_ext
    intro u
    obtain ⟨v, hv⟩ := onto f u
    have h := congrArg (fun k : E ⟶ (Fin (d.unop.len + 1) → (V ⟶ L)) => run (k e j) v) hh
    rw [← hv]
    exact h.trans (hc e j v).symm

def unitObj : Site.{u} := ⟨1, Nat.one_pos⟩

def unitArrow (U : Site) : U ⟶ unitObj :=
  ⟨fun _ => ⟨(0 : Fin 1)⟩, fun x => ⟨⟨⟨0, U.positive⟩⟩, Subsingleton.elim (α := ULift (Fin 1)) _ x⟩⟩

lemma unit_unique {U : Site} (x y : U ⟶ unitObj) : x = y := by
  apply arr_ext
  intro t
  exact Subsingleton.elim (α := ULift (Fin 1)) _ _

def unitHom (U : Site) (Z : SSet.{u}) : Z ⟶ (pres unitObj).obj (op U) where
  app d := ↾fun _ _ => unitArrow U
  naturality := by intros; rfl

lemma unitHom_unique {U : Site} {Z : SSet.{u}}
    (a b : Z ⟶ (pres unitObj).obj (op U)) : a = b := by
  ext d x
  funext j
  exact unit_unique _ _

def toUnit (L : Site) : pres L ⟶ pres unitObj where
  app U := unitHom U.unop _
  naturality := by intros; apply unitHom_unique

lemma toUnit_local (L : Site) : LocalWeakEquivalence topology (toUnit L) := by
  intro U n a b _
  let S : Sieve U :=
    { arrows := fun {V} _ => Nonempty (V ⟶ L)
      downward_closed := fun ⟨l⟩ h => ⟨h ≫ l⟩ }
  obtain ⟨V, p, q, _, _⟩ := common (unitArrow U) (unitArrow L)
  refine ⟨S, ⟨V, p, ⟨q⟩⟩, ?_⟩
  rintro W g ⟨l⟩
  obtain ⟨c, hc⟩ := extend (SSet.boundary n).ι Subtype.val_injective
    (a ≫ (pres L).map g.op) l
  exact ⟨c, unitHom W _, hc, unitHom_unique _ _, unitHom_unique _ _, unitHom_unique _ _⟩

def indexObj (n : ℕ) : Site.{u} := ⟨n + 1, Nat.zero_lt_succ n⟩

def source : Discrete (ULift.{u} ℕ) ⥤ Site.{u}ᵒᵖ ⥤ SSet.{u} :=
  Discrete.functor (fun n => pres (indexObj n.down))

def target : Discrete (ULift.{u} ℕ) ⥤ Site.{u}ᵒᵖ ⥤ SSet.{u} :=
  Discrete.functor (fun _ => pres unitObj)

def comparison : source ⟶ target :=
  Discrete.natTrans (fun i => toUnit (indexObj i.as.down))

noncomputable def targetVertex (U : Site) :
    (Δ[0] : SSet.{u}) ⟶ (sectionwiseHolim.obj target).obj (op U) := by
  refine (SSet.yonedaEquiv (n := ⦋0⦌)).symm ?_
  change (bkWeight (Discrete (ULift.{u} ℕ))).obj ⦋0⦌ ⟶ _
  exact Discrete.natTrans (fun _ => unitHom U _)

noncomputable def weightVertex (i : Discrete (ULift.{u} ℕ)) :
    (Δ[0] : SSet.{u}) ⟶ ((bkWeight (Discrete (ULift.{u} ℕ))).obj ⦋0⦌).obj i := by
  change (Δ[0] : SSet.{u}) ⟶ (Δ[0] ⊗ nerve (Over i))
  refine CartesianMonoidalCategory.lift (𝟙 _) (SSet.yonedaEquiv.symm ?_)
  exact ComposableArrows.mk₀ (Over.mk (𝟙 i))

lemma noSourceVertex (U : Site) (c : (Δ[0] : SSet.{u}) ⟶
    (sectionwiseHolim.obj source).obj (op U)) : False := by
  let i : Discrete (ULift.{u} ℕ) := ⟨⟨U.size⟩⟩
  let v := SSet.yonedaEquiv c
  change ((bkWeight (Discrete (ULift.{u} ℕ))).obj ⦋0⦌ ⟶ _) at v
  let h := SSet.yonedaEquiv (weightVertex i ≫ v.app i)
  have f : U ⟶ indexObj U.size := h (0 : Fin 1)
  have hc := Fintype.card_le_of_surjective (run f) (onto f)
  change Fintype.card (ULift.{u} (Fin (U.size + 1))) ≤ Fintype.card (ULift.{u} (Fin U.size)) at hc
  simp only [Fintype.card_ulift, Fintype.card_fin] at hc
  omega

lemma noLocal : ¬ LocalWeakEquivalence topology.{u} (sectionwiseHolim.map comparison.{u}) := by
  intro h
  have hi : IsInitial ((SSet.boundary 0 : SSet.Subcomplex (Δ[0] : SSet.{u})).toSSet) := by
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  obtain ⟨S, hS, hL⟩ := h unitObj 0 (hi.to _) (targetVertex unitObj) (hi.hom_ext _ _)
  obtain ⟨V, g, hg⟩ := hS
  obtain ⟨c, _, _, _, _, _⟩ := hL g hg
  exact noSourceVertex V c

lemma source_kan (i : Discrete (ULift.{u} ℕ)) (U : Site.{u}ᵒᵖ) :
    SSet.KanComplex ((source.obj i).obj U) :=
  codisc_kan.{u} (arrow U.unop (indexObj i.as.down))

lemma target_kan (i : Discrete (ULift.{u} ℕ)) (U : Site.{u}ᵒᵖ) :
    SSet.KanComplex ((target.obj i).obj U) :=
  codisc_kan.{u} (arrow U.unop unitObj)

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406365.main) := by
  intro h
  open Counterexample in
  exact noLocal (h Site topology (Discrete (ULift ℕ)) source target comparison
    (fun i => pres_sheaf (indexObj i.as.down)) (fun _ => pres_sheaf unitObj)
    source_kan target_kan
    (fun i => toUnit_local (indexObj i.as.down)))
