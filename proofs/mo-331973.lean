import OMAStatements.S_mo_331973

/-!
# Weak sheaves on a discrete three-point space

We refute the claim that the category of weak sheaves on every topological space admits
finite limits, exponentials, and a subobject classifier. On the discrete three-point space
`X3 = {p0, p1, p2}`, every representable presheaf and the subsheaf `S0` of proper subopens
of `U01 = {p0, p1}` are weak sheaves. Assuming finite limits and a subobject classifier `Ω`,
the characteristic maps of `S0 ↣ y(U01)` and `id : y(U2) ⟶ y(U2)` agree on `∅` and glue
to a map `χ : y(X) ⟶ Ω`. Pulling back `truth` along `χ` yields a weak sheaf `T` with sections
over `{p0}`, `{p1}`, `{p2}` that glue to a global section of `T`, producing a splitting of
`S0 ↣ y(U01)`, a contradiction.
-/

namespace MO331973

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

inductive X3 : Type
  | p0
  | p1
  | p2
  deriving DecidableEq

instance : TopologicalSpace X3 := ⊥

instance : DiscreteTopology X3 := ⟨rfl⟩

def X : TopCat.{0} := TopCat.of X3

instance : DiscreteTopology X := inferInstanceAs (DiscreteTopology X3)

abbrev C := OMA.S_mo_331973.WeakSheaves X

def p0 : X := X3.p0
def p1 : X := X3.p1
def p2 : X := X3.p2

lemma X_cases (x : X) : x = p0 ∨ x = p1 ∨ x = p2 := by
  cases x with
  | p0 => exact Or.inl rfl
  | p1 => exact Or.inr (Or.inl rfl)
  | p2 => exact Or.inr (Or.inr rfl)

def U0 : Opens X := ⟨{p0}, isOpen_discrete _⟩
def U1 : Opens X := ⟨{p1}, isOpen_discrete _⟩
def U2 : Opens X := ⟨{p2}, isOpen_discrete _⟩
def U01 : Opens X := ⟨{p0, p1}, isOpen_discrete _⟩

@[simp] lemma mem_U0 (x : X) : x ∈ U0 ↔ x = p0 := Iff.rfl
@[simp] lemma mem_U1 (x : X) : x ∈ U1 ↔ x = p1 := Iff.rfl
@[simp] lemma mem_U2 (x : X) : x ∈ U2 ↔ x = p2 := Iff.rfl
@[simp] lemma mem_U01 (x : X) : x ∈ U01 ↔ x = p0 ∨ x = p1 := Iff.rfl

lemma p0_mem_U0 : p0 ∈ U0 := rfl
lemma p1_mem_U1 : p1 ∈ U1 := rfl
lemma p2_mem_U2 : p2 ∈ U2 := rfl
lemma p0_mem_U01 : p0 ∈ U01 := Or.inl rfl
lemma p1_mem_U01 : p1 ∈ U01 := Or.inr rfl
lemma p2_not_mem_U01 : p2 ∉ U01 := by
  rintro (h | h) <;> cases h

lemma U0_le_U01 : U0 ≤ U01 := fun _ hx => Or.inl ((mem_U0 _).mp hx)
lemma U1_le_U01 : U1 ≤ U01 := fun _ hx => Or.inr ((mem_U1 _).mp hx)

lemma U0_ne_U01 : U0 ≠ U01 := by
  intro h
  have : p1 ∈ U0 := by rw [h]; exact p1_mem_U01
  cases this

lemma U1_ne_U01 : U1 ≠ U01 := by
  intro h
  have : p0 ∈ U1 := by rw [h]; exact p0_mem_U01
  cases this

lemma bot_ne_U01 : (⊥ : Opens X) ≠ U01 := by
  intro h
  have : p0 ∈ (⊥ : Opens X) := by rw [h]; exact p0_mem_U01
  exact this

def repPsh (U : Opens X) : (Opens X)ᵒᵖ ⥤ Type 0 where
  obj V := PLift (V.unop ≤ U)
  map f := TypeCat.ofHom (fun x => PLift.up ((leOfHom f.unop).trans x.down))

lemma weak_repPsh (U : Opens X) : OMA.S_mo_331973.Weak X (repPsh U) := by
  intro ι V hsup s _
  by_cases hU : U = ⊤
  · have htop : (⊤ : Opens X) ≤ U := by rw [hU]
    refine ⟨(PLift.up htop : (repPsh U).obj (op ⊤)), fun i => ?_, fun y _ => ?_⟩
    · dsimp [repPsh]; exact Subsingleton.elim _ _
    · dsimp [repPsh] at y ⊢; exact Subsingleton.elim _ _
  · exfalso
    have hnot : ∃ x : X, x ∉ U := by
      by_contra hall
      push Not at hall
      apply hU
      ext x
      exact ⟨fun _ => trivial, fun _ => hall x⟩
    rcases hnot with ⟨x, hxU⟩
    have hxsup : x ∈ iSup V := by rw [hsup]; trivial
    rw [Opens.mem_iSup] at hxsup
    rcases hxsup with ⟨i, hxi⟩
    exact hxU ((s i).down hxi)

def rep (U : Opens X) : C := ⟨repPsh U, weak_repPsh U⟩

def repHom {U V : Opens X} (h : U ≤ V) : rep U ⟶ rep V :=
  ObjectProperty.homMk
    { app := fun _ => TypeCat.ofHom (fun x => PLift.up (x.down.trans h))
      naturality := fun _ _ _ => rfl }

lemma subterminal_rep {U : Opens X} {Z : C} (f g : Z ⟶ rep U) : f = g := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  exact Subsingleton.elim (α := PLift (V.unop ≤ U)) _ _

def S0Psh : (Opens X)ᵒᵖ ⥤ Type 0 where
  obj V := PLift (V.unop ≤ U01 ∧ V.unop ≠ U01)
  map f := TypeCat.ofHom (fun x =>
    PLift.up ⟨(leOfHom f.unop).trans x.down.1,
      fun h => x.down.2 (le_antisymm x.down.1 (h ▸ leOfHom f.unop))⟩)

lemma weak_S0Psh : OMA.S_mo_331973.Weak X S0Psh := by
  intro ι V hsup s _
  exfalso
  have hp2 : p2 ∈ iSup V := by rw [hsup]; trivial
  rw [Opens.mem_iSup] at hp2
  rcases hp2 with ⟨i, hi⟩
  exact p2_not_mem_U01 ((s i).down.1 hi)

def S0 : C := ⟨S0Psh, weak_S0Psh⟩

lemma subterminal_S0 {Z : C} (f g : Z ⟶ S0) : f = g := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  exact Subsingleton.elim (α := PLift (V.unop ≤ U01 ∧ V.unop ≠ U01)) _ _

def m0 : S0 ⟶ rep U01 :=
  ObjectProperty.homMk
    { app := fun _ => TypeCat.ofHom (fun x => PLift.up x.down.1)
      naturality := fun _ _ _ => rfl }

instance : Mono m0 where
  right_cancellation _ _ _ := subterminal_S0 _ _

def toS0 {U : Opens X} (h1 : U ≤ U01) (h2 : U ≠ U01) : rep U ⟶ S0 :=
  ObjectProperty.homMk
    { app := fun _ => TypeCat.ofHom (fun x =>
        PLift.up ⟨x.down.trans h1, fun h => h2 (le_antisymm h1 (h ▸ x.down))⟩)
      naturality := fun _ _ _ => rfl }

def yonedaTo {U : Opens X} {F : C} (f : rep U ⟶ F) : F.obj.obj (op U) :=
  f.hom.app (op U) (PLift.up (le_refl U))

def yonedaFrom {U : Opens X} {F : C} (x : F.obj.obj (op U)) : rep U ⟶ F :=
  ObjectProperty.homMk
    { app := fun _ => TypeCat.ofHom (fun h => F.obj.map (homOfLE h.down).op x)
      naturality := fun _ _ f => by
        apply ConcreteCategory.hom_ext
        intro h
        change F.obj.map (homOfLE ((leOfHom f.unop).trans h.down)).op x =
          F.obj.map f ((F.obj.map (homOfLE h.down).op) x)
        have hcomp : (homOfLE ((leOfHom f.unop).trans h.down)).op =
            (homOfLE h.down).op ≫ f := rfl
        rw [hcomp, F.obj.map_comp]
        rfl }

lemma yoneda_ext {U : Opens X} {F : C} {f g : rep U ⟶ F}
    (h : yonedaTo f = yonedaTo g) : f = g := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro a
  have hf := types_congr_hom (f.hom.naturality (homOfLE a.down).op) (PLift.up (le_refl U))
  have hg := types_congr_hom (g.hom.naturality (homOfLE a.down).op) (PLift.up (le_refl U))
  have ha : (rep U).obj.map (homOfLE a.down).op (PLift.up (le_refl U)) = a := rfl
  change f.hom.app V ((rep U).obj.map (homOfLE a.down).op (PLift.up (le_refl U))) =
    F.obj.map (homOfLE a.down).op (f.hom.app (op U) (PLift.up (le_refl U))) at hf
  change g.hom.app V ((rep U).obj.map (homOfLE a.down).op (PLift.up (le_refl U))) =
    F.obj.map (homOfLE a.down).op (g.hom.app (op U) (PLift.up (le_refl U))) at hg
  rw [ha] at hf hg
  rw [hf, hg]
  exact congrArg (F.obj.map (homOfLE a.down).op) h

lemma yonedaTo_yonedaFrom {U : Opens X} {F : C} (x : F.obj.obj (op U)) :
    yonedaTo (yonedaFrom x) = x := by
  change F.obj.map (homOfLE (le_refl U)).op x = x
  have h1 : (homOfLE (le_refl U)).op = 𝟙 (op U) := rfl
  rw [h1, F.obj.map_id]
  rfl

lemma yonedaTo_comp {U V : Opens X} {F : C} (h : U ≤ V) (f : rep V ⟶ F) :
    yonedaTo (repHom h ≫ f) = F.obj.map (homOfLE h).op (yonedaTo f) := by
  have nat := types_congr_hom (f.hom.naturality (homOfLE h).op)
    (PLift.up (le_refl V) : (rep V).obj.obj (op V))
  change f.hom.app (op U) (PLift.up (le_refl U |>.trans h)) =
    F.obj.map (homOfLE h).op (f.hom.app (op V) (PLift.up (le_refl V))) at nat
  exact nat

lemma isPullback_bot_S0 :
    IsPullback (𝟙 (rep ⊥)) (toS0 bot_le bot_ne_U01) (repHom (bot_le : ⊥ ≤ U01)) m0 := by
  refine IsPullback.of_isLimit' ⟨subterminal_rep _ _⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s => s.fst) (fun _ => rfl)
    (fun s => subterminal_S0 _ _) (fun _ _ h _ => by simpa using h)

lemma isPullback_bot_U2 :
    IsPullback (𝟙 (rep ⊥)) (repHom (bot_le : ⊥ ≤ U2)) (repHom (bot_le : ⊥ ≤ U2)) (𝟙 (rep U2)) := by
  refine IsPullback.of_isLimit' ⟨subterminal_rep _ _⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s => s.fst) (fun _ => rfl)
    (fun s => subterminal_rep _ _) (fun _ _ h _ => by simpa using h)

lemma U01_inf_U2 : U01 ⊓ U2 = ⊥ := by
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    change x ∈ U2 at hx2
    rw [mem_U2] at hx2
    subst hx2
    exact p2_not_mem_U01 hx1
  · intro hx
    exact False.elim hx

lemma V3_sup : (⨆ x : X3, match x with | .p0 => U0 | .p1 => U1 | .p2 => U2) = ⊤ := by
  ext x
  constructor
  · intro _; trivial
  · intro _
    change x ∈ ⨆ x : X3, match x with | .p0 => U0 | .p1 => U1 | .p2 => U2
    rw [Opens.mem_iSup]
    rcases X_cases x with rfl | rfl | rfl
    · exact ⟨X3.p0, p0_mem_U0⟩
    · exact ⟨X3.p1, p1_mem_U1⟩
    · exact ⟨X3.p2, p2_mem_U2⟩

theorem contradiction_of_topos
    (hfin : HasFiniteLimits C)
    (hcls : @HasSubobjectClassifier C _) : False := by
  have : HasFiniteLimits C := hfin
  rcases hcls.exists_classifier with ⟨c⟩
  have hχ0 : repHom (bot_le : ⊥ ≤ U01) ≫ c.χ m0 = c.χ (𝟙 (rep ⊥)) := by
    have hp := isPullback_bot_S0.paste_vert (c.isPullback m0)
    exact c.uniq (𝟙 (rep ⊥)) hp
  have hχ1 : repHom (bot_le : ⊥ ≤ U2) ≫ c.χ (𝟙 (rep U2)) = c.χ (𝟙 (rep ⊥)) := by
    have hp := isPullback_bot_U2.paste_vert (c.isPullback (𝟙 (rep U2)))
    exact c.uniq (𝟙 (rep ⊥)) hp
  have hχ_eq : repHom (bot_le : ⊥ ≤ U01) ≫ c.χ m0 = repHom (bot_le : ⊥ ≤ U2) ≫ c.χ (𝟙 (rep U2)) :=
    hχ0.trans hχ1.symm
  let s0 : c.Ω.obj.obj (op U01) := yonedaTo (c.χ m0)
  let s1 : c.Ω.obj.obj (op U2) := yonedaTo (c.χ (𝟙 (rep U2)))
  let W : Bool → Opens X := fun b => if b then U2 else U01
  have hW_sup : iSup W = ⊤ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      change x ∈ iSup W
      rw [Opens.mem_iSup]
      rcases X_cases x with rfl | rfl | rfl
      · exact ⟨false, p0_mem_U01⟩
      · exact ⟨false, p1_mem_U01⟩
      · exact ⟨true, p2_mem_U2⟩
  let sw : (b : Bool) → c.Ω.obj.obj (op (W b)) := fun b =>
    match b with
    | false => s0
    | true => s1
  have hsw_compat : ∀ i j : Bool,
      c.Ω.obj.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (sw i) =
      c.Ω.obj.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (sw j) := by
    intro i j
    cases i <;> cases j
    · simp [W, sw]
    · have hinf : W false ⊓ W true = ⊥ := U01_inf_U2
      have h0 : c.Ω.obj.map (homOfLE (bot_le : ⊥ ≤ U01)).op s0 =
          c.Ω.obj.map (homOfLE (bot_le : ⊥ ≤ U2)).op s1 := by
        have h' := congrArg yonedaTo hχ_eq
        rw [yonedaTo_comp, yonedaTo_comp] at h'
        exact h'
      change c.Ω.obj.map (homOfLE (inf_le_left : W false ⊓ W true ≤ W false)).op s0 =
        c.Ω.obj.map (homOfLE (inf_le_right : W false ⊓ W true ≤ W true)).op s1
      have hcompL : homOfLE (inf_le_left : W false ⊓ W true ≤ W false) =
          homOfLE (hinf.le : W false ⊓ W true ≤ ⊥) ≫ homOfLE (bot_le : ⊥ ≤ U01) := rfl
      have hcompR : homOfLE (inf_le_right : W false ⊓ W true ≤ W true) =
          homOfLE (hinf.le : W false ⊓ W true ≤ ⊥) ≫ homOfLE (bot_le : ⊥ ≤ U2) := rfl
      rw [hcompL, hcompR, op_comp, op_comp, c.Ω.obj.map_comp, c.Ω.obj.map_comp]
      exact congrArg (c.Ω.obj.map (homOfLE (hinf.le : W false ⊓ W true ≤ ⊥)).op) h0
    · have hinf : W true ⊓ W false = ⊥ := by rw [inf_comm]; exact U01_inf_U2
      have h0 : c.Ω.obj.map (homOfLE (bot_le : ⊥ ≤ U2)).op s1 =
          c.Ω.obj.map (homOfLE (bot_le : ⊥ ≤ U01)).op s0 := by
        have h' := congrArg yonedaTo hχ_eq.symm
        rw [yonedaTo_comp, yonedaTo_comp] at h'
        exact h'
      change c.Ω.obj.map (homOfLE (inf_le_left : W true ⊓ W false ≤ W true)).op s1 =
        c.Ω.obj.map (homOfLE (inf_le_right : W true ⊓ W false ≤ W false)).op s0
      have hcompL : homOfLE (inf_le_left : W true ⊓ W false ≤ W true) =
          homOfLE (hinf.le : W true ⊓ W false ≤ ⊥) ≫ homOfLE (bot_le : ⊥ ≤ U2) := rfl
      have hcompR : homOfLE (inf_le_right : W true ⊓ W false ≤ W false) =
          homOfLE (hinf.le : W true ⊓ W false ≤ ⊥) ≫ homOfLE (bot_le : ⊥ ≤ U01) := rfl
      rw [hcompL, hcompR, op_comp, op_comp, c.Ω.obj.map_comp, c.Ω.obj.map_comp]
      exact congrArg (c.Ω.obj.map (homOfLE (hinf.le : W true ⊓ W false ≤ ⊥)).op) h0
    · simp [W, sw]
  rcases (c.Ω.property Bool W hW_sup sw hsw_compat).exists with ⟨tΩ, htΩ⟩
  let χ : rep ⊤ ⟶ c.Ω := yonedaFrom tΩ
  have hχ_U01 : repHom (le_top : U01 ≤ ⊤) ≫ χ = c.χ m0 := by
    apply yoneda_ext
    rw [yonedaTo_comp, yonedaTo_yonedaFrom]
    exact htΩ false
  have hχ_U2 : repHom (le_top : U2 ≤ ⊤) ≫ χ = c.χ (𝟙 (rep U2)) := by
    apply yoneda_ext
    rw [yonedaTo_comp, yonedaTo_yonedaFrom]
    exact htΩ true
  let T : C := Limits.pullback χ c.truth
  let p : T ⟶ rep ⊤ := Limits.pullback.fst χ c.truth
  let q : T ⟶ c.Ω₀ := Limits.pullback.snd χ c.truth
  have hp_mono : Mono p := (IsPullback.of_hasPullback χ c.truth).mono_fst_of_mono
  let α0 : rep U0 ⟶ T :=
    Limits.pullback.lift (repHom (le_top : U0 ≤ ⊤)) (toS0 U0_le_U01 U0_ne_U01 ≫ c.χ₀ S0) (by
      have hsub1 : repHom (le_top : U0 ≤ ⊤) = repHom U0_le_U01 ≫ repHom (le_top : U01 ≤ ⊤) :=
        subterminal_rep _ _
      have hsub2 : repHom U0_le_U01 = toS0 U0_le_U01 U0_ne_U01 ≫ m0 := subterminal_rep _ _
      rw [hsub1, Category.assoc, hχ_U01, hsub2, Category.assoc, (c.isPullback m0).w, Category.assoc])
  let α1 : rep U1 ⟶ T :=
    Limits.pullback.lift (repHom (le_top : U1 ≤ ⊤)) (toS0 U1_le_U01 U1_ne_U01 ≫ c.χ₀ S0) (by
      have hsub1 : repHom (le_top : U1 ≤ ⊤) = repHom U1_le_U01 ≫ repHom (le_top : U01 ≤ ⊤) :=
        subterminal_rep _ _
      have hsub2 : repHom U1_le_U01 = toS0 U1_le_U01 U1_ne_U01 ≫ m0 := subterminal_rep _ _
      rw [hsub1, Category.assoc, hχ_U01, hsub2, Category.assoc, (c.isPullback m0).w, Category.assoc])
  let α2 : rep U2 ⟶ T :=
    Limits.pullback.lift (repHom (le_top : U2 ≤ ⊤)) (c.χ₀ (rep U2)) (by
      rw [hχ_U2, ← Category.id_comp (c.χ (𝟙 (rep U2))), (c.isPullback (𝟙 (rep U2))).w])
  let V : X3 → Opens X := fun x =>
    match x with
    | .p0 => U0
    | .p1 => U1
    | .p2 => U2
  let α : (x : X3) → (rep (V x) ⟶ T) := fun x =>
    match x with
    | .p0 => α0
    | .p1 => α1
    | .p2 => α2
  let sT : (x : X3) → T.obj.obj (op (V x)) := fun x => yonedaTo (α x)
  have hsT_compat : ∀ i j : X3,
      T.obj.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (sT i) =
      T.obj.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (sT j) := by
    intro i j
    dsimp [sT]
    rw [← yonedaTo_comp, ← yonedaTo_comp]
    congr 1
    rw [← cancel_mono p]
    exact subterminal_rep _ _
  rcases (T.property X3 V V3_sup sT hsT_compat).exists with ⟨tT, _⟩
  let β : rep ⊤ ⟶ T := yonedaFrom tT
  have hβp : β ≫ p = 𝟙 (rep ⊤) := subterminal_rep _ _
  have hχ_split : c.χ m0 = (repHom (le_top : U01 ≤ ⊤) ≫ β ≫ q) ≫ c.truth := by
    calc c.χ m0
        = repHom (le_top : U01 ≤ ⊤) ≫ χ := hχ_U01.symm
      _ = repHom (le_top : U01 ≤ ⊤) ≫ (β ≫ p) ≫ χ := by rw [hβp, Category.id_comp]
      _ = repHom (le_top : U01 ≤ ⊤) ≫ β ≫ (p ≫ χ) := by simp only [Category.assoc]
      _ = repHom (le_top : U01 ≤ ⊤) ≫ β ≫ (q ≫ c.truth) := by rw [Limits.pullback.condition]
      _ = (repHom (le_top : U01 ≤ ⊤) ≫ β ≫ q) ≫ c.truth := by simp only [Category.assoc]
  let σ : rep U01 ⟶ S0 :=
    (c.isPullback m0).lift (𝟙 (rep U01)) (repHom (le_top : U01 ≤ ⊤) ≫ β ≫ q) (by
      rw [Category.id_comp, hχ_split])
  exact (σ.hom.app (op U01) (PLift.up (le_refl U01))).down.2 rfl

end MO331973

theorem OMA.solution : type_of% @OMA.S_mo_331973.main := by
  intro H
  rcases H MO331973.X with ⟨hfin, _, hcls⟩
  exact MO331973.contradiction_of_topos hfin hcls
