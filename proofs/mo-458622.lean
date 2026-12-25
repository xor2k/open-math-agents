import OMAStatements.S_mo_458622
import Mathlib

namespace OMA_Helpers
open CategoryTheory Simplicial Opposite OMA.S_mo_458622

/-- the vertex i of the n-simplex -/
def vtx (n : SimplexCategory) (i : Fin (n.len + 1)) : (⦋0⦌ : SimplexCategory) ⟶ n :=
  SimplexCategory.const _ n i

lemma vtx_comp {m n : SimplexCategory} (i : Fin (m.len + 1)) (α : m ⟶ n) :
    vtx m i ≫ α = vtx n (α.toOrderHom i) := by
  ext j; rfl

lemma app_nat {F X : SSet.{0}} (p : F ⟶ X) {a b : SimplexCategoryᵒᵖ} (α : a ⟶ b) (z : F.obj a) :
    p.app b (F.map α z) = X.map α (p.app a z) :=
  NatTrans.naturality_apply p α z

lemma app_congr {F X : SSet.{0}} {p q : F ⟶ X} (h : p = q) (a : SimplexCategoryᵒᵖ) (z : F.obj a) :
    p.app a z = q.app a z := by rw [h]

section
variable {X : SSet.{0}} (hX : OneEdge X) (F : Over X) (hF : IsSheaf X F)
include hX hF

lemma edge (z : F.left.obj (op ⦋1⦌)) (i : Fin 2) (w : F.left.obj (op ⦋0⦌))
    (hw : F.left.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w = z) :
    F.left.map (vtx ⦋1⦌ i).op z = w := by
  rw [← hw, ← F.left.map_comp_apply, ← op_comp]
  have : vtx ⦋1⦌ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ := by
    ext j; exact congrArg _ (Subsingleton.elim (α := Fin 1) _ _)
  rw [this, op_id, F.left.map_id_apply]

lemma edge_eq (z : F.left.obj (op ⦋1⦌)) :
    F.left.map (vtx ⦋1⦌ 0).op z = F.left.map (vtx ⦋1⦌ 1).op z := by
  obtain ⟨⟨v, hv⟩, e, he⟩ := hX
  obtain ⟨w, ⟨-, hw⟩, -⟩ := hF (op ⦋0⦌) (op ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v z
    ((he _).trans (he _).symm)
  rw [edge ⟨⟨v, hv⟩, e, he⟩ F hF z 0 w hw, edge ⟨⟨v, hv⟩, e, he⟩ F hF z 1 w hw]

lemma vtx_eq (n : SimplexCategory) (z : F.left.obj (op n)) (i : Fin (n.len + 1)) :
    F.left.map (vtx n i).op z = F.left.map (vtx n 0).op z := by
  let g : (⦋1⦌ : SimplexCategory) ⟶ n := SimplexCategory.mkOfLe 0 i (Fin.zero_le i)
  have h := edge_eq hX F hF (F.left.map g.op z)
  rw [← F.left.map_comp_apply, ← F.left.map_comp_apply, ← op_comp, ← op_comp, vtx_comp,
    vtx_comp] at h
  exact h.symm

lemma essSurj_aux : Nonempty ((constOver X).obj (F.left.obj (op ⦋0⦌)) ≅ F) := by
  let φ : F ⟶ (constOver X).obj (F.left.obj (op ⦋0⦌)) := Over.homMk
    { app := fun n => ↾fun z => (F.left.map (vtx n.unop 0).op z, F.hom.app n z)
      naturality := by
        intro a b α
        ext z
        refine Prod.ext ?_ (app_nat F.hom α z)
        change F.left.map (vtx b.unop 0).op (F.left.map α z) = F.left.map (vtx a.unop 0).op z
        rw [← vtx_eq hX F hF a.unop z (α.unop.toOrderHom 0), ← vtx_comp, op_comp,
          F.left.map_comp_apply]
        rfl } (by ext n z; rfl)
  have hb : ∀ n, Function.Bijective (φ.left.app n) := by
    intro n
    obtain ⟨⟨v, hv⟩, -⟩ := hX
    constructor
    · intro z z' h
      have h1 : F.left.map (vtx n.unop 0).op z = F.left.map (vtx n.unop 0).op z' :=
        congrArg Prod.fst h
      have h2 : F.hom.app n z = F.hom.app n z' := congrArg Prod.snd h
      exact (hF n (op ⦋0⦌) (vtx n.unop 0).op (F.hom.app n z') (F.left.map (vtx n.unop 0).op z')
        ((hv _).trans (hv _).symm)).unique ⟨h2, h1⟩ ⟨rfl, rfl⟩
    · rintro ⟨s, x⟩
      obtain ⟨z, ⟨h1, h2⟩, -⟩ := hF n (op ⦋0⦌) (vtx n.unop 0).op x s ((hv _).trans (hv _).symm)
      exact ⟨z, Prod.ext h2 h1⟩
  have : ∀ n, IsIso (φ.left.app n) := fun n => (isIso_iff_bijective _).2 (hb n)
  have : IsIso φ.left := NatIso.isIso_of_isIso_app _
  have : IsIso ((Over.forget X).map φ) := this
  have : IsIso φ := isIso_of_reflects_iso φ (Over.forget X)
  exact ⟨(asIso φ).symm⟩
end

/-- a point of the constant sheaf -/
def pt {X : SSet.{0}} {S : Type} {n : SimplexCategoryᵒᵖ} (s : S) (x : X.obj n) :
    ((constOver X).obj S).left.obj n := ((s, x) : S × X.obj n)

/-- first component -/
def pr {X : SSet.{0}} {S : Type} {n : SimplexCategoryᵒᵖ}
    (z : ((constOver X).obj S).left.obj n) : S := (show S × X.obj n from z).1

lemma full_aux {X : SSet.{0}} (hX : OneEdge X) {S T : Type}
    (g : (constOver X).obj S ⟶ (constOver X).obj T) : ∃ f : S ⟶ T, (constOver X).map f = g := by
  obtain ⟨⟨v, hv⟩, -⟩ := hX
  refine ⟨↾fun s => pr (g.left.app (op ⦋0⦌) (pt s v)), ?_⟩
  ext n z
  obtain ⟨s, x⟩ := z
  have h2 : ((constOver X).obj T).hom.app n (g.left.app n (pt s x)) = x :=
    app_congr (Over.w g) n (pt s x)
  have h1 := app_nat g.left (vtx n.unop 0).op (pt s x)
  have h3 : ((constOver X).obj S).left.map (vtx n.unop 0).op (pt s x) = pt s v :=
    Prod.ext rfl (hv _)
  have h4 : pr (g.left.app (op ⦋0⦌) (pt s v)) = pr (g.left.app n (pt s x)) :=
    (congrArg (fun k => pr (g.left.app (op ⦋0⦌) k)) h3).symm.trans (congrArg pr h1)
  exact Prod.ext h4 h2.symm

lemma equiv {X : SSet.{0}} (hX : OneEdge X) : (constSheaf X).IsEquivalence where
  faithful := ⟨by
    intro S T f g h
    obtain ⟨⟨v, hv⟩, -⟩ := hX
    ext s
    have h1 : (constOver X).map f = (constOver X).map g := congrArg (fun k => k.hom) h
    have h2 := app_congr (congrArg (fun k => Over.Hom.left k) h1) (op ⦋0⦌) (pt s v)
    exact congrArg pr h2⟩
  full := ⟨by
    intro S T g
    obtain ⟨f, hf⟩ := full_aux hX g.hom
    exact ⟨f, ObjectProperty.hom_ext _ hf⟩⟩
  essSurj := ⟨fun F => by
    obtain ⟨i⟩ := essSurj_aux hX F.obj F.property
    exact ⟨_, ⟨(IsSheaf X).fullyFaithfulι.preimageIso i⟩⟩⟩

/-- the simplicial two-sphere -/
def sphere : SSet.{0} where
  obj n := {y : (⦋2⦌ ⟶ n.unop) → Prop // ∃ σ : n.unop ⟶ ⦋2⦌, ∀ f, y f ↔ f ≫ σ = 𝟙 _}
  map α := ↾fun y => ⟨fun f => y.1 (f ≫ α.unop), by
    obtain ⟨σ, h⟩ := y.2
    exact ⟨α.unop ≫ σ, fun f => (h _).trans (by rw [Category.assoc])⟩⟩
  map_id n := by
    ext y f
    exact iff_of_eq (congrArg y.1 (Category.comp_id f))
  map_comp α β := by
    ext y f
    exact iff_of_eq (congrArg y.1 (Category.assoc f _ _).symm)

lemma eq_id_iff (g : (⦋2⦌ : SimplexCategory) ⟶ ⦋2⦌) :
    g = 𝟙 _ ↔ g.toOrderHom 0 = (0 : Fin 3) ∧ g.toOrderHom 1 = (1 : Fin 3) ∧
      g.toOrderHom 2 = (2 : Fin 3) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext j
    change Fin 3 at j
    fin_cases j
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
    · exact congrArg Fin.val h2

lemma sphere_low (n : SimplexCategory) (hn : n.len < 2) :
    ∃ v : sphere.obj (op n), ∀ w, w = v := by
  have key : ∀ (σ : n ⟶ ⦋2⦌) (f : ⦋2⦌ ⟶ n), f ≫ σ ≠ 𝟙 _ := by
    intro σ f h
    have : Mono (f ≫ σ) := by rw [h]; infer_instance
    have : Mono f := mono_of_mono f σ
    have := SimplexCategory.len_le_of_mono f
    simp at this
    omega
  refine ⟨⟨fun _ => False, SimplexCategory.const _ _ 0, fun f => ?_⟩, ?_⟩
  · simpa using key _ f
  · rintro ⟨y, σ, h⟩
    refine Subtype.ext (funext fun f => ?_)
    simpa [h] using key σ f

open Classical in
/-- the fundamental cocycle -/
noncomputable def cc (y : sphere _⦋2⦌) : ℤ := if y.1 (𝟙 _) then 1 else 0

lemma cc_pos (y : sphere _⦋2⦌) (h : y.1 (𝟙 _)) : cc y = 1 := if_pos h
lemma cc_neg (y : sphere _⦋2⦌) (h : ¬ y.1 (𝟙 _)) : cc y = 0 := if_neg h

lemma comb : ∀ a b c d : Fin 3, a ≤ b → b ≤ c → c ≤ d →
    ((if b = 0 ∧ c = 1 ∧ d = 2 then 1 else 0) - (if a = 0 ∧ c = 1 ∧ d = 2 then 1 else 0)
    + (if a = 0 ∧ b = 1 ∧ d = 2 then 1 else 0) - (if a = 0 ∧ b = 1 ∧ c = 2 then 1 else 0) : ℤ)
    = 0 := by decide

lemma cc_cocycle : IsCocycle sphere cc := by
  rintro ⟨y, σ, h⟩
  have key : ∀ i : Fin 4, cc (sphere.δ i ⟨y, σ, h⟩) =
      if (σ.toOrderHom (i.succAbove 0) = (0 : Fin 3) ∧ σ.toOrderHom (i.succAbove 1) = (1 : Fin 3) ∧
        σ.toOrderHom (i.succAbove 2) = (2 : Fin 3)) then 1 else 0 := by
    intro i
    have := (h (𝟙 _ ≫ SimplexCategory.δ i)).trans (eq_id_iff _)
    split_ifs with hc
    · exact cc_pos _ (this.2 hc)
    · exact cc_neg _ (fun h' => hc (this.1 h'))
  rw [key, key, key, key]
  exact comb (σ.toOrderHom (0 : Fin 4)) (σ.toOrderHom (1 : Fin 4)) (σ.toOrderHom (2 : Fin 4))
    (σ.toOrderHom (3 : Fin 4)) (σ.toOrderHom.monotone (by decide))
    (σ.toOrderHom.monotone (by decide)) (σ.toOrderHom.monotone (by decide))

lemma cc_not : ¬ IsCoboundary sphere cc := by
  rintro ⟨b, hb⟩
  obtain ⟨e, he⟩ := sphere_low ⦋1⦌ (by decide)
  have hbe : ∀ w, b w = b e := fun w => congrArg b (he w)
  have hc : ∀ t, cc t = b e := fun t => (hb t).trans (by simp only [hbe]; ring)
  have h1 := (cc_pos ⟨fun f => f ≫ 𝟙 _ = 𝟙 _, 𝟙 _, fun f => Iff.rfl⟩
    (Category.comp_id _)).symm.trans (hc _)
  have h2 := (cc_neg ⟨fun f => f ≫ SimplexCategory.const _ _ 0 = 𝟙 _,
    SimplexCategory.const _ _ 0, fun f => Iff.rfl⟩ (fun h => by
      have := ((eq_id_iff _).1 h).2.1
      exact absurd this (by decide))).symm.trans (hc _)
  exact one_ne_zero (h1.trans h2.symm)

end OMA_Helpers

open OMA_Helpers OMA.S_mo_458622 CategoryTheory Simplicial Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_458622.main := by
  refine ⟨fun X hX => equiv hX, ?_, sphere, ⟨sphere_low ⦋0⦌ (by decide), sphere_low ⦋1⦌ (by decide)⟩,
    cc, cc_cocycle, cc_not⟩
  intro X hX c _
  obtain ⟨v, hv⟩ := hX (op ⦋2⦌)
  refine ⟨fun _ => c v, fun t => ?_⟩
  rw [hv t]; ring
