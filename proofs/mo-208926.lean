import OMAStatements.S_mo_208926

namespace OMA.S_mo_208926.ProofHelpers
open CategoryTheory

private lemma part1 {M : Type u} {D : Type v} {B : Type w}
    [Category.{i} M] [Category.{j} D] [Category.{k} B]
    (F : M ⥤ D) (q : D ⥤ B) (ht : HasTransport (F ⋙ q))
    (hcancel : ∀ (x y : M) (f : x ⟶ y) (a b : vertical q (F.obj x)),
      a.val.hom ≫ F.map f = b.val.hom ≫ F.map f → a = b) :
    Identifies F q ↔ ∀ x, Function.Bijective (comparison F q x) := by
  constructor
  · rintro ⟨e, he, _⟩ x
    have hfun : (comparison F q x : _ → _) = (e x : _ → _) :=
      funext (fun a => (he x a).symm)
    rw [hfun]
    exact (e x).bijective
  · intro hbij
    refine ⟨fun x => MulEquiv.ofBijective (comparison F q x) (hbij x), fun _ _ => rfl, ?_⟩
    intro x y f a b
    constructor
    · intro h
      change F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom
      rw [← F.map_comp, ← F.map_comp, h]
    · intro h
      obtain ⟨a', ha'⟩ := ht x y f b
      have h' : (comparison F q x a').val.hom ≫ F.map f =
          (comparison F q x a).val.hom ≫ F.map f := by
        change F.map a'.val.hom ≫ F.map f = F.map a.val.hom ≫ F.map f
        rw [← F.map_comp, ha', F.map_comp]
        exact h.symm
      have haa' : a' = a := (hbij x).injective (hcancel x y f _ _ h')
      rw [← haa']
      exact ha'

private lemma comparison_injective {M : Type u} {D : Type v} {B : Type w}
    [Category.{i} M] [Category.{j} D] [Category.{k} B]
    (F : M ⥤ D) (q : D ⥤ B) [F.Faithful] (x : M) :
    Function.Injective (comparison F q x) := by
  intro a b hab
  have hhom : F.map a.val.hom = F.map b.val.hom := congrArg (fun z => z.val.hom) hab
  exact Subtype.ext (Iso.ext (F.map_injective hhom))

private lemma part2 {M : Type u} {D : Type v} {B : Type w}
    [Category.{i} M] [Category.{j} D] [Category.{k} B]
    (F : M ⥤ D) (q : D ⥤ B) [F.Faithful] :
    Identifies F q ↔ ∀ x, Function.Surjective (comparison F q x) := by
  constructor
  · rintro ⟨e, he, _⟩ x b
    obtain ⟨a, ha⟩ := (e x).surjective b
    exact ⟨a, (he x a).symm.trans ha⟩
  · intro hsurj
    refine ⟨fun x => MulEquiv.ofBijective (comparison F q x)
      ⟨comparison_injective F q x, hsurj x⟩, fun _ _ => rfl, ?_⟩
    intro x y f a b
    constructor
    · intro h
      change F.map a.val.hom ≫ F.map f = F.map f ≫ F.map b.val.hom
      rw [← F.map_comp, ← F.map_comp, h]
    · intro h
      apply F.map_injective
      rw [F.map_comp, F.map_comp]
      exact h

private lemma part3 {M : Type u} {D : Type v} {B : Type w}
    [Category.{i} M] [Category.{j} D] [Category.{k} B]
    (F : M ⥤ D) (q : D ⥤ B) [F.Full] [F.Faithful] :
    Identifies F q := by
  rw [part2]
  intro x b
  let ihom : x ⟶ x := F.preimage b.val.hom
  let iinv : x ⟶ x := F.preimage b.val.inv
  have h1 : ihom ≫ iinv = 𝟙 x := by
    apply F.map_injective
    simpa only [ihom, iinv, F.map_comp, F.map_preimage, F.map_id] using b.val.hom_inv_id
  have h2 : iinv ≫ ihom = 𝟙 x := by
    apply F.map_injective
    simpa only [ihom, iinv, F.map_comp, F.map_preimage, F.map_id] using b.val.inv_hom_id
  let u : Aut x := ⟨ihom, iinv, h1, h2⟩
  have hu : u ∈ vertical (F ⋙ q) x := by
    change onAut (F ⋙ q) x u = 1
    apply Iso.ext
    change q.map (F.map ihom) = 𝟙 (q.obj (F.obj x))
    rw [F.map_preimage]
    exact congrArg Iso.hom b.property
  refine ⟨⟨u, hu⟩, ?_⟩
  apply Subtype.ext
  apply Iso.ext
  change F.map ihom = b.val.hom
  exact F.map_preimage b.val.hom

private lemma part4 {D : Type v} {B : Type w}
    [Category.{j} D] [Category.{k} B]
    (T : D) (x : Under T) (q : D ⥤ B) (a : vertical q x.right) :
    a ∈ Set.range (comparison (Under.forget T) q x) ↔ x.hom ≫ a.val.hom = x.hom := by
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact u.val.hom.w
  · intro h
    have hinv : x.hom ≫ a.val.inv = x.hom := by
      calc x.hom ≫ a.val.inv
          = (x.hom ≫ a.val.hom) ≫ a.val.inv := by rw [h]
        _ = x.hom ≫ (a.val.hom ≫ a.val.inv) := by rw [Category.assoc]
        _ = x.hom := by rw [a.val.hom_inv_id, Category.comp_id]
    let uhom : x ⟶ x := Under.homMk a.val.hom h
    let uinv : x ⟶ x := Under.homMk a.val.inv hinv
    have h1 : uhom ≫ uinv = 𝟙 x := by
      ext
      exact a.val.hom_inv_id
    have h2 : uinv ≫ uhom = 𝟙 x := by
      ext
      exact a.val.inv_hom_id
    let u : Aut x := ⟨uhom, uinv, h1, h2⟩
    have hu : u ∈ vertical (Under.forget T ⋙ q) x := by
      change onAut (Under.forget T ⋙ q) x u = 1
      apply Iso.ext
      exact congrArg Iso.hom a.property
    refine ⟨⟨u, hu⟩, ?_⟩
    apply Subtype.ext
    apply Iso.ext
    rfl

private lemma part5 :
    ∃ x : Under (PUnit : Type), x.right = Bool ∧
      ¬ Function.Surjective (comparison (Under.forget (PUnit : Type))
        ((Functor.const (Type 0)).obj (PUnit : Type)) x) := by
  let x : Under (PUnit : Type) := Under.mk (TypeCat.ofHom (fun (_ : PUnit) => true))
  refine ⟨x, rfl, ?_⟩
  intro hsurj
  let swap : x.right ⟶ x.right := TypeCat.ofHom Bool.not
  have hswap : swap ≫ swap = 𝟙 x.right := by
    ext t
    exact Bool.not_not t
  let swapIso : Aut x.right := ⟨swap, swap, hswap, hswap⟩
  let q := (Functor.const (Type 0)).obj (PUnit : Type)
  have hvert : swapIso ∈ vertical q x.right := by
    change onAut q x.right swapIso = 1
    apply Iso.ext
    rfl
  let a : vertical q x.right := ⟨swapIso, hvert⟩
  have ha : x.hom ≫ a.val.hom = x.hom :=
    (part4 (PUnit : Type) x q a).mp (hsurj a)
  have hfalse : false = true := ConcreteCategory.congr_hom ha PUnit.unit
  exact Bool.noConfusion hfalse

end OMA.S_mo_208926.ProofHelpers

theorem OMA.solution : type_of% @OMA.S_mo_208926.main := by
  intro M D B _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_208926.ProofHelpers.part1
  · exact OMA.S_mo_208926.ProofHelpers.part2
  · exact fun F q _ _ => OMA.S_mo_208926.ProofHelpers.part3 F q
  · exact OMA.S_mo_208926.ProofHelpers.part4
  · exact OMA.S_mo_208926.ProofHelpers.part5
