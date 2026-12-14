import OMAStatements.S_mo_477612
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory OMA.S_mo_477612

namespace SmallExample

inductive One : Type 1 where
  | pt

instance : Category.{0} One where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

def incl : One ⥤ Type where
  obj _ := Empty
  map _ := TypeCat.ofHom Empty.elim
  map_id _ := by ext x; exact Empty.elim x
  map_comp _ _ := by ext x; exact Empty.elim x

instance : incl.Full where
  map_surjective := by
    intro X Y f
    refine ⟨(), ?_⟩
    ext x
    exact Empty.elim x

instance : incl.Faithful where
  map_injective := by intro X Y f g _; exact Subsingleton.elim (α := Unit) f g

def ret : Type ⥤ One where
  obj _ := .pt
  map _ := ()

def adj : incl ⊣ ret where
  unit := { app := fun _ => () }
  counit :=
    { app := fun _ => TypeCat.ofHom (fun x : Empty => x.elim)
      naturality := by intros; ext x; exact Empty.elim x }
  left_triangle_components := by intro X; ext x; exact Empty.elim x
  right_triangle_components := by intro Y; rfl

end SmallExample

open SmallExample

private theorem square_ext {C : Type*} [Category C] {P A B Z W : C}
    {a : P ⟶ A} {b : P ⟶ B} {c : A ⟶ Z} {d : B ⟶ Z}
    (h : IsPullbackSquare a b c d) {u v : W ⟶ P}
    (ha : u ≫ a = v ≫ a) (hb : u ≫ b = v ≫ b) : u = v :=
  (h.2 (v ≫ a) (v ≫ b) (by rw [Category.assoc, h.1, Category.assoc])).unique
    ⟨ha, hb⟩ ⟨rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_477612.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X A Y B _ _ _ _ i j Q _ _ a L R b K e
    exact ⟨(a.comp b).restrictFullyFaithful
      (Functor.FullyFaithful.ofFullyFaithful (𝟭 B))
      (Functor.FullyFaithful.ofFullyFaithful i) e (Iso.refl _)⟩
  · intro X A Y B _ _ _ _ i P _ _ a j Q _ _ b L R K e θ h F hF
    let M := R.obj (i.obj F)
    let N := j.obj (Q.obj M)
    let f : N ⟶ M := b.counit.app M
    haveI : IsIso (a.counit.app (L.obj M)) :=
      a.isIso_counit_app_iff_mem_essImage.mpr hF
    haveI : IsIso (a.counit.app (L.obj N)) :=
      a.isIso_counit_app_iff_mem_essImage.mpr ⟨K.obj (Q.obj M), ⟨e.symm.app _⟩⟩
    have hf : j.map (Q.map f) = b.counit.app N := by
      apply (cancel_epi (j.map (b.unit.app (Q.obj M)))).mp
      rw [← j.map_comp]
      simp [f, N]
    let t (Z : Y) := i.map (θ.app Z) ≫ e.inv.app (Q.obj Z)
    have ht (Z : Y) : t Z ≫ L.map (b.counit.app Z) = a.counit.app (L.obj Z) := by
      unfold t
      rw [Category.assoc, h]
    have hn : i.map (P.map (L.map f)) ≫ t M = a.counit.app (L.obj N) := by
      have u := θ.naturality f
      have v := e.inv.naturality (Q.map f)
      simp only [Functor.comp_map] at u v
      unfold t
      rw [← Category.assoc, ← i.map_comp, u, i.map_comp, Category.assoc, v, hf, h]
    change IsIso (L.map f)
    refine ⟨⟨inv (a.counit.app (L.obj M)) ≫ t M, ?_, ?_⟩⟩
    · apply (cancel_epi (a.counit.app (L.obj N))).mp
      have w := a.counit.naturality (L.map f)
      simp only [Functor.comp_map, Functor.id_map] at w
      rw [← Category.assoc, ← w, Category.assoc, IsIso.hom_inv_id_assoc, hn]
      exact (Category.comp_id _).symm
    · rw [Category.assoc, show t M ≫ L.map f = _ from ht M, IsIso.inv_hom_id]
  · intro X A Y B _ _ _ _ i j Q _ _ a L R F h
    haveI := a.isIso_counit_app_iff_mem_essImage.mpr h
    exact ⟨this, inferInstance⟩
  · refine ⟨Type, Type, Type, One, inferInstance, inferInstance, inferInstance,
      inferInstance, 𝟭 _, 𝟭 _, inferInstance, inferInstance, Adjunction.id,
      incl, ret, inferInstance, inferInstance, adj, 𝟭 _, 𝟭 _, Adjunction.id,
      incl, Iso.refl _, Unit, ⟨Unit, ⟨Iso.refl _⟩⟩, ?_⟩
    intro h
    change IsIso (adj.counit.app Unit) at h
    exact Empty.elim (inv (adj.counit.app Unit) ())
  · intro C _ X Y S U V T px py f x₁ x₂ y₁ y₂ r₁ r₂ g i q dx dy dt qc qs
      hx hy ht g₁ g₂ i₁ i₂ hq dx₁ dx₂ dy₁ dy₂ dt₁ dt₂ stable cancel sy cx st
    have hd : dt ≫ i = dx := by
      apply square_ext hx
      · rw [Category.assoc, i₁, dt₁, dx₁]
      · rw [Category.assoc, i₂, dt₂, dx₂]
    have hp : IsPullbackSquare q i dy g := by
      constructor
      · apply square_ext hy
        · rw [Category.assoc, dy₁, Category.comp_id, Category.assoc, g₁,
            ← Category.assoc, i₁, hq]
        · rw [Category.assoc, dy₂, Category.comp_id, Category.assoc, g₂,
            ← Category.assoc, i₂, hq, ht.1]
      · intro W u v huv
        have h₁ := congrArg (fun z => z ≫ y₁) huv
        have h₂ := congrArg (fun z => z ≫ y₂) huv
        simp only [Category.assoc, dy₁, dy₂, Category.comp_id, g₁, g₂] at h₁ h₂
        obtain ⟨w, ⟨w₁, w₂⟩, _⟩ := ht.2 (v ≫ x₁) (v ≫ x₂)
          (by rw [Category.assoc, Category.assoc, ← h₁, h₂])
        refine ⟨w, ⟨?_, ?_⟩, ?_⟩
        · rw [hq, ← Category.assoc, w₁, Category.assoc, ← h₁]
        · apply square_ext hx
          · rw [Category.assoc, i₁, w₁]
          · rw [Category.assoc, i₂, w₂]
        · intro z hz
          apply square_ext ht
          · rw [w₁, ← hz.2, Category.assoc, i₁]
          · rw [w₂, ← hz.2, Category.assoc, i₂]
    exact ⟨hp, hd, cancel dt i (hd.symm ▸ cx) (stable hp sy), st⟩
