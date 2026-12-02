import OMAStatements.S_mo_481527
import Mathlib
open CategoryTheory

namespace H481527

lemma unit_bij {C D : Type*} [Category* C] [Category* D] (i : D ⥤ C) [Reflective i]
    (X : C) {T : C} (hT : i.essImage T) :
    Function.Bijective (fun g : i.obj ((reflector i).obj X) ⟶ T => (reflectorAdjunction i).unit.app X ≫ g) := by
  have := (unitCompPartialBijective X hT).symm.bijective
  rw [show (fun g : i.obj ((reflector i).obj X) ⟶ T => (reflectorAdjunction i).unit.app X ≫ g)
    = ⇑(unitCompPartialBijective X hT).symm from
      funext fun f => (unitCompPartialBijective_symm_apply X hT f).symm]
  exact this

lemma pres {C : Type*} [Category* C] (W₁ W₂ : MorphismProperty C)
    (colocal₁ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W₁ f →
      W₂.isLocal.isLocal.isColocal X ∧ W₂.isLocal.isLocal.isColocal Y)
    {Z Z' : C} (e : Z ⟶ Z') (he : W₂.isLocal.isLocal e) (hZ : W₁.isLocal Z) : W₁.isLocal Z' := by
  intro X Y f hf
  have hX := (colocal₁ f hf).1 e he
  have hY := (colocal₁ f hf).2 e he
  have h0 := hZ f hf
  have key : (fun g : Y ⟶ Z' => f ≫ g) ∘ (fun g : Y ⟶ Z => g ≫ e) =
      (fun g : X ⟶ Z => g ≫ e) ∘ (fun g : Y ⟶ Z => f ≫ g) := by
    funext g; simp
  have := hX.comp h0
  rw [← key] at this
  exact (Function.Bijective.of_comp_iff _ hY).mp this

lemma comp_bij {C : Type*} [Category* C] {X A B T : C} (u : X ⟶ A) (v : A ⟶ B)
    (hu : Function.Bijective (fun g : A ⟶ T => u ≫ g))
    (hv : Function.Bijective (fun g : B ⟶ T => v ≫ g)) :
    Function.Bijective (fun g : B ⟶ T => (u ≫ v) ≫ g) := by
  have := hu.comp hv
  convert this using 1
  funext g; simp

end H481527

open H481527 in
theorem OMA.solution : type_of% @OMA.S_mo_481527.main := by
  intro C D₁ D₂ _ _ _ W₁ W₂ i₁ i₂ _ _ h₁ h₂ colocal₁ colocal₂
  set L₁ := reflector i₁ ⋙ i₁
  set L₂ := reflector i₂ ⋙ i₂
  let η₁ : ∀ X : C, X ⟶ L₁.obj X := fun X => (reflectorAdjunction i₁).unit.app X
  let η₂ : ∀ X : C, X ⟶ L₂.obj X := fun X => (reflectorAdjunction i₂).unit.app X
  have b₁ : ∀ X T, W₁.isLocal T → Function.Bijective (fun g : L₁.obj X ⟶ T => η₁ X ≫ g) :=
    fun X T hT => unit_bij i₁ X (h₁ ▸ hT)
  have b₂ : ∀ X T, W₂.isLocal T → Function.Bijective (fun g : L₂.obj X ⟶ T => η₂ X ≫ g) :=
    fun X T hT => unit_bij i₂ X (h₂ ▸ hT)
  have l₁ : ∀ X, W₁.isLocal (L₁.obj X) := fun X => h₁ ▸ i₁.obj_mem_essImage _
  have l₂ : ∀ X, W₂.isLocal (L₂.obj X) := fun X => h₂ ▸ i₂.obj_mem_essImage _
  have e₁ : ∀ X, W₁.isLocal.isLocal (η₁ X) := fun X T hT => b₁ X T hT
  have e₂ : ∀ X, W₂.isLocal.isLocal (η₂ X) := fun X T hT => b₂ X T hT
  -- both composites land in both local classes
  have lF1 : ∀ X, W₁.isLocal (L₂.obj (L₁.obj X)) := fun X =>
    pres W₁ W₂ colocal₁ (η₂ _) (e₂ _) (l₁ X)
  have lG2 : ∀ X, W₂.isLocal (L₁.obj (L₂.obj X)) := fun X =>
    pres W₂ W₁ colocal₂ (η₁ _) (e₁ _) (l₂ X)
  let u : ∀ X, X ⟶ L₂.obj (L₁.obj X) := fun X => η₁ X ≫ η₂ _
  let v : ∀ X, X ⟶ L₁.obj (L₂.obj X) := fun X => η₂ X ≫ η₁ _
  have bu : ∀ X T, W₁.isLocal T → W₂.isLocal T →
      Function.Bijective (fun g : L₂.obj (L₁.obj X) ⟶ T => u X ≫ g) := fun X T t1 t2 =>
    comp_bij _ _ (b₁ X T t1) (b₂ _ T t2)
  have bv : ∀ X T, W₁.isLocal T → W₂.isLocal T →
      Function.Bijective (fun g : L₁.obj (L₂.obj X) ⟶ T => v X ≫ g) := fun X T t1 t2 =>
    comp_bij _ _ (b₂ X T t2) (b₁ _ T t1)
  have nu : ∀ {X Y} (h : X ⟶ Y), h ≫ u Y = u X ≫ L₂.map (L₁.map h) := by
    intro X Y h
    simp only [u, η₁, η₂, Category.assoc]
    have a1 := (reflectorAdjunction i₁).unit.naturality h
    have a2 := (reflectorAdjunction i₂).unit.naturality (L₁.map h)
    simp only [Functor.id_map, Functor.comp_map] at a1 a2
    rw [reassoc_of% a1]
    simp only [L₁, L₂, Functor.comp_map] at a2 ⊢
    rw [a2]
  have nv : ∀ {X Y} (h : X ⟶ Y), h ≫ v Y = v X ≫ L₁.map (L₂.map h) := by
    intro X Y h
    simp only [v, η₁, η₂, Category.assoc]
    have a1 := (reflectorAdjunction i₂).unit.naturality h
    have a2 := (reflectorAdjunction i₁).unit.naturality (L₂.map h)
    simp only [Functor.id_map, Functor.comp_map] at a1 a2
    rw [reassoc_of% a1]
    simp only [L₁, L₂, Functor.comp_map] at a2 ⊢
    rw [a2]
  choose φ hφ using fun X => (bu X _ (l₁ _) (lG2 X)).2 (v X)
  choose ψ hψ using fun X => (bv X _ (lF1 X) (l₂ _)).2 (u X)
  simp only at hφ hψ
  refine ⟨NatIso.ofComponents (fun X => ⟨φ X, ψ X, ?_, ?_⟩) ?_⟩
  · apply (bu X _ (lF1 X) (l₂ _)).1
    simp only
    rw [← Category.assoc, hφ, hψ]; exact (Category.comp_id _).symm
  · apply (bv X _ (l₁ _) (lG2 X)).1
    simp only
    rw [← Category.assoc, hψ, hφ]; exact (Category.comp_id _).symm
  · intro X Y h
    apply (bu X _ (l₁ _) (lG2 Y)).1
    show u X ≫ L₂.map (L₁.map h) ≫ φ Y = u X ≫ φ X ≫ L₁.map (L₂.map h)
    rw [← Category.assoc, ← nu, Category.assoc, hφ, ← Category.assoc (u X), hφ, nv]
