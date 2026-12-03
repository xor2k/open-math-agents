import OMAStatements.S_mo_347860

namespace OMA.S_mo_347860.Proof

open CategoryTheory Opposite TopologicalSpace

universe u v

variable {X : TopCat.{u}} {S : X.Sheaf (Type v)} {U : Opens X}

private lemma restrictSection_id (V : Opens X) (s : S.1.obj (op V)) :
    restrictSection S (le_refl V) s = s := by
  simp [restrictSection]

private lemma restrictSection_comp {V W Z : Opens X} (h₁ : Z ≤ W) (h₂ : W ≤ V)
    (s : S.1.obj (op V)) :
    restrictSection S h₁ (restrictSection S h₂ s) = restrictSection S (h₁.trans h₂) s := by
  simp [restrictSection, ← Functor.map_comp_apply, ← op_comp]

private lemma eq_of_locally_eq_types {ι : Type*} (V : ι → Opens X)
    (s t : S.1.obj (op (iSup V)))
    (h : ∀ i, S.1.map (Opens.leSupr V i).op s = S.1.map (Opens.leSupr V i).op t) : s = t := by
  let sf : ∀ i : ι, S.1.obj (op (V i)) := fun i => S.1.map (Opens.leSupr V i).op s
  have hcompat : TopCat.Presheaf.IsCompatible S.1 V sf := by
    intro i j
    simp_rw [sf, ← ConcreteCategory.comp_apply, ← S.1.map_comp]
    rfl
  obtain ⟨gl, -, gl_uniq⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types S.property sf hcompat
  exact (gl_uniq s fun _ => rfl).trans (gl_uniq t fun i => (h i).symm).symm

private lemma subsingletonSections_ext {A B : SubsingletonSections S U}
    (h : A.sections = B.sections) : A = B := by
  cases A; cases B; simp only [SubsingletonSections.mk.injEq]; exact h

private lemma describes_unique {A : SubsingletonSections S U} {p₁ p₂ : PartialSection S U}
    (h₁ : Describes A p₁) (h₂ : Describes A p₂) : p₁ = p₂ := by
  rcases p₁ with ⟨⟨V₁, hV₁⟩, s₁⟩
  rcases p₂ with ⟨⟨V₂, hV₂⟩, s₂⟩
  have hs₁ : s₁ ∈ A.sections V₁ := (h₁ V₁ s₁).mpr ⟨le_rfl, restrictSection_id V₁ s₁⟩
  have hs₂ : s₂ ∈ A.sections V₂ := (h₂ V₂ s₂).mpr ⟨le_rfl, restrictSection_id V₂ s₂⟩
  obtain ⟨h₁₂, h_eq₁⟩ := (h₂ V₁ s₁).mp hs₁
  obtain ⟨h₂₁, _⟩ := (h₁ V₂ s₂).mp hs₂
  have hV : V₁ = V₂ := le_antisymm h₁₂ h₂₁
  subst hV
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  rw [← h_eq₁, restrictSection_id]

private noncomputable def ofPartialSection (p : PartialSection S U) : SubsingletonSections S U where
  sections W := { s | ∃ h : W ≤ p.1.1, restrictSection S h p.2 = s }
  within := fun ⟨h, _⟩ => h.trans p.1.2
  unique _ _ h₁ _ h₂ := by
    rcases h₁ with ⟨_, rfl⟩
    rcases h₂ with ⟨_, rfl⟩
    rfl
  restrict := fun h' _ ⟨h, hs⟩ => ⟨h'.trans h, by rw [← hs, restrictSection_comp]⟩
  local_mem D s hs := by
    have h_sup : ⨆ W : D, W.1 ≤ p.1.1 := iSup_le fun W => (hs W).choose
    refine ⟨h_sup, ?_⟩
    apply eq_of_locally_eq_types (fun W : D => W.1)
    intro W
    have hW := (hs W).choose_spec
    change restrictSection S (le_iSup (fun T : D => T.1) W) (restrictSection S h_sup p.2) =
      restrictSection S (le_iSup (fun T : D => T.1) W) s
    rw [restrictSection_comp, ← hW]

private lemma describes_ofPartialSection (p : PartialSection S U) :
    Describes (ofPartialSection p) p := by
  intro W s
  rfl

private noncomputable def toPartialSection (A : SubsingletonSections S U) : PartialSection S U :=
  let D : Set (Opens X) := { W | (A.sections W).Nonempty }
  let V₀ : Opens X := ⨆ W : D, W.1
  have hV₀ : V₀ ≤ U := iSup_le fun W => let ⟨_, hs⟩ := W.2; A.within hs
  let sf : ∀ W : D, S.1.obj (op W.1) := fun W => W.2.some
  have hcompat : TopCat.Presheaf.IsCompatible S.1 (fun W : D => W.1) sf := by
    intro W₁ W₂
    have h₁ : restrictSection S inf_le_left (sf W₁) ∈ A.sections (W₁.1 ⊓ W₂.1) :=
      A.restrict inf_le_left W₁.2.some_mem
    have h₂ : restrictSection S inf_le_right (sf W₂) ∈ A.sections (W₁.1 ⊓ W₂.1) :=
      A.restrict inf_le_right W₂.2.some_mem
    exact A.unique (W₁.1 ⊓ W₂.1) h₁ h₂
  let s₀ : S.1.obj (op V₀) :=
    (TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types S.property sf hcompat).choose
  ⟨⟨V₀, hV₀⟩, s₀⟩

private lemma describes_toPartialSection (A : SubsingletonSections S U) :
    Describes A (toPartialSection A) := by
  let D : Set (Opens X) := { W | (A.sections W).Nonempty }
  let V₀ : Opens X := ⨆ W : D, W.1
  let sf : ∀ W : D, S.1.obj (op W.1) := fun W => W.2.some
  have hcompat : TopCat.Presheaf.IsCompatible S.1 (fun W : D => W.1) sf := by
    intro W₁ W₂
    exact A.unique (W₁.1 ⊓ W₂.1) (A.restrict inf_le_left W₁.2.some_mem)
      (A.restrict inf_le_right W₂.2.some_mem)
  have hs₀_spec : ∀ W : D, restrictSection S (le_iSup (fun T : D => T.1) W)
      (toPartialSection A).2 = sf W :=
    (TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types S.property sf hcompat).choose_spec.1
  have hs₀_mem : (toPartialSection A).2 ∈ A.sections V₀ := by
    apply A.local_mem D
    intro W
    rw [hs₀_spec W]
    exact W.2.some_mem
  intro W s
  constructor
  · intro hs
    have hW : W ≤ V₀ := le_iSup (fun T : D => T.1) ⟨W, ⟨s, hs⟩⟩
    refine ⟨hW, A.unique W (A.restrict hW hs₀_mem) hs⟩
  · rintro ⟨hW, rfl⟩
    exact A.restrict hW hs₀_mem

noncomputable def equiv (X : TopCat.{u}) (S : X.Sheaf (Type v)) (U : Opens X) :
    SubsingletonSections S U ≃ PartialSection S U where
  toFun := toPartialSection
  invFun := ofPartialSection
  left_inv A := by
    apply subsingletonSections_ext
    ext W s
    exact (describes_toPartialSection A W s).symm
  right_inv p := by
    exact describes_unique (describes_toPartialSection (ofPartialSection p))
      (describes_ofPartialSection p)

end OMA.S_mo_347860.Proof

theorem OMA.solution : type_of% @OMA.S_mo_347860.main := by
  intro X S U
  exact ⟨OMA.S_mo_347860.Proof.equiv X S U, fun A =>
    OMA.S_mo_347860.Proof.describes_toPartialSection A⟩
