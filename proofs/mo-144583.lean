import OMAStatements.S_mo_144583
open CategoryTheory FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open scoped FirstOrder
universe u v w

namespace Joint
variable {L : FirstOrder.Language.{u,v}}

private lemma transfer {A B : Type w} [L.Structure A] [L.Structure B]
    [Nonempty A] [Nonempty B] (h : A ≅[L] B) (φ : L.Formula A)
    (hp : φ.Realize (id : A → A)) : ∃ f : A → B, φ.Realize f := by
  classical
  have ha : A ⊨ φ.exClosure := by
    apply Formula.exists_realize_equivSentence_iff_realize_exClosure.mp
    refine ⟨id, ?_⟩
    exact (Formula.realize_equivSentence_symm A _ id).mp (by simpa using hp)
  obtain ⟨f, hf⟩ := Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr
    ((elementarilyEquivalent_iff.mp h _).mp ha)
  exact ⟨f, by simpa using (Formula.realize_equivSentence_symm B _ f).mpr hf⟩

private def diag (L : FirstOrder.Language.{u,v}) {A I : Type w} [L.Structure A] (i : A → I) :
    L[[I]].Theory :=
  {σ | ∃ φ : L.Formula A, φ.Realize (id : A → A) ∧
    Formula.equivSentence (φ.relabel i) = σ}

private lemma embed {A I D : Type w} [L.Structure A] [L.Structure D]
    [L[[I]].Structure D] [(L.lhomWithConstants I).IsExpansionOn D]
    (i : A → I) (h : D ⊨ diag L i) : Nonempty (A ↪ₑ[L] D) := by
  let f : A → D := fun a => L.con (i a)
  have keep (φ : L.Formula A) (hp : φ.Realize (id : A → A)) : φ.Realize f := by
    exact Formula.realize_relabel.mp ((Formula.realize_equivSentence D (φ.relabel i)).mp
      (h.realize_of_mem _ ⟨φ, hp, rfl⟩))
  refine ⟨⟨f, ?_⟩⟩
  intro n φ x
  have aux (ψ : L.Formula (Fin n)) (hp : ψ.Realize x) : ψ.Realize (f ∘ x) :=
    Formula.realize_relabel.mp (keep (ψ.relabel x) (Formula.realize_relabel.mpr hp))
  exact ⟨fun hp => Classical.byContradiction fun hn =>
    Formula.realize_not.mp (aux φ.not (Formula.realize_not.mpr hn)) hp, aux φ⟩

private lemma sat (A B : Type w) [L.Structure A] [L.Structure B]
    [Nonempty A] [Nonempty B] (h : A ≅[L] B) :
    (diag L (Sum.inl : A → A ⊕ B) ∪ diag L (Sum.inr : B → A ⊕ B)).IsSatisfiable := by
  classical
  apply isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro s hs
  have aux : ∃ φ : L.Formula A, φ.Realize (id : A → A) ∧
      ∀ f : A → B, φ.Realize f → ∀ σ ∈ s,
        (Formula.equivSentence.symm σ).Realize (Sum.elim f id) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, Formula.realize_top.mpr trivial, by simp⟩
    | @insert σ s _ ih =>
      obtain ⟨φ, hp, ih'⟩ := ih (fun τ ht => hs (Finset.mem_insert_of_mem ht))
      rcases hs (Finset.mem_insert_self σ s) with ⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩
      · refine ⟨φ ⊓ ψ, Formula.realize_inf.mpr ⟨hp, hψ⟩, ?_⟩
        intro f hf τ ht
        obtain ⟨hf₁, hf₂⟩ := Formula.realize_inf.mp hf
        rcases Finset.mem_insert.mp ht with rfl | ht
        · rw [_root_.Equiv.symm_apply_apply, Formula.realize_relabel]
          exact hf₂
        · exact ih' f hf₁ τ ht
      · refine ⟨φ, hp, ?_⟩
        intro f hf τ ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · rw [_root_.Equiv.symm_apply_apply, Formula.realize_relabel]
          exact hψ
        · exact ih' f hf τ ht
  obtain ⟨φ, hp, hφ⟩ := aux
  obtain ⟨f, hf⟩ := transfer h φ hp
  let := constantsOn.structure (Sum.elim f (id : B → B))
  have : B ⊨ (s : L[[A ⊕ B]].Theory) :=
    ⟨fun σ ht => (Formula.realize_equivSentence_symm B σ (Sum.elim f id)).mp (hφ f hf σ ht)⟩
  exact Model.isSatisfiable B

variable {T : L.Theory}

private lemma joint (h : T.IsComplete) (A B : ModelType.{u,v,max u v w} T) :
    ∃ D : ModelType.{u,v,max u v w} T, Nonempty (A ⟶ D) ∧ Nonempty (B ⟶ D) := by
  obtain ⟨D⟩ := sat A B (h.models_elementarily_equivalent A B)
  let := (L.lhomWithConstants (A ⊕ B)).reduct D
  let := (L.lhomWithConstants (A ⊕ B)).isExpansionOn_reduct D
  obtain ⟨a⟩ := embed (L := L) (D := D) (Sum.inl : A → A ⊕ B)
    (Model.mono D.is_model Set.subset_union_left)
  obtain ⟨b⟩ := embed (L := L) (D := D) (Sum.inr : B → A ⊕ B)
    (Model.mono D.is_model Set.subset_union_right)
  exact ⟨a.elementarilyEquivalent.toModel T, ⟨a⟩, ⟨b⟩⟩

private lemma criterion {X : Type*} [Category X]
    (e : X ≌ ModelType.{u,v,max u v w} T) :
    T.IsComplete ↔ Nonempty X ∧ ∀ A B : X, ∃ D : X,
      Nonempty (A ⟶ D) ∧ Nonempty (B ⟶ D) := by
  constructor
  · intro h
    obtain ⟨M⟩ := h.1
    refine ⟨⟨e.inverse.obj (M.ulift)⟩, ?_⟩
    intro A B
    obtain ⟨D, ⟨a⟩, ⟨b⟩⟩ := joint h (e.functor.obj A) (e.functor.obj B)
    exact ⟨e.inverse.obj D, ⟨e.unitIso.hom.app A ≫ e.inverse.map a⟩,
      ⟨e.unitIso.hom.app B ≫ e.inverse.map b⟩⟩
  · rintro ⟨⟨X₀⟩, hj⟩
    apply IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
    refine ⟨Model.isSatisfiable (e.functor.obj X₀), ?_⟩
    intro M N
    let liftM (P : ModelType.{u,v,max u v} T) : ModelType.{u,v,max u v w} T :=
      ModelType.equivInduced (M := P) (_root_.Equiv.ulift.{w}.symm : P ≃ _)
    have hl (P : ModelType.{u,v,max u v} T) : P ≅[L] liftM P := by
      have g : P ≃[L] liftM P :=
        (_root_.Equiv.ulift.{w}.symm : P ≃ _).inducedStructureEquiv
      exact g.toElementaryEmbedding.elementarilyEquivalent
    obtain ⟨D, ⟨a⟩, ⟨b⟩⟩ := hj (e.inverse.obj (liftM M)) (e.inverse.obj (liftM N))
    have f : liftM M ↪ₑ[L] e.functor.obj D :=
      e.counitIso.inv.app (liftM M) ≫ e.functor.map a
    have g : liftM N ↪ₑ[L] e.functor.obj D :=
      e.counitIso.inv.app (liftM N) ≫ e.functor.map b
    exact ((hl M).trans f.elementarilyEquivalent).trans
      ((hl N).trans g.elementarilyEquivalent).symm

end Joint

theorem OMA.solution : type_of% @OMA.S_mo_144583.main := by
  intro C inst S L T e
  exact Joint.criterion e
