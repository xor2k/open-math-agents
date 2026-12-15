import OMAStatements.S_mo_270673

namespace OMA.S_mo_270673_Proof

open Set TopologicalSpace CategoryTheory OMA.S_mo_270673

universe u

variable {X : Type u} [TopologicalSpace X] (B : BooleanSubalgebra (Set X))

private def principal (x : X) : Spectrum B where
  toFun A := x ∈ (A : Set X)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := by simp
  map_bot' := by simp

private def ofUltrafilter (u : Ultrafilter X) : Spectrum B where
  toFun A := (A : Set X) ∈ u
  map_sup' A C := by
    apply propext
    change ((A : Set X) ∪ (C : Set X)) ∈ u ↔ (A : Set X) ∈ u ∨ (C : Set X) ∈ u
    exact Ultrafilter.union_mem_iff
  map_inf' A C := by
    apply propext
    change ((A : Set X) ∩ (C : Set X)) ∈ u ↔ (A : Set X) ∈ u ∧ (C : Set X) ∈ u
    exact Filter.inter_mem_iff
  map_top' := by
    change ((Set.univ : Set X) ∈ u) = True
    exact eq_true (show (Set.univ : Set X) ∈ (u : Filter X) from Filter.univ_mem)
  map_bot' := by
    change ((∅ : Set X) ∈ u) = False
    simp

private lemma tilde_full : (tilde B).Full := by
  refine ⟨fun {U V} f => ⟨homOfLE ?_, Subsingleton.elim _ _⟩⟩
  have hle : basic U.val ⊆ basic V.val := leOfHom f
  intro x hx
  exact hle (show principal B x ∈ basic U.val from hx)

private lemma exists_basic_subset_of_isOpen {s : Set (Spectrum B)} (hs : IsOpen s) :
    ∀ p ∈ s, ∃ U : DefOpen B, p ∈ basic U.val ∧ basic U.val ⊆ s := by
  induction hs with
  | basic t ht =>
    rcases ht with ⟨U, rfl⟩
    intro p hp
    exact ⟨U, hp, Subset.rfl⟩
  | univ =>
    intro p _
    refine ⟨⟨⊤, isOpen_univ⟩, ?_, subset_univ _⟩
    change p ⊤
    simp
  | inter s₁ s₂ _ _ ih₁ ih₂ =>
    intro p hp
    rcases ih₁ p hp.1 with ⟨U₁, hp₁, hsub₁⟩
    rcases ih₂ p hp.2 with ⟨U₂, hp₂, hsub₂⟩
    refine ⟨⟨U₁.val ⊓ U₂.val, U₁.prop.inter U₂.prop⟩, ?_, ?_⟩
    · change p (U₁.val ⊓ U₂.val)
      rw [map_inf]
      exact ⟨hp₁, hp₂⟩
    · intro q hq
      change q (U₁.val ⊓ U₂.val) at hq
      rw [map_inf] at hq
      exact ⟨hsub₁ hq.1, hsub₂ hq.2⟩
  | sUnion S _ ih =>
    intro p hp
    rcases hp with ⟨t, htS, hpt⟩
    rcases ih t htS p hpt with ⟨U, hpU, hsub⟩
    exact ⟨U, hpU, hsub.trans (subset_sUnion_of_mem htS)⟩

private lemma tilde_isCoverDense : (tilde B).IsCoverDense (spectralSite B) := by
  refine ⟨fun W => ?_⟩
  rw [spectralSite, Opens.mem_grothendieckTopology]
  intro p hp
  rcases exists_basic_subset_of_isOpen B W.isOpen p hp with ⟨U, hpU, hsub⟩
  refine ⟨(tilde B).obj U, homOfLE hsub, ?_, hpU⟩
  exact ⟨U, 𝟙 ((tilde B).obj U), homOfLE hsub, by simp⟩

private lemma mem_basisSite_iff_finiteCover (U : DefOpen B) (S : Sieve U) :
    S ∈ basisSite B U ↔ FiniteCover U S := by
  classical
  have : (tilde B).IsCoverDense (spectralSite B) := tilde_isCoverDense B
  have : (tilde B).Full := tilde_full B
  rw [basisSite, Functor.mem_inducedTopology_iff_of_isCoverDense]
  rw [spectralSite, Opens.mem_grothendieckTopology]
  constructor
  · intro hcov
    by_contra hnot
    unfold FiniteCover at hnot
    push Not at hnot
    choose x hxU hx using hnot
    let F : Filter X := Filter.map x Filter.atTop
    let u := Ultrafilter.of F
    have hle : (u : Filter X) ≤ F := Ultrafilter.of_le F
    let p : Spectrum B := ofUltrafilter B u
    have hpU : p ∈ (tilde B).obj U := by
      change (U.val : Set X) ∈ u
      exact hle (Filter.mem_map.mpr (Filter.Eventually.of_forall hxU))
    rcases hcov p hpU with ⟨W, g, ⟨V, f, a, hf, -⟩, hpW⟩
    have hpV : p ∈ (tilde B).obj V := (leOfHom a) hpW
    have hpVc : (V.val : Set X)ᶜ ∈ u := by
      apply hle
      apply Filter.mem_map.mpr
      apply Filter.mem_atTop_sets.mpr
      refine ⟨{⟨V, ⟨f, hf⟩⟩}, fun t ht => ?_⟩
      exact hx t ⟨V, ⟨f, hf⟩⟩ (Finset.singleton_subset_iff.mp ht)
    exact Ultrafilter.compl_notMem_iff.mpr (show (V.val : Set X) ∈ u from hpV) hpVc
  · rintro ⟨t, ht⟩ p hp
    have hle : U.val ≤ t.sup (fun i => i.1.val) := by
      intro x hx
      rcases ht x hx with ⟨i, hi, hxi⟩
      have hsub : i.1.val ≤ t.sup (fun j => j.1.val) :=
        Finset.le_sup (f := fun j => j.1.val) hi
      exact hsub hxi
    have hpt : p (t.sup (fun i => i.1.val)) := OrderHomClass.mono p hle hp
    rw [map_finset_sup, Finset.sup_eq_iSup] at hpt
    simp only [iSup_Prop_eq, Function.comp_apply] at hpt
    rcases hpt with ⟨⟨V, ⟨f, hf⟩⟩, -, hpV⟩
    refine ⟨(tilde B).obj V, (tilde B).map f, ?_, hpV⟩
    exact ⟨V, f, 𝟙 ((tilde B).obj V), hf, by simp⟩

private lemma exists_sheafEquiv :
    ∃ e : Sheaf (basisSite B) AddCommGrpCat.{u} ≌
        Sheaf (spectralSite B) AddCommGrpCat.{u},
      e.inverse ⋙ sheafToPresheaf (basisSite B) AddCommGrpCat.{u} =
        sheafToPresheaf (spectralSite B) AddCommGrpCat.{u} ⋙
          (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (tilde B).op := by
  have : (tilde B).IsCoverDense (spectralSite B) := tilde_isCoverDense B
  have : (tilde B).Full := tilde_full B
  unfold basisSite
  exact ⟨Functor.IsDenseSubsite.sheafEquiv ((tilde B).inducedTopology (spectralSite B)) (spectralSite B) (tilde B)
    AddCommGrpCat.{u}, rfl⟩

end OMA.S_mo_270673_Proof

theorem OMA.solution : type_of% @OMA.S_mo_270673.main := by
  intro L N _ _ _ _ _ _ _ _ _ m X _
  exact ⟨OMA.S_mo_270673_Proof.mem_basisSite_iff_finiteCover _,
    OMA.S_mo_270673_Proof.exists_sheafEquiv _⟩
