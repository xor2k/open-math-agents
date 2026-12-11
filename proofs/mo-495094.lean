import OMAStatements.S_mo_495094

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace OMA.SierpinskiCounterexample

noncomputable section

open scoped Classical

universe u

private abbrev B := ULift.{u} Bool
private abbrev k := ULift.{u} ℚ
private abbrev b0 : B.{u} := ⟨false⟩
private abbrev b1 : B.{u} := ⟨true⟩

local instance counterTopology : TopologicalSpace B.{u} := Topology.upperSet B.{u}

private abbrev X := TopCat.of B.{u}
private abbrev M := ModuleCat.{u} k.{u}
private abbrev K : M.{u} := ModuleCat.of k.{u} k.{u}
private abbrev S (b : B.{u}) : X.{u}.Sheaf M.{u} := skyscraperSheaf b K.{u}

private lemma all_mem (U : Opens X.{u}) (h : b0 ∈ U) (x : B.{u}) : x ∈ U :=
  U.isOpen (show b0 ≤ x by
    change false ≤ x.down
    cases x.down <;> decide) h

private lemma dimension : OMA.S_mo_495094.HasCoveringDimension B.{u} 0 := by
  refine ⟨⟨b0⟩, ?_, by simp⟩
  intro U _ cover
  obtain ⟨A, hA, ha⟩ := cover b0
  refine ⟨{A}, Set.finite_singleton _, ?_, ?_, ?_⟩
  · exact fun x => ⟨A, rfl, all_mem A ha x⟩
  · intro B hB
    have e : B = A := hB
    subst B
    exact ⟨A, hA, le_rfl⟩
  · intro x
    have e : {D ∈ ({A} : Set (Opens B.{u})) | x ∈ D} = {A} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨And.left, fun h => ⟨h, h ▸ all_mem A ha x⟩⟩
    rw [e, Set.ncard_singleton]

private def upper : Opens X.{u} :=
  ⟨{b1}, by
    intro a b hab ha
    have e : a = b1 := ha
    subst a
    rcases b with ⟨b⟩
    cases b
    · change true ≤ false at hab
      contradiction
    · rfl⟩

private lemma obj_mem (b : B.{u}) (U : (Opens X.{u})ᵒᵖ) (h : b ∈ unop U) :
    (S b).presheaf.obj U = K := by
  simp [S, skyscraperSheaf, skyscraperPresheaf, h]

private lemma map_mem (b : B.{u}) {U V : (Opens X.{u})ᵒᵖ} (f : U ⟶ V)
    (h : b ∈ unop V) :
    (S b).presheaf.map f =
      eqToHom ((obj_mem b U (f.unop.le h)).trans (obj_mem b V h).symm) := by
  simp [S, skyscraperSheaf, skyscraperPresheaf, h]

private def terminal (b : B.{u}) (U : (Opens X.{u})ᵒᵖ) (h : b ∉ unop U) :
    IsTerminal ((S b).presheaf.obj U) :=
  isTerminalSkyscraperSheafObjObjOfNotMem h

private def pApp (U : (Opens X.{u})ᵒᵖ) :
    (S b1).presheaf.obj U ⟶ (S b0).presheaf.obj U :=
  if h : b0 ∈ unop U then
    eqToHom ((obj_mem b1 U (all_mem (unop U) h b1)).trans (obj_mem b0 U h).symm)
  else
    (terminal b0 U h).from _

private def p : S b1 ⟶ S b0 :=
  ⟨{
    app := pApp
    naturality := by
      intro U V f
      by_cases h : b0 ∈ unop V
      · have hU := f.unop.le h
        have ht := all_mem (unop V) h b1
        simp only [pApp, dif_pos h, dif_pos hU, map_mem b1 f ht,
          map_mem b0 f h, eqToHom_trans]
      · exact (terminal b0 V h).hom_ext _ _
  }⟩

private lemma p_epi : Epi p := by
  have : ∀ U, Epi (p.hom.app U) := by
    intro U
    change Epi (pApp U)
    by_cases h : b0 ∈ unop U
    · simp only [pApp, dif_pos h]
      infer_instance
    · exact ⟨fun _ _ _ => (terminal b0 U h).isZero.eq_of_src _ _⟩
  have : Epi p.hom := NatTrans.epi_of_epi_app _
  exact (TopCat.Sheaf.forget M X).epi_of_epi_map (f := p) (by assumption)

private lemma no_section (s : S b0.{u} ⟶ S b1) (hs : s ≫ p = 𝟙 _) : False := by
  let U : (Opens X.{u})ᵒᵖ := op ⊤
  let V : (Opens X.{u})ᵒᵖ := op upper
  let f : U ⟶ V := (homOfLE le_top).op
  have hU := congrArg (fun t : S b0 ⟶ S b0 => t.hom.app U) hs
  change s.hom.app U ≫ p.hom.app U = 𝟙 _ at hU
  have hz : (S b0).presheaf.map f = 0 :=
    (terminal b0 V (show b0 ≠ b1 from fun e => Bool.noConfusion (congrArg ULift.down e))).isZero.eq_of_tgt _ _
  have : Mono ((S b1).presheaf.map f) := by
    rw [map_mem b1 f (show b1 ∈ unop V from rfl)]
    infer_instance
  have hn := s.hom.naturality f
  change (S b0).presheaf.map f ≫ s.hom.app V =
    s.hom.app U ≫ (S b1).presheaf.map f at hn
  rw [hz, zero_comp] at hn
  have hs0 : s.hom.app U = 0 := by
    apply (cancel_mono ((S b1).presheaf.map f)).mp
    rw [zero_comp, ← hn]
  rw [hs0, zero_comp] at hU
  have hK : (0 : K ⟶ K) = 𝟙 K :=
    obj_mem b0 U (by trivial) ▸ hU
  exact zero_ne_one (congrArg (fun g : K ⟶ K => g (1 : k.{u})) hK)

private lemma ext_not_subsingleton : ¬ Subsingleton (Abelian.Ext (S b0.{u}) (kernel p) 1) := by
  intro h
  let C : ShortComplex (X.{u}.Sheaf M.{u}) :=
    ShortComplex.mk (kernel.ι p.{u}) p.{u} (kernel.condition p.{u})
  have hC : C.ShortExact := {
    exact := ShortComplex.exact_kernel p.{u}
    mono_f := by
      change Mono (kernel.ι p.{u})
      infer_instance
    epi_g := p_epi.{u}
  }
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ (S b0) hC
    (Abelian.Ext.mk₀ (𝟙 (S b0))) (rfl : 0 + 1 = 1) (h.elim _ _)
  rw [← Abelian.Ext.mk₀_addEquiv₀_apply x, Abelian.Ext.mk₀_comp_mk₀] at hx
  exact no_section (Abelian.Ext.addEquiv₀ x)
    (Abelian.Ext.addEquiv₀.symm.injective hx)

end

end OMA.SierpinskiCounterexample

open OMA.SierpinskiCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495094.main) := by
  intro h
  exact ext_not_subsingleton (@h B counterTopology 0 dimension k inferInstance (S b0) (kernel p) 1 (by decide))
