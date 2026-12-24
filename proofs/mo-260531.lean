import OMAStatements.S_mo_260531
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_260531

variable {C : CStarHomotopyCat}

lemma ad_id (S : CompactStabilization C) (v : S.isom.Carrier) :
    C.Homotopy (S.ad v) (C.id S.K) := by
  have h2 : C.Homotopy (S.ad S.isom.w2) (C.id S.K) :=
    C.homotopy_trans (C.homotopy_symm (S.ad_homotopy_of_orth _ _ S.isom.w1_orth_w2))
      S.ad_w1_homotopy_id
  have h3 := S.ad_homotopy_of_orth _ _ (S.isom.orth_mul_right _ _ v S.isom.w1_orth_w2)
  rw [S.ad_mul] at h3
  have h4 := C.homotopy_comp (C.homotopy_refl (S.ad v)) h2
  rw [C.comp_id] at h4
  exact C.homotopy_trans (C.homotopy_symm h4)
    (C.homotopy_trans (C.homotopy_symm h3) S.ad_w1_homotopy_id)

lemma tri (A K : C.Obj) :
    C.comp (C.tensorMap (C.runitInv A) (C.id K)) (C.assoc A C.unit K) =
      C.tensorMap (C.id A) (C.lunitInv K) := by
  have h : C.comp (C.comp (C.tensorMap (C.runitInv A) (C.id K)) (C.assoc A C.unit K))
      (C.tensorMap (C.id A) (C.lunit K)) = C.id _ := by
    rw [C.comp_assoc, C.triangle, ← C.tensorMap_comp, C.inv_runit, C.comp_id, C.tensorMap_id]
  have h' := congrArg (fun f => C.comp f (C.tensorMap (C.id A) (C.lunitInv K))) h
  simp only [C.comp_assoc, C.id_comp] at h'
  rwa [← C.tensorMap_comp, C.lunit_inv, C.comp_id, C.tensorMap_id, C.comp_id] at h'

lemma corner (S : CompactStabilization C) {KH : C.Obj} (E : CornerEmbeddingData C S KH)
    (A : C.Obj) :
    C.Homotopy (C.comp (C.tensorMap (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi))
      (C.id S.K)) (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)))
      (C.id (C.tensor A S.K)) := by
  have e : C.comp (C.tensorMap (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi))
      (C.id S.K)) (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)) =
      C.tensorMap (C.id A) (S.ad E.cornerIsom) := by
    have h1 : C.tensorMap (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) (C.id S.K) =
        C.comp (C.tensorMap (C.runitInv A) (C.id S.K))
          (C.tensorMap (C.tensorMap (C.id A) E.phi) (C.id S.K)) := by
      rw [← C.tensorMap_comp, C.comp_id]
    have h2 (X Y Z : C.Obj) (f : C.Hom X Y) (g : C.Hom Y Z) :
        C.tensorMap (C.id A) (C.comp f g) =
          C.comp (C.tensorMap (C.id A) f) (C.tensorMap (C.id A) g) := by
      rw [← C.tensorMap_comp, C.comp_id]
    rw [h1, C.comp_assoc, ← C.comp_assoc _ (C.assoc A KH S.K), C.assoc_nat, C.comp_assoc,
      ← C.comp_assoc, tri, ← E.corner_eq_ad, h2, h2]
  rw [e, ← C.tensorMap_id]
  exact C.tensorMap_homotopy (C.homotopy_refl _) (ad_id S _)

lemma right (S : CompactStabilization C) {KH : C.Obj} (E : CornerEmbeddingData C S KH)
    {A B : C.Obj} (alpha : C.Hom A B) (beta : C.Hom B (C.tensor A KH))
    (h1 : C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)))
    (h2 : C.Homotopy (C.comp beta (C.tensorMap alpha (C.id KH)))
      (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) :
    IsStableHomotopyEquiv C S.K alpha := by
  refine ⟨C.comp (C.tensorMap beta (C.id S.K))
    (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)), ?_, ?_⟩
  · rw [← C.comp_assoc, ← C.tensorMap_comp, C.comp_id]
    exact C.homotopy_trans (C.homotopy_comp (C.tensorMap_homotopy h1 (C.homotopy_refl _))
      (C.homotopy_refl _)) (corner S E A)
  · have e : C.comp (C.comp (C.tensorMap beta (C.id S.K))
        (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)))
          (C.tensorMap alpha (C.id S.K)) =
        C.comp (C.tensorMap (C.comp beta (C.tensorMap alpha (C.id KH))) (C.id S.K))
          (C.comp (C.assoc B KH S.K) (C.tensorMap (C.id B) E.theta)) := by
      have a1 : C.comp (C.tensorMap (C.id A) E.theta) (C.tensorMap alpha (C.id S.K)) =
          C.comp (C.tensorMap alpha (C.tensorMap (C.id KH) (C.id S.K)))
            (C.tensorMap (C.id B) E.theta) := by
        rw [← C.tensorMap_comp, ← C.tensorMap_comp, C.tensorMap_id]
        simp only [C.id_comp, C.comp_id]
      have a2 : C.tensorMap (C.comp beta (C.tensorMap alpha (C.id KH))) (C.id S.K) =
          C.comp (C.tensorMap beta (C.id S.K))
            (C.tensorMap (C.tensorMap alpha (C.id KH)) (C.id S.K)) := by
        rw [← C.tensorMap_comp, C.comp_id]
      rw [a2, C.comp_assoc, C.comp_assoc, C.comp_assoc, a1, ← C.comp_assoc (C.assoc A KH S.K),
        ← C.assoc_nat, C.comp_assoc]
    rw [e]
    exact C.homotopy_trans (C.homotopy_comp (C.tensorMap_homotopy h2 (C.homotopy_refl _))
      (C.homotopy_refl _)) (corner S E B)

lemma unit_braid (A : C.Obj) :
    C.comp (C.lunitInv A) (C.braid C.unit A) = C.runitInv A := by
  have h : C.comp (C.comp (C.lunitInv A) (C.braid C.unit A)) (C.runit A) = C.id A := by
    rw [← C.lunit_braid, C.comp_assoc, ← C.comp_assoc (C.braid C.unit A), C.braid_inv,
      C.id_comp, C.inv_lunit]
  have h' := congrArg (fun f => C.comp f (C.runitInv A)) h
  simpa only [C.comp_assoc, C.id_comp, C.runit_inv, C.comp_id] using h'

lemma corner_braid {K : C.Obj} (phi : C.Hom C.unit K) (A : C.Obj) :
    C.comp (C.comp (C.lunitInv A) (C.tensorMap phi (C.id A))) (C.braid K A) =
      C.comp (C.runitInv A) (C.tensorMap (C.id A) phi) := by
  rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, unit_braid]

lemma corner_braid' {K : C.Obj} (phi : C.Hom C.unit K) (A : C.Obj) :
    C.comp (C.comp (C.runitInv A) (C.tensorMap (C.id A) phi)) (C.braid A K) =
      C.comp (C.lunitInv A) (C.tensorMap phi (C.id A)) := by
  rw [← corner_braid, C.comp_assoc, C.braid_inv, C.comp_id]

lemma left_iff {K : C.Obj} (phi : C.Hom C.unit K) {A B : C.Obj} (alpha : C.Hom A B) :
    (∃ beta : C.Hom B (C.tensor K A),
      C.Homotopy (C.comp alpha beta) (C.comp (C.lunitInv A) (C.tensorMap phi (C.id A))) ∧
      C.Homotopy (C.comp beta (C.tensorMap (C.id K) alpha))
        (C.comp (C.lunitInv B) (C.tensorMap phi (C.id B)))) ↔
    ∃ beta : C.Hom B (C.tensor A K),
      C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) phi)) ∧
      C.Homotopy (C.comp beta (C.tensorMap alpha (C.id K)))
        (C.comp (C.runitInv B) (C.tensorMap (C.id B) phi)) := by
  constructor
  · rintro ⟨b, h1, h2⟩
    refine ⟨C.comp b (C.braid K A), ?_, ?_⟩
    · rw [← C.comp_assoc, ← corner_braid]
      exact C.homotopy_comp h1 (C.homotopy_refl _)
    · rw [C.comp_assoc, ← C.braid_nat, ← C.comp_assoc, ← corner_braid]
      exact C.homotopy_comp h2 (C.homotopy_refl _)
  · rintro ⟨b, h1, h2⟩
    refine ⟨C.comp b (C.braid A K), ?_, ?_⟩
    · rw [← C.comp_assoc, ← corner_braid']
      exact C.homotopy_comp h1 (C.homotopy_refl _)
    · rw [C.comp_assoc, ← C.braid_nat, ← C.comp_assoc, ← corner_braid']
      exact C.homotopy_comp h2 (C.homotopy_refl _)

lemma runitInv_nat {A B : C.Obj} (f : C.Hom A B) :
    C.comp f (C.runitInv B) = C.comp (C.runitInv A) (C.tensorMap f (C.id C.unit)) := by
  have h := congrArg (fun g => C.comp (C.runitInv A) (C.comp g (C.runitInv B))) (C.runit_nat f)
  simp only [C.comp_assoc, C.runit_inv, C.comp_id] at h
  rw [h, ← C.comp_assoc, C.inv_runit, C.id_comp]

lemma conv {K : C.Obj} (phi : C.Hom C.unit K) {A B : C.Obj} (alpha : C.Hom A B)
    (h : IsStableHomotopyEquiv C K alpha) :
    ∃ beta : C.Hom B (C.tensor A K),
      C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) phi)) ∧
      C.Homotopy (C.comp beta (C.tensorMap alpha (C.id K)))
        (C.comp (C.runitInv B) (C.tensorMap (C.id B) phi)) := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨C.comp (C.comp (C.runitInv B) (C.tensorMap (C.id B) phi)) g, ?_, ?_⟩
  · have e : C.comp alpha (C.comp (C.comp (C.runitInv B) (C.tensorMap (C.id B) phi)) g) =
        C.comp (C.comp (C.runitInv A) (C.tensorMap (C.id A) phi))
          (C.comp (C.tensorMap alpha (C.id K)) g) := by
      have a : C.comp (C.tensorMap alpha (C.id C.unit)) (C.tensorMap (C.id B) phi) =
          C.comp (C.tensorMap (C.id A) phi) (C.tensorMap alpha (C.id K)) := by
        rw [← C.tensorMap_comp, ← C.tensorMap_comp]
        simp only [C.id_comp, C.comp_id]
      rw [← C.comp_assoc, ← C.comp_assoc, runitInv_nat, C.comp_assoc (C.runitInv A), a]
      simp only [C.comp_assoc]
    rw [e]
    simpa only [C.comp_id] using C.homotopy_comp (C.homotopy_refl
      (C.comp (C.runitInv A) (C.tensorMap (C.id A) phi))) h1
  · rw [C.comp_assoc]
    simpa only [C.comp_id] using C.homotopy_comp (C.homotopy_refl
      (C.comp (C.runitInv B) (C.tensorMap (C.id B) phi))) h2

def model : CStarHomotopyCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := true
  comp f g := f && g
  id_comp := by simp
  comp_id := by simp
  comp_assoc := by simp [Bool.and_assoc]
  Homotopy f g := f = g
  homotopy_refl _ := rfl
  homotopy_symm h := h.symm
  homotopy_trans h g := h.trans g
  homotopy_comp := by rintro _ _ _ _ _ _ _ rfl rfl; rfl
  tensor _ _ := ()
  unit := ()
  tensorMap f g := f && g
  tensorMap_id _ _ := rfl
  tensorMap_comp := by intro _ _ _ _ _ _; decide
  tensorMap_homotopy := by rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
  assoc _ _ _ := true
  assoc_nat := by intro _ _ _ _ _ _; decide
  lunit _ := true
  lunitInv _ := true
  lunit_inv _ := rfl
  inv_lunit _ := rfl
  lunit_nat := by intro _ _; decide
  runit _ := true
  runitInv _ := true
  runit_inv _ := rfl
  inv_runit _ := rfl
  runit_nat := by intro _ _; decide
  triangle _ _ := rfl
  braid _ _ := true
  braid_inv _ _ := rfl
  braid_nat := by intro _ _ _ _; decide
  lunit_braid _ := rfl

def stab : CompactStabilization model where
  K := ()
  isom := ⟨Unit, (), fun _ _ => (), fun _ _ => True, fun _ _ _ _ => trivial, (), (), trivial⟩
  ad _ := true
  ad_one := rfl
  ad_mul _ _ := rfl
  ad_homotopy_of_orth _ _ _ := rfl
  ad_w1_homotopy_id := rfl

def ofEquiv {α β : Type} (e : α ≃ β) : TypeBij α β :=
  ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_260531.main := by
  refine ⟨fun C S v => ad_id S v, ?_, ?_, ?_, ⟨model, stab, ?_, (), (), true, false, ?_⟩,
    ?_, ?_, ⟨ofEquiv Nat.pairEquiv⟩⟩
  · rintro C S KH E A B alpha ⟨b, h1, h2⟩
    exact right S E alpha b h1 h2
  · intro C S KH E A B alpha h
    obtain ⟨b, h1, h2⟩ := (left_iff E.phi alpha).mp h
    exact right S E alpha b h1 h2
  · intro C S E A B alpha
    have key := Iff.intro (conv E.phi alpha) (fun ⟨b, h1, h2⟩ => right S E alpha b h1 h2)
    exact ⟨key, key.trans (left_iff E.phi alpha).symm⟩
  · exact ⟨⟨true, true, true, rfl, rfl, (), rfl⟩⟩
  · exact Bool.noConfusion
  · exact ⟨⟨fun n => 2 * n, by intro m n h; omega⟩,
      ⟨fun n => 2 * n + 1, by intro m n h; omega⟩, by intro m n; dsimp; omega⟩
  · intro d hd
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := Fin d × ℕ) (β := ℕ)
    exact ⟨ofEquiv e⟩
