import OMAStatements.S_mo_354009
open OMA.S_mo_354009
open CategoryTheory Limits

namespace OMA.Mo354009

lemma finrank_eq_of_iso {X Y : FGModuleCat ℚ} (e : X ≅ Y) :
    Module.finrank ℚ X = Module.finrank ℚ Y :=
  ((ObjectProperty.ι _).mapIso e).toLinearEquiv.finrank_eq

noncomputable def coprodIsoProd (X Y : FGModuleCat.{0} ℚ) :
    X ⨿ Y ≅ FGModuleCat.of ℚ (X × Y) := by
  let i : X ⟶ FGModuleCat.of ℚ (X × Y) :=
    FGModuleCat.ofHom (LinearMap.inl ℚ X Y)
  let j : Y ⟶ FGModuleCat.of ℚ (X × Y) :=
    FGModuleCat.ofHom (LinearMap.inr ℚ X Y)
  have hc : IsColimit (BinaryCofan.mk i j) := by
    refine BinaryCofan.isColimitMk
      (fun s => FGModuleCat.ofHom (s.inl.hom.hom.coprod s.inr.hom.hom)) ?_ ?_ ?_
    · intro s
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      exact LinearMap.coprod_inl _ _
    · intro s
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      exact LinearMap.coprod_inr _ _
    · intro s m hm hn
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.prod_ext
      · exact (congrArg (fun f : X ⟶ s.pt => f.hom.hom) hm).trans
          (LinearMap.coprod_inl _ _).symm
      · exact (congrArg (fun f : Y ⟶ s.pt => f.hom.hom) hn).trans
          (LinearMap.coprod_inr _ _).symm
  exact (coprodIsCoprod X Y).coconePointUniqueUpToIso hc

def EvenRank : ObjectProperty (FGModuleCat ℚ) :=
  fun X => 2 ∣ Module.finrank ℚ X

lemma evenRank_additive : IsAdditiveFullSubcategory EvenRank := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_⟩
  · intro X Y e hX
    change 2 ∣ Module.finrank ℚ X at hX
    change 2 ∣ Module.finrank ℚ Y
    rwa [← finrank_eq_of_iso e]
  · let Z := FGModuleCat.of ℚ (Fin 0 → ℚ)
    refine ⟨Z, (IsZero.iff_id_eq_zero Z).2 ?_, ?_⟩
    · apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subsingleton.elim _ _
    · change 2 ∣ Module.finrank ℚ (Fin 0 → ℚ)
      rw [Module.finrank_zero_of_subsingleton]
      exact dvd_zero 2
  · intro X Y hX hY
    change 2 ∣ Module.finrank ℚ (X ⨿ Y : FGModuleCat ℚ)
    rw [finrank_eq_of_iso (coprodIsoProd X Y)]
    change 2 ∣ Module.finrank ℚ (X × Y)
    rw [Module.finrank_prod]
    exact dvd_add hX hY

end OMA.Mo354009

open OMA.Mo354009

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354009.main) := by
  intro h
  let X := FGModuleCat.of ℚ ℚ
  let M := FGModuleCat.of ℚ (ℚ × ℚ)
  have hM : EvenRank M := by
    change 2 ∣ Module.finrank ℚ (ℚ × ℚ)
    rw [Module.finrank_prod, Module.finrank_self]
  have hX : addCat M X := by
    refine ⟨1, X, ⟨?_⟩⟩
    exact (coprodIsoProd X X).trans (coproductUniqueIso (fun _ : Fin 1 => M)).symm
  have hEven : EvenRank X := (h ℚ ℚ M).2
    (show EvenRank ∈ {P | IsAdditiveFullSubcategory P ∧ P M} from
      ⟨evenRank_additive, hM⟩) X hX
  change 2 ∣ Module.finrank ℚ ℚ at hEven
  rw [Module.finrank_self] at hEven
  omega
