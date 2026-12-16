import OMAStatements.S_mo_346975
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.LeftExact

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_346975.main := by
  let J := TopCat.grothendieckTopology.{0}
  refine ⟨J, inferInstance, ?_⟩
  intro A B R p q _ hp x
  have h : Sheaf.IsLocallySurjective p := (Sheaf.isLocallySurjective_iff_epi p).mpr hp
  have hl : Presheaf.IsLocallySurjective J p.hom := h
  have hc := hl.imageSieve_mem (U := A) (ULift.up (𝟙 A))
  obtain ⟨S, hS, hle⟩ :=
    (TopCat.precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition).mp hc
  obtain ⟨_, _, ⟨hi⟩, u, hu⟩ := hS.1 x
  rename_i U i
  obtain ⟨r, hr⟩ := hle U i hi
  let s : J.uliftYoneda.{1}.obj U ⟶ R := J.uliftYonedaEquiv.{1}.symm r
  let f := J.uliftYoneda.{1}.preimage (s ≫ q)
  refine ⟨U, i, f, s, hS.2 hi, ⟨u, hu⟩, ?_, (J.uliftYoneda.{1}.map_preimage (s ≫ q)).symm⟩
  apply J.uliftYonedaEquiv.{1}.injective
  change p.hom.app (op U) (J.uliftYonedaEquiv.{1} s) = ULift.up (𝟙 U ≫ i)
  have hs : J.uliftYonedaEquiv.{1} s = r := J.uliftYonedaEquiv.{1}.apply_symm_apply r
  change p.hom.app (op U) r = ULift.up (i ≫ 𝟙 A) at hr
  rw [hs, hr, Category.comp_id, Category.id_comp]
