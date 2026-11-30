import OMAStatements.S_mo_458265
import Mathlib

open CategoryTheory ProfiniteGrp OMA.S_mo_458265 in
theorem OMA.solution : type_of% @OMA.S_mo_458265.main := by
  intro G q g hg
  let f : InfiniteCyclic ⟶ GrpCat.of G := GrpCat.ofHom (zpowersHom G g)
  have hf1 : f.hom (Multiplicative.ofAdd (1 : ℤ)) = g := by show g ^ (1 : ℤ) = g; simp
  have hs : ProfiniteCompletion.eta InfiniteCyclic ≫ (forget₂ _ _).map (ProfiniteCompletion.lift f) = f :=
    ProfiniteCompletion.lift_eta f
  have hfq : f ≫ (forget₂ _ _).map q = ProfiniteCompletion.eta InfiniteCyclic := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext_mint
    change q.hom (f.hom (Multiplicative.ofAdd (1 : ℤ))) = generator
    rw [hf1]; exact hg
  refine ⟨ProfiniteCompletion.lift f, ?_, ?_⟩
  · apply ProfiniteCompletion.lift_unique
    rw [Functor.map_comp, ← Category.assoc, hs, hfq]
    exact (Category.comp_id _).symm
  · have := ConcreteCategory.congr_hom hs (Multiplicative.ofAdd (1:ℤ))
    rw [← hf1]
    exact this
