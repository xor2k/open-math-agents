import OMAStatements.S_mo_289154
import Mathlib

open OMA.S_mo_289154

theorem OMA.solution : type_of% @OMA.S_mo_289154.main := by
  intro 𝕜 _ E _ _ _ _ _ _ _ _ _
  constructor
  · intro h F _ _ f hf
    have hcomp (g : StrongDual 𝕜 F) : Continuous (g.toLinearMap.comp f) := by
      apply h
      intro s hs
      change Bornology.IsVonNBounded 𝕜 ((fun x => g (f x)) '' s)
      rw [← Set.image_image g f s]
      exact (hf s hs).image g
    have hclosed (g : StrongDual 𝕜 F) :
        IsClosed {p : E × F | g (f p.1) = g p.2} :=
      isClosed_eq ((hcomp g).comp continuous_fst) (g.continuous.comp continuous_snd)
    have hgraph : {p : E × F | f p.1 = p.2} =
        ⋂ g : StrongDual 𝕜 F, {p : E × F | g (f p.1) = g p.2} := by
      ext p
      simpa only [Set.mem_ofPred_eq, Set.mem_iInter] using
        (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜) (x := f p.1) (y := p.2))
    rw [hgraph]
    exact isClosed_iInter hclosed
  · intro h f hf
    apply f.continuous_of_isClosed_ker
    have hsection : Continuous (fun x : E => (x, (0 : 𝕜))) :=
      continuous_id.prodMk continuous_const
    exact (h 𝕜 f hf).preimage hsection
