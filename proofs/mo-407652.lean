import OMAStatements.S_mo_407652
open OMA.S_mo_407652
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_407652.main := by
  intro C _ J U A _ _ _
  constructor
  refine Adjunction.restrictFullyFaithful
    (iC := sheafToPresheaf (J.over U) A) (iD := 𝟭 (Sheaf J A))
    (((Over.forget U).op.lanAdjunction A).comp (sheafificationAdjunction J A))
    (Functor.FullyFaithful.ofFullyFaithful _) (Functor.FullyFaithful.ofFullyFaithful _) ?_ ?_
  · exact (Functor.rightUnitor _).symm
  · exact Iso.refl _
