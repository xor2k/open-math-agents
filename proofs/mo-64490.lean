import OMAStatements.S_mo_64490
open OMA.S_mo_64490
open CategoryTheory

namespace Mo64490

abbrev C := SingleObj (Equiv.Perm Bool)

def A : C := SingleObj.star _

def swap : A ⟶ A := Equiv.swap false true

lemma swap_ne_id : (𝟙 A) ≠ swap := by
  intro h
  change (1 : Equiv.Perm Bool) = Equiv.swap false true at h
  have he := congrArg (fun p : Equiv.Perm Bool => p false) h
  simpa using he

lemma sieve_mem_iff_id {D : Type} [Groupoid D] {U V : D}
    (S : Sieve V) (f : U ⟶ V) :
    S.arrows f ↔ S.arrows (𝟙 V) := by
  constructor
  · intro hf
    simpa using S.downward_closed hf (inv f)
  · intro hf
    simpa using S.downward_closed hf f

lemma pullback_eq {D : Type} [Groupoid D] {U V : D}
    (S : Sieve V) (p q : U ⟶ V) :
    S.pullback p = S.pullback q := by
  apply Sieve.ext
  intro W g
  change S.arrows (g ≫ p) ↔ S.arrows (g ≫ q)
  exact (sieve_mem_iff_id S (g ≫ p)).trans (sieve_mem_iff_id S (g ≫ q)).symm

lemma app_eq_pullback (s : yoneda.obj A ⟶ omega C) (U : Cᵒᵖ)
    (p : U.unop ⟶ A) :
    s.app U p = (s.app (Opposite.op A) (𝟙 A)).pullback p := by
  have h := congrArg
    (fun k : (yoneda.obj A).obj (Opposite.op A) ⟶ (omega C).obj U => k (𝟙 A))
    (s.naturality p.op)
  change s.app U (p ≫ 𝟙 A) = (s.app (Opposite.op A) (𝟙 A)).pullback p at h
  simpa only [Category.comp_id] using h

end Mo64490

open Mo64490

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64490.main) := by
  intro h
  have hd : yoneda.map (𝟙 A) ≠ yoneda.map swap := by
    intro he
    exact swap_ne_id (yoneda.map_injective he)
  obtain ⟨s, hs⟩ := h C (yoneda.obj A) (yoneda.obj A) _ _ hd
  apply hs
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro p
  change s.app U (p ≫ 𝟙 A) = s.app U (p ≫ swap)
  rw [app_eq_pullback s U (p ≫ 𝟙 A), app_eq_pullback s U (p ≫ swap)]
  exact pullback_eq _ _ _
