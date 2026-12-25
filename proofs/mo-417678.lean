import OMAStatements.S_mo_417678
import Mathlib

namespace OMA_Helpers

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

lemma H0_iff (X : TopCat.{0}) :
    Nontrivial ((OMA.S_mo_417678.H 0).obj X) ↔ Nonempty X := by
  have e : (OMA.S_mo_417678.H 0).obj X ≅
      ∐ (fun (_ : ZerothHomotopy X) ↦ ModuleCat.of ℤ ℤ) :=
    TopCat.singularHomology₀Iso X (ModuleCat.of ℤ ℤ)
  constructor
  · intro h
    by_contra hX
    have hE : IsEmpty X := not_nonempty_iff.mp hX
    have hZ : IsEmpty (ZerothHomotopy X) := ⟨fun z => Quotient.inductionOn z hE.elim⟩
    have h0 : 𝟙 (∐ (fun (_ : ZerothHomotopy X) ↦ ModuleCat.of ℤ ℤ)) = 0 :=
      Sigma.hom_ext _ _ (fun b => hZ.elim b)
    have hz : IsZero ((OMA.S_mo_417678.H 0).obj X) :=
      ((IsZero.iff_id_eq_zero _).mpr h0).of_iso e
    exact not_subsingleton _ (ModuleCat.subsingleton_of_isZero hz)
  · rintro ⟨x⟩
    by_contra h
    have hs : Subsingleton ((OMA.S_mo_417678.H 0).obj X) := not_nontrivial_iff_subsingleton.mp h
    have hz : IsZero (∐ (fun (_ : ZerothHomotopy X) ↦ ModuleCat.of ℤ ℤ)) :=
      (ModuleCat.isZero_of_subsingleton _).of_iso e.symm
    let i : ZerothHomotopy X := Quotient.mk _ x
    have h1 : Sigma.ι (fun (_ : ZerothHomotopy X) ↦ ModuleCat.of ℤ ℤ) i ≫
        Sigma.desc (fun _ => 𝟙 _) = 𝟙 _ := by simp
    rw [hz.eq_of_tgt (Sigma.ι (fun (_ : ZerothHomotopy X) ↦ ModuleCat.of ℤ ℤ) i) 0,
      zero_comp] at h1
    have h2 := congrArg (fun f => f.hom (1 : ℤ)) h1
    exact zero_ne_one (α := ℤ) h2

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_417678.main := by
  refine ⟨fun j X Y Z f g => (OMA.S_mo_417678.H j).map_comp f g, ?_, OMA_Helpers.H0_iff, ?_⟩
  · intro j X Y f g h
    exact h.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) j
  · intro S hc hs hne
    classical
    have hex : ∃ n : ℕ, Nonempty (S (1 - 2 * (n : ℤ))) := by
      obtain ⟨c, h⟩ := hne
      obtain ⟨n, rfl⟩ := hc c h
      exact ⟨n, h⟩
    refine ⟨Nat.find hex, fun c => ?_⟩
    rw [OMA_Helpers.H0_iff]
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := hc c h
      exact ⟨n, Nat.find_min' hex h, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      induction n, hn using Nat.le_induction with
      | base => exact Nat.find_spec hex
      | succ n _ ih =>
        obtain ⟨x⟩ := ih
        obtain ⟨f⟩ := hs n
        exact ⟨f.hom x⟩
