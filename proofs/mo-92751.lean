import OMAStatements.S_mo_92751
import Mathlib

namespace OMA.S_mo_92751_aux

lemma trans_exists {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P Q : Submodule K V) (h : Module.finrank K P = Module.finrank K Q) :
    ∃ g : V ≃ₗ[K] V, P.map g.toLinearMap = Q := by
  obtain ⟨P', hP'⟩ := Submodule.exists_isCompl P
  obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl Q
  have h1 := Submodule.finrank_add_eq_of_isCompl hP'
  have h2 := Submodule.finrank_add_eq_of_isCompl hQ'
  have h3 : Module.finrank K P' = Module.finrank K Q' := by omega
  let e1 : P ≃ₗ[K] Q := LinearEquiv.ofFinrankEq P Q h
  let e2 : P' ≃ₗ[K] Q' := LinearEquiv.ofFinrankEq P' Q' h3
  let g : V ≃ₗ[K] V := (Submodule.prodEquivOfIsCompl P P' hP').symm.trans
    ((LinearEquiv.prodCongr e1 e2).trans (Submodule.prodEquivOfIsCompl Q Q' hQ'))
  have hg : ∀ p : P, g p = e1 p := by
    intro p
    simp [g, Submodule.prodEquivOfIsCompl_symm_apply_left]
  refine ⟨g, ?_⟩
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    have := hg ⟨p, hp⟩
    simp only [LinearEquiv.coe_coe]
    rw [show g p = g (⟨p, hp⟩ : P) from rfl, this]
    exact (e1 ⟨p, hp⟩).2
  · intro q hq
    refine ⟨(e1.symm ⟨q, hq⟩ : V), (e1.symm ⟨q, hq⟩).2, ?_⟩
    have := hg (e1.symm ⟨q, hq⟩)
    simp only [LinearEquiv.coe_coe]
    rw [show g (e1.symm ⟨q, hq⟩ : V) = g (e1.symm ⟨q, hq⟩ : P) from rfl, this]
    simp

end OMA.S_mo_92751_aux

theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  intro K _ _ n k P hP
  let G := (Fin n → K) ≃ₗ[K] (Fin n → K)
  have hmem : ∀ Q : Submodule K (Fin n → K), Q ∈ MulAction.orbit G P ↔ Module.finrank K Q = k := by
    intro Q
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      rw [← hP]
      exact LinearEquiv.finrank_map_eq g P
    · intro hQ
      obtain ⟨g, hg⟩ := OMA.S_mo_92751_aux.trans_exists P Q (by rw [hP, hQ])
      exact ⟨g, hg⟩
  exact ⟨(Equiv.subtypeEquivRight (fun Q => (hmem Q).symm)).trans
    (MulAction.orbitEquivQuotientStabilizer G P)⟩
