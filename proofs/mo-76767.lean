import OMAStatements.S_mo_76767
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

theorem OMA.solution : type_of% @OMA.S_mo_76767.main := by
  intro K _ TX _ _ _ TY _ _ _ dπ
  have surj : (∃ ds : TY →ₗ[K] TX, dπ ∘ₗ ds = LinearMap.id) →
      Function.Surjective dπ := by
    rintro ⟨ds, h⟩ y
    exact ⟨ds y, DFunLike.congr_fun h y⟩
  have dim (h : Function.Surjective dπ) :
      Module.finrank K (LinearMap.ker dπ) + Module.finrank K TY = Module.finrank K TX := by
    have e := dπ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h, finrank_top, Nat.add_comm] at e
    exact e
  constructor
  · intro hs
    have h := surj hs
    have e := dim h
    exact ⟨h, e, by omega⟩
  · intro hlt
    have hn : ¬ Function.Surjective dπ := by
      intro h
      have e := dim h
      omega
    exact ⟨hn, fun hs => hn (surj hs)⟩
