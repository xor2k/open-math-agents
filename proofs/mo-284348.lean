import OMAStatements.S_mo_284348
import Mathlib

open OMA.S_mo_284348

namespace OMA_Helpers

theorem small_matrix {n : ℕ} (hn : n ≤ 2) (A : Matrix (Fin n) (Fin n) ℂ)
    (hd : A.det ≠ 0) :
    (∀ t : ℂ, (1 - t • A).det =
      1 - A.trace * t + (if n = 2 then A.det else 0) * t^2) ∧
    (n = 0 → A.trace = 0) ∧ (n = 1 → A.trace ≠ 0) := by
  interval_cases n
  · simp [Matrix.det_fin_zero, Matrix.trace]
  · rw [Matrix.det_fin_one] at hd
    simp [Matrix.trace_fin_one, hd, mul_comm]
  · simp [Matrix.det_fin_two, Matrix.trace_fin_two]
    intro t
    ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_284348.main := by
  intro V _ _ _ hV ι I N F hI hN
  obtain ⟨c, hc⟩ := hN
  let W := fixedKernel I N
  have stable : ∀ x ∈ W, F x ∈ W := by
    intro x hx
    refine ⟨by rw [hc, hx.1, map_zero, smul_zero], ?_⟩
    intro i
    obtain ⟨j, hj⟩ := hI i
    rw [hj, hx.2 j]
  let f : W →ₗ[ℂ] W := F.toLinearMap.restrict stable
  have hinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (F.injective (congrArg Subtype.val h))
  let T := LinearEquiv.ofBijective f ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨T, fun x => rfl, ?_⟩
  intro n b
  have hr : Module.finrank ℂ W = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hn : n ≤ 2 := hr ▸ (hV ▸ W.finrank_le)
  have hd := (T.isUnit_det b b).ne_zero
  refine ⟨hn, ?_, hd, OMA_Helpers.small_matrix hn _ hd⟩
  constructor
  · intro h
    have ht : W = ⊤ := Submodule.eq_top_of_finrank_eq (hr.trans (h.trans hV.symm))
    have hall (x : V) : x ∈ W := ht.symm ▸ Submodule.mem_top
    exact ⟨LinearMap.ext fun x => (hall x).1, fun i => LinearMap.ext fun x => (hall x).2 i⟩
  · rintro ⟨h, hi⟩
    have ht : W = ⊤ := by
      apply top_unique
      intro x _
      exact ⟨by rw [h]; rfl, fun i => by rw [hi]; rfl⟩
    rw [← hr, ht, finrank_top, hV]
