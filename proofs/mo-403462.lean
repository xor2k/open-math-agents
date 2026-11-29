import OMAStatements.S_mo_403462
import Mathlib

namespace OMA.P403462

open Matrix OMA.S_mo_403462

/-- Every element p of the cone satisfies: p.1 0 0 ≥ 0, and p.1 0 0 = 0 forces p.2 0 = 0. -/
theorem cone_prop (d : ℕ) (i : Fin d) (p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ))
    (hp : p ∈ coneOfPairs d) : 0 ≤ p.1 i i ∧ (p.1 i i = 0 → p.2 i = 0) := by
  unfold coneOfPairs at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    simp only [vecMulVec_apply]
    exact ⟨mul_self_nonneg _, fun h0 => mul_self_eq_zero.mp h0⟩
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, Pi.add_apply]
    refine ⟨add_nonneg hx.1 hy.1, fun h0 => ?_⟩
    have h1 : x.1 i i = 0 := by linarith [hx.1, hy.1]
    have h2 : y.1 i i = 0 := by linarith [hx.1, hy.1]
    rw [hx.2 h1, hy.2 h2, add_zero]
  | smul a x _ hx =>
    obtain ⟨a, ha⟩ := a
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, Pi.smul_apply,
      Nonneg.mk_smul, smul_eq_mul]
    refine ⟨mul_nonneg ha hx.1, fun h0 => ?_⟩
    rcases mul_eq_zero.mp h0 with h | h
    · rw [h, zero_mul]
    · rw [hx.2 h, mul_zero]

end OMA.P403462

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403462.main) := by
  intro H
  have h := H 1 Nat.one_pos
  have hmem : ((0 : Matrix (Fin 1) (Fin 1) ℝ), (fun _ => (1 : ℝ))) ∈
      OMA.S_mo_403462.coneOfPairs 1 := by
    rw [h]
    exact Matrix.PosSemidef.zero
  have := (OMA.P403462.cone_prop 1 0 _ hmem).2 rfl
  simp at this
