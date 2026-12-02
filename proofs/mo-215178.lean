import OMAStatements.S_mo_215178
import Mathlib

namespace OMAH215178
open OMA.S_mo_215178

lemma key : Quot.mk RelationOnSimplex ⟨0, by norm_num, by norm_num⟩ ≠ Quot.mk RelationOnSimplex ⟨1, by norm_num, by norm_num⟩ := by
  intro h
  have := congrArg (Quot.lift (fun x : Simplex => x.1 = 0) (by
    intro a b hab
    subst hab
    simp only [half, eq_iff_iff]
    constructor <;> intro h <;> linarith)) h
  simp at this

end OMAH215178

open OMA.S_mo_215178 in
theorem OMA.solution : type_of% @OMA.S_mo_215178.main := by
  intro hT
  have hc : IsClosed (Quot.mk RelationOnSimplex ⁻¹' {Quot.mk RelationOnSimplex ⟨1, by norm_num, by norm_num⟩}) :=
    (isClosed_singleton).preimage continuous_quot_mk
  have hpow : ∀ k : ℕ, Quot.mk RelationOnSimplex (⟨(1/2:ℝ)^k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ : Simplex) = Quot.mk RelationOnSimplex ⟨1, by norm_num, by norm_num⟩ := by
    intro k
    induction k with
    | zero => congr 1
    | succ k ih =>
      rw [← ih]
      symm
      apply Quot.sound
      unfold RelationOnSimplex half
      ext
      simp [pow_succ]; ring
  have hlim : Filter.Tendsto (fun k : ℕ => (⟨(1/2:ℝ)^k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ : Simplex)) Filter.atTop (nhds ⟨0, by norm_num, by norm_num⟩) := by
    rw [tendsto_subtype_rng]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h0 := hc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k => hpow k)
  exact OMAH215178.key h0
