import OMAStatements.S_mo_424481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424481.main := by
  constructor
  · intro 𝔽 G _ _ n hn ρ
    dsimp only
    let H0 : Submodule 𝔽 (Matrix (Fin n) (Fin n) 𝔽) :=
      { carrier := {A | ∀ g : G, (ρ g).1 * A = A * (ρ g).1}
        add_mem' := fun hx hy g ↦ by rw [mul_add, add_mul, hx g, hy g]
        zero_mem' := fun g ↦ by simp
        smul_mem' := fun c _ hx g ↦ by rw [mul_smul_comm, smul_mul_assoc, hx g] }
    have hscal : ∀ c : 𝔽, c • (1 : Matrix (Fin n) (Fin n) 𝔽) ∈ H0 := fun c g ↦ by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    have hone_ne : (⟨(1 : Matrix (Fin n) (Fin n) 𝔽), by simpa using hscal 1⟩ : H0) ≠ 0 := by
      intro h0
      have h10 := congrArg (fun M : H0 ↦ M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) h0
      simp at h10
    have hdim : 1 ≤ Module.finrank 𝔽 H0 := by
      by_contra h0
      have hfin0 : Module.finrank 𝔽 H0 = 0 := by omega
      have : Subsingleton H0 := Module.finrank_zero_iff.mp hfin0
      exact hone_ne (Subsingleton.elim _ _)
    have htr : ∀ c : 𝔽, Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) 𝔽)) = (n : 𝔽) * c := fun c ↦ by
      simp [Matrix.trace, Matrix.diag, mul_comm]
    refine ⟨hscal, hdim, ?_⟩
    constructor
    · rintro ⟨c, hc, h0⟩
      rw [htr c, mul_eq_zero] at h0
      exact h0.resolve_right hc
    · intro hn0
      exact ⟨1, one_ne_zero, by rw [htr 1, hn0, zero_mul]⟩
  · intro h0 h1 h2 χ hchi h10
    omega
