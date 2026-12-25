import OMAStatements.S_mo_506227

open OMA.S_mo_506227

private lemma commute_aeval {K A : Type} [Field K] [Ring A] [Algebra K A]
    {x γ : A} (h : Commute x γ) (p : Polynomial K) :
    Commute x (Polynomial.aeval γ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [Commute, SemiconjBy]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm]
    congr 1
    exact (h.pow_right n).eq

theorem OMA.solution : type_of% @OMA.S_mo_506227.main := by
  constructor
  · intro K A _ _ _ γ γ_s γ_n p q hsum hps hqn
    constructor
    · intro x
      constructor
      · intro hx
        exact ⟨hps ▸ commute_aeval hx p, hqn ▸ commute_aeval hx q⟩
      · rintro ⟨hs, hn⟩
        rw [hsum]
        exact hs.add_right hn
    · intro g
      refine ⟨?_, ?_, ?_⟩
      · rw [hsum]
        noncomm_ring
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hpow : ∀ n : ℕ, (↑g⁻¹ * γ_n * ↑g : A) ^ n = ↑g⁻¹ * γ_n ^ n * ↑g := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, ih, pow_succ]
            calc
              (↑g⁻¹ * γ_n ^ n * ↑g) * (↑g⁻¹ * γ_n * ↑g)
                = ↑g⁻¹ * γ_n ^ n * (↑g * ↑g⁻¹) * γ_n * ↑g := by simp [mul_assoc]
              _ = ↑g⁻¹ * (γ_n ^ n * γ_n) * ↑g := by simp [mul_assoc]
        rw [hpow k, hk]
        simp
      · intro hcomm
        rw [Commute, SemiconjBy]
        calc
          (↑g⁻¹ * γ_s * ↑g) * (↑g⁻¹ * γ_n * ↑g)
            = ↑g⁻¹ * γ_s * (↑g * ↑g⁻¹) * γ_n * ↑g := by simp [mul_assoc]
          _ = ↑g⁻¹ * (γ_s * γ_n) * ↑g := by simp [mul_assoc]
          _ = ↑g⁻¹ * (γ_n * γ_s) * ↑g := by rw [hcomm.eq]
          _ = ↑g⁻¹ * γ_n * (↑g * ↑g⁻¹) * γ_s * ↑g := by simp [mul_assoc]
          _ = (↑g⁻¹ * γ_n * ↑g) * (↑g⁻¹ * γ_s * ↑g) := by simp [mul_assoc]
  · intro R V _ _ _ Λ γ_s γ_n hs
    constructor
    · intro h v hv
      have hsub := Λ.sub_mem (h v hv) (hs v hv)
      simpa [LinearMap.add_apply] using hsub
    · intro hn v hv
      exact Λ.add_mem (hs v hv) (hn v hv)
