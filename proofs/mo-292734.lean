import OMAStatements.S_mo_292734

open scoped IsMulCommutative

theorem OMA.solution : type_of% @OMA.S_mo_292734.main := by
  intro p G _ _ hp hG H _ hH
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hG.index H
  -- Centrality removes the conjugations in the transfer product over coset orbits.
  have transfer_apply (g : G) :
      ((MonoidHom.transfer (MonoidHom.id H) g : H) : G) = g ^ (p ^ k) := by
    have hconj (n : ℕ) (a : G) (ha : a⁻¹ * g ^ n * a ∈ H) :
        a⁻¹ * g ^ n * a = g ^ n := by
      rw [← mul_right_inj, ← (hH ha).comm, mul_inv_cancel_right]
    rw [MonoidHom.transfer_eq_pow (MonoidHom.id H) g hconj]
    exact congrArg (fun n : ℕ => g ^ n) hk
  refine ⟨k, hk, transfer_apply, congrArg Set.range (funext transfer_apply), ?_⟩
  intro hd
  ext g
  exact (transfer_apply g).trans (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hd g)
