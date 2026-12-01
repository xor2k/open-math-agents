import OMAStatements.S_mo_211449

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_211449.main := by
  intro F _ n C K _ _ _ _ _ _ dC dK _ _ D
  constructor
  · intro f
    rw [LinearMap.mem_ker]
    constructor
    · intro hf i
      have hi := congrFun hf i
      change (dK i).comp (f i.succ) - (f i.castSucc).comp (dC i) = 0 at hi
      exact sub_eq_zero.mp hi
    · intro hf
      funext i
      change (dK i).comp (f i.succ) - (f i.castSucc).comp (dC i) = 0
      exact sub_eq_zero.mpr (hf i)
  · have hdim : Module.finrank F (∀ i, C i →ₗ[F] K i) =
        ∑ i, Module.finrank F (C i) * Module.finrank F (K i) := by
      rw [Module.finrank_pi_fintype]
      simp_rw [Module.finrank_linearMap]
    rw [← hdim, ← D.finrank_range_add_finrank_ker, Nat.add_sub_cancel_left]
