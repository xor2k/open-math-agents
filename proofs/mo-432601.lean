import OMAStatements.S_mo_432601

open scoped Topology
open Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_432601.main := by
  intro n k
  let f (x : EuclideanSpace ℝ (Fin n)) : ℝ := (‖x‖ ^ 2) ^ (k + 1)
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    (contDiff_norm_sq ℝ).pow (k + 1)
  have ho : (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (2 * (k + 1))) =o[𝓝 0]
      (fun x => ‖x‖ ^ k) :=
    isLittleO_norm_pow_norm_pow (by omega)
  have hmin : ∀ x, x ≠ 0 → f 0 < f x := by
    intro x hx
    have hpos : 0 < f x := pow_pos (pow_pos (norm_pos_iff.mpr hx) 2) (k + 1)
    simpa [f] using hpos
  refine ⟨f, fun x => -f x, hf, hf.neg, ?_, hmin, ?_⟩
  · simpa only [f, sub_neg_eq_add, pow_mul] using ho.add ho
  · intro x hx
    exact neg_lt_neg (hmin x hx)
