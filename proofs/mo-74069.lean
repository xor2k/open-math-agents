import OMAStatements.S_mo_74069

namespace OMA.Mo74069Aux

open OMA.S_mo_74069 Polynomial Filter Function
open scoped Polynomial

private theorem eval_symbolic {n : ℕ} (G : Net n) (p : Fin n → ℝ[X])
    (x : ℝ) (v : Fin n) :
    (symbolic G p v).eval x = step G x (fun u => (p u).eval x) v := by
  by_cases hv : (G.pred v).Nonempty <;>
    simp [symbolic, step, hv, eval_comp, eval_finsetSum]

private theorem symbolic_congr_pred {n : ℕ} (G : Net n) (v : Fin n)
    {p q : Fin n → ℝ[X]} (h : ∀ u ∈ G.pred v, p u = q u) :
    symbolic G p v = symbolic G q v := by
  unfold symbolic
  rw [Finset.sum_congr rfl h]

private theorem continuous_step {n : ℕ} (G : Net n) (x : ℝ) :
    Continuous (step G x) := by
  apply continuous_pi
  intro v
  by_cases hv : (G.pred v).Nonempty
  · simp only [step, if_pos hv]
    exact (G.gate v).continuous.comp
      (continuous_finsetSum _ fun u _ => continuous_apply u)
  · simp only [step, if_neg hv]
    exact continuous_const

end OMA.Mo74069Aux

open OMA.S_mo_74069 Polynomial Filter Function
open scoped Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_74069.main := by
  intro n G
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x t
    induction t with
    | zero =>
        intro v
        rfl
    | succ t ih =>
        intro v
        simp only [iterate_succ_apply']
        rw [OMA.Mo74069Aux.eval_symbolic, funext ih]
  · intro r hr
    let p₀ : Fin n → ℝ[X] := fun _ => 0
    have agree (p p' : Fin n → ℝ[X]) (t s : ℕ) (v : Fin n)
        (ht : r v < t) (hs : r v < s) :
        (symbolic G)^[t] p v = (symbolic G)^[s] p' v := by
      induction t generalizing s v with
      | zero => omega
      | succ t ih =>
          cases s with
          | zero => omega
          | succ s =>
              simp only [iterate_succ_apply']
              apply OMA.Mo74069Aux.symbolic_congr_pred
              intro u hu
              have hlu := hr v u hu
              exact ih s u (by omega) (by omega)
    let q : Fin n → ℝ[X] := fun v => (symbolic G)^[r v + 1] p₀ v
    have stable (p : Fin n → ℝ[X]) (t : ℕ) (v : Fin n) (ht : r v < t) :
        (symbolic G)^[t] p v = q v :=
      agree p p₀ t (r v + 1) v ht (Nat.lt_succ_self _)
    refine ⟨q, ⟨?_, stable⟩, ?_⟩
    · funext v
      change symbolic G q v = (symbolic G)^[r v + 1] p₀ v
      rw [iterate_succ_apply']
      apply OMA.Mo74069Aux.symbolic_congr_pred
      intro u hu
      exact (stable p₀ (r v) u (hr v u hu)).symm
    · intro q' hq'
      funext v
      exact (hq'.2 p₀ (r v + 1) v (Nat.lt_succ_self _)).symm
  · intro x y z hz
    exact isFixedPt_of_tendsto_iterate hz (OMA.Mo74069Aux.continuous_step G x).continuousAt
  · intro x s _ _ h K hK
    let f : s → s := h.restrict (step G x) s s
    change ContractingWith K f at hK
    let z : s := hK.fixedPoint f
    refine ⟨z, ⟨congrArg Subtype.val hK.fixedPoint_isFixedPt.eq, ?_⟩, ?_⟩
    · intro y
      have hy := (continuous_subtype_val.tendsto z).comp (hK.tendsto_iterate_fixedPoint y)
      have hval (t : ℕ) : ((f^[t] y : s) : Fin n → ℝ) =
          (step G x)^[t] y.val := by
        dsimp only [f]
        rw [h.iterate_restrict]
        rfl
      simpa only [Function.comp_def, hval] using hy
    · intro w hw
      exact hK.fixedPoint_unique (show IsFixedPt f w from Subtype.ext hw.1)
