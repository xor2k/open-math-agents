import OMAStatements.S_mo_440333
import Mathlib

namespace OMA.S_mo_440333.Aux

def d0 : ℕ → ℝ := fun n => if n = 0 then 1 else 0

lemma H_d0 : H d0 = d0 := by
  funext s
  unfold H
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [d0, hn]

lemma iter_d0 (k : ℕ) : H^[k] d0 = d0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, H_d0]

end OMA.S_mo_440333.Aux

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  have hfin : (Function.support OMA.S_mo_440333.Aux.d0).Finite := by
    apply Set.Finite.subset (Set.finite_singleton 0)
    intro n hn
    by_contra h0
    exact hn (by simp only [Set.mem_singleton_iff] at h0; simp [OMA.S_mo_440333.Aux.d0, h0])
  constructor
  · intro h
    have := h _ hfin 3 (by norm_num) 0
    rw [OMA.S_mo_440333.Aux.iter_d0] at this
    rw [tsum_eq_single 0] at this
    · simp [OMA.S_mo_440333.Aux.d0] at this
    · intro n hn
      simp [OMA.S_mo_440333.Aux.d0, hn]
  · intro h
    have := h _ hfin
    rw [OMA.S_mo_440333.Aux.iter_d0, OMA.S_mo_440333.Aux.iter_d0, OMA.S_mo_440333.Aux.H_d0] at this
    rw [tsum_eq_single 0] at this
    · simp [OMA.S_mo_440333.Aux.d0] at this
    · intro n hn
      simp [OMA.S_mo_440333.Aux.d0, hn]
