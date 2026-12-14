import OMAStatements.S_mo_418731
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.Ultrafilter.Basic

open Filter

namespace Nonstandard

private lemma infinite_iff (U : Ultrafilter ℕ) (hU : ∀ n : ℕ, ({n} : Set ℕ) ∉ U)
    (P : ℕ → Prop) :
    Set.Infinite {n | P n} ↔
      ∃ x : (U : Filter ℕ).Germ ℕ, (∀ k : ℕ, (k : (U : Filter ℕ).Germ ℕ) < x) ∧
        x.LiftPred P := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h
    choose f hf hgt using h
    have hu : (U : Filter ℕ) ≤ atTop := by
      rcases U.le_cofinite_or_eq_pure with hc | ⟨n, hn⟩
      · exact hc.trans_eq Nat.cofinite_eq_atTop
      · exact (hU n (hn.symm ▸ Ultrafilter.mem_pure.mpr (Set.mem_singleton n))).elim
    refine ⟨↑f, fun k => ?_, Germ.liftPred_coe.mpr (Eventually.of_forall hf)⟩
    exact (Germ.coe_lt (φ := U) (f := fun _ => k) (g := f)).mpr
      (((eventually_ge_atTop k).filter_mono hu).mono fun n hn => hn.trans_lt (hgt n))
  · rintro ⟨x, hx, hp⟩ k
    induction x using Germ.inductionOn with
    | _ f =>
      have hk := (Germ.coe_lt (φ := U) (f := fun _ => k) (g := f)).mp (hx k)
      obtain ⟨n, hn, hn'⟩ := (hk.and (Germ.liftPred_coe.mp hp)).exists
      exact ⟨f n, hn', hn⟩

end Nonstandard

theorem OMA.solution : type_of% @OMA.S_mo_418731.main := by
  intro U hU
  exact ⟨Nonstandard.infinite_iff U hU _, Nonstandard.infinite_iff U hU _⟩
