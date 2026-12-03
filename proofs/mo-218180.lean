import OMAStatements.S_mo_218180
import Mathlib

namespace OMAH218180
open OMA.S_mo_218180

lemma run_eq {V : Type} [DecidableEq V] (v : V) : ∀ t : QueryTree V,
    v ∉ t.misses.1 → t.run v = t.misses.2
  | .answer _ => fun _ => rfl
  | .query u h m => by
    intro hv
    simp only [QueryTree.misses, List.mem_cons, not_or] at hv
    simp only [QueryTree.run, QueryTree.misses, if_neg (Ne.symm hv.1)]
    exact run_eq v m hv.2

end OMAH218180

theorem OMA.solution : type_of% @OMA.S_mo_218180.main := by
  intro n
  refine ⟨fun v => ⟨?_, fun w => ?_⟩, fun t ht => ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    unfold OMA.S_mo_218180.objective
    have e : a • x + b • y - OMA.S_mo_218180.vertex v
        = a • (x - OMA.S_mo_218180.vertex v) + b • (y - OMA.S_mo_218180.vertex v) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    simp only [smul_eq_mul, le_refl]
  · unfold OMA.S_mo_218180.objective
    split_ifs with h
    · simp [h]
    · obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
        by_contra hc; push Not at hc; exact h (funext hc)
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
        simp only [Pi.sub_apply, OMA.S_mo_218180.vertex]
        split_ifs <;> norm_num
      · refine le_trans ?_ (norm_le_pi_norm _ i)
        simp only [Pi.sub_apply, OMA.S_mo_218180.vertex]
        cases hw : w i <;> cases hv : v i <;> simp_all <;> norm_num
  · classical
    have hsub : (Finset.univ.erase t.misses.2) ⊆ t.misses.1.toFinset := by
      intro v hv
      rw [List.mem_toFinset]
      by_contra hc
      have := OMAH218180.run_eq v t hc
      rw [ht v] at this
      exact (Finset.mem_erase.1 hv).1 this
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact this.trans (List.toFinset_card_le _)
