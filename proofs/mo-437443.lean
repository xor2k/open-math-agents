import OMAStatements.S_mo_437443
import Mathlib

namespace OMA.S_mo_437443.Aux
open OMA.S_mo_437443

abbrev Cell (n : ℕ) := Fin n × Fin n × Fin n

def kr {n : ℕ} (p q : Cell n) : Prop :=
  (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) ^ 2 + (((p.2.1 : ℕ) : ℤ) - ((q.2.1 : ℕ) : ℤ)) ^ 2 +
      (((p.2.2 : ℕ) : ℤ) - ((q.2.2 : ℕ) : ℤ)) ^ 2 = 5

instance {n : ℕ} (p q : Cell n) : Decidable (kr p q) := by unfold kr; infer_instance

lemma adj_iff {n : ℕ} (p q : Cell n) : (knightGraph n).Adj p q ↔ kr p q := by
  unfold knightGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · unfold kr at *; linarith
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    unfold kr at h
    simp at h

def reach : ℕ → Finset (Cell 4)
  | 0 => {(0, 0, 0)}
  | k + 1 => reach k ∪ Finset.univ.filter (fun q => ∃ v ∈ reach k, kr v q)

lemma reach_mono {j k : ℕ} (h : j ≤ k) : reach j ⊆ reach k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma reach_walk (k : ℕ) (q : Cell 4) (h : q ∈ reach k) :
    ∃ w : (knightGraph 4).Walk (0, 0, 0) q, w.length ≤ k := by
  induction k generalizing q with
  | zero =>
    simp [reach] at h
    subst h
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | succ k ih =>
    simp only [reach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases h with h | ⟨v, hv, hvq⟩
    · obtain ⟨w, hw⟩ := ih q h
      exact ⟨w, by omega⟩
    · obtain ⟨w, hw⟩ := ih v hv
      refine ⟨w.concat ((adj_iff v q).2 hvq), ?_⟩
      rw [SimpleGraph.Walk.length_concat]; omega

lemma walk_reach {u q : Cell 4} (w : (knightGraph 4).Walk u q) (j : ℕ) (hu : u ∈ reach j) :
    q ∈ reach (j + w.length) := by
  induction w generalizing j with
  | nil => simpa using hu
  | cons h w ih =>
    rename_i a b c
    have hb : b ∈ reach (j + 1) := by
      simp only [reach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨a, hu, (adj_iff a b).1 h⟩
    have := ih (j + 1) hb
    rw [SimpleGraph.Walk.length_cons]
    rwa [show j + (w.length + 1) = j + 1 + w.length by omega]

lemma reach4 : reach 4 = Finset.univ := by
  decide +kernel

lemma not_reach3 : ((2, 3, 3) : Cell 4) ∉ reach 3 := by
  decide +kernel

end OMA.S_mo_437443.Aux

open OMA.S_mo_437443 OMA.S_mo_437443.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_437443.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨w⟩
    have iso : ∀ v : Cell 2, ¬ kr ((1 : Fin 2), (1 : Fin 2), (1 : Fin 2)) v := by decide
    cases hw : w.reverse with
    | cons h _ => exact iso _ ((adj_iff _ _).1 h)
  · rintro ⟨w⟩
    have iso : ∀ v : Cell 3, ¬ kr ((1 : Fin 3), (1 : Fin 3), (1 : Fin 3)) v := by decide
    cases hw : w.reverse with
    | cons h _ => exact iso _ ((adj_iff _ _).1 h)
  · intro q
    exact reach_walk 4 q (by rw [reach4]; exact Finset.mem_univ q)
  · refine ⟨(2, 3, 3), fun w => ?_⟩
    by_contra hlt
    push Not at hlt
    have := walk_reach w 0 (by simp [reach])
    exact not_reach3 (reach_mono (by omega) this)
