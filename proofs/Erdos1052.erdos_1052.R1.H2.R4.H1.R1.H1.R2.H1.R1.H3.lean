import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H1_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H1_R1

namespace OMA.Erdos1052Ramsey

lemma card_le_zero {S : Finset ℕ} {r : ℕ → ℕ → Prop}
    (h : ∀ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → r a b) → T.card ≤ 0) :
    S.card ≤ 0 := by
  by_contra hn
  have hpos : 0 < S.card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hs := h {v} (Finset.singleton_subset_iff.mpr hv) (by
    intro a ha b hb hab
    exact (hab ((Finset.mem_singleton.mp ha).trans
      (Finset.mem_singleton.mp hb).symm)).elim)
  rw [Finset.card_singleton] at hs
  omega

lemma filter_bound {S : Finset ℕ} {v k : ℕ} {r : ℕ → ℕ → Prop}
    [DecidablePred (r v)] (hv : v ∈ S) (hr : Symmetric r)
    (h : ∀ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → r a b) → T.card ≤ k + 1) :
    ∀ T ⊆ (S.erase v).filter (r v),
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → r a b) → T.card ≤ k := by
  intro T hT hpair
  have hmem : ∀ a ∈ T, (a ≠ v ∧ a ∈ S) ∧ r v a := by
    intro a ha
    have ha' := Finset.mem_filter.mp (hT ha)
    exact ⟨Finset.mem_erase.mp ha'.1, ha'.2⟩
  have hnot : v ∉ T := fun hvT => (hmem v hvT).1.1 rfl
  have hsub : insert v T ⊆ S := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | haT
    · exact hv
    · exact (hmem a haT).1.2
  have hinsert : ∀ a ∈ insert v T, ∀ b ∈ insert v T, a ≠ b → r a b := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haT
    · rcases Finset.mem_insert.mp hb with rfl | hbT
      · exact (hab rfl).elim
      · exact (hmem b hbT).2
    · rcases Finset.mem_insert.mp hb with rfl | hbT
      · exact hr (hmem a haT).2
      · exact hpair a haT b hbT hab
  have hcard := h (insert v T) hsub hinsert
  rw [Finset.card_insert_of_notMem hnot] at hcard
  omega

end OMA.Erdos1052Ramsey

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H1_R1.H3 := by
  classical
  unfold H3
  intro A
  induction A with
  | zero =>
    intro B
    refine ⟨0, ?_⟩
    intro S r hr hc hi
    exact OMA.Erdos1052Ramsey.card_le_zero hc
  | succ A ihA =>
    intro B
    induction B with
    | zero =>
      refine ⟨0, ?_⟩
      intro S r hr hc hi
      exact OMA.Erdos1052Ramsey.card_le_zero (r := fun a b => ¬ r a b) hi
    | succ B ihB =>
      obtain ⟨X, hX⟩ := ihA (B + 1)
      obtain ⟨Y, hY⟩ := ihB
      refine ⟨X + Y + 1, ?_⟩
      intro S r hr hc hi
      by_contra hsize
      have hpos : 0 < S.card := by omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      let P := (S.erase v).filter (r v)
      let Q := (S.erase v).filter (fun a => ¬ r v a)
      have hPS : P ⊆ S :=
        (Finset.filter_subset (r v) (S.erase v)).trans (Finset.erase_subset v S)
      have hQS : Q ⊆ S :=
        (Finset.filter_subset (fun a => ¬ r v a) (S.erase v)).trans
          (Finset.erase_subset v S)
      have hrNot : Symmetric (fun a b => ¬ r a b) := by
        intro a b hab hba
        exact hab (hr hba)
      have hp : P.card ≤ X := by
        apply hX P r hr
        · exact OMA.Erdos1052Ramsey.filter_bound (r := r) hv hr hc
        · intro T hT hpair
          exact hi T (hT.trans hPS) hpair
      have hq : Q.card ≤ Y := by
        apply hY Q r hr
        · intro T hT hpair
          exact hc T (hT.trans hQS) hpair
        · exact OMA.Erdos1052Ramsey.filter_bound (r := fun a b => ¬ r a b) hv hrNot hi
      have hpartition : P.card + Q.card = (S.erase v).card :=
        Finset.card_filter_add_card_filter_not (s := S.erase v) (r v)
      have herase := Finset.card_erase_add_one hv
      omega
