import OMAStatements.S_mo_202443
import Mathlib

namespace OMA.Helper202443

open OMA.S_mo_202443

lemma card_pos (V : Type) [Fintype V] [Nontrivial V] :
    (0 : ℝ) < (Fintype.card V : ℝ) - 1 :=
  sub_pos.mpr (Nat.one_lt_cast.mpr Fintype.one_lt_card)

lemma total_pos {V : Type} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) : (0 : ℝ) < (total G v : ℝ) := by
  obtain ⟨w, hw⟩ := exists_ne v
  have h1 : 0 < G.dist v w := hG.pos_dist_of_ne hw.symm
  have h2 : G.dist v w ≤ total G v := by
    unfold total
    exact Finset.single_le_sum (f := fun x => G.dist v x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  exact Nat.cast_pos.mpr (lt_of_lt_of_le h1 h2)

lemma clo_mono {V : Type} [Fintype V] [Nontrivial V] {G H : SimpleGraph V}
    (hG : G.Connected) (hH : H.Connected) (hle : G ≤ H) (v : V) :
    closeness G v ≤ closeness H v := by
  have ht : total H v ≤ total G v := by
    unfold total
    exact Finset.sum_le_sum (fun w _ => (hG.preconnected v w).dist_anti hle)
  have ht' : (total H v : ℝ) ≤ (total G v : ℝ) := Nat.cast_le.mpr ht
  unfold closeness
  exact div_le_div_of_nonneg_left (card_pos V).le (total_pos hH v) ht'

end OMA.Helper202443

open OMA.S_mo_202443 OMA.Helper202443 in
theorem OMA.solution : type_of% @OMA.S_mo_202443.main := by
  intro V _ _ G H hG hH
  refine ⟨fun v => ?_, fun hle => ⟨fun S => ?_, fun S T hST hT => ?_⟩⟩
  · unfold closeness
    rw [div_lt_div_iff_of_pos_left (card_pos V) (total_pos hG v) (total_pos hH v)]
    exact Nat.cast_lt
  · exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun v _ => clo_mono hG hH hle v)) (Nat.cast_nonneg _)
  · have hs : (∑ v ∈ S, closeness G v) ≤ ∑ v ∈ T, closeness H v :=
      le_trans (Finset.sum_le_sum (fun v _ => clo_mono hG hH hle v)) (hT S hST)
    rw [hST]
    exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
