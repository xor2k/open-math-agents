import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1.H3 := by
  classical
  intro α β instα instβ U G B hB huniq
  have hother (a : α) (n : β) (hn : n ∈ G) : ∃ y ∈ B n, y ≠ a := by
    by_contra h
    have hs : B n ⊆ ({a} : Finset α) := by
      intro y hy
      rw [Finset.mem_singleton]
      by_contra hya
      exact h ⟨y, hy, hya⟩
    have hc := Finset.card_le_card hs
    simp only [Finset.card_singleton] at hc
    have htwo := (hB n hn).2
    omega
  have hpivot (a : α) : (G.filter (fun n => a ∈ B n)).card ≤ U.card := by
    have hchoose : ∀ n : β, ∃ y : α, n ∈ G → y ∈ B n ∧ y ≠ a := by
      intro n
      by_cases hn : n ∈ G
      · obtain ⟨y, hy, hya⟩ := hother a n hn
        exact ⟨y, fun _ => ⟨hy, hya⟩⟩
      · exact ⟨a, fun h => (hn h).elim⟩
    choose f hf using hchoose
    have hmap : ∀ n ∈ G.filter (fun n => a ∈ B n), f n ∈ U := by
      intro n hn
      have hnG := (Finset.mem_filter.mp hn).1
      exact (hB n hnG).1 (hf n hnG).1
    have hinj : Set.InjOn f (↑(G.filter (fun n => a ∈ B n)) : Set β) := by
      intro n hn m hm he
      change n ∈ G.filter (fun n => a ∈ B n) at hn
      change m ∈ G.filter (fun n => a ∈ B n) at hm
      obtain ⟨hnG, hna⟩ := Finset.mem_filter.mp hn
      obtain ⟨hmG, hma⟩ := Finset.mem_filter.mp hm
      have hmfn : f n ∈ B m := by
        rw [he]
        exact (hf m hmG).1
      exact huniq n hnG m hmG (f n) (hf n hnG).1 a hna (hf n hnG).2 hmfn hma
    exact Finset.card_le_card_of_injOn f hmap hinj
  have hbad (T : Finset α) :
      (G.filter (fun n => ¬ Disjoint (B n) T)).card ≤ T.card * U.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hsub :
          G.filter (fun n => ¬ Disjoint (B n) (insert a S)) ⊆
            (G.filter (fun n => a ∈ B n)) ∪
              (G.filter (fun n => ¬ Disjoint (B n) S)) := by
        intro n hn
        obtain ⟨hnG, hnd⟩ := Finset.mem_filter.mp hn
        apply Finset.mem_union.mpr
        by_cases han : a ∈ B n
        · exact Or.inl (Finset.mem_filter.mpr ⟨hnG, han⟩)
        · right
          refine Finset.mem_filter.mpr ⟨hnG, ?_⟩
          intro hd
          apply hnd
          rw [Finset.disjoint_left] at hd ⊢
          intro x hx hxs
          rcases Finset.mem_insert.mp hxs with rfl | hxs
          · exact han hx
          · exact hd hx hxs
      calc
        (G.filter (fun n => ¬ Disjoint (B n) (insert a S))).card ≤
            ((G.filter (fun n => a ∈ B n)) ∪
              (G.filter (fun n => ¬ Disjoint (B n) S))).card :=
          Finset.card_le_card hsub
        _ ≤ (G.filter (fun n => a ∈ B n)).card +
            (G.filter (fun n => ¬ Disjoint (B n) S)).card :=
          Finset.card_union_le _ _
        _ ≤ U.card + S.card * U.card := Nat.add_le_add (hpivot a) ih
        _ = (insert a S).card * U.card := by
          rw [Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  intro T hT
  have hcover :
      G = (G.filter (fun n => Disjoint (B n) T)) ∪
        (G.filter (fun n => ¬ Disjoint (B n) T)) := by
    ext n
    by_cases h : Disjoint (B n) T <;> simp [h]
  calc
    G.card = ((G.filter (fun n => Disjoint (B n) T)) ∪
        (G.filter (fun n => ¬ Disjoint (B n) T))).card :=
      congrArg Finset.card hcover
    _ ≤ (G.filter (fun n => Disjoint (B n) T)).card +
        (G.filter (fun n => ¬ Disjoint (B n) T)).card :=
      Finset.card_union_le _ _
    _ ≤ (G.filter (fun n => Disjoint (B n) T)).card + T.card * U.card :=
      Nat.add_le_add_left (hbad T) _
    _ ≤ (G.filter (fun n => Disjoint (B n) T)).card + 4 * U.card :=
      Nat.add_le_add_left (Nat.mul_le_mul_right U.card hT) _
