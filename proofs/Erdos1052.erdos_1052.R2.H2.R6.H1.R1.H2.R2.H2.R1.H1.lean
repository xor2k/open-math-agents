import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro T f hf hloop
  have matchAux : ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n → S ⊆ T →
      ∃ M ⊆ S, Disjoint M (M.image f) ∧ S.card ≤ 3 * M.card := by
    intro n
    refine Nat.strongRecOn (motive := fun k =>
      ∀ S : Finset ℕ, S.card = k → S ⊆ T →
        ∃ M ⊆ S, Disjoint M (M.image f) ∧ S.card ≤ 3 * M.card) n ?_
    intro k ih S hcard hST
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp⟩ := hS
      have hpred : ∃ q : ℕ, ∀ x ∈ S, f x = p → x = q := by
        by_cases hex : ∃ q ∈ S, f q = p
        · obtain ⟨q, hq, hfq⟩ := hex
          exact ⟨q, fun x hx hfx => hf (hST hx) (hST hq) (hfx.trans hfq.symm)⟩
        · exact ⟨p, fun x hx hfx => (hex ⟨x, hx, hfx⟩).elim⟩
      obtain ⟨q, hq⟩ := hpred
      let R := S.filter (fun x => x ≠ p ∧ x ≠ f p ∧ f x ≠ p)
      have hRmem {x : ℕ} (hx : x ∈ R) :
          x ∈ S ∧ x ≠ p ∧ x ≠ f p ∧ f x ≠ p :=
        Finset.mem_filter.mp hx
      have hRlt : R.card < k := by
        have hsub : R ⊆ S.erase p := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨(hRmem hx).2.1, (hRmem hx).1⟩
        calc
          R.card ≤ (S.erase p).card := Finset.card_le_card hsub
          _ < S.card := Finset.card_erase_lt_of_mem hp
          _ = k := hcard
      have hcover : S ⊆ insert p (insert (f p) (insert q R)) := by
        intro x hx
        by_cases hxp : x = p
        · exact Finset.mem_insert.mpr (Or.inl hxp)
        refine Finset.mem_insert.mpr (Or.inr ?_)
        by_cases hxr : x = f p
        · exact Finset.mem_insert.mpr (Or.inl hxr)
        refine Finset.mem_insert.mpr (Or.inr ?_)
        by_cases hfx : f x = p
        · exact Finset.mem_insert.mpr (Or.inl (hq x hx hfx))
        · exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨hx, hxp, hxr, hfx⟩))
      have hbound : S.card ≤ R.card + 3 := by
        have h₁ := Finset.card_le_card hcover
        have h₂ := Finset.card_insert_le p (insert (f p) (insert q R))
        have h₃ := Finset.card_insert_le (f p) (insert q R)
        have h₄ := Finset.card_insert_le q R
        omega
      obtain ⟨M, hMR, hdis, hMcard⟩ :=
        ih R.card hRlt R rfl (by
          intro x hx
          exact hST (hRmem hx).1)
      have hpM : p ∉ M := by
        intro h
        exact (hRmem (hMR h)).2.1 rfl
      refine ⟨insert p M, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxp | hx
        · exact hxp.symm ▸ hp
        · exact (hRmem (hMR hx)).1
      · apply Finset.disjoint_left.mpr
        intro x hx hxi
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxi
        rcases Finset.mem_insert.mp hx with hxp | hx
        · rcases Finset.mem_insert.mp hy with hyp | hy
          · exact hloop p (hST hp) (by simpa only [hyp, hxp] using hyx)
          · exact (hRmem (hMR hy)).2.2.2 (hyx.trans hxp)
        · rcases Finset.mem_insert.mp hy with hyp | hy
          · exact (hRmem (hMR hx)).2.2.1 (hyx.symm.trans (congrArg f hyp))
          · exact (Finset.disjoint_left.mp hdis hx)
              (Finset.mem_image.mpr ⟨y, hy, hyx⟩)
      · rw [Finset.card_insert_of_notMem hpM]
        omega
    · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨∅, by simp, by simp, by simp⟩
  exact matchAux T.card T rfl (by
    intro x hx
    exact hx)
