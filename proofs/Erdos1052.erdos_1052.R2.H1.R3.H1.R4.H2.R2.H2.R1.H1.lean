import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H2_R1.H1 := by
  classical
  have card_erase_bound (s : Finset ℕ) (a : ℕ) : s.card ≤ (s.erase a).card + 1 := by
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  unfold H1
  intro X f
  induction X using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ q ∈ S, f q = p → q = r := by
      by_cases h : ∃ r ∈ S, f r = p
      · obtain ⟨r, hrS, hrp⟩ := h
        exact ⟨r, fun q hq he => hS hq hrS (he.trans hrp.symm)⟩
      · exact ⟨p, fun q hq he => (h ⟨q, hq, he⟩).elim⟩
    let Z := ((S.erase p).erase (f p)).erase r
    have memZ {q : ℕ} (hq : q ∈ Z) : q ≠ r ∧ q ≠ f p ∧ q ≠ p ∧ q ∈ S := by
      simpa only [Z, Finset.mem_erase] using hq
    have hZS : Z ⊆ S := by
      intro q hq
      exact (memZ hq).2.2.2
    have hpZ : p ∉ Z := by
      intro h
      exact (memZ h).2.2.1 rfl
    have hZlt : Z ⊂ S :=
      (Finset.ssubset_iff_of_subset hZS).2 ⟨p, hp, hpZ⟩
    have hZinj : Set.InjOn f (Z : Set ℕ) := by
      apply hS.mono
      intro q hq
      exact hZS hq
    obtain ⟨Y, hYZ, hYcard, hYdisj⟩ := ih Z hZlt hZinj
    have hcard : S.card ≤ Z.card + 3 := by
      have h₁ := Finset.card_erase_add_one hp
      have h₂ := card_erase_bound (S.erase p) (f p)
      have h₃ := card_erase_bound ((S.erase p).erase (f p)) r
      change S.card ≤ (((S.erase p).erase (f p)).erase r).card + 3
      omega
    have hpair : ∀ q ∈ Z, Disjoint ({p, f p} : Finset ℕ) {q, f q} := by
      intro q hq
      obtain ⟨hqr, hqfp, hqp, hqS⟩ := memZ hq
      have hfqp : f q ≠ p := fun h => hqr (hr q hqS h)
      have hfqfp : f q ≠ f p := fun h => hqp (hS hqS hp h)
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with h | h <;> rcases hb with g | g
      · exact hqp (g.symm.trans h)
      · exact hfqp (g.symm.trans h)
      · exact hqfp (g.symm.trans h)
      · exact hfqfp (g.symm.trans h)
    refine ⟨insert p Y, Finset.insert_subset hp (hYZ.trans hZS), ?_, ?_⟩
    · have hpY : p ∉ Y := fun h => hpZ (hYZ h)
      rw [Finset.card_insert_eq_ite, if_neg hpY]
      omega
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haY
      · have hbY := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)
        exact hpair b (hYZ hbY)
      · rcases Finset.mem_insert.mp hb with rfl | hbY
        · exact (hpair a (hYZ haY)).symm
        · exact hYdisj a haY b hbY hab
