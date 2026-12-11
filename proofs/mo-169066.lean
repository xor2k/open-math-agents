import OMAStatements.S_mo_169066

namespace OMA.Mo169066Counterexample

open OMA.S_mo_169066

private def evens : Set ℕ := Set.range fun k : ℕ => 2 * k + 2
private def odds : Set ℕ := Set.range fun k : ℕ => 2 * k + 1

private def denseSet : Set Cond :=
  {p | (p.stem = ∅ → p.side ⊆ evens) ∧ (p.stem = {0} → p.side ⊆ odds)}

private theorem dense : ∀ q, ∃ p ∈ denseSet, Ext p q := by
  intro q
  obtain ⟨a, ha, ha0⟩ := (q.inf.sdiff (Set.finite_singleton 0)).nonempty
  let F := Finset.range (a + 1)
  let p : Cond :=
    ⟨insert a q.stem, q.side \ (F : Set ℕ), q.inf.sdiff F.finite_toSet, by
      intro i hi j hj
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have hn : ¬ j < i + 1 := by
          simpa only [F, Finset.mem_coe, Finset.mem_range] using hj.2
        omega
      · exact q.sep i hi j hj.1⟩
  have hap : a ∈ p.stem := Finset.mem_insert_self _ _
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · intro h
    simp [h] at hap
  · intro h
    apply False.elim
    exact ha0 (by simpa [h] using hap)
  · refine ⟨Finset.subset_insert _ _, fun _ hj => hj.1, ?_⟩
    intro i hi hni
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha
    · exact (hni hi).elim

private theorem downward : ∀ p q, q ∈ denseSet → Ext p q → p ∈ denseSet := by
  intro p q hq h
  change (_ → _) ∧ (_ → _) at hq ⊢
  constructor
  · intro hp
    have hq0 : q.stem = ∅ := Finset.subset_empty.mp (hp ▸ h.1)
    exact h.2.1.trans (hq.1 hq0)
  · intro hp
    have hsub : q.stem ⊆ {0} := hp ▸ h.1
    rcases Finset.subset_singleton_iff.mp hsub with hq0 | hq1
    · have hzero := hq.1 hq0 (h.2.2 0 (by simp [hp]) (by simp [hq0]))
      obtain ⟨k, hk⟩ := hzero
      change 2 * k + 2 = 0 at hk
      omega
    · exact h.2.1.trans (hq.2 hq1)

private theorem hitEmpty : Hit denseSet ∅ evens := by
  let p : Cond :=
    ⟨∅, evens, Set.infinite_range_of_injective (by
      intro x y h
      change 2 * x + 2 = 2 * y + 2 at h
      omega), by simp⟩
  refine ⟨p, ?_, rfl, rfl⟩
  change ((∅ : Finset ℕ) = ∅ → evens ⊆ evens) ∧
    ((∅ : Finset ℕ) = {0} → evens ⊆ odds)
  simp

private theorem hitZero : Hit denseSet {0} odds := by
  let p : Cond :=
    ⟨{0}, odds, Set.infinite_range_of_injective (by
      intro x y h
      change 2 * x + 1 = 2 * y + 1 at h
      omega), by
      intro i hi j hj
      simp only [Finset.mem_singleton] at hi
      obtain ⟨k, hk⟩ := hj
      change 2 * k + 1 = j at hk
      omega⟩
  refine ⟨p, ?_, rfl, rfl⟩
  change (({0} : Finset ℕ) = ∅ → odds ⊆ evens) ∧
    (({0} : Finset ℕ) = {0} → odds ⊆ odds)
  simp

end OMA.Mo169066Counterexample

open OMA.S_mo_169066 OMA.Mo169066Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_169066.main) := by
  intro h
  obtain ⟨B, hBi, _, hB⟩ :=
    h denseSet dense downward ∅ Set.univ Set.infinite_univ 0
      (fun _ => Set.univ) (fun _ => 0) (by ext j; simp)
      (by intro k hk; exact ⟨Set.mem_univ _, fun j _ => Nat.zero_le j⟩)
      (fun _ _ => Set.infinite_univ) (by intro k hk; omega)
  have he : Hit denseSet ∅ B := by
    simpa using hB ∅ (Finset.empty_subset _) ⟨evens, Set.subset_univ _, hitEmpty⟩
  have ho : Hit denseSet {0} B := by
    simpa using hB {0} (by simp) ⟨odds, Set.subset_univ _, by simpa using hitZero⟩
  obtain ⟨p, hp, hps, hpb⟩ := he
  obtain ⟨q, hq, hqs, hqb⟩ := ho
  obtain ⟨b, hb⟩ := hBi.nonempty
  have hbe : b ∈ evens := hp.1 hps (hpb.symm ▸ hb)
  have hbo : b ∈ odds := hq.2 hqs (hqb.symm ▸ hb)
  obtain ⟨x, hx⟩ := hbe
  obtain ⟨y, hy⟩ := hbo
  change 2 * x + 2 = b at hx
  change 2 * y + 1 = b at hy
  omega
