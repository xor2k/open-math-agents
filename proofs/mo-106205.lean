import OMAStatements.S_mo_106205

namespace OMA.Mo106205Aux

open Filter OMA.S_mo_106205

private def family : Set (Set ℕ) :=
  {A | ∃ s : ℕ → Set ℕ, s 0 = A ∧ ∀ n, phi (s n) (s (n + 1))}

private theorem prepend {A B : Set ℕ} (h : phi A B) (hB : B ∈ family) :
    A ∈ family := by
  rcases hB with ⟨s, hs, hstep⟩
  refine ⟨fun n => Nat.casesOn n A s, rfl, ?_⟩
  intro n
  cases n with
  | zero =>
      change phi A (s 0)
      rw [hs]
      exact h
  | succ n => exact hstep n

private theorem singleton_mem (k : ℕ) : ({k} : Set ℕ) ∈ family := by
  apply prepend (B := ∅)
  · intro j
    refine ⟨(Nat.unpair k).1 + 1, fun i hi => ?_⟩
    constructor
    · intro hik
      have heq : Nat.pair i j = k := Set.mem_singleton_iff.mp hik
      have hfirst : i = (Nat.unpair k).1 := by
        simpa only [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).1) heq
      omega
    · exact False.elim
  · exact ⟨fun _ => ∅, rfl, fun _ _ => ⟨0, fun _ _ => Iff.rfl⟩⟩

private theorem action_eq {U : Ultrafilter ℕ}
    (hU : ∀ k : ℕ, ({k} : Set ℕ) ∉ U) {A B : Set ℕ} (h : phi A B) :
    action U A = B := by
  have htop : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop, le_cofinite_iff_compl_singleton_mem]
    intro k
    exact Ultrafilter.compl_mem_iff_notMem.mpr (hU k)
  ext j
  change ({i | Nat.pair i j ∈ A} : Set ℕ) ∈ U ↔ j ∈ B
  obtain ⟨N, hN⟩ := h j
  by_cases hj : j ∈ B
  · exact iff_of_true (htop (mem_atTop_sets.mpr ⟨N, fun i hi => (hN i hi).mpr hj⟩)) hj
  · apply iff_of_false _ hj
    apply Ultrafilter.compl_mem_iff_notMem.mp
    exact htop (mem_atTop_sets.mpr ⟨N, fun i hi hA => hj ((hN i hi).mp hA)⟩)

end OMA.Mo106205Aux

open Filter OMA.S_mo_106205 OMA.Mo106205Aux in
theorem OMA.solution : type_of% @OMA.S_mo_106205.main := by
  refine ⟨family, singleton_mem, ?_⟩
  intro U hU
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨A, ⟨s, hs, hstep⟩, rfl⟩
      have heq : action U A = s 1 :=
        action_eq hU (hs ▸ hstep 0)
      exact ⟨fun n => s (n + 1), heq.symm, fun n => hstep (n + 1)⟩
    · intro B hB
      let A : Set ℕ := {n | (Nat.unpair n).2 ∈ B}
      have h : phi A B := by
        intro j
        refine ⟨0, fun i _ => ?_⟩
        change (Nat.unpair (Nat.pair i j)).2 ∈ B ↔ j ∈ B
        rw [Nat.unpair_pair]
      exact ⟨A, prepend h hB, action_eq hU h⟩
  · intro A hA B _
    refine ⟨?_, action_eq hU⟩
    intro heq
    rcases hA with ⟨s, hs, hstep⟩
    have h : phi A (s 1) := hs ▸ hstep 0
    rw [← heq, action_eq hU h]
    exact h
