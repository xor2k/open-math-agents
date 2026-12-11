import OMAStatements.S_mo_122340

namespace OMA.Helper
open OMA.S_mo_122340

theorem key {V : Type*} [Fintype V] [DecidableEq V] (s : Finset (Finset V))
    (h : partitionTest s) {c d : Finset V} (hc : c ∈ s) (hd : d ∈ s) (v : V)
    (hvc : v ∈ c) (hvd : v ∈ d) : c = d := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (h.2 v)
  have h1 : c ∈ s.filter (fun c => v ∈ c) := Finset.mem_filter.mpr ⟨hc, hvc⟩
  have h2 : d ∈ s.filter (fun c => v ∈ c) := Finset.mem_filter.mpr ⟨hd, hvd⟩
  rw [ha, Finset.mem_singleton] at h1 h2
  rw [h1, h2]

def mk {V : Type*} [Fintype V] [DecidableEq V] (s : Finset (Finset V))
    (h : partitionTest s) : Finpartition (Finset.univ : Finset V) where
  parts := s
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro c hc d hd hne
    simp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro v hvc hvd
    exact hne (key s h hc hd v hvc hvd)
  sup_parts := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (h.2 v)
    have : a ∈ s.filter (fun c => v ∈ c) := by rw [ha]; exact Finset.mem_singleton_self a
    rw [Finset.mem_filter] at this
    exact Finset.mem_sup.mpr ⟨a, this.1, this.2⟩
  bot_notMem := h.1

end OMA.Helper

open OMA.S_mo_122340 in
theorem OMA.solution : type_of% @OMA.S_mo_122340.main := by
  intro V _ _ G _
  have first : ∀ s, s ∈ search G ↔
      ∃ P : Finpartition (Finset.univ : Finset V),
        P.parts = s ∧ acceptable G P.parts := by
    intro s
    unfold search
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, hp, ha⟩
      exact ⟨OMA.Helper.mk s hp, rfl, ha⟩
    · rintro ⟨P, rfl, ha⟩
      refine ⟨?_, ⟨P.bot_notMem, ?_⟩, ha⟩
      · rw [Finset.mem_powerset]
        intro c _
        rw [Finset.mem_powerset]
        exact Finset.subset_univ _
      · intro v
        rw [Finset.card_eq_one]
        refine ⟨P.part v, ?_⟩
        ext c
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hc, hv⟩
          exact (P.part_eq_of_mem hc hv).symm
        · rintro rfl
          exact ⟨P.part_mem.mpr (Finset.mem_univ v), P.mem_part_self.mpr (Finset.mem_univ v)⟩
  refine ⟨first, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨P, hP⟩
    exact h P.parts ((first _).mpr ⟨P, rfl, hP⟩)
  · intro h s hs
    obtain ⟨P, -, hP⟩ := (first s).mp hs
    exact h ⟨P, hP⟩
