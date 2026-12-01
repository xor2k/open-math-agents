import OMAStatements.S_mo_469142

open scoped BigOperators

namespace OMA.S_mo_469142

private theorem accepted_cons {m n : ℕ} {separated : Bool} {last : Option (Fin m)}
    {c : Profile m} {a : Fin m} {tail : List (Fin m)} :
    Accepted separated last c (n + 1) (a :: tail) ↔
      (0 < c a ∧ Allowed separated last a) ∧
        Accepted separated (some a) (Lower c a) n tail := by
  constructor
  · rintro ⟨hlen, hcounts, hallowed, hsep⟩
    have ha : tail.count a + 1 = c a := by simpa using hcounts a
    refine ⟨⟨by omega, hallowed⟩, by simpa using hlen, ?_, hsep⟩
    intro b
    by_cases h : b = a
    · subst b
      simp [Lower, ← ha]
    · simpa [Lower, h, Ne.symm h] using hcounts b
  · rintro ⟨⟨hpos, hallowed⟩, hlen, hcounts, hsep⟩
    refine ⟨by simp [hlen], ?_, hallowed, hsep⟩
    intro b
    by_cases h : b = a
    · subst b
      have ha : tail.count a = c a - 1 := by simpa [Lower] using hcounts a
      rw [List.count_cons_self, ha, Nat.sub_add_cancel hpos]
    · simpa [Lower, h, Ne.symm h] using hcounts b

private def prepend {α : Type} (a : α) : List α ↪ List α :=
  ⟨List.cons a, List.cons_injective⟩

private noncomputable def acceptedWords {m : ℕ} (separated : Bool) :
    ℕ → Option (Fin m) → Profile m → Finset (List (Fin m))
  | 0, _, c => if ∀ a, c a = 0 then {[]} else ∅
  | n + 1, last, c => by
      classical
      exact (Finset.univ.filter (fun a => 0 < c a ∧ Allowed separated last a)).biUnion
        (fun a => (acceptedWords separated n (some a) (Lower c a)).map (prepend a))

private theorem mem_acceptedWords {m : ℕ} (separated : Bool) (n : ℕ)
    (last : Option (Fin m)) (c : Profile m) (w : List (Fin m)) :
    w ∈ acceptedWords separated n last c ↔ Accepted separated last c n w := by
  classical
  induction n generalizing last c w with
  | zero =>
    by_cases hc : ∀ a, c a = 0 <;>
      cases w <;> simp [acceptedWords, Accepted, SeparatedFrom, hc, eq_comm]
  | succ n ih =>
    rw [acceptedWords, Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hw⟩
      obtain ⟨tail, htail, rfl⟩ := Finset.mem_map.mp hw
      exact accepted_cons.mpr ⟨(Finset.mem_filter.mp ha).2, (ih _ _ _).mp htail⟩
    · intro hw
      cases w with
      | nil => simp [Accepted] at hw
      | cons a tail =>
        obtain ⟨ha, htail⟩ := accepted_cons.mp hw
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
          Finset.mem_map.mpr ⟨tail, (ih _ _ _).mpr htail, rfl⟩⟩

-- The cardinality of the union is the sum of the cardinalities of its
-- disjoint first-letter classes (adapted from `SixSquares.enum_card` in proofs/oeis-a344810.lean).
private theorem card_acceptedWords {m : ℕ} (separated : Bool) (n : ℕ)
    (last : Option (Fin m)) (c : Profile m) :
    (acceptedWords separated n last c).card = enumerate separated n last c := by
  classical
  induction n generalizing last c with
  | zero =>
    by_cases hc : ∀ a, c a = 0 <;> simp [acceptedWords, enumerate, hc]
  | succ n ih =>
    rw [acceptedWords, enumerate, Finset.card_biUnion]
    · simp only [Finset.card_map, ih]
    · intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro w hwa hwb
      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hwa
      obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hwb
      have h : a :: u = b :: v := hu.trans hv.symm
      exact hab (List.cons.inj h).1

end OMA.S_mo_469142

open OMA.S_mo_469142 in
theorem OMA.solution : type_of% @OMA.S_mo_469142.main := by
  intro m n separated last c
  exact ⟨acceptedWords separated n last c, mem_acceptedWords separated n last c,
    card_acceptedWords separated n last c⟩
