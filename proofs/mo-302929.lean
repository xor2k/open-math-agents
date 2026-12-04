import OMAStatements.S_mo_302929

open OMA.S_mo_302929

namespace OMA.Mo302929

def SquareLattice := Fin 10

instance : Fintype SquareLattice := inferInstanceAs (Fintype (Fin 10))

instance : Nonempty SquareLattice := ⟨(0 : Fin 10)⟩

instance : DecidableEq SquareLattice := inferInstanceAs (DecidableEq (Fin 10))

def mask (x : SquareLattice) : ℕ :=
  (#[0, 1, 2, 4, 8, 3, 6, 12, 9, 15] : Array ℕ)[(show Fin 10 from x).val]!

def lower (x y : SquareLattice) : Prop := mask x &&& mask y = mask x

instance (x y : SquareLattice) : Decidable (lower x y) :=
  inferInstanceAs (Decidable (_ = _))

def supSquare (x y : SquareLattice) : SquareLattice :=
  ((List.finRange 10).find? fun z => decide (lower x z ∧ lower y z)).getD (9 : Fin 10)

def infSquare (x y : SquareLattice) : SquareLattice :=
  ((List.finRange 10).reverse.find? fun z => decide (lower z x ∧ lower z y)).getD (0 : Fin 10)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
instance : Lattice SquareLattice where
  le := lower
  le_refl := by show ∀ a : SquareLattice, lower a a; decide
  le_trans := by show ∀ a b c : SquareLattice, lower a b → lower b c → lower a c; decide
  le_antisymm := by show ∀ a b : SquareLattice, lower a b → lower b a → a = b; decide
  sup := supSquare
  le_sup_left := by show ∀ a b : SquareLattice, lower a (supSquare a b); decide
  le_sup_right := by show ∀ a b : SquareLattice, lower b (supSquare a b); decide
  sup_le := by
    show ∀ a b c : SquareLattice, lower a c → lower b c → lower (supSquare a b) c
    decide
  inf := infSquare
  inf_le_left := by show ∀ a b : SquareLattice, lower (infSquare a b) a; decide
  inf_le_right := by show ∀ a b : SquareLattice, lower (infSquare a b) b; decide
  le_inf := by
    show ∀ a b c : SquareLattice, lower a b → lower a c → lower a (infSquare b c)
    decide

instance (x y : SquareLattice) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (lower x y))

instance (x : SquareLattice) : Decidable (SupIrred x) := by
  unfold SupIrred IsMin
  infer_instance

instance (x : SquareLattice) : Decidable (InfIrred x) := by
  unfold InfIrred IsMax
  infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma triple_bound :
    ∀ a b c : SquareLattice, a ≠ b → a ≠ c → b ≠ c →
      SupIrred a → SupIrred b → SupIrred c →
      a ≤ b ⊔ c ∨ b ≤ a ⊔ c ∨ c ≤ a ⊔ b := by
  decide

lemma excluded_le {s : Finset SquareLattice} (hs : Shattered s)
    {a b c : SquareLattice} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) : ¬ a ≤ b ⊔ c := by
  obtain ⟨x, hx⟩ := hs.2 (s.erase a) (Finset.erase_subset _ _)
  have hbx : b ≤ x := (hx b hb).2 (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
  have hcx : c ≤ x := (hx c hc).2 (Finset.mem_erase.mpr ⟨hac.symm, hc⟩)
  intro h
  exact Finset.notMem_erase a s ((hx a ha).1 (h.trans (sup_le hbx hcx)))

lemma square_vc : VCAtMost SquareLattice 2 := by
  intro s hs
  by_contra! h
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h₁ := Finset.card_erase_of_mem ha
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have h₂ := Finset.card_erase_of_mem hb'
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase a).erase b).card)
  obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb'
  obtain ⟨hcb, hc''⟩ := Finset.mem_erase.mp hc'
  obtain ⟨hca, hc⟩ := Finset.mem_erase.mp hc''
  rcases triple_bound a b c hba.symm hca.symm hcb.symm
    (hs.1 a ha) (hs.1 b hb) (hs.1 c hc) with h' | h' | h'
  · exact excluded_le hs ha hb hc hba.symm hca.symm h'
  · exact excluded_le hs hb ha hc hba hcb.symm h'
  · exact excluded_le hs hc ha hb hca hcb h'

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma square_admissible : Admissible SquareLattice 2 2 := by
  refine ⟨square_vc, ?_, ?_⟩
  · unfold JoinCount
    rw [Nat.card_eq_fintype_card]
    decide
  · unfold MeetCount
    rw [Nat.card_eq_fintype_card]
    decide

end OMA.Mo302929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302929.main) := by
  intro h
  have hh := (h 2 2 (by decide) (by decide)).2
    OMA.Mo302929.SquareLattice OMA.Mo302929.square_admissible
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hh
  exact (by decide : ¬ (Fintype.card OMA.Mo302929.SquareLattice ≤
    Fintype.card (Grid 2 2))) hh
