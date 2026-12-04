import OMAStatements.S_mo_282095
import Mathlib

open OMA.S_mo_282095

lemma mex_eq_zero (values : Finset ℕ) : mex values = 0 ↔ 0 ∉ values := by
  simp only [mex, Nat.find_eq_zero]

lemma mex_ne_zero (values : Finset ℕ) : mex values ≠ 0 ↔ 0 ∈ values :=
  ⟨fun h => Decidable.byContradiction fun h0 => h ((mex_eq_zero values).mpr h0),
   fun h0 h => (mex_eq_zero values).mp h h0⟩

lemma afterMove_card_lt {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (remaining : Finset V) (v : remaining) :
    (afterMove G remaining v.val).card < remaining.card := by
  unfold afterMove
  exact lt_of_le_of_lt (Finset.card_filter_le ..) (Finset.card_erase_lt_of_mem v.property)

lemma winning_iff_nimber_ne_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (remaining : Finset V) :
    Winning G remaining ↔ nimber G remaining ≠ 0 := by
  suffices h : ∀ (n : ℕ) (s : Finset V), s.card < n → (Winning G s ↔ nimber G s ≠ 0) from
    h (remaining.card + 1) remaining (by omega)
  intro n
  induction n with
  | zero =>
    intro s hs
    omega
  | succ n ih =>
    intro s hs
    rw [Winning, nimber, mex_ne_zero, Finset.mem_image]
    constructor
    · rintro ⟨v, hv⟩
      have hcard : (afterMove G s v.val).card < n := by
        have hlt := afterMove_card_lt G s v
        omega
      have ihv := ih (afterMove G s v.val) hcard
      refine ⟨v, Finset.mem_attach s v, ?_⟩
      exact Decidable.byContradiction fun hne => hv (ihv.mpr hne)
    · rintro ⟨v, _, hv⟩
      have hcard : (afterMove G s v.val).card < n := by
        have hlt := afterMove_card_lt G s v
        omega
      have ihv := ih (afterMove G s v.val) hcard
      refine ⟨v, ?_⟩
      intro hw
      exact ihv.mp hw hv

lemma available_insert {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (chosen : Finset V) (v : V) :
    available G (insert v chosen) = afterMove G (available G chosen) v := by
  ext w
  simp only [available, afterMove, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hw, hadj⟩
    refine ⟨⟨fun h => hw (Or.inl h), fun hc => hw (Or.inr hc), ?_⟩, ?_⟩
    · intro u hu
      exact hadj u (Or.inr hu)
    · exact hadj v (Or.inl rfl)
  · rintro ⟨⟨hne, hwc, hadj⟩, hv⟩
    refine ⟨?_, ?_⟩
    · rintro (rfl | hc)
      · exact hne rfl
      · exact hwc hc
    · rintro u (rfl | hc)
      · exact hv
      · exact hadj u hc

theorem OMA.solution : type_of% @OMA.S_mo_282095.main := by
  intro V _ _ G _
  refine ⟨?_, ?_⟩
  · intro chosen v _
    exact available_insert G chosen v
  · intro chosen
    exact winning_iff_nimber_ne_zero G (available G chosen)
