import OMAStatements.S_mo_481936

namespace OMA.S_mo_481936

open Finset
open scoped BigOperators

section Words

variable {ι : Type} [DecidableEq ι]

private theorem exponent_append (u v : List (ι × Bool)) :
    exponent (u ++ v) = exponent u + exponent v := by
  induction u with
  | nil => simp [exponent]
  | cons a u ih => simp [exponent, ih, add_assoc]

private theorem exponent_replicate (n : ℕ) (a : ι × Bool) :
    exponent (List.replicate n a) = n • letter a := by
  induction n with
  | zero => simp [exponent]
  | succ n ih => rw [List.replicate_succ, exponent, ih, succ_nsmul']

private theorem signed_eq_natAbs (a : ℤ) :
    (if 0 ≤ a then a else -a) = (a.natAbs : ℤ) := by
  split_ifs with h
  · exact (Int.natAbs_of_nonneg h).symm
  · simpa only [Int.natAbs_neg] using
      (Int.natAbs_of_nonneg (a := -a) (by omega)).symm

private theorem exponent_coordinate (i : ι) (a : ℤ) :
    exponent (List.replicate a.natAbs (i, decide (0 ≤ a))) =
      fun j => if j = i then a else 0 := by
  funext j
  rw [exponent_replicate, Pi.smul_apply]
  by_cases hj : j = i
  · subst j
    by_cases h : 0 ≤ a
    · simp [letter, unitCoeff, h, Int.natAbs_of_nonneg h]
    · have hsign := signed_eq_natAbs a
      rw [if_neg h] at hsign
      simp [letter, unitCoeff, h, ← hsign]
  · by_cases h : 0 ≤ a <;> simp [letter, unitCoeff, h, hj]

private theorem word_of_exponent [Fintype ι] (z : ι → ℤ) :
    ∃ w : List (ι × Bool), exponent w = z ∧ w.length = lengthCost z ∧
      ((∀ i, 0 ≤ z i) → ∀ l ∈ w, l.2 = true) := by
  let word (i : ι) := List.replicate (z i).natAbs (i, decide (0 ≤ z i))
  have aux (s : Finset ι) :
      ∃ w : List (ι × Bool),
        exponent w = ∑ i ∈ s, (fun j => if j = i then z i else 0) ∧
        w.length = ∑ i ∈ s, (z i).natAbs ∧
        ((∀ i, 0 ≤ z i) → ∀ l ∈ w, l.2 = true) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp [exponent], by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨w, hw, hlen, hpos⟩ := ih
      refine ⟨word i ++ w, ?_, ?_, ?_⟩
      · simp only [exponent_append, hw, sum_insert hi, word, exponent_coordinate]
      · simp [word, hlen, sum_insert hi]
      · intro hz l hl
        rcases List.mem_append.mp hl with hl | hl
        · rw [List.eq_of_mem_replicate hl]
          exact decide_eq_true (hz i)
        · exact hpos hz l hl
  obtain ⟨w, hw, hlen, hpos⟩ := aux univ
  refine ⟨w, ?_, hlen, hpos⟩
  rw [hw]
  funext j
  simp [Finset.sum_apply]

private theorem lengthCost_letter [Fintype ι] (a : ι × Bool) :
    lengthCost (letter a) = 1 := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [lengthCost, letter, unitCoeff, apply_ite]

private theorem lengthCost_exponent_le [Fintype ι] (w : List (ι × Bool)) :
    lengthCost (exponent w) ≤ w.length := by
  induction w with
  | nil => simp [lengthCost, exponent]
  | cons a w ih =>
    calc
      lengthCost (exponent (a :: w)) ≤
          ∑ i, ((letter a i).natAbs + (exponent w i).natAbs) :=
        sum_le_sum (fun i _ => Int.natAbs_add_le _ _)
      _ = lengthCost (letter a) + lengthCost (exponent w) := sum_add_distrib
      _ ≤ (a :: w).length := by rw [lengthCost_letter, List.length_cons]; omega

private theorem exponent_nonneg (w : List (ι × Bool)) (hw : ∀ l ∈ w, l.2 = true) :
    ∀ i, 0 ≤ exponent w i := by
  induction w with
  | nil => simp [exponent]
  | cons a w ih =>
    intro i
    have ha := hw a (List.mem_cons_self ..)
    have hletter : 0 ≤ letter a i := by
      simp only [letter, ha, if_true, unitCoeff]
      split <;> decide
    exact add_nonneg hletter (ih (fun l hl => hw l (List.mem_cons_of_mem _ hl)) i)

end Words

private theorem lengthCost_iff_signCost {ι : Type} [Fintype ι] (z : ι → ℤ) (L : ℕ) :
    lengthCost z ≤ L ↔ ∀ sigma : ι → Bool, signCost sigma z ≤ (L : ℤ) := by
  rw [← Int.ofNat_le, lengthCost, Nat.cast_sum]
  constructor
  · intro h sigma
    refine (sum_le_sum fun i _ => ?_).trans h
    change (if sigma i then z i else -z i) ≤ ((z i).natAbs : ℤ)
    split
    · exact Int.le_natAbs
    · simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -z i))
  · intro h
    let sigma (i : ι) : Bool := decide (0 ≤ z i)
    have hs : signCost sigma z = ∑ i, ((z i).natAbs : ℤ) := by
      apply sum_congr rfl
      intro i _
      simpa [sigma] using signed_eq_natAbs (z i)
    rw [← hs]
    exact h sigma

section Edges

variable {ι X : Type} [AddAction (ι → ℤ) X]

private theorem sub_vadd_eq_self_iff (base : X) (a b : ι → ℤ) :
    (a - b) +ᵥ base = base ↔ a +ᵥ base = b +ᵥ base := by
  rw [show a - b = -b + a by abel, add_vadd, neg_vadd_eq_iff]

variable [DecidableEq ι]

private theorem edge_mem (rep : X → ι → ℤ) (i : ι) (x : X) :
    rep x + unitCoeff i - rep (unitCoeff i +ᵥ x) ∈ edgeLattice rep :=
  AddSubgroup.subset_closure ⟨i, x, rfl⟩

private theorem signed_edge_mem (rep : X → ι → ℤ) (a : ι × Bool) (x : X) :
    rep x + letter a - rep (letter a +ᵥ x) ∈ edgeLattice rep := by
  rcases a with ⟨i, b⟩
  cases b with
  | false =>
    let y := -unitCoeff i +ᵥ x
    have hy : unitCoeff i +ᵥ y = x := by simp [y, ← add_vadd]
    have h := (edgeLattice rep).neg_mem (edge_mem rep i y)
    rw [hy] at h
    change rep x + -unitCoeff i - rep y ∈ edgeLattice rep
    rwa [show rep x + -unitCoeff i - rep y = -(rep y + unitCoeff i - rep x) by abel]
  | true => simpa [letter] using edge_mem rep i x

private theorem path_mem (rep : X → ι → ℤ) (w : List (ι × Bool)) (x : X) :
    rep x + exponent w - rep (exponent w +ᵥ x) ∈ edgeLattice rep := by
  induction w with
  | nil => simp [exponent]
  | cons a w ih =>
    rw [exponent, add_vadd]
    let y := exponent w +ᵥ x
    change rep x + (letter a + exponent w) - rep (letter a +ᵥ y) ∈ edgeLattice rep
    rw [show rep x + (letter a + exponent w) - rep (letter a +ᵥ y) =
      (rep x + exponent w - rep y) + (rep y + letter a - rep (letter a +ᵥ y)) by abel]
    exact (edgeLattice rep).add_mem ih (signed_edge_mem rep a y)

private theorem action_iff_edgeLattice [Fintype ι] (base : X) (rep : X → ι → ℤ)
    (hbase : rep base = 0) (hrep : ∀ x, rep x +ᵥ base = x) (x : X) (z : ι → ℤ) :
    z +ᵥ base = x ↔ z - rep x ∈ edgeLattice rep := by
  have hstab : edgeLattice rep ≤ AddAction.stabilizer (ι → ℤ) base := by
    rw [edgeLattice, AddSubgroup.closure_le]
    rintro _ ⟨i, y, rfl⟩
    apply (sub_vadd_eq_self_iff base _ _).mpr
    rw [add_comm (rep y) (unitCoeff i), add_vadd, hrep, hrep]
  constructor
  · intro hx
    obtain ⟨w, hw, _, _⟩ := word_of_exponent z
    simpa only [hw, hbase, zero_add, hx] using path_mem rep w base
  · intro hz
    simpa only [hrep] using (sub_vadd_eq_self_iff base z (rep x)).mp (hstab hz)

end Edges

end OMA.S_mo_481936

open OMA.S_mo_481936 in
theorem OMA.solution : type_of% @OMA.S_mo_481936.main := by
  intro ι O _ _ X _ base rep hbase hrep
  have horbit (o : O) (x : X o) (z : ι → ℤ) :=
    action_iff_edgeLattice (base o) (rep o) (hbase o) (hrep o) x z
  refine ⟨horbit, ?_, lengthCost_iff_signCost⟩
  intro target L
  constructor
  · constructor
    · rintro ⟨w, hlen, hw⟩
      exact ⟨exponent w, (lengthCost_exponent_le w).trans hlen,
        fun o => (horbit o (target o) (exponent w)).mp (hw o)⟩
    · rintro ⟨z, hlen, hz⟩
      obtain ⟨w, hw, hcost, _⟩ := word_of_exponent z
      exact ⟨w, hcost.le.trans hlen, fun o => hw ▸ (horbit o (target o) z).mpr (hz o)⟩
  · constructor
    · rintro ⟨w, hlen, hpos, hw⟩
      exact ⟨exponent w, (lengthCost_exponent_le w).trans hlen, exponent_nonneg w hpos,
        fun o => (horbit o (target o) (exponent w)).mp (hw o)⟩
    · rintro ⟨z, hlen, hnonneg, hz⟩
      obtain ⟨w, hw, hcost, hpos⟩ := word_of_exponent z
      exact ⟨w, hcost.le.trans hlen, hpos hnonneg,
        fun o => hw ▸ (horbit o (target o) z).mpr (hz o)⟩
