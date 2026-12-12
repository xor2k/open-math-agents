import OMAStatements.S_mo_121491
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_121491.Aux

variable {Q : Type} (o : OrdDivGrp Q)

private abbrev group : AddCommGroup Q where
  zero := o.zero
  add := o.add
  neg := o.neg
  add_assoc := o.add_assoc
  add_comm := o.add_comm
  zero_add := o.zero_add
  add_zero a := by
    change o.add a o.zero = a
    rw [o.add_comm, o.zero_add]
  neg_add_cancel a := by
    change o.add (o.neg a) a = o.zero
    rw [o.add_comm, o.add_neg]
  nsmul := @nsmulRec Q ⟨o.zero⟩ ⟨o.add⟩
  nsmul_zero := by intros <;> rfl
  nsmul_succ := by intros <;> rfl
  zsmul := by
    letI : Zero Q := ⟨o.zero⟩
    letI : Add Q := ⟨o.add⟩
    letI : Neg Q := ⟨o.neg⟩
    exact zsmulRec
  zsmul_zero' := by intros <;> rfl
  zsmul_succ' := by intros <;> rfl
  zsmul_neg' := by intros <;> rfl

private abbrev order : LinearOrder Q where
  le := o.le
  le_refl := o.le_refl
  le_trans := o.le_trans
  le_antisymm := o.le_antisymm
  le_total := o.le_total
  toDecidableLE := o.decLe
  toDecidableEq := o.decEq

private theorem ordered :
    letI := group o
    letI := order o
    IsOrderedAddMonoid Q := by
  let := group o
  let := order o
  constructor
  · intro a b h c
    change o.le (o.add a c) (o.add b c)
    rw [o.add_comm a c, o.add_comm b c]
    exact o.add_le_add_left a b c h
  · exact fun a b h c => o.add_le_add_left a b c h

private theorem sub_as_sub (c a : Q) :
    letI := group o
    sub o c a = c - a := rfl

private theorem reflect (c a : Q) : sub o c (sub o c a) = a := by
  let := group o
  simp only [sub_as_sub, sub_sub_cancel]

private theorem fixed_iff (c a : Q) : sub o c a = a ↔ o.add a a = c := by
  let := group o
  change c - a = a ↔ a + a = c
  rw [sub_eq_iff_eq_add, eq_comm]

private def bag {α : Type} {n : Nat} (u : Fin n → α) : Multiset α :=
  List.ofFn u

private theorem bag_last {α : Type} {n : Nat} (u : Fin (n + 1) → α) :
    bag u = u (Fin.last n) ::ₘ bag (fun i => u i.castSucc) := by
  rw [bag, List.ofFn_succ', List.concat_eq_append]
  exact Multiset.coe_eq_coe.mpr (List.perm_append_comm)

private theorem bag_map {α β : Type} {n : Nat} (f : α → β) (u : Fin n → α) :
    (bag u).map f = bag (fun i => f (u i)) := by
  simp [bag, List.map_ofFn, Function.comp_def]

private theorem bag_count {n : Nat} (u : Fin n → Q) (q : Q) :
    letI := o.decEq
    (bag u).count q = finCount o u q := by
  let := o.decEq
  induction n with
  | zero => simp [bag, finCount]
  | succ n ih =>
    rw [bag_last, Multiset.count_cons, finCount, ih]
    by_cases h : q = u (Fin.last n)
    · simp [h]
    · simp [h, Ne.symm h]

private theorem bag_eq {n : Nat} {u v : Fin n → Q} :
    SameMultiset o u v ↔ bag u = bag v := by
  let := o.decEq
  rw [Multiset.ext]
  simp only [bag_count, SameMultiset]

private theorem paired_append {n : Nat} (u : Fin n → Q) (c : Q) :
    pairedSlopes o u c = Fin.append u (fun i => sub o c (u i)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp [pairedSlopes, i.isLt]
  · rw [Fin.append_right]
    simp [pairedSlopes]

private theorem bag_pair {n : Nat} (u : Fin n → Q) (c : Q) :
    bag (pairedSlopes o u c) = bag u + (bag u).map (sub o c) := by
  rw [bag_map]
  simp [bag, paired_append, List.ofFn_fin_append, Multiset.coe_add]

private theorem bag_sum {α : Type} [AddCommMonoid α] {n : Nat} (u : Fin n → α) :
    (bag u).sum = ∑ i, u i := by
  induction n with
  | zero => simp [bag]
  | succ n ih => rw [bag_last, Multiset.sum_cons, Fin.sum_univ_castSucc, ih, add_comm]

private theorem similitude {n : Nat} (hn : 1 ≤ n) {u v : Fin n → Q} {c d : Q}
    (h : bag (pairedSlopes o u c) = bag (pairedSlopes o v d)) : c = d := by
  let := group o
  let := order o
  let := ordered o
  have sum_pair (w : Fin n → Q) (a : Q) :
      (bag (pairedSlopes o w a)).sum = n • a := by
    rw [bag_pair, bag_map, Multiset.sum_add, bag_sum, bag_sum, ← Finset.sum_add_distrib]
    simp only [sub_as_sub, add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hs := congrArg Multiset.sum h
  rw [sum_pair, sum_pair] at hs
  exact nsmul_right_injective (by omega : n ≠ 0) hs

private def side (c a : Q) : Bool :=
  letI := order o
  decide (a < sub o c a)

private theorem side_reflect (c a : Q) (h : a ≠ sub o c a) :
    side o c (sub o c a) = !(side o c a) := by
  let := order o
  unfold side
  rw [reflect]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [hlt, not_lt_of_ge hlt.le]
  · simp [hgt, not_lt_of_ge hgt.le]

private def normal (c a : Q) : Q :=
  if side o c a then a else sub o c a

private theorem normal_reflect (c a : Q) : normal o c (sub o c a) = normal o c a := by
  by_cases h : a = sub o c a
  · rw [← h]
  · unfold normal
    rw [side_reflect o c a h, reflect]
    cases side o c a <;> rfl

private theorem normal_fiber {c a b : Q} (h : normal o c b = normal o c a) :
    b = a ∨ b = sub o c a := by
  unfold normal at h
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (by rw [← h, reflect])
  · exact Or.inl (by rw [← reflect o c b, h, reflect])

private theorem split_map {α β : Type} (f : α → β) {s : Multiset α}
    {a : β} {t : Multiset β} (h : s.map f = a ::ₘ t) :
    ∃ b s', s = b ::ₘ s' ∧ f b = a ∧ s'.map f = t := by
  have hm : a ∈ s.map f := by rw [h]; simp
  obtain ⟨b, hb, hf⟩ := Multiset.mem_map.mp hm
  obtain ⟨s', hs⟩ := Multiset.exists_cons_of_mem hb
  refine ⟨b, s', hs, hf, ?_⟩
  rw [hs, Multiset.map_cons, hf] at h
  exact (Multiset.cons_inj_right a).mp h

private theorem lift_signs (c : Q) {n : Nat} (u : Fin n → Q) (s : Multiset Q)
    (h : s.map (normal o c) = (bag u).map (normal o c)) :
    ∃ signs, bag (signFlip o signs c u) = s := by
  induction n generalizing s with
  | zero =>
    have hs : s = 0 := by simpa [bag] using h
    exact ⟨fun _ => false, by simp [bag, hs]⟩
  | succ n ih =>
    rw [bag_last u, Multiset.map_cons] at h
    obtain ⟨b, t, rfl, hb, ht⟩ := split_map _ h
    obtain ⟨signs, hs⟩ := ih (fun i => u i.castSucc) t ht
    obtain ⟨bit, hbit⟩ : ∃ bit : Bool,
        (if bit then sub o c (u (Fin.last n)) else u (Fin.last n)) = b := by
      rcases normal_fiber o hb with h | h
      · exact ⟨false, h.symm⟩
      · exact ⟨true, h.symm⟩
    refine ⟨Fin.snoc signs bit, ?_⟩
    rw [bag_last]
    change bag (fun i : Fin n => if signs i then sub o c (u i.castSucc) else u i.castSucc) =
      t at hs
    simpa only [signFlip, Fin.snoc_last, Fin.snoc_castSucc, hbit] using
      congrArg (fun t => b ::ₘ t) hs

private theorem normalized_pair (c : Q) {n : Nat} (u : Fin n → Q) :
    (bag (pairedSlopes o u c)).map (normal o c) =
      (bag u).map (normal o c) + (bag u).map (normal o c) := by
  rw [bag_pair, Multiset.map_add, Multiset.map_map]
  simp only [Function.comp_def, normal_reflect]

private theorem pair_flip (c : Q) {n : Nat} (u : Fin n → Q) (s : Fin n → Bool) :
    bag (pairedSlopes o (signFlip o s c u) c) = bag (pairedSlopes o u c) := by
  simp only [bag_pair]
  induction n with
  | zero => rfl
  | succ n ih =>
    let v : Fin n → Q := fun i => u i.castSucc
    let t : Fin n → Bool := fun i => s i.castSucc
    have hh := ih v t
    rw [bag_last u, bag_last (signFlip o s c u)]
    simp only [← Multiset.singleton_add]
    change ({signFlip o s c u (Fin.last n)} + bag (signFlip o t c v)) +
      ({sub o c (signFlip o s c u (Fin.last n))} + (bag (signFlip o t c v)).map (sub o c)) =
      ({u (Fin.last n)} + bag v) +
      ({sub o c (u (Fin.last n))} + (bag v).map (sub o c))
    conv_lhs => rw [add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    rw [hh]
    cases hb : s (Fin.last n) <;> simp [signFlip, hb, reflect, add_comm]

private theorem symplectic (g : Nat) (hg : 1 ≤ g)
    (u v : Fin g → Q) (c d : Q) :
    SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d) ↔ GSpOrbitEquiv o u c v d := by
  rw [bag_eq]
  constructor
  · intro h
    have hc := similitude o hg h
    subst d
    have hm := congrArg (Multiset.map (normal o c)) h
    rw [normalized_pair, normalized_pair] at hm
    have hnorm := (nsmul_right_injective (by decide : (2 : Nat) ≠ 0))
      (show 2 • (bag u).map (normal o c) = 2 • (bag v).map (normal o c) by
        simpa only [two_nsmul] using hm)
    obtain ⟨s, hs⟩ := lift_signs o c u (bag v) hnorm.symm
    exact ⟨rfl, s, (bag_eq o).mpr hs⟩
  · rintro ⟨rfl, s, hs⟩
    rw [← pair_flip o c u s, bag_pair, bag_pair, (bag_eq o).mp hs]

private theorem inert (n : Nat) (hn : 1 ≤ n) (u v : Fin n → Q) (c d : Q)
    (hu : IsInertGaloisInvariant o u c) (hv : IsInertGaloisInvariant o v d) :
    SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d) ↔ GUOrbitEquiv o u c v d := by
  have hu' := (bag_eq o).mp hu
  have hv' := (bag_eq o).mp hv
  rw [← bag_map (sub o c) u] at hu'
  rw [← bag_map (sub o d) v] at hv'
  rw [bag_eq]
  constructor
  · intro h
    have hc := similitude o hn h
    subst d
    rw [bag_pair, bag_pair, ← hu', ← hv'] at h
    exact ⟨rfl, (bag_eq o).mpr (nsmul_right_injective (by decide : (2 : Nat) ≠ 0)
      (show 2 • bag u = 2 • bag v by simpa only [two_nsmul] using h))⟩
  · rintro ⟨rfl, h⟩
    rw [bag_pair, bag_pair, (bag_eq o).mp h]

private def bitValue (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private theorem bit_injective : Function.Injective bitValue := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact False.elim (by revert h; decide)

private theorem bit_xor (a b : Bool) : bitValue (xor a b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> decide

private theorem parity_sum {n : Nat} (s : Fin n → Bool) :
    bitValue (parityBool s) = ∑ i, bitValue (s i) := by
  induction n with
  | zero => simp [parityBool, bitValue]
  | succ n ih => rw [parityBool, bit_xor, Fin.sum_univ_castSucc, ih]

private theorem parity_xor {n : Nat} (s t : Fin n → Bool) :
    parityBool (fun i => xor (s i) (t i)) = xor (parityBool s) (parityBool t) := by
  apply bit_injective
  simp only [bit_xor, parity_sum, Finset.sum_add_distrib]

private theorem parity_single {n : Nat} (j : Fin n) :
    parityBool (fun i => decide (i = j)) = true := by
  apply bit_injective
  rw [parity_sum]
  simp [bitValue, Finset.sum_ite_eq']

private theorem parity_bag {n : Nat} {u v : Fin n → Q} (f : Q → Bool) (h : bag u = bag v) :
    parityBool (fun i => f (u i)) = parityBool (fun i => f (v i)) := by
  apply bit_injective
  have hh := congrArg (fun m : Multiset Q => (m.map (bitValue ∘ f)).sum) h
  simpa only [bag_map, bag_sum, Function.comp_apply, parity_sum] using hh

private theorem midpoint (g : Nat) (hg : 1 ≤ g)
    (u v : Fin g → Q) (c d : Q)
    (hm : ∃ i, o.add (u i) (u i) = c)
    (h : SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d)) :
    GSOOrbitEquiv o u c v d := by
  obtain ⟨hc, s, hs⟩ := (symplectic o g hg u v c d).mp h
  refine ⟨hc, ?_⟩
  cases hp : parityBool s
  · exact ⟨s, hp, hs⟩
  · obtain ⟨j, hj⟩ := hm
    let t : Fin g → Bool := fun i => xor (s i) (decide (i = j))
    refine ⟨t, ?_, ?_⟩
    · rw [show t = (fun i => xor (s i) (decide (i = j))) from rfl,
        parity_xor, hp, parity_single]
      rfl
    · have he : signFlip o t c u = signFlip o s c u := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [signFlip, (fixed_iff o c (u j)).mpr hj]
        · simp [signFlip, t, hi]
      simpa only [he] using hs

private theorem side_flip (c : Q) {n : Nat} (u : Fin n → Q)
    (h : ∀ i, u i ≠ sub o c (u i)) (s : Fin n → Bool) :
    (fun i => side o c (signFlip o s c u i)) = fun i => xor (side o c (u i)) (s i) := by
  funext i
  cases hb : s i <;> simp [signFlip, hb, side_reflect o c (u i) (h i)]

private theorem no_midpoint (g : Nat) (hg : 1 ≤ g) (u : Fin g → Q) (c : Q)
    (hm : ∀ i, o.add (u i) (u i) ≠ c) :
    ∃ v : Fin g → Q,
      SameMultiset o (pairedSlopes o u c) (pairedSlopes o v c) ∧
        ¬ GSOOrbitEquiv o u c v c := by
  let j : Fin g := ⟨0, by omega⟩
  let t : Fin g → Bool := fun i => decide (i = j)
  refine ⟨signFlip o t c u, (bag_eq o).mpr (pair_flip o c u t).symm, ?_⟩
  rintro ⟨_, s, hs, h⟩
  have hne (i : Fin g) : u i ≠ sub o c (u i) :=
    fun e => hm i ((fixed_iff o c (u i)).mp e.symm)
  have he := parity_bag (side o c) ((bag_eq o).mp h)
  have ht : parityBool t = true := parity_single j
  rw [side_flip o c u hne s, side_flip o c u hne t, parity_xor, parity_xor, hs, ht] at he
  cases parityBool (fun i => side o c (u i)) <;> simp at he

private theorem orthogonal_int (g : Nat) (hg : 1 ≤ g) :
    ∃ u v : Fin g → Int,
      SameMultiset intOrdGrp (pairedSlopes intOrdGrp u 1) (pairedSlopes intOrdGrp v 1) ∧
        ¬ GSOOrbitEquiv intOrdGrp u 1 v 1 := by
  refine ⟨fun _ => 0, no_midpoint intOrdGrp g hg (fun _ => 0) 1 ?_⟩
  intro _
  decide

private theorem split_two :
    SameMultiset intOrdGrp (pairedSlopes intOrdGrp unitarySplit2A 1)
      (pairedSlopes intOrdGrp unitarySplit2B 1) ∧
    ¬ GUOrbitEquiv intOrdGrp unitarySplit2A 1 unitarySplit2B 1 := by
  constructor
  · apply (bag_eq intOrdGrp).mpr
    decide
  · rintro ⟨_, h⟩
    have hc := h 1
    exact (by decide : finCount intOrdGrp unitarySplit2A 1 ≠
      finCount intOrdGrp unitarySplit2B 1) hc

private theorem split_three :
    finSum intOrdGrp unitarySplit3A = finSum intOrdGrp unitarySplit3B ∧
    SameMultiset intOrdGrp (pairedSlopes intOrdGrp unitarySplit3A 6)
      (pairedSlopes intOrdGrp unitarySplit3B 6) ∧
    ¬ GUOrbitEquiv intOrdGrp unitarySplit3A 6 unitarySplit3B 6 := by
  refine ⟨by decide, (bag_eq intOrdGrp).mpr (by decide), ?_⟩
  rintro ⟨_, h⟩
  have hc := h 5
  exact (by decide : finCount intOrdGrp unitarySplit3A 5 ≠
    finCount intOrdGrp unitarySplit3B 5) hc

end OMA.S_mo_121491.Aux

open OMA.S_mo_121491.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_121491.main := by
  exact ⟨@symplectic, ⟨@inert, split_two, split_three⟩,
    ⟨@midpoint, @no_midpoint, orthogonal_int⟩⟩
