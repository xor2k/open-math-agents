import OMAStatements.S_mo_198442

open OMA.S_mo_198442
open Finset
open scoped BigOperators

namespace Pollard

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def reps (A B : Finset G) (x : G) : ℕ :=
  (A.filter fun a => x - a ∈ B).card

lemma reps_le (A B : Finset G) (x : G) : reps A B x ≤ A.card :=
  card_le_card (filter_subset _ _)

lemma reps_comm (A B : Finset G) (x : G) : reps A B x = reps B A x := by
  unfold reps
  refine card_bij' (fun a _ => x - a) (fun b _ => x - b) ?_ ?_ ?_ ?_
  · intro a ha
    simpa [mem_filter, and_comm] using ha
  · intro b hb
    simpa [mem_filter, and_comm] using hb
  · intros
    simp
  · intros
    simp

lemma reps_fiber (A B : Finset G) (x : G) :
    reps A B x = ((A ×ˢ B).filter fun ab => ab.1 + ab.2 = x).card := by
  unfold reps
  refine card_bij' (fun a _ => (a, x - a)) (fun ab _ => ab.1) ?_ ?_ ?_ ?_
  · intro a ha
    simp [mem_filter] at ha
    simp [ha.1, ha.2, add_comm a (x - a)]
  · intro ab hab
    rcases mem_filter.mp hab with ⟨hab, he⟩
    rcases mem_product.mp hab with ⟨ha, hb⟩
    have hh : x - ab.1 = ab.2 := by rw [← he, add_sub_cancel_left]
    exact mem_filter.mpr ⟨ha, hh.symm ▸ hb⟩
  · intros
    rfl
  · intro ab hab
    have he := (mem_filter.mp hab).2
    exact Prod.ext rfl (by rw [← he, add_sub_cancel_left])

lemma reps_total [Fintype G] (A B : Finset G) :
    (∑ x : G, reps A B x) = A.card * B.card := by
  simp only [reps_fiber]
  simpa using
    (sum_fiberwise_of_maps_to (s := A ×ˢ B) (t := (univ : Finset G))
      (g := fun ab => ab.1 + ab.2) (fun _ _ => mem_univ _) (fun _ => (1 : ℕ)))

lemma reps_union (A B C : Finset G) (h : Disjoint A B) (x : G) :
    reps (A ∪ B) C x = reps A C x + reps B C x := by
  unfold reps
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

lemma reps_transform (A B : Finset G) (x : G) :
    reps A B x = reps (A ∪ B) (A ∩ B) x + reps (A \ B) (B \ A) x := by
  let I := A ∩ B
  let X := A \ B
  let Y := B \ A
  have ha : X ∪ I = A := sdiff_union_inter A B
  have hb : Y ∪ I = B := by simpa [I, Y, inter_comm] using sdiff_union_inter B A
  have hu : (X ∪ Y) ∪ I = A ∪ B := by
    ext z
    by_cases hz : z ∈ A <;> by_cases hw : z ∈ B <;> simp [X, Y, I, hz, hw]
  have hxi : Disjoint X I := by
    rw [disjoint_left]
    intro z hz hi
    exact (mem_sdiff.mp hz).2 (mem_inter.mp hi).2
  have hyi : Disjoint Y I := by
    rw [disjoint_left]
    intro z hz hi
    exact (mem_sdiff.mp hz).2 (mem_inter.mp hi).1
  have hxy : Disjoint X Y := by
    rw [disjoint_left]
    intro z hz hy
    exact (mem_sdiff.mp hz).2 (mem_sdiff.mp hy).1
  have hux : Disjoint (X ∪ Y) I := by
    rw [disjoint_left]
    intro z hz hi
    rcases mem_union.mp hz with hz | hz
    · exact disjoint_left.mp hxi hz hi
    · exact disjoint_left.mp hyi hz hi
  change reps A B x = reps (A ∪ B) I x + reps X Y x
  rw [← hu, ← ha, ← hb, reps_union _ _ _ hxi, reps_union _ _ _ hux,
    reps_union _ _ _ hxy, reps_comm X (Y ∪ I), reps_comm I (Y ∪ I),
    reps_union _ _ _ hyi, reps_union _ _ _ hyi,
    reps_comm Y X, reps_comm I X]
  omega

lemma layers [Fintype G] (A B : Finset G) (t : ℕ) :
    (∑ i ∈ Icc 1 t, (univ.filter fun x => i ≤ reps A B x).card) =
      ∑ x : G, min t (reps A B x) := by
  calc
    _ = ∑ i ∈ Icc 1 t, ∑ x : G, if i ≤ reps A B x then (1 : ℕ) else 0 := by
      exact sum_congr rfl fun i _ => (sum_boole _ _).symm
    _ = ∑ x : G, ∑ i ∈ Icc 1 t, if i ≤ reps A B x then (1 : ℕ) else 0 :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [sum_boole]
      have h : ((Icc 1 t).filter fun i => i ≤ reps A B x) =
          Icc 1 (min t (reps A B x)) := by
        ext i
        simp only [mem_filter, mem_Icc, le_min_iff]
        omega
      simp [h, Nat.card_Icc]

def shift (B : Finset G) (e : G) : Finset G :=
  B.image fun b => b + e

lemma shift_card (B : Finset G) (e : G) : (shift B e).card = B.card :=
  card_image_of_injective _ fun _ _ h => add_right_cancel h

lemma reps_shift (A B : Finset G) (e x : G) :
    reps A (shift B e) (x + e) = reps A B x := by
  unfold reps
  congr 1
  apply filter_congr
  intro a _
  simp only [shift, mem_image]
  constructor
  · rintro ⟨b, hb, he⟩
    have hh : b + e = (x - a) + e := he.trans (by abel)
    rwa [← add_right_cancel hh]
  · intro ha
    exact ⟨x - a, ha, by abel⟩

lemma sum_shift [Fintype G] (A B : Finset G) (e : G) (t : ℕ) :
    (∑ x : G, min t (reps A (shift B e) x)) = ∑ x : G, min t (reps A B x) := by
  calc
    _ = ∑ x : G, min t (reps A (shift B e) (x + e)) :=
      (Equiv.sum_comp (Equiv.addRight e) _).symm
    _ = _ := by simp only [reps_shift]

lemma reps_lower [Fintype G] (A B : Finset G) (x : G) :
    A.card + B.card ≤ Fintype.card G + reps A B x := by
  let C := B.image fun b => x - b
  have hc : C.card = B.card :=
    card_image_of_injective _ fun _ _ h => sub_right_inj.mp h
  have hr : (A ∩ C).card = reps A B x := by
    unfold reps
    congr 1
    ext a
    simp only [mem_inter, mem_filter, C, mem_image]
    constructor
    · rintro ⟨ha, b, hb, rfl⟩
      exact ⟨ha, by simpa using hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨ha, x - a, hb, by simp⟩
  have h := card_union_add_card_inter A C
  have hh := card_le_univ (A ∪ C)
  omega

variable {p : ℕ} [Fact p.Prime]

lemma partial_shift (A B : Finset (ZMod p)) (ha : A.Nonempty)
    (hp : A.card < p) (hb : 1 < B.card) :
    ∃ e : ZMod p, 0 < (A ∩ shift B e).card ∧ (A ∩ shift B e).card < B.card := by
  obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.mp hb
  have hd : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have he : ∃ a ∈ A, a + (c - b) ∉ A := by
    by_contra! h
    obtain ⟨a, ha⟩ := ha
    have hn (n : ℕ) : a + (n : ZMod p) * (c - b) ∈ A := by
      induction n with
      | zero => simpa using ha
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact h _ ih
    have hall (x : ZMod p) : x ∈ A := by
      let y := (x - a) / (c - b)
      have hh := hn y.val
      rw [ZMod.natCast_zmod_val] at hh
      dsimp [y] at hh
      rw [div_mul_cancel₀ _ hd, add_comm a, sub_add_cancel] at hh
      exact hh
    have hu : A = univ := eq_univ_of_forall hall
    simp [hu, ZMod.card] at hp
  obtain ⟨a, ha, hac⟩ := he
  let e := a - b
  have hb' : a ∈ shift B e :=
    mem_image.mpr ⟨b, hb, by dsimp [e]; abel⟩
  have hc' : a + (c - b) ∈ shift B e :=
    mem_image.mpr ⟨c, hc, by dsimp [e]; abel⟩
  refine ⟨e, card_pos.mpr ⟨a, mem_inter.mpr ⟨ha, hb'⟩⟩, ?_⟩
  rw [← shift_card B e]
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, ?_⟩
  intro heq
  exact hac (mem_inter.mp (heq.symm ▸ hc')).1

set_option maxHeartbeats 1000000 in
lemma inequality (A B : Finset (ZMod p)) (t : ℕ)
    (hBA : B.card ≤ A.card) (ht : t ≤ B.card) :
    min (t * (A.card + B.card - t)) (t * p) ≤
      ∑ x : ZMod p, min t (reps A B x) := by
  suffices hh : ∀ n : ℕ, ∀ (A B : Finset (ZMod p)) (t : ℕ),
      B.card = n → B.card ≤ A.card → t ≤ B.card →
      min (t * (A.card + B.card - t)) (t * p) ≤
        ∑ x : ZMod p, min t (reps A B x) from hh B.card A B t rfl hBA ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B t hn hBA ht
    by_cases h0 : t = 0
    · simp [h0]
    by_cases htB : t = B.card
    · subst t
      calc
        _ ≤ B.card * A.card := by
          have h : A.card + B.card - B.card = A.card := by omega
          rw [h]
          exact min_le_left _ _
        _ = ∑ x : ZMod p, min B.card (reps A B x) := by
          rw [Nat.mul_comm, ← reps_total]
          apply sum_congr rfl
          intro x _
          rw [min_eq_right]
          rw [reps_comm]
          exact reps_le _ _ _
    let w := A.card + B.card - t
    change min (t * w) (t * p) ≤ _
    by_cases hs : p ≤ w
    · rw [min_eq_right (Nat.mul_le_mul_left t hs)]
      calc
        t * p = ∑ _ : ZMod p, t := by simp [ZMod.card, Nat.mul_comm]
        _ ≤ _ := by
          apply sum_le_sum
          intro x _
          have hr := reps_lower A B x
          rw [ZMod.card] at hr
          exact le_min (le_refl _) (by dsimp [w] at hs; omega)
    rw [min_eq_left (Nat.mul_le_mul_left t (by omega : w ≤ p))]
    have hA : A.Nonempty := card_pos.mp (by omega)
    have hAp : A.card < p := by dsimp [w] at hs; omega
    obtain ⟨e, hi0, hib⟩ := partial_shift A B hA hAp (by omega)
    rw [← sum_shift A B e t]
    let C := shift B e
    let I := A ∩ C
    let U := A ∪ C
    let X := A \ C
    let Y := C \ A
    let i := I.card
    change 0 < i at hi0
    change i < B.card at hib
    change t * w ≤ ∑ x : ZMod p, min t (reps A C x)
    have hc : C.card = B.card := shift_card B e
    have hu : U.card + i = A.card + C.card := card_union_add_card_inter A C
    have hw : w + t = A.card + C.card := by dsimp [w]; omega
    have hrep (x : ZMod p) : reps A C x = reps U I x + reps X Y x :=
      reps_transform A C x
    by_cases hti : t ≤ i
    · have hIU : I.card ≤ U.card := by
        apply card_le_card
        intro a ha
        exact mem_union_left _ (mem_inter.mp ha).1
      have hh := ih i (by omega) U I t rfl hIU hti
      have harg : U.card + I.card - t = w := by change U.card + i - t = w; omega
      rw [harg, min_eq_left (Nat.mul_le_mul_left t (by omega : w ≤ p))] at hh
      refine hh.trans (sum_le_sum fun x _ => ?_)
      rw [hrep]
      exact min_le_min_left _ (Nat.le_add_right _ _)
    · let v := t - i
      have hx : X.card + i = A.card := by
        have h : A \ I = X := by
          ext a
          by_cases ha : a ∈ A <;> by_cases hc : a ∈ C <;> simp [X, I, ha, hc]
        rw [← h]
        exact card_sdiff_add_card_eq_card inter_subset_left
      have hy : Y.card + i = C.card := by
        have h : C \ I = Y := by
          ext a
          by_cases ha : a ∈ A <;> by_cases hc : a ∈ C <;> simp [Y, I, ha, hc]
        rw [← h]
        exact card_sdiff_add_card_eq_card inter_subset_right
      have hh := ih Y.card (by omega) X Y v rfl (by omega) (by dsimp [v]; omega)
      have harg : X.card + Y.card - v = w - i := by dsimp [v]; omega
      rw [harg, min_eq_left (Nat.mul_le_mul_left v (by omega : w - i ≤ p))] at hh
      have hpt (x : ZMod p) :
          reps U I x + min v (reps X Y x) ≤ min t (reps A C x) := by
        rw [hrep]
        apply le_min
        · have hb : reps U I x ≤ i := by
            rw [reps_comm]
            exact reps_le _ _ _
          have hm := min_le_left v (reps X Y x)
          dsimp [v] at hm
          omega
        · exact Nat.add_le_add_left (min_le_right _ _) _
      have hui : U.card = w - i + t := by omega
      have hit : i + v = t := by dsimp [v]; omega
      have hwi : w - i + i = w := by omega
      calc
        t * w = t * (w - i + i) := by rw [hwi]
        _ = (i + v) * (w - i) + i * t := by rw [hit]; ring
        _ = i * U.card + v * (w - i) := by rw [hui]; ring
        _ ≤ (∑ x : ZMod p, reps U I x) + ∑ x : ZMod p, min v (reps X Y x) := by
          rw [reps_total, Nat.mul_comm U.card]
          exact Nat.add_le_add_left hh _
        _ = ∑ x : ZMod p, (reps U I x + min v (reps X Y x)) := by rw [sum_add_distrib]
        _ ≤ _ := sum_le_sum fun x _ => hpt x

end Pollard

theorem OMA.solution : type_of% @OMA.S_mo_198442.main := by
  intro p hp A B t hBA _ ht
  simpa only [← Pollard.reps_fiber, Pollard.layers] using Pollard.inequality A B t hBA ht
