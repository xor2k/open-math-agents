import OMAStatements.S_mo_175779
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod

open OMA.S_mo_175779

namespace PencilHelpers

variable {K X : Type} [Field K] (s0 s1 : X → K)

private lemma fullFiber (x : X) (hx : s0 x = 0 ∧ s1 x = 0) (p : P1 K) :
    inPencilGraph s0 s1 x p := by
  refine Quotient.inductionOn p ?_
  intro u
  change u.1.1 * s0 x + u.1.2 * s1 x = 0
  simp [hx]

private lemma offBase (x : X) (hx : ¬ (s0 x = 0 ∧ s1 x = 0)) :
    s0 x ≠ 0 ∨ s1 x ≠ 0 := by
  by_cases h : s0 x = 0
  · exact Or.inr fun h' => hx ⟨h, h'⟩
  · exact Or.inl h

private lemma singleFiber (x : X) (hx : s0 x ≠ 0 ∨ s1 x ≠ 0) :
    ∃! p : P1 K, inPencilGraph s0 s1 x p := by
  have hn : (-s1 x, s0 x) ≠ (0, 0) := by
    intro h
    exact hx.elim (fun h0 => h0 (congrArg Prod.snd h))
      (fun h1 => h1 (neg_eq_zero.mp (congrArg Prod.fst h)))
  refine ⟨Quotient.mk (p1Setoid K) ⟨(-s1 x, s0 x), hn⟩, ?_, ?_⟩
  · change (-s1 x) * s0 x + s0 x * s1 x = 0
    rw [neg_mul, mul_comm (s0 x), neg_add_cancel]
  · intro q
    refine Quotient.inductionOn q ?_
    intro u hu
    change u.1.1 * s0 x + u.1.2 * s1 x = 0 at hu
    apply Eq.symm
    apply Quotient.sound
    change p1Rel K ⟨(-s1 x, s0 x), hn⟩ u
    by_cases h0 : s0 x = 0
    · have h1 := hx.resolve_left (not_not.mpr h0)
      rw [h0, mul_zero, zero_add] at hu
      have h2 := (mul_eq_zero.mp hu).resolve_right h1
      have h3 : u.1.1 ≠ 0 := fun h => u.2 (Prod.ext h h2)
      refine ⟨u.1.1 / (-s1 x), div_ne_zero h3 (neg_ne_zero.mpr h1),
        div_mul_cancel₀ _ (neg_ne_zero.mpr h1), ?_⟩
      change u.1.1 / (-s1 x) * s0 x = u.1.2
      rw [h0, mul_zero, h2]
    · have h2 : u.1.2 ≠ 0 := by
        intro h
        rw [h, zero_mul, add_zero] at hu
        exact u.2 (Prod.ext ((mul_eq_zero.mp hu).resolve_right h0) h)
      refine ⟨u.1.2 / s0 x, div_ne_zero h2 h0, ?_, div_mul_cancel₀ _ h0⟩
      change u.1.2 / s0 x * (-s1 x) = u.1.1
      rw [div_mul_eq_mul_div, mul_neg, ← eq_neg_of_add_eq_zero_left hu,
        mul_div_cancel_right₀ _ h0]

private def chart (K : Type) [Field K] [DecidableEq K] : P1 K ≃ Option K where
  toFun p := Quotient.liftOn p
    (fun u => if u.1.2 = 0 then none else some (u.1.1 / u.1.2))
    (by
      rintro u v ⟨c, hc, h1, h2⟩
      rw [← h1, ← h2, mul_div_mul_left _ _ hc]
      simp [mul_eq_zero, hc])
  invFun
    | none => Quotient.mk (p1Setoid K) ⟨(1, 0), by simp⟩
    | some a => Quotient.mk (p1Setoid K) ⟨(a, 1), by simp⟩
  left_inv p := by
    refine Quotient.inductionOn p ?_
    intro u
    by_cases h : u.1.2 = 0
    · simp only [Quotient.liftOn_mk, h, ↓reduceIte]
      apply Quotient.sound
      have hn : u.1.1 ≠ 0 := fun h' => u.2 (Prod.ext h' h)
      exact ⟨u.1.1, hn, mul_one _, (mul_zero _).trans h.symm⟩
    · simp only [Quotient.liftOn_mk, h, ↓reduceIte]
      apply Quotient.sound
      exact ⟨u.1.2, h, mul_div_cancel₀ u.1.1 h, mul_one _⟩
  right_inv
    | none => by simp
    | some a => by simp

end PencilHelpers

open PencilHelpers in
theorem OMA.solution : type_of% @OMA.S_mo_175779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K X _ s0 s1
    exact ⟨singleFiber s0 s1, fullFiber s0 s1⟩
  · intro K X _ s0 s1
    refine ⟨fullFiber s0 s1, ?_⟩
    intro x p q hpq hp hq
    by_contra hx
    exact hpq ((singleFiber s0 s1 x (offBase s0 s1 x hx)).unique hp hq)
  · intro K V _ _ hV a b d0 d1
    constructor
    · intro hab t0 t1 _ hall
      obtain ⟨v⟩ := hV
      have hz : t0 * d0 v + t1 * d1 v = 0 := by simpa using hall v 0 0
      rcases hab with ha | hb
      · apply ha
        simpa [hz] using hall v 1 0
      · apply hb
        simpa [hz] using hall v 0 1
    · rintro ⟨ha, hb⟩
      constructor
      · intro h c d hcd
        by_contra hn
        apply h c d (fun e => hn ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
        intro v u0 u1
        simp [ha, hb, hcd v]
      · intro h c d hn hall
        obtain ⟨hc, hd⟩ := h c d (fun v => by simpa using hall v 0 0)
        exact hn (Prod.ext hc hd)
  · intro K X _ _ _ _ _ s0 s1
    classical
    letI : Fintype (P1 K) := Fintype.ofEquiv (Option K) (chart K).symm
    have hc : Fintype.card (P1 K) = Fintype.card K + 1 :=
      (Fintype.card_congr (chart K)).trans Fintype.card_option
    refine ⟨inferInstance, inferInstance, inferInstance, hc, ?_⟩
    have hf (x : X) : Fintype.card {p : P1 K // inPencilGraph s0 s1 x p} =
        1 + (if s0 x = 0 ∧ s1 x = 0 then Fintype.card K else 0) := by
      by_cases hx : s0 x = 0 ∧ s1 x = 0
      · rw [if_pos hx, Fintype.card_subtype]
        simp [fullFiber s0 s1 x hx, hc, Nat.add_comm]
      · rw [if_neg hx, Nat.add_zero]
        obtain ⟨p, hp, hu⟩ := singleFiber s0 s1 x (offBase s0 s1 x hx)
        exact Fintype.card_eq_one_iff.mpr ⟨⟨p, hp⟩, fun q => Subtype.ext (hu q.1 q.2)⟩
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (inPencilGraph s0 s1)),
      Fintype.card_sigma]
    simp_rw [hf]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp [BaseLocus, Fintype.card_subtype, Nat.mul_comm]
