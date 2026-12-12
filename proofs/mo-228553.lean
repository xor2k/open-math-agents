import OMAStatements.S_mo_228553
import Mathlib

open OMA.S_mo_228553

namespace PrymAux

private def hom {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (h : ∀ x y, f (x + y) = f x + f y) : A →+ B where
  toFun := f
  map_add' := h
  map_zero' := by
    apply add_left_cancel (a := f 0)
    rw [← h, add_zero, add_zero]

end PrymAux

open PrymAux

theorem OMA.solution : type_of% @OMA.S_mo_228553.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J J' _ _ s p l data
    obtain ⟨⟨hs, inv⟩, hp, hl, comp, ps, sl⟩ := data
    have pr : ∀ z, InPrym s z → p z = 0 ∧ s z = -z := by
      rintro _ ⟨x, rfl⟩
      have a : p (x - s x) = p x - p (s x) := map_sub (hom p hp) _ _
      have b : s (x - s x) = s x - s (s x) := map_sub (hom s hs) _ _
      rw [a, b, ps, inv, sub_self, neg_sub]
      exact ⟨rfl, rfl⟩
    refine ⟨pr, ?_, ?_, ?_⟩
    · intro y hy
      have zero : l 0 = 0 := map_zero (hom l hl)
      have e := comp y
      rw [hy, zero] at e
      have h : s y = -y := by
        apply add_left_cancel (a := y)
        rw [← e, add_neg_cancel]
      exact ⟨h, y, by rw [h, sub_neg_eq_add]⟩
    · rintro _ ⟨w, rfl⟩ hz
      have h := (pr _ hz).2
      rw [sl] at h
      exact (congrArg (fun t => l w + t) h).trans (add_neg_cancel _)
    · intro x
      rw [comp]
      abel
  · intro R _ g h T hh data
    obtain ⟨ha, hm, ht⟩ := data
    let F : (Fin g → R) →+ (Fin g → R) := hom T ha
    have sub (u v : Fin g → R) :
        T (fun i => u i - v i) = fun i => T u i - T v i := map_sub F u v
    have dbl (x : R) : h * (x + x) = x := by
      calc
        _ = 2 * h * x := by ring
        _ = x := by rw [hh, one_mul]
    have fixed (u : Fin g → R) (hu : T u = fun i => -u i) :
        projMinus h T u = u := by
      funext i
      unfold projMinus
      rw [hu, sub_neg_eq_add, dbl]
    constructor
    · intro u
      have plus : T (projPlus h T u) = projPlus h T u := by
        unfold projPlus
        rw [hm, ha, ht]
        funext i
        rw [add_comm]
      have minus : T (projMinus h T u) = fun i => -projMinus h T u i := by
        unfold projMinus
        rw [hm, sub, ht]
        funext i
        ring
      refine ⟨?_, plus, minus, ?_, fixed _ minus, ?_, ?_⟩
      · intro i
        unfold projPlus projMinus
        rw [← mul_add, show u i + T u i + (u i - T u i) = u i + u i by ring, dbl]
      · funext i
        change h * (projPlus h T u i + T (projPlus h T u) i) = _
        rw [plus, dbl]
      · funext i
        simp [projPlus, minus]
      · funext i
        simp [projMinus, plus]
    · intro v span w hw
      obtain ⟨c, hc⟩ := span w
      have lc (b : Fin g → Fin g → R) :
          linComb c b = ∑ j, fun i => c j * b j i := by
        funext i
        simp [linComb, Finset.sum_apply]
      have eq : T (linComb c v) = linComb c (fun j => T (v j)) := by
        rw [lc, lc]
        change F _ = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => hm (c j) (v j)
      refine ⟨c, ?_⟩
      calc
        _ = projMinus h T (linComb c v) := by
          funext i
          unfold projMinus
          rw [eq]
          simp only [linComb, ← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = w := by rw [hc, fixed w hw]
  · intro C J _ a s d hs
    have eq (p : Fin d → C) :
        abelPrymSum a s p = (∑ i, a (p i)) - s (∑ i, a (p i)) := by
      unfold abelPrymSum
      rw [Finset.sum_sub_distrib]
      exact congrArg (fun t => (∑ i, a (p i)) - t)
        (map_sum (hom s hs.1) (fun i => a (p i)) Finset.univ).symm
    refine ⟨?_, fun p => ⟨_, eq p⟩, ?_⟩
    · intro π ρ hl hr p
      let e : Equiv.Perm (Fin d) := ⟨π, ρ, hl, hr⟩
      exact Equiv.sum_comp e (fun i => a (p i) - s (a (p i)))
    · rintro sur _ ⟨x, rfl⟩
      obtain ⟨p, hp⟩ := sur x
      exact ⟨p, by rw [eq, hp]⟩
  · intro C P Q _ d N q G sur ker kill mult
    choose r hr using sur
    let chi := fun y => N • r y
    have lift (x : P) : chi (q x) = N • x := by
      have e := kill _ ((ker _ x).mp (hr (q x)))
      rw [smul_sub, sub_eq_zero] at e
      exact e
    have onto (z : P) : ∃ y, chi y = z := by
      obtain ⟨x, hx⟩ := mult z
      exact ⟨q x, (lift x).trans hx⟩
    refine ⟨chi, lift, ?_, ?_, onto, ?_⟩
    · intro f hf
      funext y
      exact (congrArg f (hr y).symm).trans (hf (r y))
    · intro x y
      rw [lift, lift, lift, smul_add]
    · intro psi sym cover
      constructor
      · intro π ρ hl hr p
        exact congrArg chi (sym π ρ hl hr p)
      · intro z
        obtain ⟨y, hy⟩ := onto z
        obtain ⟨p, rfl⟩ := cover y
        exact ⟨p, hy⟩
