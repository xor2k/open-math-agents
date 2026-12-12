import OMAStatements.S_mo_356181
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Fintype.Basic

namespace OMA.SkewExample

open OMA.S_mo_356181

private theorem local_iff {R : Type} [Ring R] (J : R → Prop)
    (hJ : IsTwoSidedIdeal J) (h1 : ¬ J 1) :
    IsUniqueMaxIdeal J ↔ ∀ r : R, ¬ J r → ∃ s : R, r * s = 1 ∧ s * r = 1 := by
  constructor
  · intro h r hr
    let L : R → Prop := fun x => ∃ a : R, a * r = x
    let M : R → Prop := fun x => ∃ a : R, r * a = x
    have hL : IsLeftIdeal L := by
      refine ⟨⟨0, zero_mul r⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, add_mul a b r⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨-a, neg_mul a r⟩
      · rintro b _ ⟨a, rfl⟩
        exact ⟨b * a, mul_assoc b a r⟩
    have hM : IsRightIdeal M := by
      refine ⟨⟨0, mul_zero r⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, mul_add r a b⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨-a, mul_neg r a⟩
      · rintro b _ ⟨a, rfl⟩
        exact ⟨a * b, (mul_assoc r a b).symm⟩
    classical
    have hl : L 1 := by
      by_contra hn
      exact hr (h.2.2.1 L hL hn r ⟨1, one_mul r⟩)
    have hm : M 1 := by
      by_contra hn
      exact hr (h.2.2.2 M hM hn r ⟨1, mul_one r⟩)
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hm
    have hab : a = b := calc
      a = a * (r * b) := by rw [hb, mul_one]
      _ = (a * r) * b := (mul_assoc a r b).symm
      _ = b := by rw [ha, one_mul]
    exact ⟨b, hb, hab ▸ ha⟩
  · intro h
    refine ⟨hJ, h1, ?_, ?_⟩
    · intro I hI hI1 r hr
      classical
      by_contra hn
      obtain ⟨s, _, hs⟩ := h r hn
      exact hI1 (hs ▸ hI.2.2.2 s r hr)
    · intro I hI hI1 r hr
      classical
      by_contra hn
      obtain ⟨s, hs, _⟩ := h r hn
      exact hI1 (hs ▸ hI.2.2.2 s r hr)

private def R := Fin 16
private instance : DecidableEq R := inferInstanceAs (DecidableEq (Fin 16))
private instance (p : R → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  @Fintype.decidableForallFintype (Fin 16) p ‹DecidablePred p› (Fin.fintype 16)
private instance (p : R → Prop) [DecidablePred p] : Decidable (∃ x, p x) :=
  @Fintype.decidableExistsFintype (Fin 16) p ‹DecidablePred p› (Fin.fintype 16)

private def pack (a b : Nat) : R := Fin.ofNat 16 (a + 4 * b)
private def base (x : R) : Nat := x.val % 4
private def coeff (x : R) : Nat := x.val / 4
private def fm (a b : Nat) : Nat :=
  if a = 0 ∨ b = 0 then 0 else (a + b - 2) % 3 + 1
private def twist (a : Nat) : Nat := if a < 2 then a else 5 - a

private instance : Add R := ⟨fun x y => pack (base x ^^^ base y) (coeff x ^^^ coeff y)⟩
private instance : Mul R := ⟨fun x y =>
  pack (fm (base x) (base y)) (fm (base x) (coeff y) ^^^ fm (coeff x) (twist (base y)))⟩
private instance : Neg R := ⟨id⟩
private instance : Zero R := ⟨pack 0 0⟩
private instance : One R := ⟨pack 1 0⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private instance : Ring R :=
  Ring.ofMinimalAxioms
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def J (x : R) : Prop := base x = 0
private instance (x : R) : Decidable (J x) := inferInstanceAs (Decidable (base x = 0))

private def leftMap (x : R) : R := pack 0 (base x)
private def rightMap (x : R) : R := pack 0 (twist (base x))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem example_exists :
    ∃ (R : Type) (_ : Ring R) (J : R → Prop),
      IsUniqueMaxIdeal J ∧ IsUniqueMinIdeal J ∧
      (∃ fL : R → R, IsLeftQuotIso J J fL) ∧
      (∃ fR : R → R, IsRightQuotIso J J fR) ∧
      ¬ ∃ fBi : R → R, IsBimoduleQuotIso J J fBi := by
  have hJ : IsTwoSidedIdeal J := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> decide +kernel
  have h1 : ¬ J 1 := by decide +kernel
  have units : ∀ r : R, ¬ J r → ∃ s : R, r * s = 1 ∧ s * r = 1 := by
    decide +kernel
  have generate : ∀ x s : R, x ≠ 0 → J s →
      ∃ a b : R, a * x = s ∧ x * b = s := by
    decide +kernel
  refine ⟨R, inferInstance, J, (local_iff J hJ h1).2 units, ?_, ?_, ?_, ?_⟩
  · refine ⟨hJ, ⟨pack 0 1, by decide +kernel, by decide +kernel⟩, ?_, ?_⟩
    · rintro I hI ⟨x, hx, hx0⟩ s hs
      obtain ⟨a, _, ha, _⟩ := generate x s hx0 hs
      exact ha ▸ hI.2.2.2 a x hx
    · rintro I hI ⟨x, hx, hx0⟩ s hs
      obtain ⟨_, b, _, hb⟩ := generate x s hx0 hs
      exact hb ▸ hI.2.2.2 b x hx
  · refine ⟨leftMap, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨rightMap, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · rintro ⟨f, hfL, hfR⟩
    let w : R := pack 2 0
    have commute : ∀ z : R, J z → w * z = z * w → z = 0 := by
      change ∀ z : R, J z → pack 2 0 * z = z * pack 2 0 → z = 0
      decide +kernel
    have hl : f w = w * f 1 := by simpa only [mul_one] using hfL.2.2.1 w 1
    have hr : f w = f 1 * w := by simpa only [one_mul] using hfR.2.2.1 w 1
    exact h1 ((hfL.2.2.2.1 1).1 (commute (f 1) (hfL.1 1) (hl.symm.trans hr)))

end OMA.SkewExample

open OMA.S_mo_356181 in
theorem OMA.solution : type_of% @OMA.S_mo_356181.main := by
  refine ⟨fun _ _ J hJ h1 => OMA.SkewExample.local_iff J hJ h1, ?_,
    OMA.SkewExample.example_exists⟩
  intro A _ J S f hf
  refine ⟨hf, hf.1, hf.2.1, ?_, hf.2.2.2.1, hf.2.2.2.2⟩
  intro r x
  rw [mul_comm x r, hf.2.2.1 r x, mul_comm r (f x)]
