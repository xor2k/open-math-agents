import OMAStatements.S_mo_300513
import Mathlib.Tactic.Ring

namespace OMA.S_mo_300513.ProofHelpers

private lemma map_zero {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] {f : U → V} (hf : IsLinearMap f) : f 0 = 0 := by
  simpa using hf.2 0 0

private lemma map_sub {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] {f : U → V} (hf : IsLinearMap f) (x y : U) :
    f (x - y) = f x - f y := by
  have hneg : f (-y) = -f y := by simpa using hf.2 (-1) y
  simp only [sub_eq_add_neg, hf.1, hneg]

end OMA.S_mo_300513.ProofHelpers

open OMA.S_mo_300513 in
open OMA.S_mo_300513.ProofHelpers in
theorem OMA.solution : type_of% @OMA.S_mo_300513.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A0 A1 A2 B0 B1 B2 C0 C1 C2
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      dA0 dA1 dB0 dB1 dC0 dC1 i0 i1 i2 r0 r1
      _ _ hdB0 hdB1 _ _ _ _ _ _ hr1
      _ hcB _ _ hcomm1 hcommR hinj2 hsurj0 hexact
    have hiff (b : B1) (hb : dB1 b = 0) :
        IsCoboundary dC0 (r1 b) ↔
          ∃ a : A1, dA1 a = 0 ∧ Cohomologous dB0 b (i1 a) := by
      constructor
      · rintro ⟨c0, hc0⟩
        obtain ⟨b0, hb0⟩ := hsurj0 c0
        have hr : r1 (b - dB0 b0) = 0 := by
          rw [map_sub hr1, hcommR, hb0, hc0, sub_self]
        obtain ⟨a, ha⟩ := hexact.2 _ hr
        refine ⟨a, hinj2 _ ?_, b0, ?_⟩
        · rw [hcomm1, ha, map_sub hdB1, hb, hcB b0, sub_self]
        · rw [ha, sub_sub_cancel]
      · rintro ⟨a, _, b0, hb0⟩
        have hb_eq : b = dB0 b0 + i1 a := by rw [← hb0, sub_add_cancel]
        refine ⟨r0 b0, ?_⟩
        rw [hb_eq, hr1.1, hcommR, hexact.1 a, add_zero]
    refine ⟨hiff, ?_⟩
    intro hi b hb hcob
    obtain ⟨a, ha, b0, hb0⟩ := (hiff b hb).mp hcob
    obtain ⟨b0', hb0'⟩ := hi a ha
    refine ⟨b0 + b0', ?_⟩
    rw [hdB0.1, hb0', ← hb0, sub_add_cancel]
  · intro HA HB HC _ _ _ _ _ _ iStar rho hi _ hexact
    have hiff : HasTrivialKernel rho ↔ ∀ a : HA, iStar a = 0 := by
      constructor
      · intro hker a
        exact hker (iStar a) (hexact.1 a)
      · intro hzero v hv
        obtain ⟨a, ha⟩ := hexact.2 v hv
        rw [← ha, hzero a]
    refine ⟨hiff, ?_, ?_⟩
    · intro hA
      apply hiff.mpr
      intro a
      rw [hA a, map_zero hi]
    · intro dClass hd
      exact ⟨iStar dClass, hd, hexact.1 dClass⟩
  · intro n p q
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hpq, hpn⟩
      subst q
      by_cases hp0 : p = 0
      · subst p
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro u
          simp [cpGysinPush, cpRestrict]
        · intro v hv
          have hv0 : v = 0 := by simpa [cpRestrict] using hv
          exact ⟨0, by simp [cpGysinPush, hv0]⟩
        · simp [HasTrivialKernel, cpRestrict]
      · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro u
          simp [cpRestrict, hp0]
        · intro v _
          exact ⟨v, by simp [cpGysinPush, hp1, hpn]⟩
        · constructor
          · intro hker
            exact (one_ne_zero (hker 1 (by simp [cpRestrict, hp0]))).elim
          · exact fun h => (hp0 h).elim
    · rintro x ⟨hpq, hp1, hpn⟩
      subst q
      have hp0 : p ≠ 0 := Nat.ne_of_gt hp1
      simp [cpGysinPush, cpRestrict, hp1, hpn, hp0]
    · intro hq x
      subst q
      have h : ¬ (p = 0 ∧ 1 ≤ p ∧ p ≤ n) := by omega
      exact if_neg h
  · intro a b hab
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y
      ext <;> simp [quadricGysinPush, add_mul]
    · intro c x
      ext <;> simp [quadricGysinPush, mul_assoc]
    · intro x y
      change b * (x.1 + y.1) - a * (x.2 + y.2) =
        (b * x.1 - a * x.2) + (b * y.1 - a * y.2)
      ring
    · intro c x
      change b * (c * x.1) - a * (c * x.2) = c * (b * x.1 - a * x.2)
      ring
    · intro u
      change b * (u * a) - a * (u * b) = 0
      ring
    · intro v hv
      have hv' : b * v.1 = a * v.2 := sub_eq_zero.mp hv
      rcases hab with ha | hb
      · refine ⟨v.1 / a, Prod.ext (div_mul_cancel₀ _ ha) ?_⟩
        calc
          v.1 / a * b = b * v.1 / a := by ring
          _ = a * v.2 / a := by rw [hv']
          _ = v.2 := mul_div_cancel_left₀ _ ha
      · refine ⟨v.2 / b, Prod.ext ?_ (div_mul_cancel₀ _ hb)⟩
        calc
          v.2 / b * a = a * v.2 / b := by ring
          _ = b * v.1 / b := by rw [hv']
          _ = v.1 := mul_div_cancel_left₀ _ hb
    · intro hker
      have h0 : (a, b) = 0 := hker (a, b) (by
        change b * a - a * b = 0
        ring)
      rcases hab with ha | hb
      · exact ha (congrArg Prod.fst h0)
      · exact hb (congrArg Prod.snd h0)
    · intro ha hb
      have hval : quadricRestrict a b (a, -b) = 2 * a * b := by
        change b * a - a * (-b) = 2 * a * b
        ring
      exact ⟨hval, hval ▸ mul_ne_zero (mul_ne_zero two_ne_zero ha) hb⟩
