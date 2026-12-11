import OMAStatements.S_mo_499836
import Mathlib

namespace OMA.CartierProof

open OMA.S_mo_499836

private def intNorm (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

private theorem unit_norm (z : ℤ × ℤ) (hz : isEisIntUnit z) :
    eisNorm (eisEmbed z) = 1 := by
  obtain ⟨w, hw⟩ := hz
  have hp : intNorm z * intNorm w = 1 := by
    calc
      intNorm z * intNorm w = intNorm (eisIntMul z w) := by
        simp only [intNorm, eisIntMul]
        ring
      _ = 1 := by rw [hw]; norm_num [intNorm]
  have hnonneg : 0 ≤ intNorm z := by
    unfold intNorm
    nlinarith [sq_nonneg (z.1 - z.2), sq_nonneg z.1, sq_nonneg z.2]
  have h : intNorm z = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hp with h | h
    · exact h.1
    · omega
  calc
    eisNorm (eisEmbed z) = (intNorm z : ℚ) := by
      push_cast [eisNorm, eisEmbed, intNorm]
      rfl
    _ = 1 := by rw [h]; norm_num

private theorem cube_roots (x : ℚ × ℚ) :
    eisPow x 3 = (1, 0) ↔ x = (1, 0) ∨ x = (0, 1) ∨ x = (-1, -1) := by
  rcases x with ⟨a, b⟩
  have oddThree : Odd (3 : ℕ) := ⟨1, rfl⟩
  constructor
  · intro h
    have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    simp only [eisPow, eisMul] at hf hs
    have hsplit : 3 * a * b * (a - b) = 0 := by
      linear_combination hs
    rcases mul_eq_zero.mp hsplit with hab | hab
    · rcases mul_eq_zero.mp hab with ha | hb
      · have ha' : a = 0 := (mul_eq_zero.mp ha).resolve_left (by norm_num)
        subst a
        have hpow : b ^ 3 = (1 : ℚ) ^ 3 := by linear_combination hf
        have hb' : b = 1 := oddThree.pow_injective hpow
        subst b
        exact Or.inr (Or.inl rfl)
      · subst b
        have hpow : a ^ 3 = (1 : ℚ) ^ 3 := by linear_combination hf
        have ha' : a = 1 := oddThree.pow_injective hpow
        subst a
        exact Or.inl rfl
    · have heq : a = b := sub_eq_zero.mp hab
      subst b
      have hpow : a ^ 3 = (-1 : ℚ) ^ 3 := by linear_combination -hf
      have ha' : a = -1 := oddThree.pow_injective hpow
      subst a
      exact Or.inr (Or.inr rfl)
  · rintro (h | h | h) <;> rw [h] <;> norm_num [eisPow, eisMul]

private theorem integral_cube_root (x : ℚ × ℚ) (hx : eisPow x 3 = (1, 0)) :
    ∃! z : ℤ × ℤ, isEisIntUnit z ∧ eisEmbed z = x := by
  have hex : ∃ z : ℤ × ℤ, isEisIntUnit z ∧ eisEmbed z = x := by
    rcases (cube_roots x).mp hx with rfl | rfl | rfl
    · exact ⟨(1, 0), ⟨(1, 0), by decide⟩, by norm_num [eisEmbed]⟩
    · exact ⟨(0, 1), ⟨(-1, -1), by decide⟩, by norm_num [eisEmbed]⟩
    · exact ⟨(-1, -1), ⟨(0, 1), by decide⟩, by norm_num [eisEmbed]⟩
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, hz, ?_⟩
  intro w hw
  have h := hw.2.trans hz.2.symm
  apply Prod.ext
  · have hfst : (w.1 : ℚ) = (z.1 : ℚ) := congrArg Prod.fst h
    exact_mod_cast hfst
  · have hsnd : (w.2 : ℚ) = (z.2 : ℚ) := congrArg Prod.snd h
    exact_mod_cast hsnd

end OMA.CartierProof

open OMA.S_mo_499836 OMA.CartierProof

theorem OMA.solution : type_of% @OMA.S_mo_499836.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N n _ hn q hq
    have h : q = 1 ∨ q = -1 := by
      rcases (pow_eq_one_iff_of_ne_zero (by omega : n ≠ 0)).mp hq with h | h
      · exact Or.inl h
      · exact Or.inr h.1
    refine ⟨h, ?_⟩
    rcases h with rfl | rfl <;> simp [isSUnit, inSInt]
  · have hnorm : eisNorm (eisEmbed (3, 0)) = 9 := by norm_num [eisNorm, eisEmbed]
    refine ⟨unit_norm, hnorm, ?_, cube_roots, integral_cube_root⟩
    intro h
    have heq := (unit_norm _ h).symm.trans hnorm
    norm_num at heq
  · classical
    intro G M A R invG actM actA actR zeroM addM oneA mulA oneR mulR ι n
      hInv₁ hInv₂ _ hMul hInj hAct hTors hSurj
    refine ⟨?_, ?_, ?_⟩
    · intro φ₁ φ₂ h
      exact funext fun x => hInj _ _ (h x)
    · intro φ hφ hEq
      constructor
      · intro x y
        change ι (φ (addM x y)) = mulA (ι (φ x)) (ι (φ y))
        rw [hφ, hMul]
      · intro g x
        change actA g (ι (φ (actM (invG g) x))) = ι (φ x)
        rw [← hAct, ← hEq, hInv₁]
    · intro ψ hψ hZero hInv
      have hIter (k : ℕ) (x : M) :
          ψ (iterAdd zeroM addM k x) = iterMul oneA mulA k (ψ x) := by
        induction k with
        | zero => exact hZero
        | succ k ih => rw [iterAdd, iterMul, hψ, ih]
      have hLift (x : M) : ∃ r : R, ι r = ψ x := by
        apply hSurj
        rw [← hIter, hTors, hZero]
      choose φ hφ using hLift
      refine ⟨φ, ?_, ?_, hφ⟩
      · intro x y
        apply hInj
        rw [hMul, hφ, hφ, hφ]
        exact hψ x y
      · intro g x
        apply hInj
        rw [hAct, hφ, hφ]
        have h := hInv g (actM g x)
        rw [hInv₂] at h
        exact h.symm
  · refine ⟨?_, by decide, by decide⟩
    intro p hp hPrime x hDiff hRoot
    have hPow : (p : ℤ) ∣ (x - 1) ^ p := by
      have heq : (x ^ p - 1) - ((x ^ p - 1) - (x - 1) ^ p) = (x - 1) ^ p := by ring
      rw [← heq]
      exact dvd_sub hRoot hDiff
    have hStep (k : ℕ) : (p : ℤ) ∣ (x - 1) ^ (k + 1) → (p : ℤ) ∣ x - 1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        intro h
        exact (hPrime _ _ h).elim ih id
    cases p with
    | zero => omega
    | succ k => exact hStep k hPow
