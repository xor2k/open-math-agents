import OMAStatements.S_mo_48219
import Mathlib

open OMA.S_mo_48219

namespace ColorTwist

variable {k Γ : Type} [CommRing k]

lemma skew {ε σ τ : Γ → Γ → k}
    (e : ∀ a b, ε a b * ε b a = 1) (i : ∀ a b, σ a b * τ a b = 1)
    (a b : Γ) :
    twistedFactor ε σ τ a b * twistedFactor ε σ τ b a = 1 := by
  unfold twistedFactor
  calc
    _ = (ε a b * ε b a) * (σ a b * τ a b) * (σ b a * τ b a) := by ac_rfl
    _ = 1 := by rw [e, i, i, one_mul, one_mul]

lemma invProd {x y u v w : k} (h : x * y * w = 1)
    (hu : x * u = 1) (hv : y * v = 1) : w = u * v := by
  apply left_inv_eq_right_inv ((mul_comm _ _).trans h)
  calc
    _ = (x * u) * (y * v) := by ac_rfl
    _ = 1 := by rw [hu, hv, one_mul]

end ColorTwist

theorem OMA.solution : type_of% @OMA.S_mo_48219.main := by
  intro k Γ L _ _ _ _ H ε br he hl
  obtain ⟨e₁, e₂, es⟩ := he
  obtain ⟨hg, _, _, sl, sr, grade, skew, jac⟩ := hl
  have ez (a : Γ) : ε 0 a = 1 := by
    have h := es (0 + 0) a
    rw [e₁, zero_add, mul_assoc, es, mul_one] at h
    exact h
  have act (a : Γ) (x v : L) (hx : H 0 x) (hv : H a v) : H a (br x v) := by
    simpa only [zero_add] using grade 0 a x v hx hv
  have deriv (a : Γ) (x y z : L) (hx : H 0 x) (hy : H a y) :
      br x (br y z) = br (br x y) z + br y (br x z) := by
    rw [jac 0 a x y z hx hy, ez, one_smul]
  refine ⟨⟨?_, fun a => es a a, ?_⟩, ?_, ?_, ?_⟩
  · intro a
    exact ⟨ez a, by simpa only [ez, mul_one] using es a 0⟩
  · intro a b
    rw [e₁, e₂, e₂]
    calc
      _ = ε a a * ε b b * (ε a b * ε b a) := by ac_rfl
      _ = _ := by rw [es, mul_one]
  · refine ⟨act 0, ?_, fun x y z hx hy _ => deriv 0 x y z hx hy, act, ?_,
      fun a _ x u v hx hu _ => deriv a x u v hx hu⟩
    · intro x y hx hy
      rw [skew 0 0 x y hx hy, ez, one_smul]
    · intro a x y v hx hy _
      rw [deriv 0 x y v hx hy, add_sub_cancel_right]
  · intro σ τ hs
    obtain ⟨i, coc⟩ := hs
    refine ⟨?_, ColorTwist.skew es i, ?_, ?_, ?_, ?_⟩
    · intro a
      rw [twistedFactor, mul_assoc, i, mul_one]
    · intro a b x y hx hy
      exact hg.2.2 _ _ _ (grade a b x y hx hy)
    · intro a b x y hx hy
      unfold twistedBr twistedFactor
      rw [skew a b x y hx hy, smul_neg, ← mul_smul, ← mul_smul,
        mul_assoc (ε a b * σ a b), mul_comm (τ b a), i, mul_one, mul_comm (σ a b)]
    · intro a b c x y z hx hy _
      have coeff :
          twistedFactor ε σ τ a b * (σ b (a + c) * σ a c) =
            σ a b * σ (a + b) c * ε a b := by
        rw [← coc, add_comm b a, twistedFactor]
        calc
          _ = σ a b * σ (a + b) c * ε a b * (σ b a * τ b a) := by ac_rfl
          _ = _ := by rw [i, mul_one]
      unfold twistedBr
      rw [sr, sl, sr, jac a b x y z hx hy]
      rw [← mul_smul, ← coc a b c, smul_add, ← mul_smul, ← mul_smul,
        ← mul_smul, ← mul_smul, mul_assoc (twistedFactor ε σ τ a b), coeff,
        mul_comm (σ (a + b) c) (σ a b)]
    · intro norm a x v
      rw [twistedBr, norm, one_smul]
  · intro σ τ s₁ s₂ i
    refine ⟨⟨i, ?_⟩, ?_, ?_, ColorTwist.skew es i⟩
    · intro a b c
      rw [s₁, s₂, mul_assoc]
    · intro a b c
      have h := i c (a + b)
      rw [s₂] at h
      unfold twistedFactor
      rw [e₁, s₁, ColorTwist.invProd h (i c a) (i c b)]
      ac_rfl
    · intro a b c
      have h := i (b + c) a
      rw [s₁] at h
      unfold twistedFactor
      rw [e₂, s₂, ColorTwist.invProd h (i b a) (i c a)]
      ac_rfl
