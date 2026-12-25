import OMAStatements.S_mo_479133
import Mathlib

open OMA.S_mo_479133

theorem OMA.solution : type_of% @OMA.S_mo_479133.main := by
  have hinj : ∀ (C D : Type) (f : C → D), Function.Surjective f →
      Function.Injective (fun p : AutMap f => p.1.1) := by
    intro C D f hsurj ⟨⟨φ1, ψ1⟩, h1⟩ ⟨⟨φ2, ψ2⟩, h2⟩ heq
    dsimp only at heq
    subst heq
    have hψ : ψ1 = ψ2 := by
      apply Equiv.ext; intro y
      obtain ⟨x, rfl⟩ := hsurj y
      exact (h1 x).symm.trans (h2 x)
    subst hψ
    rfl
  refine ⟨hinj, ?_, ?_⟩
  · intro C D f H hsurj hfin
    refine Set.Finite.of_finite_image (f := fun p : AutMap f => p.1.1) ?_ (hinj C D f hsurj).injOn
    exact hfin.subset (by rintro _ ⟨p, hp, rfl⟩; exact hp)
  · intro g h d R hd hrh
    refine ⟨?_, ?_, ?_⟩
    · intro hh; nlinarith
    · intro hh; nlinarith
    · intro hR
      rw [hR, Nat.cast_zero, add_zero] at hrh
      refine ⟨?_, ?_, ?_⟩
      · intro hh; subst hh; simp only [Nat.cast_zero, mul_zero, zero_sub] at hrh; exact ⟨by nlinarith, by nlinarith⟩
      · intro hh; subst hh; omega
      · intro hh
        have hpos : 1 ≤ h := by omega
        have hz : (g : ℤ) = (d : ℤ) * ((h : ℤ) - 1) + 1 := by linarith
        exact_mod_cast (by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
          exact hz : (g : ℤ) = ((d * (h - 1) + 1 : ℕ) : ℤ))
