import OMAStatements.S_mo_236643
import Mathlib

namespace OMA_Helpers

lemma hom_zero (G : Type) [Group G] [Fintype G] (d : G → ℚ)
    (hd : ∀ g h, d (g * h) = d g + d h) (g : G) : d g = 0 := by
  have h1 : ∑ h, d (g * h) = ∑ h, d h := Equiv.sum_comp (Equiv.mulLeft g) d
  simp only [hd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h3 : (Fintype.card G : ℚ) * d g = 0 := by linarith
  exact (mul_eq_zero.mp h3).resolve_left h2

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_236643.main := by
  intro G _ _
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have h2 : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨fun g => (∑ k, (c g k : ℚ)) / Fintype.card G, ?_, ?_⟩
    · intro g h
      have h1 : ∑ k, (c g (h * k) : ℚ) = ∑ k, (c g k : ℚ) :=
        Equiv.sum_comp (Equiv.mulLeft h) (fun k => (c g k : ℚ))
      have h3 : ∑ k, ((c h k : ℚ) - c (g * h) k + c g (h * k) - c g h) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        exact_mod_cast hc g h k
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, h1] at h3
      show (c g h : ℚ) = _ / _ + _ / _ - _ / _
      rw [← add_div, ← sub_div, eq_div_iff h2]
      linarith
    · intro f hf
      funext g
      have key : ∑ k, (c g k : ℚ) = Fintype.card G * f g := by
        have h1 : ∑ k, f (g * k) = ∑ k, f k := Equiv.sum_comp (Equiv.mulLeft g) f
        rw [Finset.sum_congr rfl (fun k _ => hf g k)]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, h1]
        ring
      show f g = _ / _
      rw [key, eq_div_iff h2]
      ring
  · intro c f hf
    refine ⟨?_, ?_, ?_⟩
    · intro g h k
      have : ((c h k - c (g * h) k + c g (h * k) - c g h : ℤ) : ℚ) = 0 := by
        push_cast
        rw [hf, hf, hf, hf, mul_assoc]
        ring
      exact_mod_cast this
    · rintro ⟨b, hb⟩ g
      refine ⟨b g, ?_⟩
      have := OMA_Helpers.hom_zero G (fun g => f g - b g) (by
        intro g h
        have h1 := hf g h
        rw [hb g h] at h1
        push_cast at h1
        show f (g * h) - b (g * h) = f g - b g + (f h - b h)
        linarith) g
      exact sub_eq_zero.mp this
    · intro h
      choose b hb using h
      refine ⟨b, fun g h => ?_⟩
      have h1 := hf g h
      rw [hb, hb, hb] at h1
      exact_mod_cast h1
  · intro f hf
    choose c hc using hf
    exact ⟨c, fun g h => (hc g h).symm⟩
