import OMAStatements.S_mo_115880

/-!
# Chevalley-twisted dual versus naive dual of a Lie algebra representation

Source: https://mathoverflow.net/questions/115880
Credit: @Kay0k1

Algebraic mechanism behind the two dualities on category O that the question compares with
duality of D-modules. Let rho be a representation of a Lie algebra L on M and tau a linear
anti-involution-type map of L (tau [x,y] = [tau y, tau x], e.g. the Chevalley transpose).
(1) The twisted dual action (x . f) = f o rho (tau x) on linear functionals is again a
representation. (2) If tau fixes h, a functional of weight mu for h in the twisted dual kills
every vector of weight lam for h unless lam = mu: the twisted dual has the same weights, so it
stays in category O for the same Borel. (3) The naive dual action (x . f) = - f o rho x is a
representation, and (4) there a functional of weight mu kills weight lam vectors unless
lam = - mu: weights are negated, which is the passage to the opposite Borel mentioned in the
question. Scope: only this linear-algebra mechanism; D-modules, localization, twists and the
comparison with Verdier duality are not formalized. Weak fit: the post is a reference request.
-/

open OMA.S_mo_115880

theorem OMA.solution : type_of% @OMA.S_mo_115880.main := by
  intro K L M _ _ _ _ _ ρ τ hρ hτ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y f
    ext m
    rw [hτ, hρ]
    simp [LinearMap.sub_apply, Module.End.mul_apply]
  · intro h lam mu m f hh hm hf hne
    have h1 := congrArg (fun g : M →ₗ[K] K => g m) hf
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hh, hm, map_smul, smul_eq_mul] at h1
    have h2 : (lam - mu) * f m = 0 := by rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (sub_eq_zero.1 h3) hne
    · exact h3
  · intro x y f
    ext m
    rw [hρ]
    simp [LinearMap.sub_apply, Module.End.mul_apply]
  · intro h lam mu m f hm hf hne
    have h1 := congrArg (fun g : M →ₗ[K] K => g m) hf
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.neg_apply, hm, map_smul,
      smul_eq_mul] at h1
    have h2 : (lam + mu) * f m = 0 := by rw [add_mul, ← h1]; ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (eq_neg_of_add_eq_zero_left h3) hne
    · exact h3
