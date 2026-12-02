import OMAStatements.S_mo_500876

open Matrix OMA.S_mo_500876

theorem OMA.solution : type_of% @OMA.S_mo_500876.main := by
  intro q K _ _ hcard Q Q' _ _ horbit
  obtain ⟨g, hg, c, hc, hQ⟩ := horbit
  change gᵀ * g.map (· ^ q) = 1 at hg
  obtain ⟨p, hpchar, n, hp, hn⟩ := FiniteField.card' K
  let : CharP K p := hpchar
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := Nat.exists_base_eq_prime_pow_of_prime_pow_eq_base_pow
    hp (by decide : (2 : ℕ) ≠ 0) (hn.symm.trans hcard)
  let σ : K →+* K := iterateFrobenius K p m
  have hσ (x : K) : σ x = x ^ q := by
    rw [hm]
    rfl
  let H (v : Fin 3 → K) : K := ∑ i, v i ^ (q + 1)
  have hH (v : Fin 3 → K) : H (g *ᵥ v) = H v := by
    have hdot (w : Fin 3 → K) : H w = w ⬝ᵥ (σ ∘ w) := by
      simp only [H, dotProduct, Function.comp_apply, hσ, pow_succ']
    have hmap : σ ∘ (g *ᵥ v) = g.map σ *ᵥ (σ ∘ v) :=
      funext (RingHom.map_mulVec σ g v)
    have hmap_g : g.map σ = g.map (· ^ q) := by
      ext i j
      exact hσ (g i j)
    rw [hdot, hdot, hmap, hmap_g, ← vecMul_transpose, ← dotProduct_mulVec,
      mulVec_mulVec, hg, one_mulVec]
  have hH_smul (a : K) (v : Fin 3 → K) : H (a • v) = a ^ (q + 1) * H v := by
    simp only [H, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have hgdet : IsUnit g.det := by
    simpa only [det_transpose] using Matrix.isUnit_det_of_right_inverse hg
  let e := g.toLinearEquiv' (g.invertibleOfIsUnitDet hgdet)
  let f : Equiv.Perm (Projectivization K (Fin 3 → K)) := MulAction.toPerm e
  have hmem (P : Projectivization K (Fin 3 → K)) :
      f P ∈ conicPoints Q' ∩ hermitianCurve q K ↔
        P ∈ conicPoints Q ∩ hermitianCurve q K := by
    have hv : e P.rep ≠ 0 := (e.map_ne_zero_iff).mpr P.rep_nonzero
    have hf : f P = Projectivization.mk K (e P.rep) hv := by
      change e • P = _
      conv_lhs => rw [← P.mk_rep]
      exact Projectivization.smul_mk e P.rep_nonzero
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (e P.rep) hv
    have hrep : (f P).rep = (a : K) • (g *ᵥ P.rep) := by
      rw [hf, ← ha, Units.smul_def]
      rfl
    change (Q' (f P).rep = 0 ∧ H (f P).rep = 0) ↔ (Q P.rep = 0 ∧ H P.rep = 0)
    rw [hrep, Q'.map_smul, smul_eq_mul, hQ, hH_smul, hH]
    simp [Units.ne_zero a, hc]
  refine (show Set.BijOn f (conicPoints Q ∩ hermitianCurve q K)
    (conicPoints Q' ∩ hermitianCurve q K) from ⟨fun P hP => (hmem P).2 hP,
      f.injective.injOn, ?_⟩).ncard_eq
  intro P hP
  exact ⟨f.symm P, (hmem (f.symm P)).1 (by simpa using hP), f.apply_symm_apply P⟩
