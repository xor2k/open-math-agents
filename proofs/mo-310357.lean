import OMAStatements.S_mo_310357

/-!
# Averaging: cohomology of invariants equals invariants of cohomology

Source: https://mathoverflow.net/questions/310357
Credit: @Kay0k1

Algebraic mechanism behind the equivariant de Rham theorem for orbifolds. Locally an
orbifold is a quotient by a finite group, and the comparison between forms on the quotient
and invariant forms upstairs rests on averaging over the group, which needs the group order
to be invertible in the coefficients. Main states, for a finite group G acting linearly on
a cochain complex (V, d) over a field in which |G| is nonzero, with d equivariant: (1) an
invariant coboundary is the coboundary of an invariant element, and (2) every cocycle whose
class is G-invariant is cohomologous to an invariant cocycle. Together these say that the
cohomology of the invariant subcomplex maps isomorphically onto the invariants of the
cohomology. Scope and caveat: pure homological algebra of the averaging argument; orbifolds,
the Cartan complex and the Borel construction are not formalized, so the theorem asked about
is not proved, only the step that makes finite isotropy harmless over the reals.
-/

open OMA.S_mo_310357

theorem OMA.solution : type_of% @OMA.S_mo_310357.main := by
  intro k G V _ _ _ _ _ _ _ d hc hdd hd
  have hinv : ∀ (u : V) (h : G), h • (((Fintype.card G : k))⁻¹ • ∑ g : G, g • u)
      = ((Fintype.card G : k))⁻¹ • ∑ g : G, g • u := by
    intro u h
    rw [smul_comm, Finset.smul_sum]
    congr 1
    simp only [smul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)
  have hcard : ∀ v : V, ((Fintype.card G : k))⁻¹ • ∑ _g : G, v = v := by
    intro v
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  constructor
  · rintro v hv ⟨u, hu⟩
    refine ⟨((Fintype.card G : k))⁻¹ • ∑ g : G, g • u, hinv u, ?_⟩
    rw [map_smul, map_sum]
    simp only [hd, hu, hv]
    exact hcard v
  · intro v hv0 hcls
    choose u hu using hcls
    refine ⟨((Fintype.card G : k))⁻¹ • ∑ g : G, g • v, hinv v, ?_,
      ((Fintype.card G : k))⁻¹ • ∑ g : G, -(u g), ?_⟩
    · rw [map_smul, map_sum]
      simp [hd, hv0]
    · have e : v - ((Fintype.card G : k))⁻¹ • ∑ g : G, g • v
          = ((Fintype.card G : k))⁻¹ • ∑ g : G, (v - g • v) := by
        rw [Finset.sum_sub_distrib, smul_sub, hcard]
      rw [e, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [map_neg, ← hu g]
      abel
