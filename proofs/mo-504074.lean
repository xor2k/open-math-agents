import OMAStatements.S_mo_504074
import Mathlib

namespace MO504074

open OMA.S_mo_504074 Polynomial

private abbrev modulus : ℕ := 3 ^ 18

private noncomputable def relation (_ : Fin 1) : MvPolynomial (Fin 1) ℤ :=
  (MvPolynomial.X 0 ^ 2 + 9) ^ 2

private abbrev K := PolyQuot modulus 1 1 relation

private noncomputable def x : K := Ideal.Quotient.mk _ (MvPolynomial.X 0)

private lemma mapped_relation (i : Fin 1) :
    MvPolynomial.map (Int.castRingHom (ZMod modulus)) (relation i) =
      (MvPolynomial.X 0 ^ 2 + 9) ^ 2 := by
  simp [relation]

private lemma square_zero : (x ^ 2 + 9) ^ 2 = 0 := by
  have h : (Ideal.Quotient.mk _ :
      MvPolynomial (Fin 1) (ZMod modulus) →+* K)
      (MvPolynomial.map (Int.castRingHom (ZMod modulus)) (relation 0)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self 0))
  simpa only [mapped_relation, map_pow, map_add, map_ofNat, x] using h

private lemma three_pow_eq_zero : (3 : ZMod modulus) ^ 18 = 0 := by
  exact_mod_cast ZMod.natCast_self modulus

private lemma char_relation : (3 : K) ^ 18 = 0 := by
  simpa only [map_pow, map_ofNat, map_zero] using
    congrArg (Ideal.Quotient.mk _ |>.comp MvPolynomial.C) three_pow_eq_zero

private lemma x_pow_eq_zero : x ^ 18 = 0 := by
  let t : K := x ^ 2 + 9
  have ht : t ^ 2 = 0 := square_zero
  have hx : x ^ 2 = t - 9 := by simp [t]
  have hc : (t - 9) ^ 3 = 243 * t - 729 := by
    linear_combination (t - 27) * ht
  calc
    x ^ 18 = ((x ^ 2) ^ 3) ^ 3 := by rw [← pow_mul, ← pow_mul]
    _ = (243 * t - 729) ^ 3 := by rw [hx, hc]
    _ = (3 : K) ^ 18 * (t - 1) := by
      linear_combination ((243 : K) ^ 3 * t - 3 * 243 ^ 2 * 729) * ht
    _ = 0 := by rw [char_relation, zero_mul]

private noncomputable def p : (ZMod modulus)[X] := (X ^ 2 + C 9) ^ 2

private noncomputable def evaluate : MvPolynomial (Fin 1) (ZMod modulus) →+* AdjoinRoot p :=
  MvPolynomial.eval₂Hom (AdjoinRoot.of p) (fun _ => AdjoinRoot.root p)

private lemma evaluate_X : evaluate (MvPolynomial.X 0) = AdjoinRoot.root p :=
  MvPolynomial.eval₂Hom_X' _ _ _

private noncomputable def toAdjoinRoot : K →+* AdjoinRoot p :=
  Ideal.Quotient.lift _ evaluate (by
    intro g hg
    apply RingHom.mem_ker.mp
    refine (Ideal.span_le.mpr ?_) hg
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    change evaluate (MvPolynomial.map (Int.castRingHom (ZMod modulus)) (relation i)) = 0
    rw [mapped_relation, map_pow, map_add, map_pow, evaluate_X, map_ofNat]
    have h := AdjoinRoot.eval₂_root p
    rwa [p, eval₂_pow, eval₂_add, eval₂_X_pow, eval₂_C, map_ofNat] at h)

private lemma toAdjoinRoot_x : toAdjoinRoot x = AdjoinRoot.root p := by
  exact evaluate_X

/-- The product reduces to a cubic with leading coefficient `3 ^ 17`. -/
private lemma product_ne_zero : (3 : K) ^ 9 * x ^ 9 * (x ^ 2 + 9) ≠ 0 := by
  have hprod :
      (3 : K) ^ 9 * x ^ 9 * (x ^ 2 + 9) = (3 : K) ^ 17 * x * (x ^ 2 + 9) := by
    linear_combination ((3 : K) ^ 9 * x * (x ^ 6 - 9 * x ^ 4 + 81 * x ^ 2 - 729)) *
      square_zero
  rw [hprod]
  let c : ZMod modulus := 3 ^ 17
  let q : (ZMod modulus)[X] := C c * (X * (X ^ 2 + C 9))
  have hcoeff : q.coeff 3 = c := by
    have hq : q = C c * X ^ 3 + C (c * 9) * X := by
      dsimp [q]
      rw [map_mul]
      ring
    rw [hq]
    simp [coeff_C_mul, coeff_X_pow]
  have hc : c ≠ 0 := by decide
  have hq0 : q ≠ 0 := by
    intro h
    apply hc
    simpa [h] using hcoeff.symm
  have hp : p.Monic := (monic_X_pow_add_C 9 (by decide : 2 ≠ 0)).pow 2
  have : Fact (1 < modulus) := ⟨by decide⟩
  have hpdeg : p.natDegree = 4 := by
    unfold p
    rw [(monic_X_pow_add_C 9 (by decide : 2 ≠ 0)).natDegree_pow, natDegree_X_pow_add_C]
  have hqdeg : q.natDegree ≤ 3 := by
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_mul_le.trans (by simp)
  have hq_image := AdjoinRoot.mk_ne_zero_of_degree_lt hp hq0
    ((natDegree_lt_natDegree_iff hq0).mp (by omega))
  intro h
  apply hq_image
  have himage := congrArg toAdjoinRoot h
  simpa [q, c, map_mul, map_pow, map_add, map_ofNat, map_zero,
    AdjoinRoot.mk_X, toAdjoinRoot_x, ← mul_assoc] using himage

private theorem witness : type_of% @OMA.S_mo_504074.main := by
  classical
  let a : K := 3 ^ 9
  let b : K := x ^ 9
  let c : K := x ^ 2 + 9
  have ha : a ^ 2 = 0 := by simpa [a, ← pow_mul] using char_relation
  have hb : b ^ 2 = 0 := by simpa [b, ← pow_mul] using x_pow_eq_zero
  have hc : c ^ 2 = 0 := square_zero
  have habc : a * b * c ≠ 0 := product_ne_zero
  have hab : a ≠ b := by
    intro h
    apply habc
    rw [← h, ← pow_two, ha, zero_mul]
  have hac : a ≠ c := by
    intro h
    apply habc
    rw [← h, mul_right_comm, ← pow_two, ha, zero_mul]
  have hbc : b ≠ c := by
    intro h
    apply habc
    rw [← h, mul_assoc, ← pow_two, hb, mul_zero]
  have ha_notMem : a ∉ ({b, c} : Finset _) := by simp [hab, hac]
  refine ⟨modulus, 1, 2, 1, relation, {a, b, c}, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_⟩
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · rw [Finset.prod_insert ha_notMem, Finset.prod_pair hbc]
    simpa only [id, mul_assoc] using habc
  · rw [Finset.card_insert_of_notMem ha_notMem, Finset.card_pair hbc]
    decide

end MO504074

theorem OMA.solution : type_of% @OMA.S_mo_504074.main := MO504074.witness
