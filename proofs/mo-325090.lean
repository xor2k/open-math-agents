import OMAStatements.S_mo_325090

namespace OMA.ModularSymbolProof

open OMA.S_mo_325090

private def vec (x : CuspRep) : ZMod 2 × ZMod 2 :=
  (x.val.1, x.val.2)

private def symF (x y : CuspRep) : ZMod 2 × ZMod 2 :=
  vec x + vec y

private lemma vec_ne (x : CuspRep) : vec x ≠ 0 := by
  intro h
  obtain ⟨u, v, huv⟩ := x.property
  have h1 : (x.val.1 : ZMod 2) = 0 := congrArg Prod.fst h
  have h2 : (x.val.2 : ZMod 2) = 0 := congrArg Prod.snd h
  have hc := congrArg (Int.cast (R := ZMod 2)) huv
  simp [h1, h2] at hc

private lemma vec_eq {x y : CuspRep} (h : sameCusp x y) : vec x = vec y := by
  have cross : ∀ u v : ZMod 2 × ZMod 2, u ≠ 0 → v ≠ 0 →
      u.1 * v.2 = u.2 * v.1 → u = v := by decide
  apply cross _ _ (vec_ne x) (vec_ne y)
  unfold sameCusp at h
  simpa [vec] using congrArg (Int.cast (R := ZMod 2)) h

private lemma twice : ∀ u : ZMod 2 × ZMod 2, u + u = 0 := by decide

private lemma transform_add {R : Type} [CommRing R] (a b c d : R) (u v : R × R) :
    transform a b c d (u + v) = transform a b c d u + transform a b c d v := by
  apply Prod.ext <;> simp [transform] <;> ring

private lemma isSymbol_symF : IsSymbol symF where
  respectsCusp := by
    intro x x' y y' hx hy
    rw [symF, symF, vec_eq hx, vec_eq hy]
  triangle := by
    intro x y z
    calc
      symF x y + symF y z = vec x + (vec y + vec y) + vec z := by
        simp [symF, add_assoc]
      _ = symF x z := by rw [twice, add_zero, symF]
  equivariant := by
    intro a b c d h x y
    have act (z : CuspRep) : vec (transformCusp a b c d h z) =
        transform (a : ZMod 2) b c d (vec z) := by
      simp [vec, transformCusp, transform]
    rw [symF, act, act, symF, transform_add]

private def infC : CuspRep := ⟨(1, 0), isCoprime_one_left⟩
private def zeroC : CuspRep := ⟨(0, 1), isCoprime_one_right⟩

private def term (a b c d : ℤ) (h : a * d - b * c ≠ 0) (x : CuspRep) :=
  transform (d : ZMod 2) (-(b : ZMod 2)) (-(c : ZMod 2)) a
    (vec (imageCusp a b c d h x))

private lemma split_term (a b c d : ℤ) (h : a * d - b * c ≠ 0) (x y : CuspRep) :
    heckeTerm a b c d h symF x y = term a b c d h x + term a b c d h y := by
  exact transform_add _ _ _ _ _ _

private def contribution (p a b c d : ZMod 2) (u : ZMod 2 × ZMod 2) :=
  if transform a b c d u = 0 then u else p • u

private lemma eval_term (p : ℕ) (hp : p.Prime) (a b c d : ℤ)
    (hd : a * d - b * c = (p : ℤ)) (h : a * d - b * c ≠ 0) (x : CuspRep) :
    term a b c d h x = contribution p a b c d (vec x) := by
  let v := transform a b c d x.val
  let g := Int.gcd v.1 v.2
  let y := imageCusp a b c d h x
  let w := transform d (-b) (-c) a y.val
  have h1 : (g : ℤ) * y.val.1 = v.1 :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_left v.1 v.2)
  have h2 : (g : ℤ) * y.val.2 = v.2 :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_right v.1 v.2)
  have hw1 : (g : ℤ) * w.1 = (p : ℤ) * x.val.1 := by
    change (g : ℤ) * (d * y.val.1 + -b * y.val.2) = _
    simp only [v, transform] at h1 h2
    linear_combination d * h1 - b * h2 + x.val.1 * hd
  have hw2 : (g : ℤ) * w.2 = (p : ℤ) * x.val.2 := by
    change (g : ℤ) * (-c * y.val.1 + a * y.val.2) = _
    simp only [v, transform] at h1 h2
    linear_combination a * h2 - c * h1 + x.val.2 * hd
  have hgp : g ∣ p := by
    obtain ⟨r, s, hrs⟩ := x.property
    apply Int.ofNat_dvd.mp
    refine ⟨r * w.1 + s * w.2, ?_⟩
    linear_combination -r * hw1 - s * hw2 - (p : ℤ) * hrs
  have hact : transform (a : ZMod 2) b c d (vec x) = (g : ZMod 2) • vec y := by
    apply Prod.ext
    · simpa [v, transform, vec] using congrArg (Int.cast (R := ZMod 2)) h1.symm
    · simpa [v, transform, vec] using congrArg (Int.cast (R := ZMod 2)) h2.symm
  have ht : term a b c d h x = ((w.1 : ZMod 2), (w.2 : ZMod 2)) := by
    simp [term, w, y, vec, transform]
  rw [ht, contribution, hact]
  rcases hp.eq_one_or_self_of_dvd g hgp with hg | hg
  · rw [hg, Nat.cast_one, one_smul, if_neg (vec_ne y)]
    rw [hg, Nat.cast_one, one_mul] at hw1 hw2
    simp [hw1, hw2, vec]
  · rw [hg] at hw1 hw2 ⊢
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have e1 := mul_left_cancel₀ hp0 hw1
    have e2 := mul_left_cancel₀ hp0 hw2
    rw [e1, e2]
    change vec x = _
    by_cases htwo : p = 2
    · rw [htwo, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_smul, if_pos rfl]
    · rw [ZMod.natCast_eq_one_iff_odd.mpr (hp.odd_of_ne_two htwo), one_smul,
        if_neg (vec_ne y), one_smul]

private lemma at_two : ∀ u : ZMod 2 × ZMod 2,
    contribution 2 2 0 0 1 u +
      (contribution 2 1 0 0 2 u + contribution 2 1 1 0 2 u) = u := by
  decide

private lemma prime_vec (p : ℕ) (hp : p.Prime) (x : CuspRep) :
    term p 0 0 1 (by simpa using hp.ne_zero) x +
      ∑ j : Fin p, term 1 (j.val : ℤ) 0 p (by simpa using hp.ne_zero) x =
      (if p = 2 then (1 : ZMod 2) else 0) • vec x := by
  rw [eval_term p hp _ _ _ _ (by ring)]
  have hj (j : Fin p) :
      term 1 (j.val : ℤ) 0 p (by simpa using hp.ne_zero) x =
        contribution p 1 j.val 0 p (vec x) := by
    simpa only [Int.cast_one, Int.cast_zero, Int.cast_natCast] using
      eval_term p hp 1 j.val 0 p (by ring) (by simpa using hp.ne_zero) x
  simp only [hj, Int.cast_natCast, Int.cast_zero, Int.cast_one]
  by_cases h : p = 2
  · subst p
    rw [Fin.sum_univ_two, if_pos rfl, one_smul]
    simpa using at_two (vec x)
  · have hodd := ZMod.natCast_eq_one_iff_odd.mpr (hp.odd_of_ne_two h)
    rw [if_neg h, zero_smul]
    simp only [contribution, hodd, one_smul, ite_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod 2), hodd, one_smul, twice]

private lemma eigen (p : ℕ) (hp : p.Prime) (x y : CuspRep) :
    heckePrime p hp symF x y = (if p = 2 then (1 : ZMod 2) else 0) • symF x y := by
  simp only [heckePrime, split_term, Finset.sum_add_distrib]
  rw [add_add_add_comm, prime_vec p hp x, prime_vec p hp y, symF, smul_add]

private lemma no_lift (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    (K : Type) [Field K] (base : ZMod 2 →+* K) (red : R →+* K)
    (F : CuspRep → CuspRep → R × R) (hF : IsSymbol F) :
    ¬ ∀ x y, (red (F x y).1, red (F x y).2) = (base (symF x y).1, base (symF x y).2) := by
  intro hlift
  have hneg (x : CuspRep) : sameCusp (transformCusp (-1) 0 0 (-1) (by norm_num) x) x := by
    simp [sameCusp, transformCusp, transform, mul_comm]
  have heq := (hF.respectsCusp _ _ _ _ (hneg infC) (hneg zeroC)).symm.trans
    (hF.equivariant (-1) 0 0 (-1) (by norm_num) infC zeroC)
  have hf : (F infC zeroC).1 = -(F infC zeroC).1 := by
    simpa [transform] using congrArg Prod.fst heq
  have hmul : (2 : R) * (F infC zeroC).1 = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hf
  have hz : (F infC zeroC).1 = 0 := (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hred : red (F infC zeroC).1 = base (symF infC zeroC).1 :=
    congrArg Prod.fst (hlift infC zeroC)
  rw [hz, map_zero, show (symF infC zeroC).1 = 1 by decide, map_one] at hred
  exact zero_ne_one hred

end OMA.ModularSymbolProof

open OMA.ModularSymbolProof

theorem OMA.solution : type_of% @OMA.S_mo_325090.main := by
  exact ⟨symF, isSymbol_symF, ⟨infC, zeroC, by decide⟩, eigen, no_lift⟩
