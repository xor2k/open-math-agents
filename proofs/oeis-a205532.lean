import OMAStatements.S_oeis_a205532

namespace OMA.S_oeis_a205532

open Polynomial

private theorem quadratic_monic_degree {R : Type*} [CommRing R] [Nontrivial R] (b : R) :
    IsMonicOfDegree (X ^ 2 - C b * X + 1) 2 := by
  rw [isMonicOfDegree_iff]
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one,
      show i ≠ 0 by omega, show 1 ≠ i by omega, show i ≠ 2 by omega]
  · simp [coeff_add, coeff_sub, coeff_X_pow, coeff_one]

private theorem zmod_two_ne_zero {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro hz
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz
  exact hp₂ (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp.two_le)

private theorem euler_iff {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (d : ℤ) :
    (d : ZMod p) ^ (p / 2) = -1 ↔ jacobiSym d p = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← legendreSym.eq_pow, jacobiSym.legendreSym.to_jacobiSym]
  constructor
  · intro h
    rcases jacobiSym.trichotomy d p with hz | ho | hn
    · simp [hz] at h
    · have hne : (1 : ZMod p) ≠ -1 := by
        intro he
        apply zmod_two_ne_zero hp hp₂
        linear_combination he
      exact (hne (by simpa only [ho, Int.cast_one] using h)).elim
    · exact hn
  · intro h
    simp only [h, Int.cast_neg, Int.cast_one]

/-- In the quadratic quotient, Euler's criterion sends the square root of the
discriminant to its negative under Frobenius. The class of `X + 2` has norm `5 + 2*b`. -/
private theorem quadratic_remainder {p : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2) (b : ZMod p)
    (he : (b ^ 2 - 4) ^ (p / 2) = -1) :
    ((X + 2 : (ZMod p)[X]) ^ (p + 1)) %ₘ (X ^ 2 - C b * X + 1) = C (5 + 2 * b) := by
  let f : (ZMod p)[X] := X ^ 2 - C b * X + 1
  have hf : IsMonicOfDegree f 2 := quadratic_monic_degree b
  have hdeg : f.degree = 2 := by rw [degree_eq_natDegree hf.monic.ne_zero, hf.natDegree_eq]; rfl
  let _ : CharP (AdjoinRoot f) p :=
    charP_of_injective_ringHom (AdjoinRoot.of.injective_of_degree_ne_zero (by simp [hdeg])) p
  let x := AdjoinRoot.root f
  let c := AdjoinRoot.of f b
  have hroot : x ^ 2 - c * x + 1 = 0 := by
    simpa only [f, map_add, map_sub, map_mul, map_one, map_pow, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C, x, c] using (AdjoinRoot.mk_self (f := f))
  have hsquare : (2 * x - c) ^ 2 = AdjoinRoot.of f (b ^ 2 - 4) := by
    rw [map_sub, map_pow, map_ofNat]
    change (2 * x - c) ^ 2 = c ^ 2 - 4
    linear_combination 4 * hroot
  have he' : (AdjoinRoot.of f (b ^ 2 - 4)) ^ (p / 2) = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg (AdjoinRoot.of f) he
  have hodd : p % 2 = 1 := hp.1.eq_two_or_odd.resolve_left hp₂
  have hpexp : 2 * (p / 2) + 1 = p := by
    have := Nat.two_mul_odd_div_two hodd
    omega
  have hneg : (2 * x - c) ^ p = -(2 * x - c) := by
    calc
      _ = ((2 * x - c) ^ 2) ^ (p / 2) * (2 * x - c) := by
        rw [← pow_mul, ← pow_succ, hpexp]
      _ = _ := by rw [hsquare, he', neg_one_mul]
  have hc : c ^ p = c := by
    simpa only [c, map_pow] using congrArg (AdjoinRoot.of f) (ZMod.pow_card b)
  have htwo : (2 : AdjoinRoot f) ^ p = 2 := by
    simpa only [map_pow, map_ofNat] using
      congrArg (AdjoinRoot.of f) (ZMod.pow_card (2 : ZMod p))
  have hunit : IsUnit (2 : AdjoinRoot f) := by
    simpa only [map_ofNat] using (zmod_two_ne_zero hp.1 hp₂).isUnit.map (AdjoinRoot.of f)
  have hconj : x ^ p = c - x := by
    rw [sub_pow_char (p := p), mul_pow, htwo, hc] at hneg
    apply hunit.mul_left_cancel
    linear_combination hneg
  have hquot : AdjoinRoot.mk f ((X + 2) ^ (p + 1)) = AdjoinRoot.mk f (C (5 + 2 * b)) := by
    simp only [map_pow, map_add, map_ofNat, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul]
    change (x + 2) ^ (p + 1) = 5 + 2 * c
    rw [pow_succ, add_pow_char (p := p), hconj, htwo]
    change (c - x + 2) * (x + 2) = 5 + 2 * c
    linear_combination -hroot
  have hconst : C (5 + 2 * b) %ₘ f = C (5 + 2 * b) := by
    apply (modByMonic_eq_self_iff hf.monic).mpr
    exact degree_C_le.trans_lt (by simp [hdeg])
  simpa only [AdjoinRoot.modByMonicHom_mk, hconst] using
    congrArg (AdjoinRoot.modByMonicHom hf.monic) hquot

private theorem test_iff_jacobi {p y : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    test p y ↔ jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  unfold test kron
  rw [if_neg hp₂]
  refine ⟨And.left, fun hj => ?_⟩
  have he := (euler_iff hp hp₂ _).mpr hj
  push_cast at he
  refine ⟨hj, ?_, ?_⟩
  · exact quadratic_remainder hp₂ _ he
  · simpa only [map_neg, neg_mul, sub_neg_eq_add, mul_neg, sub_eq_add_neg, neg_neg] using
      quadratic_remainder hp₂ (-(y : ZMod p)) (by simpa only [neg_sq] using he)

private theorem a205535_eq_of_min {p y : ℕ} (hle : y ≤ p) (ht : test p y)
    (hmin : ∀ z < y, ¬test p z) : a205535 p = (y : ℤ) := by
  let _ := Classical.propDecidable
  have hex : ∃ z, z ≤ p ∧ test p z := ⟨y, hle, ht⟩
  have hf : Nat.find hex = y := le_antisymm (Nat.find_min' hex ⟨hle, ht⟩)
    (le_of_not_gt fun h => hmin _ h (Nat.find_spec hex).2)
  unfold a205535
  rw [dif_pos hex, hf]

private theorem a205535_le_of_test {p y : ℕ} (hle : y ≤ p) (ht : test p y) :
    a205535 p ≤ (y : ℤ) := by
  let _ := Classical.propDecidable
  have hex : ∃ z, z ≤ p ∧ test p z := ⟨y, hle, ht⟩
  unfold a205535
  rw [dif_pos hex]
  exact_mod_cast Nat.find_min' hex ⟨hle, ht⟩

private theorem a205535_two : a205535 2 = 1 := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  have htwo' : (2 : (ZMod 2)[X]) = 0 := by
    exact CharP.cast_eq_zero (ZMod 2)[X] 2
  have hfive : (5 : ZMod 2) = 1 := by decide
  have hneg : -(X : (ZMod 2)[X]) = X := by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, htwo', zero_mul]
  let f : (ZMod 2)[X] := X ^ 2 + X + 1
  have hf : IsMonicOfDegree f 2 := by
    simpa only [f, map_neg, map_one, neg_one_mul, sub_neg_eq_add] using
      quadratic_monic_degree (-1 : ZMod 2)
  have hrem : (X ^ 3 : (ZMod 2)[X]) %ₘ f = 1 := by
    calc
      _ = 1 %ₘ f := modByMonic_eq_of_dvd_sub hf.monic ⟨X - 1, by dsimp [f]; ring⟩
      _ = _ := (modByMonic_eq_self_iff hf.monic).mpr (by
        rw [degree_one, degree_eq_natDegree hf.monic.ne_zero, hf.natDegree_eq]
        decide)
  change a205535 2 = ((1 : ℕ) : ℤ)
  apply a205535_eq_of_min (by decide)
  · refine ⟨by decide, ?_, ?_⟩
    · simpa only [f, htwo', add_zero, Nat.cast_one, map_one, one_mul, sub_eq_add_neg, hneg,
        hfive, htwo, zero_mul] using hrem
    · simpa only [f, htwo', add_zero, Nat.cast_one, map_one, one_mul, sub_zero, hfive, htwo,
        zero_mul] using hrem
  · intro z hz ht
    have : z = 0 := by omega
    subst z
    exact (by decide : kron ((0 : ℤ) ^ 2 - 4) 2 ≠ -1) ht.1

open scoped NumberTheorySymbols

private def signedNonres (p k : ℕ) : Prop :=
  J((k : ℤ) | p) = -1 ∨ J(-(k : ℤ) | p) = -1

private theorem leastNonres_le {p k : ℕ} (hk : 1 ≤ k) (hn : signedNonres p k) :
    leastNonres p ≤ k :=
  Nat.sInf_le (show k ∈ {j | 1 ≤ j ∧ signedNonres p j} from ⟨hk, hn⟩)

private theorem leastNonres_spec {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    leastNonres p < p ∧ 1 ≤ leastNonres p ∧ signedNonres p (leastNonres p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have hj : J((a.val : ℤ) | p) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    simpa only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val] using ha
  have hk : 1 ≤ a.val := by
    by_contra! h
    rw [Nat.lt_one_iff.mp h, Nat.cast_zero, jacobiSym.zero_left hp.one_lt] at hj
    omega
  have hw : signedNonres p a.val := Or.inl hj
  have hm : leastNonres p ∈ {k | 1 ≤ k ∧ signedNonres p k} := Nat.sInf_mem ⟨a.val, hk, hw⟩
  exact ⟨(leastNonres_le hk hw).trans_lt (ZMod.val_lt a), hm⟩

private theorem jacobi_one_of_ne_neg_one {p : ℕ} {d : ℤ} (hp : p.Prime)
    (hd : (d : ZMod p) ≠ 0) (hn : J(d | p) ≠ -1) : J(d | p) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at hn ⊢
  exact (legendreSym.eq_one_or_neg_one p hd).resolve_right hn

private theorem jacobi_nonneg_of_abs_lt {p : ℕ} {d : ℤ} (hp : p.Prime)
    (hd : d.natAbs < leastNonres p) : 0 ≤ J(d | p) := by
  rcases jacobiSym.trichotomy d p with h | h | h
  · omega
  · omega
  · by_cases hz : d = 0
    · rw [hz, jacobiSym.zero_left hp.one_lt] at h
      omega
    · exfalso
      apply (not_le_of_gt hd)
      apply leastNonres_le (Int.natAbs_pos.mpr hz)
      rcases Int.natAbs_eq d with he | he
      · exact Or.inl (by rwa [← he])
      · exact Or.inr (by rwa [← he])

private theorem jacobi_one_of_nat_lt_least {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hkl : k < leastNonres p) (hlp : leastNonres p < p) : J((k : ℤ) | p) = 1 := by
  apply jacobi_one_of_ne_neg_one hp
  · intro hz
    rw [Int.cast_natCast] at hz
    exact (hkl.trans hlp).not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp hz))
  · exact fun h => hkl.not_ge (leastNonres_le hk (Or.inl h))

private theorem jacobi_neg_one_of_leastNonres {p : ℕ} (hp : p.Prime)
    (hl : 2 ≤ leastNonres p) : J((-1 : ℤ) | p) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply jacobi_one_of_ne_neg_one hp (by simp)
  intro hn
  have h := leastNonres_le (k := 1) (by decide) (Or.inr hn)
  omega

private theorem jacobi_neg_of_neg_one {p : ℕ} (h : J((-1 : ℤ) | p) = 1) (d : ℤ) :
    J(-d | p) = J(d | p) := by
  rw [← neg_one_mul d, jacobiSym.mul_left, h, one_mul]

private theorem leastNonres_char {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hl : 2 ≤ leastNonres p) :
    J((leastNonres p : ℤ) | p) = -1 := by
  have hs := (leastNonres_spec hp hp₂).2.2
  simpa only [signedNonres, jacobi_neg_of_neg_one (jacobi_neg_one_of_leastNonres hp hl), or_self]
    using hs

private theorem jacobi_discriminant (p y : ℕ) :
    J(((y : ℤ) ^ 2 - 4) | p) = J(((y : ℤ) - 2) | p) * J(((y : ℤ) + 2) | p) := by
  rw [← jacobiSym.mul_left]
  congr 1
  ring

/-- If the least absolute nonresidue is at least five, its predecessor by two
is the first argument with nonsquare discriminant. -/
private theorem a205535_eq_of_leastNonres_ge_five {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hfive : 5 ≤ leastNonres p) : a205535 p = ((leastNonres p - 2 : ℕ) : ℤ) := by
  have hlp := (leastNonres_spec hp hp₂).1
  have hsmall : J(((leastNonres p - 4 : ℕ) : ℤ) | p) = 1 :=
    jacobi_one_of_nat_lt_least hp (by omega) (by omega) hlp
  have hlarge := leastNonres_char hp hp₂ (by omega)
  apply a205535_eq_of_min (by omega)
  · apply (test_iff_jacobi hp hp₂).mpr
    rw [jacobi_discriminant, show (↑(leastNonres p - 2) : ℤ) - 2 = ↑(leastNonres p - 4) by omega,
      show (↑(leastNonres p - 2) : ℤ) + 2 = ↑(leastNonres p) by omega, hsmall, hlarge, one_mul]
  · intro y hy ht
    have hminus : ((y : ℤ) - 2).natAbs < leastNonres p := by omega
    have hplus : ((y : ℤ) + 2).natAbs < leastNonres p := by omega
    have hprod := mul_nonneg (jacobi_nonneg_of_abs_lt hp hminus) (jacobi_nonneg_of_abs_lt hp hplus)
    rw [← jacobi_discriminant, (test_iff_jacobi hp hp₂).mp ht] at hprod
    omega

private theorem leastNonres_ne_eight {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) : leastNonres p ≠ 8 := by
  intro h
  have htwo : J((2 : ℤ) | p) = 1 :=
    jacobi_one_of_nat_lt_least hp (k := 2) (by decide) (by omega) (leastNonres_spec hp hp₂).1
  have hn := leastNonres_char hp hp₂ (by omega)
  rw [h, Nat.cast_ofNat, show (8 : ℤ) = 2 ^ 3 by norm_num, jacobiSym.pow_left, htwo, one_pow] at hn
  omega

private theorem a205535_le_six {p : ℕ} (hp : p.Prime) (hp₆ : 6 ≤ p)
    (hl : leastNonres p ≤ 7) : a205535 p ≤ 6 := by
  have hp₂ : p ≠ 2 := by omega
  by_cases hfive : 5 ≤ leastNonres p
  · rw [a205535_eq_of_leastNonres_ge_five hp hp₂ hfive]
    omega
  by_contra! ha
  have hd (y : ℕ) (hy : y ≤ 6) : J(((y : ℤ) ^ 2 - 4) | p) ≠ -1 := by
    intro hj
    have := a205535_le_of_test (hy.trans hp₆) ((test_iff_jacobi hp hp₂).mpr hj)
    omega
  have htwo : J((2 : ℤ) | p) = 1 := by
    apply jacobi_one_of_ne_neg_one hp (by simpa using zmod_two_ne_zero hp hp₂)
    intro hn
    apply hd 6 (by decide)
    rw [show ((6 : ℕ) : ℤ) ^ 2 - 4 = 2 ^ 5 by norm_num, jacobiSym.pow_left, hn]
    norm_num
  have hfour : J((4 : ℤ) | p) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, jacobiSym.pow_left, htwo, one_pow]
  let _ : Fact p.Prime := ⟨hp⟩
  have hmone : J((-1 : ℤ) | p) = 1 := by
    apply jacobi_one_of_ne_neg_one hp (by simp)
    intro hn
    apply hd 0 (by decide)
    rw [show ((0 : ℕ) : ℤ) ^ 2 - 4 = (-1) * 4 by norm_num, jacobiSym.mul_left, hn, hfour, mul_one]
  have hthree : J((3 : ℤ) | p) ≠ -1 := by
    have hn := hd 1 (by decide)
    rw [show ((1 : ℕ) : ℤ) ^ 2 - 4 = -3 by norm_num, jacobi_neg_of_neg_one hmone] at hn
    exact hn
  have ⟨_, hpos, hn⟩ := leastNonres_spec hp hp₂
  have he : J((leastNonres p : ℤ) | p) = -1 := by
    simpa only [signedNonres, jacobi_neg_of_neg_one hmone, or_self] using hn
  interval_cases leastNonres p <;> norm_num [htwo, hthree, hfour] at he

private def eulerNeg (p : ℕ) (d : ℤ) : Bool :=
  decide ((d : ZMod p) ^ (p / 2) = -1)

private theorem eulerNeg_eq_true {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (d : ℤ) :
    eulerNeg p d = true ↔ J(d | p) = -1 := by
  simpa only [eulerNeg, decide_eq_true_eq] using euler_iff hp hp₂ d

private theorem findIdx_range_spec (f : ℕ → Bool) (bound : ℕ)
    (h : (List.range bound).findIdx f < bound) :
    f ((List.range bound).findIdx f) = true ∧ ∀ j < (List.range bound).findIdx f, f j = false := by
  have h' : (List.range bound).findIdx f < (List.range bound).length := by simpa using h
  simpa only [List.getElem_range] using (List.findIdx_eq h').mp rfl

private def discSmall (p : ℕ) : ℕ :=
  if p = 2 then 1 else (List.range 7).findIdx fun y => eulerNeg p ((y : ℤ) ^ 2 - 4)

private def nonresTest (p k : ℕ) : Bool :=
  decide (1 ≤ k) && (eulerNeg p (k : ℤ) || eulerNeg p (-(k : ℤ)))

private def nonresSmall (p : ℕ) : ℕ := (List.range 8).findIdx (nonresTest p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem discSmall_bound : ∀ p : Fin 242, p.val.Prime → discSmall p.val ≤ min 6 p.val := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem nonresSmall_bound :
    ∀ p : Fin 242, p.val.Prime → p.val ≠ 2 → nonresSmall p.val < 8 := by
  decide +kernel

private theorem small_a_eq {p : ℕ} (hp : p.Prime) (hcut : p < 242) :
    a205535 p = (discSmall p : ℤ) := by
  by_cases hp₂ : p = 2
  · subst p
    exact a205535_two
  have h := discSmall_bound ⟨p, hcut⟩ hp
  change discSmall p ≤ min 6 p at h
  simp only [discSmall, if_neg hp₂] at h ⊢
  have hs := findIdx_range_spec (fun y => eulerNeg p ((y : ℤ) ^ 2 - 4)) 7
    ((le_min_iff.mp h).1.trans_lt (by decide))
  apply a205535_eq_of_min (le_min_iff.mp h).2
  · exact (test_iff_jacobi hp hp₂).mpr ((eulerNeg_eq_true hp hp₂ _).mp hs.1)
  · intro y hy ht
    have hn := (eulerNeg_eq_true hp hp₂ _).mpr ((test_iff_jacobi hp hp₂).mp ht)
    rw [hs.2 _ hy] at hn
    contradiction

private theorem small_nonres_eq {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hcut : p < 242) :
    leastNonres p = nonresSmall p := by
  have htest (k : ℕ) : nonresTest p k = true ↔ 1 ≤ k ∧ signedNonres p k := by
    simp [nonresTest, eulerNeg_eq_true hp hp₂, signedNonres]
  have hs := findIdx_range_spec (nonresTest p) 8 (nonresSmall_bound ⟨p, hcut⟩ hp hp₂)
  have hw := (htest _).mp hs.1
  apply le_antisymm (leastNonres_le hw.1 hw.2)
  by_contra! hlt
  have ht := (htest _).mpr (leastNonres_spec hp hp₂).2
  rw [hs.2 _ hlt] at ht
  contradiction

private theorem prime_109 : Nat.Prime 109 := by norm_num

private theorem prime_241 : Nat.Prime 241 := by norm_num

private theorem a205535_109 : a205535 109 = 6 := by
  rw [small_a_eq prime_109 (by decide)]
  decide +kernel

private theorem leastNonres_241 : leastNonres 241 = 7 := by
  rw [small_nonres_eq prime_241 (by decide) (by decide)]
  decide +kernel

private theorem small_a_le_six {p : ℕ} (hp : p.Prime) (hcut : p < 242) : a205535 p ≤ 6 := by
  have h := (le_min_iff.mp (discSmall_bound ⟨p, hcut⟩ hp)).1
  rw [small_a_eq hp hcut]
  exact_mod_cast h

/-- The two record predicates agree after 241. The earlier records of height six
and seven supply the respective thresholds for a new record. -/
private theorem records_agree_after {p : ℕ} (hcut : 242 ≤ p) : IsRecord p ↔ IsA102295 p := by
  by_cases hp : p.Prime
  · have hp₂ : p ≠ 2 := by omega
    by_cases hlarge : 7 < leastNonres p
    · have hLp : 9 ≤ leastNonres p := by
        have := leastNonres_ne_eight hp hp₂
        omega
      have ha := a205535_eq_of_leastNonres_ge_five hp hp₂ (by omega)
      have haBig : 6 < a205535 p := by omega
      constructor
      · intro hr
        refine ⟨hp, hp₂, fun q hq hq₂ hqp => ?_⟩
        by_cases hLq : 7 < leastNonres q
        · have haq := a205535_eq_of_leastNonres_ge_five hq hq₂ (by omega)
          have hcomp := hr.2 q hq hqp
          omega
        · omega
      · intro hr
        refine ⟨hp, fun q hq hqp => ?_⟩
        by_cases hqsmall : q < 242
        · exact (small_a_le_six hq hqsmall).trans_lt haBig
        · have hq₂ : q ≠ 2 := by omega
          have hcomp := hr.2.2 q hq hq₂ hqp
          by_cases hLq : 7 < leastNonres q
          · have haq := a205535_eq_of_leastNonres_ge_five hq hq₂ (by omega)
            omega
          · exact (a205535_le_six hq (by omega) (by omega)).trans_lt haBig
    · have hale := a205535_le_six hp (by omega) (by omega)
      have hnA : ¬IsA102295 p := by
        intro hr
        have h := hr.2.2 241 prime_241 (by decide) (by omega)
        rw [leastNonres_241] at h
        exact hlarge h
      have hnR : ¬IsRecord p := by
        intro hr
        have h := hr.2 109 prime_109 (by omega)
        rw [a205535_109] at h
        exact (not_lt_of_ge hale) h
      exact iff_of_false hnR hnA
  · exact iff_of_false (fun h => hp h.1) (fun h => hp h.1)

private def discRecordSmall (p : ℕ) : Prop :=
  p.Prime ∧ ∀ q : Fin p, q.val.Prime → discSmall q.val < discSmall p

private instance (p : ℕ) : Decidable (discRecordSmall p) := by
  unfold discRecordSmall
  infer_instance

private def nonresRecordSmall (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧
    ∀ q : Fin p, q.val.Prime → q.val ≠ 2 → nonresSmall q.val < nonresSmall p

private instance (p : ℕ) : Decidable (nonresRecordSmall p) := by
  unfold nonresRecordSmall
  infer_instance

private theorem record_iff_small {p : ℕ} (hcut : p < 242) : IsRecord p ↔ discRecordSmall p := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun q hq => ?_⟩
    have hlt := h q hq q.isLt
    rw [small_a_eq hq (q.isLt.trans hcut), small_a_eq hp hcut] at hlt
    exact_mod_cast hlt
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun q hq hqp => ?_⟩
    rw [small_a_eq hq (hqp.trans hcut), small_a_eq hp hcut]
    exact_mod_cast h ⟨q, hqp⟩ hq

private theorem nonres_record_iff_small {p : ℕ} (hcut : p < 242) :
    IsA102295 p ↔ nonresRecordSmall p := by
  constructor
  · rintro ⟨hp, hp₂, h⟩
    refine ⟨hp, hp₂, fun q hq hq₂ => ?_⟩
    have hlt := h q hq hq₂ q.isLt
    rwa [small_nonres_eq hq hq₂ (q.isLt.trans hcut), small_nonres_eq hp hp₂ hcut] at hlt
  · rintro ⟨hp, hp₂, h⟩
    refine ⟨hp, hp₂, fun q hq hq₂ hqp => ?_⟩
    rw [small_nonres_eq hq hq₂ (hqp.trans hcut), small_nonres_eq hp hp₂ hcut]
    exact h ⟨q, hqp⟩ hq hq₂

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem discRecordSmall_count : Nat.count discRecordSmall 242 = 4 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem nonresRecordSmall_count : Nat.count nonresRecordSmall 242 = 5 := by
  decide +kernel

private theorem count_congr_below {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {n : ℕ} (h : ∀ q < n, P q ↔ Q q) : Nat.count P n = Nat.count Q n := by
  simp only [Nat.count_eq_card_filter_range]
  exact congrArg Finset.card (Finset.filter_congr fun q hq => h q (Finset.mem_range.mp hq))

open scoped Classical

private theorem record_count_prefix : Nat.count IsRecord 242 = 4 :=
  (count_congr_below fun _ h => record_iff_small h).trans discRecordSmall_count

private theorem nonres_record_count_prefix : Nat.count IsA102295 242 = 5 :=
  (count_congr_below fun _ h => nonres_record_iff_small h).trans nonresRecordSmall_count

private theorem record_count_shift {n : ℕ} (h : 242 ≤ n) :
    Nat.count IsA102295 n = Nat.count IsRecord n + 1 := by
  induction n, h using Nat.le_induction with
  | base => rw [record_count_prefix, nonres_record_count_prefix]
  | succ n hn ih =>
    by_cases hr : IsRecord n
    · have ha := (records_agree_after hn).mp hr
      simp only [Nat.count_succ, if_pos hr, if_pos ha, ih]
    · have ha := mt (records_agree_after hn).mpr hr
      simp only [Nat.count_succ, if_neg hr, if_neg ha, ih, add_zero]

private theorem cutoff_le_of_nth_ne_zero {P : ℕ → Prop} [DecidablePred P] {n k : ℕ}
    (hk : Nat.count P n ≤ k) (hne : Nat.nth P k ≠ 0) : n ≤ Nat.nth P k := by
  by_contra! hlt
  have hc := Nat.count_strict_mono (Nat.nth_mem_of_ne_zero hne) hlt
  rw [Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hne)] at hc
  omega

end OMA.S_oeis_a205532

open OMA.S_oeis_a205532 in
theorem OMA.solution : type_of% @OMA.S_oeis_a205532.main := by
  classical
  intro k hk
  by_cases hr : Nat.nth IsRecord k = 0
  · rw [hr]
    by_contra he
    have hn : Nat.nth IsA102295 (k + 1) ≠ 0 := Ne.symm he
    have hcut := cutoff_le_of_nth_ne_zero (n := 242) (by rw [nonres_record_count_prefix]; omega) hn
    have hs := record_count_shift hcut
    rw [Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hn)] at hs
    have hcount : Nat.count IsRecord (Nat.nth IsA102295 (k + 1)) = k := by omega
    have h := Nat.nth_count ((records_agree_after hcut).mpr (Nat.nth_mem_of_ne_zero hn))
    rw [hcount, hr] at h
    exact he h
  · have hcut := cutoff_le_of_nth_ne_zero (n := 242) (by rwa [record_count_prefix]) hr
    have hs := record_count_shift hcut
    rw [Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hr)] at hs
    have h := Nat.nth_count ((records_agree_after hcut).mp (Nat.nth_mem_of_ne_zero hr))
    rwa [hs, eq_comm] at h
