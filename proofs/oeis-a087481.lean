import OMAStatements.S_oeis_a087481

open OMA.S_oeis_a087481
open Polynomial
open scoped BigOperators

private lemma lw_tail_degree {R : Type*} [Ring R] [Nontrivial R]
    (n : ℕ) (s : Fin n → Bool) (hn : 0 < n) :
    (∑ i : Fin n, ((if s i then 1 else -1 : R[X]) * X ^ i.val)).natDegree < n := by
  apply lt_of_le_of_lt (b := n - 1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  have hi := i.isLt
  split <;> simp [natDegree_X_pow] <;> omega

private lemma lw_monic {n : ℕ} (s : Fin n → Bool) (hn : 0 < n) :
    (littlewood n s).Monic := by
  apply monic_X_pow_add
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast lw_tail_degree (R := ℤ) n s hn)

private lemma lw_degree {n : ℕ} (s : Fin n → Bool) (hn : 0 < n) :
    (littlewood n s).natDegree = n := by
  unfold littlewood
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  simpa only [natDegree_X_pow] using lw_tail_degree (R := ℤ) n s hn

private def lw_geom {R : Type*} [Ring R] (n : ℕ) (x : R) : R :=
  ∑ i ∈ Finset.range n, x ^ i

private lemma lw_pos (n : ℕ) :
    littlewood n (fun _ => true) = lw_geom (n + 1) (X : ℤ[X]) := by
  simp only [littlewood, if_true, one_mul, lw_geom, Finset.sum_range_succ]
  rw [Fin.sum_univ_eq_sum_range, add_comm]

private lemma lw_geom_degree {n : ℕ} (hn : 0 < n) :
    (lw_geom (n + 1) (X : ℤ[X])).natDegree = n := by
  rw [← lw_pos]
  exact lw_degree _ hn

private lemma lw_geom_mul (a b : ℕ) :
    lw_geom (a * b) (X : ℤ[X]) = lw_geom a X * lw_geom b (X ^ a) := by
  have hx : (X : ℤ[X]) ≠ 1 := by
    intro h
    have hh := congrArg natDegree h
    simp at hh
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  unfold lw_geom
  rw [geom_sum_mul, mul_comm (∑ i ∈ Finset.range a, (X : ℤ[X]) ^ i), mul_assoc,
    geom_sum_mul, geom_sum_mul, ← pow_mul]

private lemma lw_all_iff (n : ℕ) :
    count n = 2 ^ n ↔ ∀ s, Irreducible (littlewood n s) := by
  classical
  have hc : Nat.card (Fin n → Bool) = 2 ^ n := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool)]
    rfl
  change Nat.card {s : Fin n → Bool // Irreducible (littlewood n s)} = 2 ^ n ↔ _
  rw [← hc]
  constructor
  · intro h s
    have hs := ((Nat.bijective_iff_injective_and_card
      (Subtype.val : {s : Fin n → Bool // Irreducible (littlewood n s)} → Fin n → Bool)).2
      ⟨Subtype.val_injective, h⟩).2
    obtain ⟨t, rfl⟩ := hs s
    exact t.property
  · intro h
    exact Nat.card_congr
      { toFun := Subtype.val
        invFun := fun s => ⟨s, h s⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

private lemma lw_prime (n : ℕ) (hn : 0 < n) (h : count n = 2 ^ n) : (n + 1).Prime := by
  apply Nat.prime_def_lt'.2
  refine ⟨by omega, ?_⟩
  intro a ha hlt hab
  obtain ⟨b, hb⟩ := hab
  have hi := (lw_all_iff n).1 h (fun _ => true)
  rw [lw_pos, hb, lw_geom_mul] at hi
  have hd : (lw_geom a (X : ℤ[X])).natDegree = a - 1 := by
    have he : a - 1 + 1 = a := by omega
    convert lw_geom_degree (n := a - 1) (by omega) using 1
    rw [he]
  rcases hi.isUnit_or_isUnit rfl with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hh := natDegree_mul_le (p := lw_geom a (X : ℤ[X]))
        (q := lw_geom b (X ^ a))
    rw [← lw_geom_mul, ← hb, lw_geom_degree hn, hd, natDegree_eq_zero_of_isUnit hu] at hh
    omega

private lemma lw_map (n : ℕ) (s : Fin n → Bool) :
    (littlewood n s).map (Int.castRingHom (ZMod 2)) =
      lw_geom (n + 1) (X : (ZMod 2)[X]) := by
  simp only [littlewood, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_X, lw_geom, Finset.sum_range_succ]
  rw [add_comm, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : (-1 : (ZMod 2)[X]) = 1 := by
    rw [← C_1, ← map_neg]
    congr 1
  split <;> simp [he]

private lemma lw_one : count 1 = 2 := by
  change count 1 = 2 ^ 1
  apply (lw_all_iff 1).2
  intro s
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (lw_monic s (by decide))
  rw [lw_map]
  apply irreducible_of_degree_eq_one
  have hh : lw_geom 2 (X : (ZMod 2)[X]) = X + 1 := by
    simp [lw_geom, Finset.sum_range_succ, add_comm]
  rw [hh]
  simpa only [C_neg, C_1, sub_neg_eq_add] using (degree_X_sub_C (R := ZMod 2) (-1))

private def lw_flip {n : ℕ} (s : Fin n → Bool) (i : Fin n) : Bool :=
  if Even (n + i.val) then s i else !(s i)

private lemma lw_flip_flip {n : ℕ} (s : Fin n → Bool) :
    lw_flip (lw_flip s) = s := by
  funext i
  by_cases h : Even (n + i.val) <;> simp [lw_flip, h]

private lemma lw_comp_sq (f : ℤ[X]) :
    (f.comp (-X)).comp (-X) = f := by
  rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]

private noncomputable def lw_comp : ℤ[X] ≃+* ℤ[X] where
  toFun := compRingHom (-X)
  invFun := compRingHom (-X)
  left_inv := lw_comp_sq
  right_inv := lw_comp_sq
  map_mul' := map_mul _
  map_add' := map_add _

private lemma lw_flip_poly {n : ℕ} (s : Fin n → Bool) :
    littlewood n (lw_flip s) = lw_comp (littlewood n s) * (-1) ^ n := by
  change _ = compRingHom (-X) (littlewood n s) * (-1) ^ n
  have hx : compRingHom (-(X : ℤ[X])) X = -X := X_comp
  have hn : (-1 : ℤ[X]) ^ (n + n) = 1 := by
    apply Even.neg_one_pow
    exact ⟨n, rfl⟩
  simp only [littlewood, map_add, map_pow, hx, map_sum, map_mul,
    add_mul, Finset.sum_mul]
  congr 1
  · rw [← neg_one_mul, mul_pow, mul_right_comm, ← pow_add, hn, one_mul]
  · apply Finset.sum_congr rfl
    intro i _
    have he : (-(X : ℤ[X])) ^ i.val = (-1) ^ i.val * X ^ i.val := by
      rw [← mul_pow, neg_one_mul]
    rw [he]
    have hterm : ∀ c : ℤ[X], c * ((-1) ^ i.val * X ^ i.val) * (-1) ^ n =
        c * (-1) ^ (n + i.val) * X ^ i.val := by
      intro c
      rw [pow_add]
      ac_rfl
    rw [hterm]
    rcases Nat.even_or_odd (n + i.val) with h | h
    · cases hs : s i <;> simp [lw_flip, h, hs, h.neg_one_pow (α := ℤ[X])]
    · have h' := Nat.not_even_iff_odd.mpr h
      cases hs : s i <;> simp [lw_flip, h', hs, h.neg_one_pow (α := ℤ[X])]

private lemma lw_flip_irred {n : ℕ} (s : Fin n → Bool) :
    Irreducible (littlewood n (lw_flip s)) ↔ Irreducible (littlewood n s) := by
  rw [lw_flip_poly]
  have hu : IsUnit ((-1 : ℤ[X]) ^ n) := (isUnit_one.neg).pow n
  obtain ⟨u, hu⟩ := hu
  rw [← hu, irreducible_mul_units]
  exact MulEquiv.irreducible_iff lw_comp

private lemma lw_even (n : ℕ) (hn : 0 < n) : 2 ∣ count n := by
  classical
  let j : Fin n := ⟨n - 1, by omega⟩
  have hj : ¬ Even (n + j.val) := by
    intro ⟨k, hk⟩
    change n + (n - 1) = k + k at hk
    omega
  let T := {s : Fin n → Bool // Irreducible (littlewood n s)}
  let f : T → T := fun s => ⟨lw_flip s.val, (lw_flip_irred _).2 s.property⟩
  have hf (s : T) : f (f s) = s := Subtype.ext (lw_flip_flip _)
  have he (s : T) : (f s).val j = !(s.val j) := by simp [f, lw_flip, hj]
  let P : T → Prop := fun s => s.val j = true
  let e : {s : T // P s} ≃ {s : T // ¬ P s} :=
    { toFun := fun s => ⟨f s.val, by
        change ¬ (f s.val).val j = true
        rw [he, s.property]
        decide⟩
      invFun := fun s => ⟨f s.val, by
        change (f s.val).val j = true
        have hs : s.val.val j = false := by
          have h := s.property
          change ¬ s.val.val j = true at h
          cases hh : s.val.val j <;> simp_all
        rw [he, hs]
        rfl⟩
      left_inv := fun s => Subtype.ext (hf s.val)
      right_inv := fun s => Subtype.ext (hf s.val) }
  change 2 ∣ Nat.card T
  have hc := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum, ← Nat.card_congr e] at hc
  rw [← hc]
  exact ⟨Nat.card {s : T // P s}, by omega⟩

private lemma lw_factor_degree {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ho : orderOf (2 : ZMod p) = p - 1) {f : (ZMod 2)[X]}
    (hf : Irreducible f) (hd : f ∣ cyclotomic p (ZMod 2)) :
    p - 1 ≤ f.natDegree := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Irreducible f) := ⟨hf⟩
  let K := AdjoinRoot f
  let z : K := AdjoinRoot.root f
  let b := AdjoinRoot.powerBasis hf.ne_zero
  have he : K ≃ (Fin f.natDegree → ZMod 2) := b.basis.equivFun.toEquiv
  letI : Finite K := Finite.of_equiv _ he.symm
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ f.natDegree := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr he, Nat.card_fun, Nat.card_fin,
      Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]
  have hz0 : eval₂ (AdjoinRoot.of f) z (cyclotomic p (ZMod 2)) = 0 := by
    obtain ⟨g, hg⟩ := hd
    rw [hg, eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  have hzsum : (∑ i ∈ Finset.range p, z ^ i) = 0 := by
    rw [cyclotomic_prime] at hz0
    change eval₂RingHom (AdjoinRoot.of f) z (∑ i ∈ Finset.range p, X ^ i) = 0 at hz0
    rw [map_sum] at hz0
    have hx : eval₂RingHom (AdjoinRoot.of f) z X = z := eval₂_X _ _
    simpa only [map_pow, hx] using hz0
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hcast : (p : K) ≠ 0 := by
    have him : (p : ZMod 2) ≠ 0 := by
      intro hc
      have hh := (ZMod.natCast_eq_zero_iff p 2).1 hc
      obtain ⟨k, hk⟩ := hpodd
      omega
    simpa only [map_natCast, map_zero] using
      ((_root_.map_ne_zero (AdjoinRoot.of f)).2 him)
  have hz1 : z ≠ 1 := by
    intro hh
    apply hcast
    simpa [hh] using hzsum
  have hzp : z ^ p = 1 := by
    have hs := geom_sum_mul z p
    rw [hzsum, zero_mul] at hs
    exact sub_eq_zero.mp hs.symm
  have hzo : orderOf z = p := by
    rcases (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one hzp) with h | h
    · exact (hz1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hz_ne : z ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hzp
    exact zero_ne_one hzp
  have hdvd := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one z hz_ne)
  rw [hzo, hcard] at hdvd
  have hh : ((2 ^ f.natDegree - 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, sub_eq_zero] at hh
  have hpd := orderOf_dvd_of_pow_eq_one hh
  rw [ho] at hpd
  have hpos : 0 < f.natDegree := by
    exact_mod_cast lt_of_lt_of_le (degree_pos_of_irreducible hf) degree_le_natDegree
  exact Nat.le_of_dvd hpos hpd

private lemma lw_cyclo {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ho : orderOf (2 : ZMod p) = p - 1) : Irreducible (cyclotomic p (ZMod 2)) := by
  let F := cyclotomic p (ZMod 2)
  have hF : F.natDegree = p - 1 := by
    rw [natDegree_cyclotomic, Nat.totient_prime hp]
  have hne : ¬ IsUnit F := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  have hFne : F ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hF
    omega
  obtain ⟨f, hf, hd⟩ := WfDvdMonoid.exists_irreducible_factor hne hFne
  have h := lw_factor_degree hp hp2 ho hf hd
  rw [← hF] at h
  exact (associated_of_dvd_of_natDegree_le hd hFne h).irreducible hf

private lemma lw_full (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ho : orderOf (2 : ZMod p) = p - 1) : count (p - 1) = 2 ^ (p - 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  apply (lw_all_iff _).2
  intro s
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (lw_monic s (by omega))
  rw [lw_map, show p - 1 + 1 = p by omega]
  simpa only [cyclotomic_prime, lw_geom] using lw_cyclo hp hp2 ho

theorem OMA.solution : type_of% @OMA.S_oeis_a087481.main := by
  exact ⟨lw_even, lw_prime, lw_full, lw_one⟩
