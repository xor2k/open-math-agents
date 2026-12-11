import OMAStatements.S_mo_264315

open scoped BigOperators ArithmeticFunction
open Finset
namespace OMA.Mo264315Aux

private def Roots (d n : ℕ) := {x : ZMod n // x ^ 2 = (d : ZMod n)}

private noncomputable def rootCount (d n : ℕ) := Nat.card (Roots d n)

private noncomputable abbrev rootsFintype (d n : ℕ) [NeZero n] : Fintype (Roots d n) := by
  classical
  unfold Roots
  infer_instance

private theorem residue_bound {d p k l : ℕ} (hp : p ≠ 0) (hl : l ≤ k)
    (U : Finset (ZMod (p ^ l)))
    (hU : ∀ x : Roots d (p ^ k), (x.val.val : ZMod (p ^ l)) ∈ U) :
    rootCount d (p ^ k) ≤ U.card * p ^ (k - l) := by
  classical
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp⟩
  let := rootsFintype d (p ^ k)
  let f (x : Roots d (p ^ k)) : U × Fin (p ^ (k-l)) :=
    (⟨(x.val.val : ZMod (p ^ l)), hU x⟩,
      ⟨x.val.val / p ^ l, (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
        rw [← pow_add, Nat.sub_add_cancel hl]
        exact ZMod.val_lt x.val)⟩)
  have hf : Function.Injective f := by
    intro x y he
    have h₁ := congrArg (fun t : U × Fin (p ^ (k-l)) => t.1.val.val) he
    have h₂ := congrArg (fun t : U × Fin (p ^ (k-l)) => t.2.val) he
    change ((x.val.val : ZMod (p ^ l))).val = ((y.val.val : ZMod (p ^ l))).val at h₁
    simp only [ZMod.val_natCast] at h₁
    change x.val.val / p ^ l = y.val.val / p ^ l at h₂
    apply Subtype.ext
    have hv : x.val.val = y.val.val := by
      calc
        x.val.val = x.val.val % p^l + p^l * (x.val.val / p^l) := (Nat.mod_add_div _ _).symm
        _ = y.val.val := by rw [h₁, h₂, Nat.mod_add_div]
    simpa only [ZMod.natCast_zmod_val] using
      congrArg (fun n : ℕ => (n : ZMod (p ^ k))) hv
  simpa [rootCount, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf

private theorem root_dvd {d p k : ℕ} [NeZero (p ^ k)] (x : Roots d (p ^ k)) :
    ((p ^ k : ℕ) : ℤ) ∣ (x.val.val : ℤ)^2 - d := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact sub_eq_zero.mpr x.property

private theorem root_pow_iff {d p k j : ℕ} [NeZero (p ^ k)] (hj : j ≤ k)
    (x : Roots d (p ^ k)) : p^j ∣ x.val.val^2 ↔ p^j ∣ d := by
  have hh := dvd_trans (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow p hj)) (root_dvd x)
  constructor
  · intro h
    apply Int.natCast_dvd_natCast.1
    have h' : ((p^j : ℕ) : ℤ) ∣ (x.val.val : ℤ)^2 := by exact_mod_cast h
    have he : (d : ℤ) = (x.val.val : ℤ)^2 - ((x.val.val : ℤ)^2 - d) := by ring
    rw [he]
    exact Int.dvd_sub h' hh
  · intro h
    have h' := Int.natCast_dvd_natCast.2 h
    have h'' : ((p^j : ℕ) : ℤ) ∣ (x.val.val : ℤ)^2 := by
      have he : (x.val.val : ℤ)^2 = ((x.val.val : ℤ)^2 - d) + d := by ring
      rw [he]
      exact Int.dvd_add hh h'
    exact_mod_cast h''

private theorem sq_pow_dvd {p j x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    p^j ∣ x^2 ↔ j ≤ 2 * x.factorization p := by
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hx), Nat.factorization_pow]
  rfl

private theorem root_low {d p k : ℕ} (hp : p.Prime) (hd : d ≠ 0)
    (hk : k ≤ d.factorization p) : rootCount d (p^k) ≤ p^(k/2) := by
  classical
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hl : (k+1)/2 ≤ k := by omega
  have he : k - (k+1)/2 = k/2 := by omega
  have h := residue_bound (d := d) hp.ne_zero hl {0} (fun x => by
    apply Finset.mem_singleton.2
    have hv : p^((k+1)/2) ∣ x.val.val := by
      by_cases hx : x.val.val = 0
      · simp [hx]
      have h := (sq_pow_dvd hp hx).1 ((root_pow_iff (le_refl k) x).2
        ((hp.pow_dvd_iff_le_factorization hd).2 hk))
      exact (hp.pow_dvd_iff_le_factorization hx).2 (by omega)
    rw [← Int.cast_natCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd_natCast.2 hv))
  simpa [he] using h

private theorem root_exact {d p k : ℕ} (hp : p.Prime) (hd : d ≠ 0)
    [NeZero (p ^ k)] (hk : d.factorization p < k) (x : Roots d (p^k)) :
    x.val.val ≠ 0 ∧ 2 * x.val.val.factorization p = d.factorization p := by
  let e := d.factorization p
  have h₁ : p^e ∣ x.val.val^2 :=
    (root_pow_iff (by omega : e ≤ k) x).2 ((hp.pow_dvd_iff_le_factorization hd).2 le_rfl)
  have h₂ : ¬ p^(e+1) ∣ x.val.val^2 := by
    rw [root_pow_iff (by omega : e+1 ≤ k) x, hp.pow_dvd_iff_le_factorization hd]
    omega
  have hx : x.val.val ≠ 0 := by
    intro he
    simp [he] at h₂
  rw [sq_pow_dvd hp hx] at h₁ h₂
  exact ⟨hx, by omega⟩

private theorem pow_dvd_other {p k v : ℕ} {a b : ℤ} (hp : p.Prime)
    (ha : ¬ ((p^(v+1) : ℕ) : ℤ) ∣ a)
    (hab : ((p^k : ℕ) : ℤ) ∣ a*b) : ((p^(k-v) : ℕ) : ℤ) ∣ b := by
  by_cases hb : b = 0
  · simp [hb]
  have ha₀ : a ≠ 0 := by
    intro h
    simp [h] at ha
  have ha' : a.natAbs ≠ 0 := by simpa using ha₀
  have hb' : b.natAbs ≠ 0 := by simpa using hb
  rw [Int.natCast_dvd, Int.natAbs_mul, hp.pow_dvd_iff_le_factorization (mul_ne_zero ha' hb'),
    Nat.factorization_mul ha' hb', Finsupp.add_apply] at hab
  rw [Int.natCast_dvd, hp.pow_dvd_iff_le_factorization ha'] at ha
  rw [Int.natCast_dvd, hp.pow_dvd_iff_le_factorization hb']
  omega

private def extra (p : ℕ) : ℕ := if p = 2 then 1 else 0

private theorem extra_eq (p : ℕ) : (2 : ℕ).factorization p = extra p := by
  rw [← pow_one 2, Nat.prime_two.factorization_pow]
  simp [extra, Finsupp.single_apply, eq_comm]

private theorem extra_pow (p : ℕ) : p ^ extra p = (if p = 2 then 2 else 1) := by
  by_cases h : p = 2 <;> simp [extra, h]

private theorem root_high {d p k : ℕ} (hp : p.Prime) (hd : d ≠ 0)
    (hk : d.factorization p < k) :
    rootCount d (p^k) ≤ (if p = 2 then 2 else 1) * (2 * p^(d.factorization p / 2)) := by
  classical
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hR : Nonempty (Roots d (p^k))
  · obtain ⟨y⟩ := hR
    let r := d.factorization p / 2
    let v := r + extra p
    let l := k - v
    have h₀ : v ≤ k := by
      dsimp [v, r, extra]
      split <;> omega
    let U : Finset (ZMod (p^l)) := {(y.val.val : ZMod (p^l)), -(y.val.val : ZMod (p^l))}
    have hu : ∀ x : Roots d (p^k), (x.val.val : ZMod (p^l)) ∈ U := by
      intro x
      obtain ⟨hx, hxv⟩ := root_exact hp hd hk x
      have hnot : ¬ ((p^(v+1) : ℕ) : ℤ) ∣ 2 * (x.val.val : ℤ) := by
        have hne : 2 * x.val.val ≠ 0 := by positivity
        have hh : ¬ p^(v+1) ∣ 2 * x.val.val := by
          rw [hp.pow_dvd_iff_le_factorization hne, Nat.factorization_mul (by decide : 2 ≠ 0) hx,
            Finsupp.add_apply, extra_eq]
          dsimp [v, r]
          omega
        exact_mod_cast hh
      let a : ℤ := (x.val.val : ℤ) - y.val.val
      let b : ℤ := (x.val.val : ℤ) + y.val.val
      have hab : ((p^k : ℕ) : ℤ) ∣ a*b := by
        have he : a*b = ((x.val.val : ℤ)^2 - d) - ((y.val.val : ℤ)^2 - d) := by
          dsimp [a, b]
          ring
        rw [he]
        exact Int.dvd_sub (root_dvd x) (root_dvd y)
      have hh : ((p^l : ℕ) : ℤ) ∣ a ∨ ((p^l : ℕ) : ℤ) ∣ b := by
        by_cases ha : ((p^(v+1) : ℕ) : ℤ) ∣ a
        · left
          have hb : ¬ ((p^(v+1) : ℕ) : ℤ) ∣ b := by
            intro hb
            apply hnot
            have he : 2 * (x.val.val : ℤ) = a + b := by
              dsimp [a, b]
              ring
            rw [he]
            exact Int.dvd_add ha hb
          exact pow_dvd_other hp hb (by simpa [mul_comm] using hab)
        · exact Or.inr (pow_dvd_other hp ha hab)
      rcases hh with ha | hb
      · apply mem_insert.mpr
        left
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ha
        dsimp [a] at h
        push_cast at h
        exact sub_eq_zero.mp h
      · apply mem_insert_of_mem
        apply mem_singleton.2
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hb
        dsimp [b] at h
        push_cast at h
        exact eq_neg_of_add_eq_zero_left h
    have hc : U.card ≤ 2 := by
      simpa [U] using (card_insert_le (s := ({-(y.val.val : ZMod (p^l))} : Finset _))
        (a := (y.val.val : ZMod (p^l))))
    have he : k-l = v := by dsimp [l]; omega
    calc
      rootCount d (p^k) ≤ U.card * p^(k-l) := residue_bound hp.ne_zero (Nat.sub_le _ _) U hu
      _ ≤ 2 * p^(k-l) := Nat.mul_le_mul_right _ hc
      _ = _ := by rw [he]; dsimp [v]; rw [pow_add, extra_pow]; ac_rfl
  · let : IsEmpty (Roots d (p^k)) := not_nonempty_iff.mp hR
    simp [rootCount]


private def localWeight (d p j : ℕ) : ℕ :=
  let r := d.factorization p / 2
  if (j % 2 = 0 ∧ j ≤ 2*r) ∨ j = 2*r+1 then p^(j/2) else 0

private theorem localWeight_zero (d p : ℕ) : localWeight d p 0 = 1 := by
  simp [localWeight]

private def weight (d : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (localWeight d), by simp⟩

private def bound (d : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta * weight d

private theorem weight_mul (d : ℕ) : (weight d).IsMultiplicative := by
  refine ⟨by simp [weight], ?_⟩
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · simp [weight]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [weight]
  simpa only [weight, ArithmeticFunction.coe_mk, if_neg ha, if_neg hb,
    if_neg (mul_ne_zero ha hb), Nat.factorization_mul_of_coprime hab] using
    Finsupp.prod_add_index_of_disjoint hab.disjoint_primeFactors (localWeight d)

private theorem weight_pow {d p j : ℕ} (hp : p.Prime) :
    weight d (p^j) = localWeight d p j := by
  simp [weight, hp.ne_zero, hp.factorization_pow, Finsupp.prod_single_index,
    localWeight_zero]

private theorem root_mul {d a b : ℕ} (h : a.Coprime b) :
    rootCount d (a*b) = rootCount d a * rootCount d b := by
  let e := ZMod.chineseRemainder h
  have H (x : ZMod (a*b)) : x^2 = (d : ZMod (a*b)) ↔
      (e x).1^2 = (d : ZMod a) ∧ (e x).2^2 = (d : ZMod b) := by
    rw [← e.injective.eq_iff]
    simp only [map_pow, map_natCast, Prod.ext_iff]
    rfl
  let E : Roots d (a*b) ≃ Roots d a × Roots d b :=
    { toFun := fun x => (⟨(e x.val).1, ((H x.val).1 x.property).1⟩,
        ⟨(e x.val).2, ((H x.val).1 x.property).2⟩)
      invFun := fun y => ⟨e.symm (y.1.val, y.2.val), (H _).2 (by
        rw [e.apply_symm_apply]
        exact ⟨y.1.property, y.2.property⟩)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => by
        apply Prod.ext <;> apply Subtype.ext
        · exact congrArg Prod.fst (e.apply_symm_apply (y.1.val, y.2.val))
        · exact congrArg Prod.snd (e.apply_symm_apply (y.1.val, y.2.val)) }
  exact (Nat.card_congr E).trans (Nat.card_prod _ _)

private theorem bound_pow {d p k : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    rootCount d (p^k) ≤ (if p = 2 then 2 else 1) * bound d (p^k) := by
  have hh : bound d (p^k) = ∑ j ∈ range (k+1), localWeight d p j := by
    simp only [bound, ArithmeticFunction.zeta_mul_apply, Nat.sum_divisors_prime_pow hp,
      weight_pow hp]
  let r := d.factorization p / 2
  have hlo (j : ℕ) (hj : j ≤ r) : localWeight d p (2*j) = p^j := by
    dsimp [localWeight, r] at *
    rw [if_pos (Or.inl ⟨by omega, by omega⟩)]
    congr 1
    omega
  by_cases hk : k ≤ d.factorization p
  · have hs : p^(k/2) ≤ bound d (p^k) := by
      rw [hh, ← hlo (k/2) (by dsimp [r]; omega)]
      exact single_le_sum (f := localWeight d p) (fun _ _ => Nat.zero_le _) (by
        simp only [mem_range]; omega)
    exact (root_low hp hd hk).trans (by split <;> omega)
  · have ht : localWeight d p (2*r+1) = p^r := by
      change (if ((2*r+1) % 2 = 0 ∧ 2*r+1 ≤ 2*r) ∨ 2*r+1 = 2*r+1
        then p^((2*r+1)/2) else 0) = _
      rw [if_pos (Or.inr rfl)]
      congr 1
      omega
    have hs : 2 * p^r ≤ bound d (p^k) := by
      rw [hh]
      calc
        2 * p^r = ∑ j ∈ ({2*r, 2*r+1} : Finset ℕ), localWeight d p j := by
          rw [sum_insert (by simp), sum_singleton, hlo r le_rfl, ht]
          omega
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
          simp only [insert_subset_iff, singleton_subset_iff, mem_range]
          dsimp [r]
          omega) (fun _ _ _ => Nat.zero_le _)
    exact (root_high hp hd (by omega)).trans (Nat.mul_le_mul_left _ hs)

private theorem root_bound {d : ℕ} (hd : d ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    rootCount d n ≤ 2 * bound d n := by
  suffices H : rootCount d n ≤ (if 2 ∣ n then 2 else 1) * bound d n by
    have h := H
    split at h <;> omega
  have hB : (bound d).IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.mul (weight_mul d)
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one =>
    have h : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
    let := rootsFintype d 1
    let : Subsingleton (Roots d 1) := by unfold Roots; infer_instance
    simpa [hB.1, rootCount, Nat.card_eq_fintype_card] using ((Fintype.card_le_one_iff_subsingleton (α := Roots d 1)).2 inferInstance)
  | prime_pow p k hp hk =>
    have H : 2 ∣ p^k ↔ p = 2 := by
      exact ⟨fun h => ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow h)).symm, fun h => by subst p; exact dvd_pow_self 2 hk.ne'⟩
    simpa only [H] using bound_pow (d := d) (k := k) hp hd
  | coprime a b ha hb hab ia ib =>
    rw [root_mul hab, hB.2 hab]
    have H : (if 2 ∣ a then 2 else 1) * (if 2 ∣ b then 2 else 1) =
        (if 2 ∣ a*b then 2 else 1) := by
      simp only [Nat.prime_two.dvd_mul]
      by_cases h₁ : 2 ∣ a <;> by_cases h₂ : 2 ∣ b <;> simp [h₁, h₂]
      have hg := Nat.dvd_gcd h₁ h₂
      change a.gcd b = 1 at hab
      rw [hab] at hg
      omega
    calc
      _ ≤ _ := Nat.mul_le_mul (ia (by omega)) (ib (by omega))
      _ = _ := by rw [← H]; ac_rfl


private def compress (q : ℕ) : ℕ :=
  q.factorization.prod fun p j => p^((j+1)/2)

private theorem compress_pos (q : ℕ) : 0 < compress q := by
  change 0 < ∏ p ∈ q.primeFactors, p^((q.factorization p+1)/2)
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private theorem compress_factorization (q p : ℕ) :
    (compress q).factorization p = (q.factorization p+1)/2 := by
  classical
  change (∏ j ∈ q.primeFactors, j^((q.factorization j+1)/2)).factorization p = _
  rw [Nat.factorization_prod_apply (S := q.primeFactors)
    (g := fun j => j^((q.factorization j+1)/2)) (fun x hx =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hx).ne_zero)]
  rw [Finset.sum_eq_single p]
  · by_cases hp : p.Prime
    · simp [hp.factorization_pow]
    · rw [Nat.factorization_eq_zero_of_not_prime q hp]
      norm_num
  · intro j hj hjp
    simp [(Nat.prime_of_mem_primeFactors hj).factorization_pow, Ne.symm hjp]
  · intro hp
    change p ∉ q.factorization.support at hp
    have hz : q.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hz]

private theorem admissible {d q : ℕ} (h : weight d q ≠ 0) (p : ℕ) :
    (q.factorization p % 2 = 0 ∧ q.factorization p ≤ 2*(d.factorization p/2)) ∨
      q.factorization p = 2*(d.factorization p/2)+1 := by
  by_cases hp : p ∈ q.factorization.support
  · have hh : localWeight d p (q.factorization p) ≠ 0 := by
      have hq : q ≠ 0 := by
        intro he
        simp [he, weight] at h
      have hz : q.factorization.prod (localWeight d) ≠ 0 := by simpa [weight, hq] using h
      exact (Finset.prod_ne_zero_iff.mp hz) p hp
    by_contra ht
    exact hh (if_neg ht)
  · simp [Finsupp.notMem_support_iff.mp hp]

private theorem compress_injective {d a b : ℕ} (ha : weight d a ≠ 0)
    (hb : weight d b ≠ 0) (h : compress a = compress b) : a = b := by
  have ha₀ : a ≠ 0 := by intro he; simp [he, weight] at ha
  have hb₀ : b ≠ 0 := by intro he; simp [he, weight] at hb
  apply Nat.eq_of_factorization_eq ha₀ hb₀
  intro p
  have h' := congrArg (fun q : ℕ => q.factorization p) h
  simp only [compress_factorization] at h'
  have ha' := admissible ha p
  have hb' := admissible hb p
  omega

private theorem weight_compress {d q : ℕ} (hq : weight d q ≠ 0) :
    weight d q * compress q = q := by
  have hq₀ : q ≠ 0 := by intro he; simp [he, weight] at hq
  rw [show weight d q = q.factorization.prod (localWeight d) by simp [weight, hq₀],
    compress, ← Finsupp.prod_mul]
  refine Eq.trans ?_ (Nat.prod_factorization_pow_eq_self hq₀)
  apply Finsupp.prod_congr
  intro p hp
  have h := admissible hq p
  rw [localWeight, if_pos h, ← pow_add]
  congr 1
  omega

private theorem multiples_card (N q : ℕ) :
    ((Icc 1 N).filter (fun n => q ∣ n)).card ≤ N/q := by
  calc
    _ ≤ (Icc 1 (N/q)).card := by
      refine card_le_card_of_injOn (fun n => n / q) ?_ ?_
      · intro n hn
        simp only [mem_coe, mem_filter, mem_Icc] at hn ⊢
        have h := Nat.div_mul_cancel hn.2
        refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
        apply Nat.pos_of_ne_zero
        intro he
        simp [he] at h
        omega
      · intro a ha b hb he
        simp only [mem_coe, mem_filter, mem_Icc] at ha hb
        change a / q = b / q at he
        exact (Nat.div_mul_cancel ha.2).symm.trans
          ((congrArg (fun t : ℕ => t*q) he).trans (Nat.div_mul_cancel hb.2))
    _ = _ := by simp

private theorem sum_bound (d N : ℕ) :
    (∑ n ∈ Icc 1 N, (bound d n : ℝ)) ≤
      (N : ℝ) * (harmonic N : ℝ) := by
  classical
  let T := Icc 1 N
  let V := T.filter (fun q => weight d q ≠ 0)
  have he (n : ℕ) (hn : n ∈ T) :
      (bound d n : ℝ) = ∑ q ∈ V, if q ∣ n then (weight d q : ℝ) else 0 := by
    have hn' := mem_Icc.mp hn
    simp only [bound, ArithmeticFunction.zeta_mul_apply, Nat.cast_sum]
    rw [← Finset.sum_filter]
    refine (sum_subset (s₂ := n.divisors) ?_ ?_).symm
    · intro q hq
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, by omega⟩
    · intro q hq hnot
      obtain ⟨hdiv, hnzero⟩ := Nat.mem_divisors.mp hq
      have hmem : q ∈ T := mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hdiv (by omega), (Nat.le_of_dvd (by omega) hdiv).trans hn'.2⟩
      by_contra hnz
      exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨hmem, by exact_mod_cast hnz⟩, hdiv⟩)
  have H (q : ℕ) (hq : q ∈ V) :
      (∑ n ∈ T, if q ∣ n then (weight d q : ℝ) else 0) ≤ (N : ℝ) * (compress q : ℝ)⁻¹ := by
    have hc : (0 : ℝ) < compress q := by exact_mod_cast compress_pos q
    have hw : (weight d q : ℝ) * compress q = q := by
      exact_mod_cast weight_compress (mem_filter.mp hq).2
    have hm : (((T.filter (fun n => q ∣ n)).card : ℕ) : ℝ) * q ≤ N := by
      exact_mod_cast (Nat.mul_le_mul_right q (multiples_card N q)).trans (Nat.div_mul_le_self N q)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply (le_div_iff₀ hc).2
    rw [mul_assoc, hw]
    exact hm
  have hsub : V.image compress ⊆ T := by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hm
    have hw := (mem_filter.mp hq).2
    have hb := (mem_Icc.mp (mem_filter.mp hq).1).2
    have h := weight_compress hw
    exact mem_Icc.mpr ⟨compress_pos q, (show compress q ≤ q from
      calc
        compress q ≤ weight d q * compress q := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hw)
        _ = q := h).trans hb⟩
  have hi : Set.InjOn compress V := by
    intro a ha b hb hab
    exact compress_injective (mem_filter.mp ha).2 (mem_filter.mp hb).2 hab
  change (∑ n ∈ T, (bound d n : ℝ)) ≤ _
  calc
    _ = ∑ q ∈ V, ∑ n ∈ T, if q ∣ n then (weight d q : ℝ) else 0 := by
      rw [← sum_comm]
      exact sum_congr rfl he
    _ ≤ ∑ q ∈ V, (N : ℝ) * (compress q : ℝ)⁻¹ := sum_le_sum H
    _ = ∑ m ∈ V.image compress, (N : ℝ) * (m : ℝ)⁻¹ := by
      rw [sum_image (s := V) (g := compress) (f := fun m : ℕ => (N : ℝ) * (m : ℝ)⁻¹) hi]
    _ ≤ ∑ m ∈ T, (N : ℝ) * (m : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = _ := by simp only [T, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, mul_sum]


private abbrev Form := ℤ × ℤ × ℤ

private def modulus (f : Form) := 2 * f.1.natAbs

private theorem positive_geometry {d : ℕ} {a b c : ℤ} (ha : 0 < a) (hc : c < 0)
    (hdisc : b^2 - 4*a*c = d) (hred : |a+c| < b) :
    a.natAbs ≤ d.sqrt ∧ (d : ℤ) < (b + (2*a.natAbs : ℕ))^2 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hred
  have H := mul_pos (show 0 < b - (a+c) by omega) (show 0 < b+(a+c) by omega)
  have J := mul_pos ha (show 0 < b+(a+c) by omega)
  have K := mul_pos (neg_pos.mpr hc) (show 0 < -c+2*a by omega)
  rw [Nat.le_sqrt]
  constructor
  · have h : (a.natAbs : ℤ)*(a.natAbs : ℤ) ≤ d := by
      rw [Int.natAbs_of_nonneg ha.le]
      nlinarith
    exact_mod_cast h
  · push_cast
    rw [abs_of_pos ha]
    nlinarith

private theorem geometry {d : ℕ} {f : Form} (hf : S_mo_264315.IsReducedForm d f) :
    modulus f ∈ Icc 1 (2 * d.sqrt) ∧
    0 < f.2.1 ∧ f.2.1^2 < (d : ℤ) ∧ (d : ℤ) < (f.2.1 + (modulus f : ℤ))^2 := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨hdisc, hac, hred, _⟩ := hf
  change b^2 - 4*a*c = (d : ℤ) at hdisc
  change a*c < 0 at hac
  change |a+c| < b at hred
  have ha₀ : a ≠ 0 := by
    intro he
    simp [he] at hac
  have haabs : 0 < a.natAbs := by simpa using ha₀
  have hg : a.natAbs ≤ d.sqrt ∧ (d : ℤ) < (b + (2*a.natAbs : ℕ))^2 := by
    rcases (mul_neg_iff.mp hac) with hh | hh
    · exact positive_geometry hh.1 hh.2 hdisc hred
    · have h₁ : b^2 - 4*(-a)*(-c) = (d : ℤ) := by linarith
      have h₂ : |(-a)+(-c)| < b := by rw [← neg_add, abs_neg]; exact hred
      simpa only [Int.natAbs_neg] using positive_geometry (neg_pos.mpr hh.1)
        (neg_neg_of_pos hh.2) h₁ h₂
  exact ⟨mem_Icc.mpr ⟨by change 1 ≤ 2*a.natAbs; omega, Nat.mul_le_mul_left 2 hg.1⟩,
    lt_of_le_of_lt (abs_nonneg _) hred, by nlinarith, hg.2⟩

private theorem square_lt_shift {u v n D : ℤ} (hu : 0 < u) (hv : 0 < v) (hn : 0 ≤ n)
    (h₁ : u^2 < D) (h₂ : D < (v+n)^2) : u < v+n := by
  by_contra! h
  have H := mul_nonneg (show 0 ≤ u-(v+n) by omega) (show 0 ≤ u+(v+n) by omega)
  nlinarith

private theorem fiber_bound (d n : ℕ) (hn : n ≠ 0) (S : Finset Form)
    (hS : ∀ f ∈ S, S_mo_264315.IsReducedForm d f) :
    (S.filter (fun f => modulus f = n)).card ≤ 2 * rootCount d n := by
  classical
  let : NeZero n := ⟨hn⟩
  let := rootsFintype d n
  let X := S.filter (fun f => modulus f = n)
  have hx (f : X) : modulus f.val = n := (mem_filter.mp f.property).2
  have hr (f : X) := hS f.val (mem_filter.mp f.property).1
  let F (f : X) : Bool × Roots d n :=
    (decide (0 < f.val.1), ⟨(f.val.2.1 : ZMod n), by
      have hd : f.val.2.1^2 - (d : ℤ) = 4*f.val.1*f.val.2.2 := by
        have h := (hr f).1
        linarith
      have hdiv : (n : ℤ) ∣ 2*f.val.1 := by
        rw [← hx f]
        change (((2*f.val.1.natAbs : ℕ)) : ℤ) ∣ 2*f.val.1
        push_cast
        exact mul_dvd_mul_left 2 (Int.natAbs_dvd_natAbs.mp (by simp))
      have hdvd : (n : ℤ) ∣ f.val.2.1^2 - d := by
        rw [hd, show 4*f.val.1*f.val.2.2 = (2*f.val.1)*(2*f.val.2.2) by ring]
        exact dvd_mul_of_dvd_left hdiv _
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
      push_cast at h
      exact sub_eq_zero.mp h⟩)
  have hF : Function.Injective F := by
    intro f g h
    have Hf := (geometry (hr f)).2
    have Hg := (geometry (hr g)).2
    rw [hx f] at Hf
    rw [hx g] at Hg
    have he : (f.val.2.1 : ZMod n) = (g.val.2.1 : ZMod n) :=
      congrArg (fun t : Bool × Roots d n => t.2.val) h
    have hd := ((ZMod.intCast_eq_intCast_iff _ _ _).1 he).dvd
    have h₁ := square_lt_shift Hf.1 Hg.1 (Int.natCast_nonneg n) Hf.2.1 Hg.2.2
    have h₂ := square_lt_shift Hg.1 Hf.1 (Int.natCast_nonneg n) Hg.2.1 Hf.2.2
    have hsmall : (g.val.2.1 - f.val.2.1).natAbs < (n : ℤ).natAbs := by
      by_cases hh : 0 ≤ g.val.2.1 - f.val.2.1
      · exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hh (by omega)
      · rw [← Int.natAbs_neg (g.val.2.1 - f.val.2.1)]
        exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
    have hb : f.val.2.1 = g.val.2.1 := by
      have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsmall
      omega
    have haabs : f.val.1.natAbs = g.val.1.natAbs := by
      have hm := (hx f).trans (hx g).symm
      change 2*f.val.1.natAbs = 2*g.val.1.natAbs at hm
      omega
    have hs : (0 < f.val.1) ↔ (0 < g.val.1) := by
      have hs' : decide (0 < f.val.1) = decide (0 < g.val.1) := congrArg Prod.fst h
      simpa only [decide_eq_decide] using hs'
    have ha : f.val.1 = g.val.1 := by
      rcases Int.natAbs_eq_natAbs_iff.mp haabs with h' | h'
      · exact h'
      · by_cases hf : 0 < f.val.1
        · have hg := hs.mp hf
          omega
        · have hg := mt hs.mpr hf
          omega
    have hc : f.val.2.2 = g.val.2.2 := by
      have hd₁ := (hr f).1
      have hd₂ := (hr g).1
      rw [ha, hb] at hd₁
      have hz : (4*g.val.1)*(f.val.2.2-g.val.2.2) = 0 := by linarith
      rcases mul_eq_zero.mp hz with hz | hz
      · have : g.val.1 = 0 := by omega
        have hm := hx g
        simp [modulus, this] at hm
        exact (hn hm.symm).elim
      · omega
    exact Subtype.ext (Prod.ext ha (Prod.ext hb hc))
  simpa [X, rootCount, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective F hF

private theorem forms_bound (d : ℕ) (hd : d ≠ 0) (S : Finset Form)
    (hS : ∀ f ∈ S, S_mo_264315.IsReducedForm d f) :
    (S.card : ℝ) ≤ 4 * (2*d.sqrt : ℕ) * (harmonic (2*d.sqrt) : ℝ) := by
  classical
  let N := 2*d.sqrt
  let T := Icc 1 N
  have hmap : Set.MapsTo modulus ↑S ↑T := fun f hf => (geometry (hS f hf)).1
  have hc : S.card ≤ ∑ n ∈ T, 4 * bound d n := by
    rw [card_eq_sum_card_fiberwise hmap]
    apply sum_le_sum
    intro n hn
    have hn' : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    exact (fiber_bound d n hn' S hS).trans (by have := root_bound hd n hn'; omega)
  have hcast : (S.card : ℝ) ≤ ∑ n ∈ T, 4 * (bound d n : ℝ) := by exact_mod_cast hc
  rw [← mul_sum] at hcast
  exact hcast.trans (by
    simpa [N, T, mul_assoc] using mul_le_mul_of_nonneg_left (sum_bound d N) (by norm_num : (0 : ℝ) ≤ 4))

theorem final_bound (d : ℕ) (hd : 2 ≤ d) (S : Finset Form)
    (hS : ∀ f ∈ S, S_mo_264315.IsReducedForm d f) :
    (S.card : ℝ) ≤ 32 * Real.sqrt d * Real.log d := by
  let N := 2*d.sqrt
  have hN : 0 < N := by
    have := Nat.sqrt_pos.mpr (show 0 < d by omega)
    dsimp [N]
    omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd'
  have hone : (1 : ℝ) ≤ 2 * Real.log d := by
    linarith [Real.log_two_gt_d9]
  have hsqrt : (d.sqrt : ℝ) ≤ Real.sqrt d := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    rw [pow_two]
    exact_mod_cast (Nat.le_sqrt.mp (le_refl d.sqrt))
  have hN' : (N : ℝ) ≤ 2 * Real.sqrt d := by
    dsimp [N]
    push_cast
    linarith
  have hNd : (N : ℝ) ≤ 2 * d := by
    dsimp [N]
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sqrt_le_self d)
  have hh : (harmonic N : ℝ) ≤ 4 * Real.log d := by
    refine (harmonic_le_one_add_log N).trans ?_
    have h := Real.log_le_log (by exact_mod_cast hN) hNd
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    linarith
  calc
    _ ≤ 4 * (N : ℝ) * (harmonic N : ℝ) := forms_bound d (by omega) S hS
    _ ≤ (4 * (2 * Real.sqrt d)) * (4 * Real.log d) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hN' (by norm_num)) hh
      · rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        exact sum_nonneg (fun _ _ => by positivity)
      · positivity
    _ = _ := by ring

end OMA.Mo264315Aux

theorem OMA.solution : type_of% @OMA.S_mo_264315.main := by
  refine ⟨32, ?_⟩
  intro d hd _ S hS
  exact OMA.Mo264315Aux.final_bound d hd S hS
