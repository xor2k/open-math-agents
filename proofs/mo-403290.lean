import OMAStatements.S_mo_403290
import Mathlib

open OMA.S_mo_403290 ArithmeticFunction Finset Function
namespace Cox

lemma cycles {X : Type} (f : X → X) (h : ℕ) (hp : 0 < h)
    (s : Finset X) (hs : ∀ x ∈ s, minimalPeriod f x = h)
    (hc : ∀ x ∈ s, f x ∈ s) : h ∣ s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    let t := (range h).image fun i => f^[i] x
    have ht : t.card = h := by
      unfold t
      rw [card_image_of_injOn, card_range]
      simpa [hs x hx] using (iterate_injOn_Iio_minimalPeriod (f := f) (x := x))
    have sub : t ⊆ s := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact (show Set.MapsTo f (↑s) (↑s) from fun {z} hz => hc z hz).iterate i hx
    have small : s \ t ⊂ s := by
      refine ⟨sdiff_subset, fun e => ?_⟩
      exact (mem_sdiff.mp (e hx)).2 (mem_image.mpr ⟨0,mem_range.mpr hp,rfl⟩)
    have recu := ih _ small (fun y hy => hs y (mem_sdiff.mp hy).1)
    rw [← card_sdiff_add_card_eq_card sub, ht]
    refine dvd_add (recu ?_) (dvd_refl _)
    intro y hy
    obtain ⟨ys,yt⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨hc y ys, fun e => yt ?_⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp e
    have ey : f^[h - 1] (f y) = y := by
      rw [← iterate_succ_apply, show (h-1).succ = h by omega, ← hs y ys,
        iterate_minimalPeriod]
    refine mem_image.mpr ⟨(h-1+i) % h, mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
    rw [← hs x hx, iterate_mod_minimalPeriod_eq, hs x hx, iterate_add_apply, hi, ey]

lemma fixed (M : ℕ) [NeZero M] (a : ℤ) (k : ℕ) :
    (coxeterFixedSet M a k).card = Nat.gcd (a ^ k - 1).natAbs M := by
  classical
  let z := a ^ k - 1
  have E (x : ZMod M) : ((a : ZMod M)^k - 1) * x = 0 ↔
      x ∈ (nsmulAddMonoidHom (α := ZMod M) z.natAbs).ker := by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul,
      ← Int.cast_natCast, Int.natCast_natAbs]
    rcases le_total 0 z with h|h
    · simp [abs_of_nonneg h, z]
    · rw [abs_of_nonpos h]
      rw [Int.cast_neg, neg_mul, neg_eq_zero]
      simp [z]
  unfold coxeterFixedSet
  simp_rw [E]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card, Nat.gcd_comm]

lemma uniform (M : ℕ) [NeZero M] (a : ℤ) (h : ℕ) (hp : 1 ≤ h)
    (ha : (a : ZMod M)^h = 1) :
    ((coxeterRegularSet M a h).card : ℤ) =
      ∑ d ∈ h.divisors, moebius d * (Nat.gcd (a ^ (h/d) - 1).natAbs M : ℤ) ∧
    h ∣ (coxeterRegularSet M a h).card := by
  classical
  let f := fun x : ZMod M => (a : ZMod M) * x
  let p := minimalPeriod f
  have E (k : ℕ) (x : ZMod M) : ((a : ZMod M)^k - 1) * x = 0 ↔ p x ∣ k := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact (show (a : ZMod M)^k * x = x ↔ IsPeriodicPt f k x by
      simp [IsPeriodicPt, IsFixedPt, f, mul_left_iterate]).trans isPeriodicPt_iff_minimalPeriod_dvd
  have D (x) : p x ∣ h := (E h x).mp (by simp [ha])
  have R : coxeterRegularSet M a h = univ.filter (fun x => p x = h) := by
    ext x
    simp only [coxeterRegularSet, mem_filter, mem_univ, true_and, mem_range, ne_eq, E]
    constructor
    · intro H
      exact le_antisymm (Nat.le_of_dvd hp (D x)) (le_of_not_gt fun l =>
        H _ l (Nat.pos_of_dvd_of_pos (D x) hp) (dvd_refl _))
    · intro e k l pos d
      exact l.not_ge (e ▸ Nat.le_of_dvd pos d : h ≤ k)
  rw [R]
  refine ⟨?_, cycles f h hp _ (fun x hx => (mem_filter.mp hx).2) ?_⟩
  · let F := fun i => ((univ.filter fun x => p x = i).card : ℤ)
    let G := fun i => (Nat.gcd (a^i-1).natAbs M : ℤ)
    have S : ∀ n > 0, ∑ i ∈ n.divisors, F i = G n := by
      intro n hn
      unfold G
      rw [← fixed]
      let s := coxeterFixedSet M a n
      have A (x) : x ∈ s ↔ p x ∣ n := by simp [s, coxeterFixedSet, E]
      have B : ∀ x ∈ s, p x ∈ n.divisors :=
        fun x hx => Nat.mem_divisors.mpr ⟨(A x).mp hx, hn.ne'⟩
      have T := sum_fiberwise_of_maps_to B (fun _ => (1 : ℤ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at T
      refine Eq.trans (sum_congr rfl ?_) T
      intro i hi
      have L : (univ.filter fun x => p x = i) = s.filter (fun x => p x = i) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, A]
        exact ⟨fun e => ⟨e.symm ▸ (Nat.mem_divisors.mp hi).1,e⟩, And.right⟩
      unfold F
      rw [L]
    have U := (sum_eq_iff_sum_mul_moebius_eq.mp S h hp).symm
    simp only [Int.cast_id] at U
    rw [Nat.sum_divisorsAntidiagonal (fun d i => (↑(moebius d) : ℤ) * G i)] at U
    simpa [F,G] using U
  · intro x hx
    have H : x ∈ periodicPts f := ⟨h,hp,isPeriodicPt_iff_minimalPeriod_dvd.mpr (D x)⟩
    exact mem_filter.mpr ⟨mem_univ _, (minimalPeriod_apply H).trans (mem_filter.mp hx).2⟩

lemma pos {q : ℕ} (hq : 2 ≤ q) (i : ℕ) : 1 ≤ q^i :=
  Nat.one_le_pow i q (by omega)

lemma countNat {q M n : ℕ} [NeZero M] (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hd : M ∣ q^n - 1) :
    ((coxeterRegularSet M q n).card : ℤ) =
      ∑ d ∈ n.divisors, moebius d * (Nat.gcd (q^(n/d)-1) M : ℤ) := by
  have H : ((q : ℤ) : ZMod M)^n = 1 := by
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub (pos hq n), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at e
    simpa using e
  rw [(uniform M q n hn H).1]
  refine sum_congr rfl fun d _ => ?_
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ℤ), ← Nat.cast_sub (pos hq _), Int.natAbs_natCast]

lemma muZero {n : ℕ} (hn : 2 ≤ n) : ∑ d ∈ n.divisors, moebius d = 0 := by
  rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply, if_neg (by omega)]

lemma gl (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) [NeZero (q^n-1)] :
    ((coxeterRegularSet (q^n-1) q n).card : ℤ) = irredPolyCountNum q n := by
  rw [countNat hq (by omega) (dvd_refl _), irredPolyCountNum]
  conv_rhs => rw [← sub_zero (∑ _ ∈ _, _), ← muZero hn, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.gcd_eq_left (Nat.pow_sub_one_dvd_pow_sub_one q
    (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1)), Nat.cast_sub (pos hq _),
    Nat.cast_pow, Nat.cast_one, mul_sub, mul_one]

lemma pgcd (q n : ℕ) (hq : 2 ≤ q) (_hn : 1 ≤ n) (k : ℕ) (hk : k ∣ n) :
    Nat.gcd (q^k-1) ((q^n-1)/(q-1)) =
      (q^k-1)/(q-1) * Nat.gcd (q-1) (n/k) := by
  let s := ∑ i ∈ range (n/k), (q^k)^i
  let t := (q^k-1)/(q-1)
  have D : q-1 ∣ q^k-1 := by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd k)
  have A : t * (q-1) = q^k-1 := Nat.div_mul_cancel D
  have B : (q^n-1)/(q-1) = t*s := by
    apply Nat.div_eq_of_eq_mul_left (by omega : 0 < q-1)
    rw [mul_right_comm, A, mul_comm, show s * (q^k-1) = q^n-1 by
      unfold s
      rw [geom_sum_mul_of_one_le (pos hq k), ← pow_mul, Nat.mul_div_cancel' hk]]
  have C : s ≡ n/k [MOD q-1] := by
    have P := ((Nat.modEq_iff_dvd' (pos hq k)).mpr D).symm
    simpa [s] using (Nat.ModEq.sum (s := range (n/k)) (fun i _ => P.pow i))
  rw [B, ← A, Nat.gcd_mul_left, Nat.gcd_comm (q-1) s, C.gcd_eq, Nat.gcd_comm (n/k)]
  rw [A]

lemma pgl (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero ((q^n-1)/(q-1))] :
    ((coxeterRegularSet ((q^n-1)/(q-1)) q n).card : ℤ) =
      ∑ d ∈ n.divisors, moebius d *
        (((q^(n/d)-1)/(q-1) * Nat.gcd (q-1) d : ℕ) : ℤ) := by
  have D : q-1 ∣ q^n-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd n)
  rw [countNat hq hn (Nat.div_dvd_of_dvd D)]
  refine sum_congr rfl fun d hd => ?_
  have H := (Nat.mem_divisors.mp hd).1
  rw [pgcd q n hq hn _ (Nat.div_dvd_of_dvd H), Nat.div_div_self H (by omega)]

lemma two (q : ℕ) (hq : 2 ≤ q) [NeZero ((q^2-1)/(q-1))] :
    (coxeterRegularSet ((q^2-1)/(q-1)) q 2).card / 2 =
      if q % 2 = 0 then q / 2 else (q-1)/2 := by
  have Q : (q^2-1)/(q-1) = q+1 := by
    apply Nat.div_eq_of_eq_mul_left (by omega : 0 < q-1)
    rw [Nat.add_mul, one_mul, Nat.mul_sub, mul_one, sq]
    have := Nat.le_mul_self q
    omega
  have E := pgl q 2 hq (by decide)
  rw [show Nat.divisors 2 = {1,2} by decide, sum_pair (by decide : (1:ℕ) ≠ 2),
    moebius_apply_prime Nat.prime_two] at E
  norm_num [Q, Nat.div_self (by omega : 0 < q-1)] at E
  rw [Nat.gcd_comm, Nat.gcd_rec] at E
  split
  · rw [show (q-1)%2 = 1 by omega] at E
    norm_num at E
    omega
  · rw [show (q-1)%2 = 0 by omega] at E
    norm_num at E
    omega

lemma unitary (q n : ℕ) (_hq : 2 ≤ q) (hn : 3 ≤ n) (ho : n%2 = 1)
    [NeZero (q^n+1)] :
    ((coxeterRegularSet (q^n+1) (-(q:ℤ)) n).card : ℤ) = irredPolyCountNum q n := by
  have H : (Int.cast (-(q:ℤ)) : ZMod (q^n+1))^n = 1 := by
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl (q^n+1))
    push_cast at e ⊢
    rw [(Nat.odd_iff.mpr ho).neg_pow]
    linear_combination -e
  rw [(uniform _ _ _ (by omega : 1 ≤ n) H).1, irredPolyCountNum]
  conv_rhs => rw [← add_zero (∑ _ ∈ _, _), ← muZero (by omega : 2 ≤ n), ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have D := (Nat.mem_divisors.mp hd).1
  have N := Nat.div_mul_cancel D
  have O : Odd (n/d) ∧ Odd d := by rw [← Nat.odd_mul, N, Nat.odd_iff]; exact ho
  have L : q^(n/d)+1 ∣ q^n+1 := by
    have T := O.2.add_dvd_pow_add_pow ((q:ℤ)^(n/d)) 1
    rw [← pow_mul, N, one_pow] at T
    exact_mod_cast T
  rw [O.1.neg_pow, show -(q:ℤ)^(n/d)-1 = -((q:ℤ)^(n/d)+1) by ring,
    Int.natAbs_neg, ← Nat.cast_pow, ← Nat.cast_succ, Int.natAbs_natCast, Nat.gcd_eq_left L]
  push_cast
  ring

lemma squareDvd (x : ℕ) (hx : 1 ≤ x) : x+1 ∣ x^2-1 := by
  refine ⟨x-1, ?_⟩
  rw [Nat.add_mul, one_mul, Nat.mul_sub, mul_one, sq]
  have := Nat.le_mul_self x
  omega

lemma smallG {q n k : ℕ} (hq : 2 ≤ q) (hk : 0 < k) (D : k ∣ n) :
    Nat.gcd (q^k-1) (q^n+1) = Nat.gcd (q-1) 2 := by
  have P := (Nat.modEq_iff_dvd' (pos hq n)).mpr (Nat.pow_sub_one_dvd_pow_sub_one q D)
  rw [Nat.gcd_comm, (P.symm.add_right 1).gcd_eq, Nat.gcd_comm]
  have T : q^k ≡ q [MOD 2] := by
    rcases Nat.mod_two_eq_zero_or_one q with e|e
    · have h : q ≡ 0 [MOD 2] := e
      exact (h.pow k).trans (by rw [zero_pow hk.ne']; exact h.symm)
    · have h : q ≡ 1 [MOD 2] := e
      exact (h.pow k).trans (by rw [one_pow]; exact h.symm)
  exact (Nat.ModEq.sub (pos hq k) (by omega : 1 ≤ q) T (Nat.ModEq.refl 1)).gcd_eq

lemma largeG {q n l d : ℕ} (hq : 2 ≤ q) (N : n = l*d) (O : Odd d) :
    Nat.gcd (q^(2*l)-1) (q^n+1) = q^l+1 := by
  obtain ⟨e,he⟩ := O
  have E : n = 2*l*e + l := by rw [N,he]; ring
  have P : q^(2*l) ≡ 1 [MOD q^(2*l)-1] :=
    ((Nat.modEq_iff_dvd' (pos hq _)).mpr (dvd_refl _)).symm
  have T : q^n ≡ q^l [MOD q^(2*l)-1] := by
    rw [E, pow_add, pow_mul q (2*l) e]
    simpa using (P.pow e).mul_right (q^l)
  rw [Nat.gcd_comm, (T.add_right 1).gcd_eq, Nat.gcd_eq_left]
  rw [mul_comm 2, pow_mul]
  exact squareDvd _ (pos hq l)

lemma splitG (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (k : ℕ) (hk : k ∣ 2*n) :
    Nat.gcd (q^k-1) (q^n+1) =
      if k ∣ n then Nat.gcd (q-1) 2 else q^(k/2)+1 := by
  have kp := Nat.pos_of_dvd_of_pos hk (by omega)
  split
  · exact smallG hq kp ‹k ∣ n›
  next h =>
    obtain ⟨d,D⟩ := hk
    have O : Odd d := by
      by_contra he
      obtain ⟨e,he⟩ := Nat.not_odd_iff_even.mp he
      rw [he, mul_add] at D
      exact h ⟨e,by omega⟩
    have K : 2 ∣ k := O.coprime_two_left.dvd_of_dvd_mul_right ⟨n,D.symm⟩
    obtain ⟨l,rfl⟩ := K
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [mul_assoc] at D
    exact largeG hq (by exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) D) O

lemma symp (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero (q^n+1)] :
    ((coxeterRegularSet (q^n+1) q (2*n)).card : ℤ) =
      (∑ d ∈ n.divisors.filter (fun d => d%2 = 1),
        moebius d * ((q^(n/d)+1 : ℕ) : ℤ)) +
      (Nat.gcd (q-1) 2 : ℤ) * ∑ e ∈ n.divisors, moebius (2*e) := by
  have H : q^n+1 ∣ q^(2*n)-1 := by
    rw [mul_comm 2, pow_mul]
    exact squareDvd _ (pos hq _)
  rw [countNat hq (by omega) H, ← sum_filter_add_sum_filter_not _ (fun d => d%2 = 1), mul_sum]
  congr 1
  · have S : (2*n).divisors.filter (fun d => d%2 = 1) =
        n.divisors.filter (fun d => d%2 = 1) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨D,_⟩,o⟩
        exact ⟨⟨(Nat.odd_iff.mpr o).coprime_two_right.dvd_of_dvd_mul_left D,by omega⟩,o⟩
      · rintro ⟨⟨D,_⟩,o⟩
        exact ⟨⟨dvd_mul_of_dvd_right D _,by omega⟩,o⟩
    rw [S]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd,o⟩ := mem_filter.mp hd
    have D := (Nat.mem_divisors.mp hd).1
    rw [Nat.mul_div_assoc 2 D, largeG hq (Nat.div_mul_cancel D).symm (Nat.odd_iff.mpr o)]
  · symm
    refine sum_bij (fun e _ => 2*e) ?_ ?_ ?_ ?_
    · intro e he
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp he).1, by omega⟩, by omega⟩
    · intros
      omega
    · intro d hd
      obtain ⟨hd,o⟩ := mem_filter.mp hd
      have E : d = 2*(d/2) := by omega
      refine ⟨d/2,Nat.mem_divisors.mpr ⟨?_,by omega⟩,E.symm⟩
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [← E]
      exact (Nat.mem_divisors.mp hd).1
    · intro e he
      have D := (Nat.mem_divisors.mp he).1
      rw [Nat.mul_div_mul_left _ _ (by decide : 0 < 2),
        smallG hq (Nat.div_pos (Nat.le_of_dvd hn D) (Nat.pos_of_dvd_of_pos D hn))
          (Nat.div_dvd_of_dvd D), mul_comm]

end Cox

theorem OMA.solution : type_of% @OMA.S_mo_403290.main := by
  refine ⟨?_, Cox.gl, ?_, Cox.two, Cox.unitary, ?_⟩
  · intro M inst a h hp ha
    exact ⟨Cox.fixed M a, Cox.uniform M a h hp ha⟩
  · intro q n hq hn
    exact ⟨Cox.pgcd q n hq hn, Cox.pgl q n hq hn⟩
  · intro q n hq hn
    exact ⟨Cox.splitG q n hq hn, Cox.symp q n hq hn⟩
