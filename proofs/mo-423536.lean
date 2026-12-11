import OMAStatements.S_mo_423536
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace OMA.S_mo_423536_Proof

open OMA.S_mo_423536

private lemma mul_assoc (p q r : Hurwitz) :
    hmul (hmul p q) r = hmul p (hmul q r) := by
  cases p; cases q; cases r
  simp only [hmul, Hurwitz.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma mul_one (q : Hurwitz) : hmul hOne q = q ∧ hmul q hOne = q := by
  cases q
  simp [hmul, hOne]

private lemma mul_conj (q : Hurwitz) :
    hmul q (hconj q) = ⟨nrd q, 0, 0, 0⟩ ∧
      hmul (hconj q) q = ⟨nrd q, 0, 0, 0⟩ := by
  cases q
  simp only [hmul, hconj, nrd, Hurwitz.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring

private lemma norm_mul (p q : Hurwitz) : nrd (hmul p q) = nrd p * nrd q := by
  cases p; cases q
  simp only [hmul, nrd]
  ring

private lemma four_mul_norm (a b c d : Int) :
    4 * nrd ⟨a, b, c, d⟩ =
      (2 * a + d) ^ 2 + (2 * b + d) ^ 2 + (2 * c + d) ^ 2 + d ^ 2 := by
  simp only [nrd]
  ring

private lemma norm_nonneg_zero (q : Hurwitz) : 0 ≤ nrd q ∧ (nrd q = 0 ↔ q = hZero) := by
  refine ⟨?_, ?_⟩
  · rcases q with ⟨a, b, c, d⟩
    linarith [four_mul_norm a b c d, sq_nonneg (2 * a + d),
      sq_nonneg (2 * b + d), sq_nonneg (2 * c + d), sq_nonneg d]
  · constructor
    · rcases q with ⟨a, b, c, d⟩
      intro h
      have hsum : (2 * a + d) ^ 2 + (2 * b + d) ^ 2 + (2 * c + d) ^ 2 + d ^ 2 = 0 := by
        simpa [h] using (four_mul_norm a b c d).symm
      have ha : (2 * a + d) ^ 2 ≤ 0 := by
        linarith [sq_nonneg (2 * b + d), sq_nonneg (2 * c + d), sq_nonneg d]
      have hb : (2 * b + d) ^ 2 ≤ 0 := by
        linarith [sq_nonneg (2 * a + d), sq_nonneg (2 * c + d), sq_nonneg d]
      have hc : (2 * c + d) ^ 2 ≤ 0 := by
        linarith [sq_nonneg (2 * a + d), sq_nonneg (2 * b + d), sq_nonneg d]
      have hd : d ^ 2 ≤ 0 := by
        linarith [sq_nonneg (2 * a + d), sq_nonneg (2 * b + d), sq_nonneg (2 * c + d)]
      have hd0 : d = 0 := by nlinarith
      have ha0 : a = 0 := by nlinarith
      have hb0 : b = 0 := by nlinarith
      have hc0 : c = 0 := by nlinarith
      simp [hZero, ha0, hb0, hc0, hd0]
    · rintro rfl
      rfl

private def scalar (c : Int) : Hurwitz := ⟨c, 0, 0, 0⟩

private lemma mul_scalar (q : Hurwitz) (c : Int) :
    hmul q (scalar c) = ⟨q.x0 * c, q.x1 * c, q.x2 * c, q.x3 * c⟩ := by
  cases q
  simp [hmul, scalar]

private lemma scalar_comm (q : Hurwitz) (c : Int) :
    hmul (scalar c) q = hmul q (scalar c) := by
  cases q
  simp [hmul, scalar, _root_.mul_comm]

private lemma cancel_right (q u v : Hurwitz) (hq : 0 < nrd q) (h : hmul u q = hmul v q) :
    u = v := by
  have he := congrArg (fun w => hmul w (hconj q)) h
  change hmul (hmul u q) (hconj q) = hmul (hmul v q) (hconj q) at he
  rw [mul_assoc, mul_assoc, (mul_conj q).1] at he
  change hmul u (scalar (nrd q)) = hmul v (scalar (nrd q)) at he
  rw [mul_scalar, mul_scalar] at he
  cases u; cases v
  simp only [Hurwitz.mk.injEq] at he ⊢
  rcases he with ⟨h0, h1, h2, h3⟩
  exact ⟨mul_right_cancel₀ hq.ne' h0, mul_right_cancel₀ hq.ne' h1,
    mul_right_cancel₀ hq.ne' h2, mul_right_cancel₀ hq.ne' h3⟩

private def toTuple (q : Hurwitz) : Int × Int × Int × Int :=
  (q.x0, q.x1, q.x2, q.x3)

private lemma toTuple_inj : Function.Injective toTuple := by
  intro p q h
  cases p; cases q
  simp only [toTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

private def unitCheck (i j k l : Fin 5) : Bool :=
  let q : Hurwitz := ⟨(i : Int) - 2, (j : Int) - 2, (k : Int) - 2, (l : Int) - 2⟩
  !(nrd q == 1) || (hurwitzUnits.map toTuple).contains (toTuple q)

private lemma unitCheck_all : ∀ i j k l : Fin 5, unitCheck i j k l = true := by decide

private lemma square_bound (x : Int) (h : x ^ 2 ≤ 4) : -2 ≤ x ∧ x ≤ 2 := by
  constructor <;> nlinarith

private lemma units_spec :
    hurwitzUnits.length = 24 ∧ hurwitzUnits.Nodup ∧
      ∀ q : Hurwitz, nrd q = 1 ↔ q ∈ hurwitzUnits := by
  refine ⟨rfl, List.Nodup.of_map toTuple (by decide), fun q => ?_⟩
  constructor
  · intro hq
    cases q with | mk a b c d =>
    have h4 : (2 * a + d) ^ 2 + (2 * b + d) ^ 2 + (2 * c + d) ^ 2 + d ^ 2 = 4 := by
      simpa [hq] using (four_mul_norm a b c d).symm
    have hd := square_bound d (by
      linarith [sq_nonneg (2 * a + d), sq_nonneg (2 * b + d), sq_nonneg (2 * c + d)])
    have ha := square_bound (2 * a + d) (by
      linarith [sq_nonneg d, sq_nonneg (2 * b + d), sq_nonneg (2 * c + d)])
    have hb := square_bound (2 * b + d) (by
      linarith [sq_nonneg d, sq_nonneg (2 * a + d), sq_nonneg (2 * c + d)])
    have hc := square_bound (2 * c + d) (by
      linarith [sq_nonneg d, sq_nonneg (2 * a + d), sq_nonneg (2 * b + d)])
    let i : Fin 5 := ⟨(a + 2).toNat, by omega⟩
    let j : Fin 5 := ⟨(b + 2).toNat, by omega⟩
    let k : Fin 5 := ⟨(c + 2).toNat, by omega⟩
    let l : Fin 5 := ⟨(d + 2).toNat, by omega⟩
    have hchk := unitCheck_all i j k l
    have hq' : (⟨(i : Int) - 2, (j : Int) - 2, (k : Int) - 2, (l : Int) - 2⟩ : Hurwitz) =
        ⟨a, b, c, d⟩ := by
      simp only [i, j, k, l, Hurwitz.mk.injEq]
      omega
    simp only [unitCheck, hq', hq, beq_self_eq_true, Bool.not_true, Bool.false_or,
      List.contains_iff_mem] at hchk
    rcases List.mem_map.mp hchk with ⟨u, hu, he⟩
    exact toTuple_inj he ▸ hu
  · intro hq
    have hall : ∀ t ∈ hurwitzUnits.map toTuple, nrd ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ = 1 := by
      decide
    have he := hall (toTuple q) (List.mem_map_of_mem hq)
    cases q
    exact he

private lemma pi_spec :
    nrd hPi = 2 ∧ ∀ q : Hurwitz, nrd q % 2 = 0 ↔ ∃ q' : Hurwitz, q = hmul q' hPi := by
  refine ⟨rfl, fun q => ?_⟩
  constructor
  · intro hq
    cases q with | mk a b c d =>
    have hpar : (a + b + c) % 2 = 0 ∧ d % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
        rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
        rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
        rcases Int.emod_two_eq_zero_or_one d with hd | hd <;>
        simp [nrd, Int.add_emod, Int.mul_emod, ha, hb, hc, hd] at hq <;> omega
    refine ⟨⟨(a + b - c) / 2, (-a + b - c - d) / 2, -d / 2, c + d⟩, ?_⟩
    simp only [hmul, hPi, Hurwitz.mk.injEq]
    omega
  · rintro ⟨q', rfl⟩
    rw [norm_mul, show nrd hPi = 2 from rfl]
    omega

private def div3 (q : Hurwitz) : Bool :=
  (q.x0 % 3 == 0) && (q.x1 % 3 == 0) && (q.x2 % 3 == 0) && (q.x3 % 3 == 0)

private def mod3Check (i j k l : Fin 3) : Bool :=
  let p : Hurwitz := ⟨i, j, k, l⟩
  !(nrd p % 3 == 0) || norm3Reps.any (fun r => div3 (hmul p (hconj r)))

private lemma mod3Check_all : ∀ i j k l : Fin 3, mod3Check i j k l = true := by decide

private lemma reps_norm : ∀ r ∈ norm3Reps, nrd r = 3 := by
  intro r hr
  simp only [norm3Reps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

private lemma reps_unique (r s : Hurwitz) (hr : r ∈ norm3Reps) (hs : s ∈ norm3Reps)
    (hdiv : div3 (hmul s (hconj r)) = true) : r = s := by
  simp only [norm3Reps, List.mem_cons, List.not_mem_nil, or_false] at hr hs
  rcases hr with rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert hdiv; decide)

private def rem3 (q : Hurwitz) : Hurwitz :=
  ⟨q.x0 % 3, q.x1 % 3, q.x2 % 3, q.x3 % 3⟩

private lemma norm_rem3 (q : Hurwitz) : nrd (rem3 q) % 3 = nrd q % 3 := by
  rcases q with ⟨a, b, c, d⟩
  change nrd (rem3 ⟨a, b, c, d⟩) ≡ nrd ⟨a, b, c, d⟩ [ZMOD 3]
  simp only [rem3, nrd]
  repeat' first | apply Int.ModEq.add | apply Int.ModEq.mul | apply Int.mod_modEq

private lemma div3_rem3 (q r : Hurwitz) : div3 (hmul (rem3 q) r) = div3 (hmul q r) := by
  rcases q with ⟨a, b, c, d⟩
  rcases r with ⟨e, f, g, h⟩
  suffices he : rem3 (hmul (rem3 ⟨a, b, c, d⟩) ⟨e, f, g, h⟩) =
      rem3 (hmul ⟨a, b, c, d⟩ ⟨e, f, g, h⟩) by
    exact congrArg (fun z : Hurwitz => (z.x0 == 0) && (z.x1 == 0) &&
      (z.x2 == 0) && (z.x3 == 0)) he
  simp only [rem3, hmul, Hurwitz.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Int.ModEq.eq <;>
    repeat' first | apply Int.ModEq.add | apply Int.ModEq.sub | apply Int.ModEq.neg | apply Int.ModEq.mul |
      apply Int.mod_modEq | apply Int.ModEq.refl

private lemma norm3_spec :
    norm3Reps.length = sigma1Odd 3 ∧
      (∀ q : Hurwitz, nrd q = 3 ↔ ∃ u, u ∈ hurwitzUnits ∧ ∃ r, r ∈ norm3Reps ∧ q = hmul u r) ∧
      (∀ u₁ u₂ r₁ r₂ : Hurwitz,
        u₁ ∈ hurwitzUnits → u₂ ∈ hurwitzUnits → r₁ ∈ norm3Reps → r₂ ∈ norm3Reps →
        hmul u₁ r₁ = hmul u₂ r₂ → u₁ = u₂ ∧ r₁ = r₂) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro q
    constructor
    · intro hq
      let i : Fin 3 := ⟨(q.x0 % 3).toNat, by omega⟩
      let j : Fin 3 := ⟨(q.x1 % 3).toNat, by omega⟩
      let k : Fin 3 := ⟨(q.x2 % 3).toNat, by omega⟩
      let l : Fin 3 := ⟨(q.x3 % 3).toNat, by omega⟩
      have hi : (⟨i, j, k, l⟩ : Hurwitz) = rem3 q := by
        simp only [i, j, k, l, rem3, Hurwitz.mk.injEq]
        omega
      have hm : nrd (rem3 q) % 3 = 0 := by rw [norm_rem3, hq]; rfl
      have hchk := mod3Check_all i j k l
      simp only [mod3Check, hi, hm, beq_self_eq_true, Bool.not_true, Bool.false_or,
        List.any_eq_true] at hchk
      rcases hchk with ⟨r, hr, hp⟩
      rw [div3_rem3] at hp
      let w := hmul q (hconj r)
      change div3 w = true at hp
      simp only [div3, Bool.and_eq_true, beq_iff_eq] at hp
      rcases hp with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      let u : Hurwitz := ⟨w.x0 / 3, w.x1 / 3, w.x2 / 3, w.x3 / 3⟩
      have hu3 : hmul u (scalar 3) = w := by
        calc
          hmul u (scalar 3) = ⟨w.x0, w.x1, w.x2, w.x3⟩ := by
            simp only [mul_scalar, u, Hurwitz.mk.injEq]
            omega
          _ = w := by cases w; rfl
      have hr3 := reps_norm r hr
      have he : hmul (hmul u r) (scalar 3) = hmul q (scalar 3) := by
        calc
          hmul (hmul u r) (scalar 3) = hmul u (hmul r (scalar 3)) := mul_assoc _ _ _
          _ = hmul u (hmul (scalar 3) r) := by rw [scalar_comm]
          _ = hmul (hmul u (scalar 3)) r := (mul_assoc _ _ _).symm
          _ = hmul (hmul q (hconj r)) r := by rw [hu3]
          _ = hmul q (scalar 3) := by rw [mul_assoc, (mul_conj r).2, hr3]; rfl
      have huq := cancel_right (scalar 3) (hmul u r) q (by decide) he
      have hn := norm_mul u r
      rw [huq, hq, hr3] at hn
      exact ⟨u, (units_spec.2.2 u).mp (by omega), r, hr, huq.symm⟩
    · rintro ⟨u, hu, r, hr, rfl⟩
      rw [norm_mul, (units_spec.2.2 u).mpr hu, reps_norm r hr, _root_.one_mul]
  · intro u v r s _ hv hr hs he
    have hvn := (units_spec.2.2 v).mpr hv
    have hrn := reps_norm r hr
    have hr' : hmul (hmul (hconj v) u) r = s := by
      rw [mul_assoc, he, ← mul_assoc, (mul_conj v).2, hvn]
      exact (mul_one s).1
    have hs' : hmul (hmul (hconj v) u) (scalar 3) = hmul s (hconj r) := by
      calc
        hmul (hmul (hconj v) u) (scalar 3) = hmul (hmul (hconj v) u) (hmul r (hconj r)) := by
          rw [(mul_conj r).1, hrn]; rfl
        _ = hmul s (hconj r) := by rw [← mul_assoc, hr']
    have hdiv : div3 (hmul s (hconj r)) = true := by
      rw [← hs', mul_scalar]
      simp only [div3, Bool.and_eq_true, beq_iff_eq]
      omega
    have hrs := reps_unique r s hr hs hdiv
    rw [← hrs] at he
    exact ⟨cancel_right r u v (by omega) he, hrs⟩

private lemma sumDivs_eq (n : Nat) (hn : 1 ≤ n) (f : Nat → Nat) :
    sumDivs n f = ∑ d ∈ n.divisors, f d := by
  have aux : ∀ k, sumDivsAux n f k =
      ∑ d ∈ Finset.Ico 1 (k + 1), if d ∣ n then f d else 0 := by
    intro k
    induction k with
    | zero => simp [sumDivsAux]
    | succ k ih =>
      rw [sumDivsAux, ih, Finset.sum_Ico_succ_top (show 1 ≤ k + 1 by omega)]
      simp [Nat.dvd_iff_mod_eq_zero]
  rw [sumDivs, aux n]
  have hs : n.divisors = (Finset.Ico 1 (n + 1)).filter (· ∣ n) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.lt_succ_of_le (Nat.le_of_dvd hn hd)⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [hs, Finset.sum_filter]

private lemma sigma_eq (n : Nat) (hn : 1 ≤ n) :
    sigma1 n = ∑ d ∈ n.divisors, d :=
  sumDivs_eq n hn (fun d => d)

private lemma sigma_odd_eq (n : Nat) (hn : 1 ≤ n) :
    sigma1Odd n = ∑ d ∈ n.divisors, if d % 2 = 1 then d else 0 :=
  sumDivs_eq n hn (fun d => if d % 2 = 1 then d else 0)

private lemma odd_double (m : Nat) (hm : 1 ≤ m) :
    sigma1Odd (2 * m) = sigma1Odd m := by
  rw [sigma_odd_eq (2 * m) (by omega), sigma_odd_eq m hm]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, ho⟩
    have hc : Nat.Coprime d 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    exact ⟨⟨hc.dvd_of_dvd_mul_left hd, by omega⟩, ho⟩
  · rintro ⟨⟨hd, _⟩, ho⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, ho⟩

private lemma odd_of_odd (n : Nat) (hn : n % 2 = 1) : sigma1Odd n = sigma1 n := by
  have hn1 : 1 ≤ n := by omega
  rw [sigma_odd_eq n hn1, sigma_eq n hn1]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd := (Nat.mem_divisors.mp hd).1
  have ho : d % 2 = 1 := by
    by_contra h
    have hdn : 2 ∣ n := dvd_trans (show 2 ∣ d by omega) hdvd
    omega
  simp [ho]

private lemma odd_double_add (m : Nat) (hm : 1 ≤ m) :
    sigma1Odd (2 * m) + 2 * sigma1 m = sigma1 (2 * m) := by
  rw [sigma_odd_eq (2 * m) (by omega), sigma_eq m hm, sigma_eq (2 * m) (by omega)]
  have hs : ∑ d ∈ (2 * m).divisors, d =
      (∑ d ∈ (2 * m).divisors, if d % 2 = 1 then d else 0) +
      (∑ d ∈ (2 * m).divisors, if d % 2 = 0 then d else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h]
  rw [hs]
  congr 1
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hi : (2 * m).divisors.filter (· % 2 = 0) = m.divisors.image (2 * ·) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, he⟩
      have hd' : 2 * (d / 2) ∣ 2 * m := by rwa [show 2 * (d / 2) = d by omega]
      exact ⟨d / 2, ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd', by omega⟩,
        by omega⟩
    · rintro ⟨k, ⟨hk, _⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left 2 hk, by omega⟩, by omega⟩
  rw [hi, Finset.sum_image]
  intro a _ b _ hab
  change 2 * a = 2 * b at hab
  omega

private lemma odd_two_pow (k : Nat) : sigma1Odd (2 ^ k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', odd_double (2 ^ k) Nat.one_le_two_pow, ih]

private lemma odd_mul (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (hg : Nat.gcd m n = 1) :
    sigma1Odd (m * n) = sigma1Odd m * sigma1Odd n := by
  have hc : m.Coprime n := hg
  rw [sigma_odd_eq (m * n) (Nat.mul_pos hm hn), sigma_odd_eq m hm, sigma_odd_eq n hn]
  let f : Nat → Nat := fun d => if d % 2 = 1 then d else 0
  have hf (a b : Nat) : f (a * b) = f a * f b := by
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp [f, Nat.mul_mod, ha, hb]
  change (∑ d ∈ (m * n).divisors, f d) = (∑ a ∈ m.divisors, f a) * (∑ b ∈ n.divisors, f b)
  rw [hc.divisors_mul, Finset.sum_map]
  change (∑ p ∈ (m.divisors ×ˢ n.divisors).attach, f (p.val.1 * p.val.2)) = _
  rw [Finset.sum_attach _ (fun p : Nat × Nat => f (p.1 * p.2)), Finset.sum_product' _ _ (fun a b : Nat => f (a * b))]
  simp_rw [hf]
  rw [← Finset.sum_mul_sum]

end OMA.S_mo_423536_Proof

open OMA.S_mo_423536_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_423536.main := by
  exact ⟨mul_assoc, mul_one, mul_conj, norm_mul, norm_nonneg_zero, cancel_right,
    units_spec, pi_spec, norm3_spec, odd_double, odd_of_odd, odd_double_add, odd_two_pow, odd_mul⟩
