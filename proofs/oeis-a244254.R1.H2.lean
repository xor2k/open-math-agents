import OMAReductions.R_oeis_a244254_R1
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_oeis_a244254_R1.H2 := by
  classical
  intro m _
  let f := (m + 1).factorial
  let d := f * (2 * f + 1)
  have hd : 0 < d := Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
  have htri : d = 2 * f * (2 * f + 1) / 2 := by
    rw [show 2 * f * (2 * f + 1) = 2 * d by dsimp [d]; ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hsmall (p : ℕ) (hp : p.Prime) (hle : p ≤ m + 1) : p ∣ d :=
    (Nat.dvd_factorial hp.pos hle).trans (dvd_mul_right f _)

  -- Attach a distinct prime above the entire span to each excluded offset.
  let J := (Finset.range (m * d + 1)).filter (fun j => ¬ d ∣ j)
  let P (j : ℕ) := Nat.nth Nat.Prime (m * d + 1 + j)
  have hmono : StrictMono P := fun a b hab =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_left hab _)
  have hprime (j : ℕ) : (P j).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hlarge (j : ℕ) : m * d < P j := by
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (m * d + 1 + j)
    change m * d + 1 + j ≤ P j at this
    omega
  have hcop : Set.Pairwise (J : Set ℕ) (fun a b => (P a).Coprime (P b)) := by
    intro a _ b _ hab
    exact (Nat.coprime_primes (hprime a) (hprime b)).2 (hmono.injective.ne hab)
  let Q := ∏ j ∈ J, P j
  have hQ : 0 < Q := Finset.prod_pos fun j _ => (hprime j).pos
  obtain ⟨r, hr⟩ :=
    Nat.chineseRemainderOfFinset (fun j => P j - j) P J
      (fun j _ => (hprime j).ne_zero) hcop
  have hJ (j : ℕ) (hj : j ∈ J) : j ≤ m * d ∧ ¬ d ∣ j := by
    simpa [J, Nat.lt_succ_iff] using hj
  have hrdiv (j : ℕ) (hj : j ∈ J) : P j ∣ r + j := by
    apply Nat.modEq_zero_iff_dvd.mp
    have h := (hr j hj).add_right j
    rw [Nat.sub_add_cancel ((hJ j hj).1.trans (hlarge j).le)] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)

  refine ⟨d, 2 * f, Q, r, hd, htri, hQ, rfl, ?_, ?_⟩
  · intro p hp
    by_cases hpQ : p ∣ Q
    · obtain ⟨j, hj, hjp⟩ := (hp.prime.dvd_finsetProd_iff P).mp hpQ
      have heq : P j = p := ((hprime j).dvd_iff_eq hp.ne_one).mp hjp
      subst p
      refine ⟨0, fun i hi hdiv => (hJ j hj).2 ?_⟩
      simp only [mul_zero, zero_add] at hdiv
      have hmod : i * d ≡ j [MOD P j] :=
        Nat.ModEq.add_left_cancel' r
          ((Nat.modEq_zero_iff_dvd.mpr hdiv).trans
            (Nat.modEq_zero_iff_dvd.mpr (hrdiv j hj)).symm)
      have hi' : i * d < P j := (Nat.mul_le_mul_right d hi).trans_lt (hlarge j)
      have hj' : j < P j := (hJ j hj).1.trans_lt (hlarge j)
      have hij : i * d = j := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hmod
      exact hij ▸ dvd_mul_left d i
    · -- In the field modulo p, choose the starting term to be 1 or d.
      let : Fact p.Prime := ⟨hp⟩
      let b : ZMod p := if p ∣ d then 1 else d
      have hQp : (Q : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff Q p).mp hpQ
      let a : ZMod p := (b - r) / Q
      have ha : (Q : ZMod p) * a + r = b := by
        dsimp only [a]
        rw [mul_comm (Q : ZMod p), div_mul_cancel₀ _ hQp, sub_add_cancel]
      refine ⟨a.val, fun i hi => ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
        Nat.cast_mul, ZMod.natCast_zmod_val, ha]
      by_cases hpd : p ∣ d
      · have hz := (ZMod.natCast_eq_zero_iff d p).2 hpd
        simp [b, hpd, hz]
      · have hpbig : m + 1 < p := lt_of_not_ge (fun h => hpd (hsmall p hp h))
        have hip : i + 1 < p := (Nat.succ_le_succ hi).trans_lt hpbig
        have hine : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
          exact mt (ZMod.natCast_eq_zero_iff _ _).mp
            (fun h => (Nat.not_le_of_lt hip) (Nat.le_of_dvd (Nat.succ_pos _) h))
        have hdne : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hpd
        simpa only [b, if_neg hpd, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
          mul_ne_zero (show (1 : ZMod p) + i ≠ 0 by simpa [add_comm] using hine) hdne
  · intro j hj hnd
    have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hnd⟩
    exact ⟨P j, hprime j, Finset.dvd_prod_of_mem P hjJ, hrdiv j hjJ⟩
