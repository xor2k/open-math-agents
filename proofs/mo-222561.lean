import OMAStatements.S_mo_222561
import Mathlib.Tactic.Ring

namespace OMA.S_mo_222561.Proof

private lemma not_dvd_small {p : Nat} {c : Int} (hc : 0 < c) (hlt : c < (p : Int)) :
    ¬ (Int.ofNat p ∣ c) := by
  intro h
  exact (not_le_of_gt hlt) (Int.le_of_dvd hc h)

private lemma not_dvd_mul {p : Nat} (hp : IsPrimeNat p) {u v : Int}
    (hu : ¬ (Int.ofNat p ∣ u)) (hv : ¬ (Int.ofNat p ∣ v)) :
    ¬ (Int.ofNat p ∣ u * v) := by
  intro h
  exact (hp.2 u v h).elim hu hv

private lemma not_dvd_one_add_mul {p : Nat} (hp : IsPrimeNat p) (c : Int)
    {n : Nat} (hn : 1 ≤ n) : ¬ (Int.ofNat p ∣ 1 + c * Int.ofNat (p ^ n)) := by
  intro ⟨k, hk⟩
  have hpn : Int.ofNat (p ^ n) = Int.ofNat p * Int.ofNat (p ^ (n - 1)) := by
    have h1 : n = n - 1 + 1 := by omega
    conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_comm]
    rfl
  rw [hpn] at hk
  have hp2 := hp.1
  apply not_dvd_small (p := p) (c := 1) (by omega) (by omega)
  refine ⟨k - c * Int.ofNat (p ^ (n - 1)), ?_⟩
  rw [mul_sub, ← hk]
  ring

private lemma exact_val {p k : Nat} {m u : Int} (hp : IsPrimeNat p)
    (hu : ¬ (Int.ofNat p ∣ u)) (hm : m = (p : Int) ^ k * u) :
    HasExactVal p k m := by
  change ((↑(p ^ k) : Int) ∣ m) ∧ ¬ ((↑(p ^ (k + 1)) : Int) ∣ m)
  rw [Int.natCast_pow, Int.natCast_pow, pow_succ, hm]
  refine ⟨⟨u, rfl⟩, ?_⟩
  intro ⟨t, ht⟩
  have hp2 := hp.1
  have hne : (p : Int) ^ k ≠ 0 := pow_ne_zero k (by omega)
  rw [mul_assoc] at ht
  exact hu ⟨t, Int.eq_of_mul_eq_mul_left hne ht⟩

private lemma part2 : Part2ExplicitTwoIsogeny := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b x y h
    rw [show (y * (x * x - b)) * (y * (x * x - b)) =
        y * y * ((x * x - b) * (x * x - b)) by ring, h]
    ring
  · intro a b
    unfold c4E2 c4E1
    ring
  · intro a b
    unfold discE2 discE1
    ring
  · intro a b
    unfold discE2 discE1
    ring

private lemma cast_pow (p n : Nat) : Int.ofNat (p ^ n) = (p : Int) ^ n :=
  Int.natCast_pow p n

private lemma part3 : Part3PadicMinimalWitnesses := by
  intro p hp hp5
  have h3 : ¬ (Int.ofNat p ∣ 3) := not_dvd_small (by omega) (by omega)
  have h4 : ¬ (Int.ofNat p ∣ 4) := not_dvd_small (by omega) (by omega)
  have h16 : ¬ (Int.ofNat p ∣ 16) := not_dvd_mul hp h4 h4
  have h256 : ¬ (Int.ofNat p ∣ 256) := not_dvd_mul hp h16 h16
  have family (n r : Nat) (hn : 1 ≤ n) :
      let a := (p : Int) ^ r
      let b := Int.ofNat (p ^ (n + 2 * r))
      HasExactVal p (2 * r) (c4E1 a b) ∧ HasExactVal p (2 * r) (c4E2 a b) ∧
      HasExactVal p (6 * r + 2 * n) (discE1 a b) ∧ HasExactVal p (6 * r + n) (discE2 a b) := by
    dsimp only
    have hm3 := not_dvd_one_add_mul hp (-3) hn
    have hp12 := not_dvd_one_add_mul hp 12 hn
    have hm4 := not_dvd_one_add_mul hp (-4) hn
    rw [part2.2.1, part2.2.2.1]
    unfold c4E1 discE1
    refine ⟨exact_val hp (not_dvd_mul hp h16 hm3) ?_,
      exact_val hp (not_dvd_mul hp h16 hp12) ?_,
      exact_val hp (not_dvd_mul hp h16 hm4) ?_,
      exact_val hp (not_dvd_mul hp h256 (not_dvd_mul hp hm4 hm4)) ?_⟩
    all_goals (simp only [cast_pow]; ring)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, pow_zero] using family n 0 hn
  · intro n hn
    simpa only [Nat.mul_one, pow_one] using! family n 1 hn
  · dsimp only
    have hm3 : ¬ (Int.ofNat p ∣ -3) := fun h => h3 (Int.dvd_neg.mp h)
    have hm4 : ¬ (Int.ofNat p ∣ -4) := fun h => h4 (Int.dvd_neg.mp h)
    rw [part2.2.1, part2.2.2.1]
    unfold c4E1 discE1
    refine ⟨exact_val hp (not_dvd_mul hp h16 hm3) ?_,
      exact_val hp (not_dvd_mul hp h16 (not_dvd_mul hp h3 h4)) ?_,
      exact_val hp (not_dvd_mul hp h16 hm4) ?_,
      exact_val hp (not_dvd_mul hp h256 h16) ?_⟩
    all_goals (rw [cast_pow]; ring)

end OMA.S_mo_222561.Proof

theorem OMA.solution : type_of% @OMA.S_mo_222561.main :=
  ⟨OMA.S_mo_222561.Proof.part2, OMA.S_mo_222561.Proof.part3⟩
