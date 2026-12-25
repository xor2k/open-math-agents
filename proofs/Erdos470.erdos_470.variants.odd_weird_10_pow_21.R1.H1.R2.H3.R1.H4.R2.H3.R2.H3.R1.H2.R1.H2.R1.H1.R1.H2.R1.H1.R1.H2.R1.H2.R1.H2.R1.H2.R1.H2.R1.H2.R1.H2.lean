import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Erdős Problem #470 (`odd_weird_10_pow_21`) — Cutoff-45 `H2` (`3·5^(≥2)·13^a·23^b·37^c·43^d`, 3 Tails)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2`:
`closes [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (37, 1, false), (43, 1, false)] 45 3 (10 ^ 21)`.

## Attribution
- Erdős Problem #470 (odd weird numbers).
- Wenjie Fang, *Odd weird numbers up to 10^21* (2022, arXiv:2207.12906).
- Defining upstream reduction (`main 82be869213`, blob `a314a30715a7c86f012bf4c1f2fc437aecfe1bc1`).
- Builds on the verified descending-divisor seed, symmetric coprime lifting, telescoping `c = 5`
  modular residue lifting, quadratic AM-GM final-prime bridge, and unique-final-prime (`a3 ≥ 2`)
  `decide +kernel` certificate frameworks from accepted Erdős #470 proofs under `@bdolan02`.
-/

namespace Erdos470Cutoff45H2v326

private def LIMIT : ℕ := 1000000000000000000000
private def B0 : ℕ := 35678175
private def T0 : ℕ := 146969

/- ### Part 1: Divisor-sum arithmetic, boundary exclusions, ratio bounds, and AM-GM `p3` bridge -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    have h1 : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    rw [h1, add_mul]
    have h2 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
      have : p - 1 + 1 = p := by omega
      calc p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * (p - 1 + 1) := by ring
        _ = p ^ (k + 1) * p := by rw [this]
        _ = p ^ (k + 1 + 1) := by rw [← pow_succ]
    omega

private lemma sigmaPE_ratio_le {p lo : ℕ} (hlo : 2 ≤ lo) (hle : lo ≤ p) (e : ℕ) :
    sigmaPE p e * (lo - 1) < p ^ e * lo := by
  have hp : 2 ≤ p := le_trans hlo hle
  have h1 : sigmaPE p e * (p - 1) < p ^ e * p := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt hp e
  have h2 : sigmaPE p e * (p - 1) * (lo - 1) < p ^ e * p * (lo - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : p * (lo - 1) ≤ (p - 1) * lo := by
    have hpl : p * (lo - 1) + p = p * lo := by
      calc p * (lo - 1) + p = p * (lo - 1 + 1) := by ring
        _ = p * lo := by rw [show lo - 1 + 1 = lo by omega]
    have hlp : (p - 1) * lo + lo = p * lo := by
      calc (p - 1) * lo + lo = (p - 1 + 1) * lo := by ring
        _ = p * lo := by rw [show p - 1 + 1 = p by omega]
    omega
  have h4 : p ^ e * p * (lo - 1) ≤ p ^ e * lo * (p - 1) := by
    have := Nat.mul_le_mul_left (p ^ e) h3
    calc p ^ e * p * (lo - 1) = p ^ e * (p * (lo - 1)) := by ring
      _ ≤ p ^ e * ((p - 1) * lo) := this
      _ = p ^ e * lo * (p - 1) := by ring
  have h5 : sigmaPE p e * (lo - 1) * (p - 1) < p ^ e * lo * (p - 1) := by
    calc sigmaPE p e * (lo - 1) * (p - 1) = sigmaPE p e * (p - 1) * (lo - 1) := by ring
      _ < p ^ e * p * (lo - 1) := h2
      _ ≤ p ^ e * lo * (p - 1) := h4
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma sigmaPE_eq_sum_divisors {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    change (∑ x ∈ Finset.range (k + 1), p ^ x) + p ^ (k + 1) = sigmaPE p k + p ^ (k + 1)
    rw [ih]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have hm := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma coprime_list_prod_right {p : ℕ} :
    ∀ (l : List ℕ), (∀ x ∈ l, Nat.Coprime p x) → Nat.Coprime p l.prod
  | [], _ => Nat.coprime_one_right p
  | x :: xs, h =>
    Nat.Coprime.mul_right (h x (List.mem_cons_self ..))
      (coprime_list_prod_right xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private lemma sum_divisors_eq_prod_sigmaPE :
    ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, x.1.Prime) →
      l.Pairwise (fun x y => x.1 < y.1) →
      ∑ d ∈ (Nat.divisors (l.map fun x => x.1 ^ x.2).prod), d =
        (l.map fun x => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hpr, hpw => by
    have hp : p.Prime := hpr (p, e) (List.mem_cons_self ..)
    have htl_pr : ∀ x ∈ tl, x.1.Prime := fun x hx => hpr x (List.mem_cons_of_mem _ hx)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hlt : ∀ x ∈ tl, p < x.1 := hpw_cons.1
    have hcop : Nat.Coprime (p ^ e) (tl.map fun x => x.1 ^ x.2).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_list_prod_right
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨q, f⟩, hqf, rfl⟩
      apply Nat.Coprime.pow_right
      have hq : q.Prime := htl_pr (q, f) hqf
      have hne : p ≠ q := ne_of_lt (hlt (q, f) hqf)
      exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd))
    simp only [List.map_cons, List.prod_cons]
    rw [sum_divisors_mul_coprime hcop, sigmaPE_eq_sum_divisors hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_pr hpw_cons.2]


private lemma pow_le_sigmaPE (p : ℕ) : ∀ e : ℕ, p ^ e ≤ sigmaPE p e
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    change p ^ (e + 1) ≤ sigmaPE p e + p ^ (e + 1)
    omega


private lemma sigmaPE_succ_eq (p m : ℕ) : sigmaPE p (m + 1) = 1 + p * sigmaPE p m := by
  induction m with
  | zero => simp [sigmaPE]
  | succ k ih =>
    calc sigmaPE p (k + 2) = sigmaPE p (k + 1) + p ^ (k + 2) := rfl
      _ = (1 + p * sigmaPE p k) + p * p ^ (k + 1) := by rw [ih, pow_succ']
      _ = 1 + p * (sigmaPE p k + p ^ (k + 1)) := by ring
      _ = 1 + p * sigmaPE p (k + 1) := rfl

private lemma sigmaPE_ratio_mono {p : ℕ} :
    ∀ {b e : ℕ}, b ≤ e → sigmaPE p b * p ^ e ≤ sigmaPE p e * p ^ b := by
  intro b e hbe
  induction hbe with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [sigmaPE_succ_eq, pow_succ]
    calc sigmaPE p b * (p ^ m * p) = p * (sigmaPE p b * p ^ m) := by ring
      _ ≤ p * (sigmaPE p m * p ^ b) := Nat.mul_le_mul_left p ih
      _ ≤ p ^ b + p * (sigmaPE p m * p ^ b) := Nat.le_add_left _ _
      _ = (1 + p * sigmaPE p m) * p ^ b := by ring

private lemma prime_ge_47 {p : ℕ} (h45 : 45 ≤ p) (hp : p.Prime) (hodd : Odd p) : 47 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 22 := by omega
  subst hm; norm_num at hp

private lemma prime_ge_53 {p : ℕ} (h49 : 49 ≤ p) (hp : p.Prime) (hodd : Odd p) : 53 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 24 ∨ m = 25 := by omega
  rcases hm with rfl | rfl <;> norm_num at hp

private lemma prime_ge_59 {p : ℕ} (h55 : 55 ≤ p) (hp : p.Prime) (hodd : Odd p) : 59 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 27 ∨ m = 28 := by omega
  rcases hm with rfl | rfl <;> norm_num at hp

private lemma ratio_lt_of_ge {b p a : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) :
    (b - 1) * sigmaPE p a < b * p ^ a := by
  have hs := sigmaPE_mul_pred_lt (p := p) (by clear * - hb hbp; omega) a
  have hr : p * (b - 1) ≤ (p - 1) * b := by
    have h1 : (p - 1) * b + b = p * b := by
      have : (p - 1) + 1 = p := by clear * - hb hbp; omega
      calc (p - 1) * b + b = ((p - 1) + 1) * b := by ring
        _ = p * b := by rw [this]
    have h2 : p * (b - 1) + p = p * b := by
      have : (b - 1) + 1 = b := by clear * - hb; omega
      calc p * (b - 1) + p = p * ((b - 1) + 1) := by ring
        _ = p * b := by rw [this]
    clear * - h1 h2 hbp; omega
  have hmul : (p - 1) * ((b - 1) * sigmaPE p a) < (p - 1) * (b * p ^ a) := by
    calc (p - 1) * ((b - 1) * sigmaPE p a) = (b - 1) * (sigmaPE p a * (p - 1)) := by ring
      _ < (b - 1) * p ^ (a + 1) := Nat.mul_lt_mul_of_pos_left hs (by clear * - hb; omega)
      _ = (p * (b - 1)) * p ^ a := by rw [pow_succ]; ring
      _ ≤ ((p - 1) * b) * p ^ a := Nat.mul_le_mul_right _ hr
      _ = (p - 1) * (b * p ^ a) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma sigma_B_lt (e5 e13 e23 e37 e43 : ℕ) :
    1197504 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43) <
      2378545 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43) := by
  have h5  := sigmaPE_mul_pred_lt (p := 5)  (by decide : 2 ≤ 5)  e5
  have h13 := sigmaPE_mul_pred_lt (p := 13) (by decide : 2 ≤ 13) e13
  have h23 := sigmaPE_mul_pred_lt (p := 23) (by decide : 2 ≤ 23) e23
  have h37 := sigmaPE_mul_pred_lt (p := 37) (by decide : 2 ≤ 37) e37
  have h43 := sigmaPE_mul_pred_lt (p := 43) (by decide : 2 ≤ 43) e43
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5 h13) h23) h37) h43
  have hL : 1197504 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43) =
      3 * (sigmaPE 5 e5 * (5 - 1) * (sigmaPE 13 e13 * (13 - 1)) * (sigmaPE 23 e23 * (23 - 1)) *
        (sigmaPE 37 e37 * (37 - 1)) * (sigmaPE 43 e43 * (43 - 1))) := by ring
  have hR : 2378545 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43) =
      3 * (5 ^ (e5 + 1) * 13 ^ (e13 + 1) * 23 ^ (e23 + 1) * 37 ^ (e37 + 1) * 43 ^ (e43 + 1)) := by
    simp only [pow_succ]; ring
  rw [hL, hR]
  exact Nat.mul_lt_mul_of_pos_left hprod (by decide)

private lemma sigma_n_lt_11_5 {e5 e13 e23 e37 e43 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 47 ≤ p1) (hp2 : 53 ≤ p2) (hp3 : 59 ≤ p3) :
    5 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) <
    11 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
  have hB := sigma_B_lt e5 e13 e23 e37 e43
  have h1 := ratio_lt_of_ge (b := 47) (p := p1) (a := a1) (by decide) hp1
  have h2 := ratio_lt_of_ge (b := 53) (p := p2) (a := a2) (by decide) hp2
  have h3 := ratio_lt_of_ge (b := 59) (p := p3) (a := a3) (by decide) hp3
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hB h1) h2) h3
  have hc : 5 * (2378545 * 47 * 53 * 59) ≤ 11 * (1197504 * 46 * 52 * 58) := by decide
  have hmul : (1197504 * 46 * 52 * 58) *
      (5 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)) <
      (1197504 * 46 * 52 * 58) *
      (11 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
    calc (1197504 * 46 * 52 * 58) *
          (5 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3))
        = 5 * (1197504 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43) *
            ((47 - 1) * sigmaPE p1 a1) * ((53 - 1) * sigmaPE p2 a2) * ((59 - 1) * sigmaPE p3 a3)) := by ring
      _ < 5 * (2378545 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43) *
            (47 * p1 ^ a1) * (53 * p2 ^ a2) * (59 * p3 ^ a3)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
      _ = (5 * (2378545 * 47 * 53 * 59)) *
            (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
      _ ≤ (11 * (1197504 * 46 * 52 * 58)) *
            (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
          Nat.mul_le_mul_right _ hc
      _ = (1197504 * 46 * 52 * 58) *
            (11 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma p1_le_433 {e5 e13 e23 e37 e43 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 ≤ 433 := by
  by_contra hgt
  have h1 : 434 ≤ p1 := by clear * - hgt; omega
  have h2 : 436 ≤ p2 := by clear * - h1 hp12; omega
  have h3 : 438 ≤ p3 := by clear * - h2 hp23; omega
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (sigma_B_lt e5 e13 e23 e37 e43)
    (ratio_lt_of_ge (b := 434) (p := p1) (a := a1) (by decide) h1))
    (ratio_lt_of_ge (b := 436) (p := p2) (a := a2) (by decide) h2))
    (ratio_lt_of_ge (b := 438) (p := p3) (a := a3) (by decide) h3)
  set n := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set S := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hS_lt : (1197504 * 433 * 435 * 437) * S < (2378545 * 434 * 436 * 438) * n := by
    calc (1197504 * 433 * 435 * 437) * S
        = 1197504 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43) *
          ((434 - 1) * sigmaPE p1 a1) * ((436 - 1) * sigmaPE p2 a2) * ((438 - 1) * sigmaPE p3 a3) := by dsimp only [S]; ring
      _ < 2378545 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43) *
          (434 * p1 ^ a1) * (436 * p2 ^ a2) * (438 * p3 ^ a3) := hprod
      _ = (2378545 * 434 * 436 * 438) * n := by dsimp only [n]; ring
  have hc : 2378545 * 434 * 436 * 438 ≤ 2 * (1197504 * 433 * 435 * 437) := by decide
  have hcon : (1197504 * 433 * 435 * 437) * (2 * n) < (1197504 * 433 * 435 * 437) * (2 * n) := by
    calc (1197504 * 433 * 435 * 437) * (2 * n) < (1197504 * 433 * 435 * 437) * S := Nat.mul_lt_mul_of_pos_left hAb (by decide)
      _ < (2378545 * 434 * 436 * 438) * n := hS_lt
      _ ≤ (2 * (1197504 * 433 * 435 * 437)) * n := Nat.mul_le_mul_right n hc
      _ = (1197504 * 433 * 435 * 437) * (2 * n) := by ring
  exact lt_irrefl _ hcon

private lemma p1_mul_p2_gt_6833 {e5 e13 e23 e37 e43 p1 a1 p2 a2 : ℕ}
    (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he23 : 1 ≤ e23) (he37 : 1 ≤ e37) (he43 : 1 ≤ e43)
    (hp1 : 47 ≤ p1) (ha1 : 1 ≤ a1) (hp2 : 53 ≤ p2) (ha2 : 1 ≤ a2)
    (hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2)) :
    6834 ≤ p1 * p2 := by
  by_contra hlt
  have hle : p1 * p2 ≤ 6833 := by clear * - hlt; omega
  have hge : 2491 ≤ p1 * p2 := by
    calc 2491 = 47 * 53 := by decide
      _ ≤ p1 * p2 := Nat.mul_le_mul hp1 hp2
  have h5  : 31 * 5 ^ e5 ≤ sigmaPE 5 e5 * 25 := by
    have := sigmaPE_ratio_mono (p := 5) he5; rw [show sigmaPE 5 2 = 31 by decide] at this; exact this
  have h13 : 14 * 13 ^ e13 ≤ sigmaPE 13 e13 * 13 := by
    have := sigmaPE_ratio_mono (p := 13) he13; rw [show sigmaPE 13 1 = 14 by decide, pow_one] at this; exact this
  have h23 : 24 * 23 ^ e23 ≤ sigmaPE 23 e23 * 23 := by
    have := sigmaPE_ratio_mono (p := 23) he23; rw [show sigmaPE 23 1 = 24 by decide, pow_one] at this; exact this
  have h37 : 38 * 37 ^ e37 ≤ sigmaPE 37 e37 * 37 := by
    have := sigmaPE_ratio_mono (p := 37) he37; rw [show sigmaPE 37 1 = 38 by decide, pow_one] at this; exact this
  have h43 : 44 * 43 ^ e43 ≤ sigmaPE 43 e43 * 43 := by
    have := sigmaPE_ratio_mono (p := 43) he43; rw [show sigmaPE 43 1 = 44 by decide, pow_one] at this; exact this
  have hp1m : (p1 + 1) * p1 ^ a1 ≤ sigmaPE p1 a1 * p1 := by
    have := sigmaPE_ratio_mono (p := p1) ha1; rw [show sigmaPE p1 1 = p1 + 1 by simp [sigmaPE]; ring, pow_one] at this; exact this
  have hp2m : (p2 + 1) * p2 ^ a2 ≤ sigmaPE p2 a2 * p2 := by
    have := sigmaPE_ratio_mono (p := p2) ha2; rw [show sigmaPE p2 1 = p2 + 1 by simp [sigmaPE]; ring, pow_one] at this; exact this
  set M8 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2
  set sM8 := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
    sigmaPE p1 a1 * sigmaPE p2 a2
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul h5 h13) h23) h37) h43) hp1m) hp2m
  have hlo : 69662208 * ((p1 + 1) * (p2 + 1)) * M8 ≤ sM8 * (35678175 * (p1 * p2)) := by
    have hL : 69662208 * ((p1 + 1) * (p2 + 1)) * M8 =
        12 * (31 * 5 ^ e5 * (14 * 13 ^ e13) * (24 * 23 ^ e23) * (38 * 37 ^ e37) * (44 * 43 ^ e43) *
          ((p1 + 1) * p1 ^ a1) * ((p2 + 1) * p2 ^ a2)) := by dsimp only [M8]; ring
    have hR : sM8 * (35678175 * (p1 * p2)) =
        12 * (sigmaPE 5 e5 * 25 * (sigmaPE 13 e13 * 13) * (sigmaPE 23 e23 * 23) * (sigmaPE 37 e37 * 37) *
          (sigmaPE 43 e43 * 43) * (sigmaPE p1 a1 * p1) * (sigmaPE p2 a2 * p2)) := by dsimp only [sM8]; ring
    rw [hL, hR]
    exact Nat.mul_le_mul_left 12 hprod
  have hM8_pos : 0 < M8 := by
    have hp1_pos : 0 < p1 := by clear * - hp1; omega
    have hp2_pos : 0 < p2 := by clear * - hp2; omega
    positivity
  have hlt1 : 69662208 * ((p1 + 1) * (p2 + 1)) * M8 < (2 * 35678175 * (p1 * p2)) * M8 := by
    calc 69662208 * ((p1 + 1) * (p2 + 1)) * M8 ≤ sM8 * (35678175 * (p1 * p2)) := hlo
      _ < (2 * M8) * (35678175 * (p1 * p2)) := Nat.mul_lt_mul_of_pos_right hM8_def (by clear * - hge; omega)
      _ = (2 * 35678175 * (p1 * p2)) * M8 := by ring
  have hlt2 : 69662208 * ((p1 + 1) * (p2 + 1)) < 2 * 35678175 * (p1 * p2) :=
    Nat.lt_of_mul_lt_mul_right hlt1
  set x := p1 * p2
  have hsum : 69662208 * (p1 + p2) + 69662208 < 1694142 * x := by
    have heq : 69662208 * ((p1 + 1) * (p2 + 1)) = 69662208 * x + 69662208 * (p1 + p2) + 69662208 := by dsimp only [x]; ring
    have heq2 : 2 * 35678175 * x = 69662208 * x + 1694142 * x := by ring
    rw [heq, heq2] at hlt2
    clear * - hlt2; omega
  have hsub : 69662208 * (p1 + p2) < 1694142 * x - 69662208 := by clear * - hsum; omega
  have hsq : (69662208 * (p1 + p2)) * (69662208 * (p1 + p2)) <
      (1694142 * x - 69662208) * (1694142 * x - 69662208) :=
    Nat.mul_lt_mul'' hsub hsub
  have hamgm : 4 * x ≤ (p1 + p2) * (p1 + p2) := by
    dsimp only [x]
    by_cases h12 : p1 ≤ p2
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
      have : (p1 + (p1 + d)) * (p1 + (p1 + d)) = 4 * (p1 * (p1 + d)) + d * d := by ring
      omega
    · have h21 : p2 ≤ p1 := by clear * - h12; omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h21
      have : ((p2 + d) + p2) * ((p2 + d) + p2) = 4 * ((p2 + d) * p2) + d * d := by ring
      omega
  have h4x : 4 * 69662208 * 69662208 * x < (1694142 * x - 69662208) * (1694142 * x - 69662208) := by
    have h1 : 4 * 69662208 * 69662208 * x ≤ (69662208 * (p1 + p2)) * (69662208 * (p1 + p2)) := by
      calc 4 * 69662208 * 69662208 * x = (69662208 * 69662208) * (4 * x) := by ring
        _ ≤ (69662208 * 69662208) * ((p1 + p2) * (p1 + p2)) := Nat.mul_le_mul_left _ hamgm
        _ = (69662208 * (p1 + p2)) * (69662208 * (p1 + p2)) := by ring
    exact lt_of_le_of_lt h1 hsq
  have hge_sub : 69662208 ≤ 1694142 * x := by clear * - hge; omega
  have hexp : (1694142 * x - 69662208) * (1694142 * x - 69662208) + 2 * 1694142 * 69662208 * x =
      1694142 * 1694142 * (x * x) + 69662208 * 69662208 := by
    set u := 1694142 * x - 69662208
    have hu : u + 69662208 = 1694142 * x := by clear * - hge_sub; omega
    calc u * u + 2 * 1694142 * 69662208 * x
        = u * u + 2 * (1694142 * x) * 69662208 := by ring
      _ = u * u + 2 * (u + 69662208) * 69662208 := by rw [← hu]
      _ = (u + 69662208) * (u + 69662208) + 69662208 * 69662208 := by ring
      _ = (1694142 * x) * (1694142 * x) + 69662208 * 69662208 := by rw [hu]
      _ = 1694142 * 1694142 * (x * x) + 69662208 * 69662208 := by ring
  have hquad : (4 * 69662208 * 69662208 + 2 * 1694142 * 69662208) * x <
      1694142 * 1694142 * (x * x) + 69662208 * 69662208 := by
    have h1 : (4 * 69662208 * 69662208 + 2 * 1694142 * 69662208) * x =
        4 * 69662208 * 69662208 * x + 2 * 1694142 * 69662208 * x := by ring
    rw [h1, ← hexp]; exact Nat.add_lt_add_right h4x _
  have hmul2491 : (2491 * (4 * 69662208 * 69662208 + 2 * 1694142 * 69662208)) * x <
      (2491 * (1694142 * 1694142) * 6833 + 69662208 * 69662208) * x := by
    have h1 : 2491 * (1694142 * 1694142 * (x * x)) ≤ (2491 * (1694142 * 1694142) * 6833) * x := by
      calc 2491 * (1694142 * 1694142 * (x * x)) = (2491 * (1694142 * 1694142)) * x * x := by ring
        _ ≤ (2491 * (1694142 * 1694142)) * 6833 * x := Nat.mul_le_mul_right x (Nat.mul_le_mul_left _ hle)
        _ = (2491 * (1694142 * 1694142) * 6833) * x := by ring
    have h2 : 2491 * (69662208 * 69662208) ≤ (69662208 * 69662208) * x := by
      rw [mul_comm (69662208 * 69662208) x]; exact Nat.mul_le_mul_right _ hge
    calc (2491 * (4 * 69662208 * 69662208 + 2 * 1694142 * 69662208)) * x
        = 2491 * ((4 * 69662208 * 69662208 + 2 * 1694142 * 69662208) * x) := by ring
      _ < 2491 * (1694142 * 1694142 * (x * x) + 69662208 * 69662208) := Nat.mul_lt_mul_of_pos_left hquad (by decide)
      _ = 2491 * (1694142 * 1694142 * (x * x)) + 2491 * (69662208 * 69662208) := by ring
      _ ≤ (2491 * (1694142 * 1694142) * 6833) * x + (69662208 * 69662208) * x := Nat.add_le_add h1 h2
      _ = (2491 * (1694142 * 1694142) * 6833 + 69662208 * 69662208) * x := by ring
  have hcontra := Nat.lt_of_mul_lt_mul_right hmul2491
  exact not_le_of_gt hcontra (by norm_num)

/- ### Part 2: Purely symbolic `Δ ≥ 51` closure (seed `22,425`, AM-GM `p3` bridge, `R5/R13/R23` lifts) -/

private lemma pseudoperfect_of_complement {n Δ : ℕ} (hn : 0 < n)
    (hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors) (hsum : ∑ d ∈ T, d = Δ) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have h1 : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h2 : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if iv.2 + 1 < a then iv :: (a, b) :: rest
    else if b + 1 < iv.1 then (a, b) :: pushIv iv rest
    else pushIv (min iv.1 a, max iv.2 b) rest

private def mergeIvs : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | iv :: rest, acc => mergeIvs rest (pushIv iv acc)

private def stepIvs (ivs : List (ℕ × ℕ)) (d : ℕ) : List (ℕ × ℕ) :=
  mergeIvs (ivs.map fun (a, b) => (a + d, b + d)) ivs

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  induction acc generalizing iv with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj; exact hiv t ht1 ht2
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    have hab : ∀ t, a ≤ t → t ≤ b → ∃ T ⊆ S, ∑ d ∈ T, d = t := hacc (a, b) (List.mem_cons_self ..)
    have hrest : ValidIvs S rest := fun j hj => hacc j (List.mem_cons_of_mem _ hj)
    unfold pushIv
    split_ifs with h1 h2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hiv t ht1 ht2
      · exact hacc j hj' t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hab t ht1 ht2
      · exact ih hiv hrest j hj' t ht1 ht2
    · apply ih _ hrest
      intro t ht1 ht2
      by_cases hle : t ≤ iv.2
      · by_cases hge : iv.1 ≤ t
        · exact hiv t hge hle
        · exact hab t (by omega) (by omega)
      · exact hab t (by omega) (by omega)

private lemma validIvs_mergeIvs {S : Finset ℕ} :
    ∀ {xs acc : List (ℕ × ℕ)}, ValidIvs S xs → ValidIvs S acc → ValidIvs S (mergeIvs xs acc)
  | [], _, _, hacc => hacc
  | iv :: rest, _acc, hxs, hacc =>
    validIvs_mergeIvs (xs := rest)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hxs iv (List.mem_cons_self ..)) hacc)

private lemma validIvs_stepIvs {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {d : ℕ}
    (hd : d ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert d S) (stepIvs ivs d) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    rcases List.mem_map.mp hj with ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at ht1 ht2
    have ht_sub : a ≤ t - d ∧ t - d ≤ b := by omega
    obtain ⟨T, hT, hsum⟩ := h (a, b) hab (t - d) ht_sub.1 ht_sub.2
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    have hdT : d ∉ T := fun hm => hd (hT hm)
    rw [Finset.sum_insert hdT, hsum]; omega
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hsum⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert d S), hsum⟩

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs :
    ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private def checkSeed (B sumB lo hi : ℕ) (L : List ℕ) : Bool :=
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (B % d = 0) && decide (d < B)) &&
  decide (L.sum = sumB) &&
  ivs.any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2))

private lemma seed_sound {B sumB lo hi : ℕ} {L : List ℕ} (h : checkSeed B sumB lo hi L = true) :
    (∀ d ∈ L.toFinset, d ∣ B ∧ d < B) ∧
    ∑ d ∈ L.toFinset, d = sumB ∧
    ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
  simp only [checkSeed, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hnd_b, hdvd_b⟩, hsum_eq⟩, ⟨iv, hiv_mem, hiv_lo, hiv_hi⟩⟩
  have hnd : L.Nodup := nodup_of_nodupBool hnd_b
  have hvalid := validIvs_subsetSumIvs L hnd
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have hmem : d ∈ L := List.mem_toFinset.mp hd
    have hpair := hdvd_b d hmem
    exact ⟨Nat.dvd_of_mod_eq_zero hpair.1, hpair.2⟩
  · rw [List.sum_toFinset _ hnd]; simpa using hsum_eq
  · intro t ht1 ht2
    exact hvalid iv hiv_mem t (le_trans hiv_lo ht1) (le_trans ht2 hiv_hi)


private lemma symCov_mul_prime_disjoint {U A : Finset ℕ} {L q : ℕ}
    (hL : 0 < L) (hq : 2 ≤ q)
    (hndvd : ∀ u ∈ U, ¬ q ∣ u)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ U, d) + 1)
    (h2L_A : 2 * L ≤ ∑ d ∈ A, d)
    (hU : ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) - L → ∃ T ⊆ U, ∑ d ∈ T, d = t)
    (hA : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∈ U ∨ ∃ x ∈ A, d = x * q) ∧
      ∑ d ∈ A', d = (∑ d ∈ U, d) + q * (∑ d ∈ A, d) ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) + q * (∑ d ∈ A, d) - L → ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  set SU := ∑ d ∈ U, d
  set SA := ∑ d ∈ A, d
  let img := A.image (· * q)
  have hdisj : Disjoint U img := by
    rw [Finset.disjoint_left]
    intro d hd himg
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
    exact hndvd (y * q) hd (dvd_mul_left q y)
  have hinj : ∀ x ∈ A, ∀ y ∈ A, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SA := by
    rw [Finset.sum_image hinj, ← Finset.sum_mul]; dsimp only [SA]; ring
  refine ⟨U ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hdU | hdI
    · exact Or.inl hdU
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
      exact Or.inr ⟨y, hy, rfl⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    by_cases hlow : t ≤ SU - L
    · obtain ⟨T, hT, hs⟩ := hU t ht1 hlow
      exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    · by_cases hmid : t ≤ q * (SA - L) + (SU - L)
      · have hqL : q * L + L ≤ t := by omega
        set a := min (SA - L) ((t - L) / q)
        have ha_lo : L ≤ a := by
          apply le_min (by omega)
          rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
          have : L * q = q * L := Nat.mul_comm L q
          omega
        have ha_hi : a ≤ SA - L := min_le_left _ _
        have hqa_le : q * a ≤ t - L := by
          have hdiv : a ≤ (t - L) / q := min_le_right _ _
          exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (t - L) q)
        set r := t - q * a
        have hr_lo : L ≤ r := by omega
        have hr_hi : r ≤ SU - L := by
          by_cases hcmp : (t - L) / q ≤ SA - L
          · have ha_eq : a = (t - L) / q := min_eq_right hcmp
            have hmod : t - L = q * ((t - L) / q) + (t - L) % q := (Nat.div_add_mod (t - L) q).symm
            have hrem : (t - L) % q < q := Nat.mod_lt _ (by omega)
            have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [ha_eq]; omega
            have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
            omega
          · have ha_eq : a = SA - L := min_eq_left (by omega)
            dsimp only [r]; rw [ha_eq]; omega
        obtain ⟨T1, hT1, hs1⟩ := hU r hr_lo hr_hi
        obtain ⟨T2, hT2, hs2⟩ := hA a ha_lo ha_hi
        let T2' := T2.image (· * q)
        have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
        have hTdisj : Disjoint T1 T2' :=
          Finset.disjoint_of_subset_left hT1 (Finset.disjoint_of_subset_right hT2'_sub hdisj)
        have hT2'_sum : ∑ d ∈ T2', d = q * a := by
          have hinj2 : ∀ x ∈ T2, ∀ y ∈ T2, x * q = y * q → x = y := fun x hx y hy =>
            hinj x (hT2 hx) y (hT2 hy)
          rw [Finset.sum_image hinj2, ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hTdisj, hs1, hT2'_sum]; omega
      · set s := SU + q * SA - t
        have hs1 : L ≤ s := by omega
        have hqL_le : q * L ≤ SU := by omega
        have hs2 : s ≤ q * (SA - L) + (SU - L) := by
          have hqL2 : q * (SA - L) + q * L = q * SA := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ SA)]
          omega
        by_cases hslow : s ≤ SU - L
        · obtain ⟨T, hT, hs⟩ := hU s hs1 hslow
          have hTsub : T ⊆ U ∪ img := Finset.Subset.trans hT Finset.subset_union_left
          refine ⟨(U ∪ img) \ T, Finset.sdiff_subset, ?_⟩
          have hsd : ∑ d ∈ (U ∪ img) \ T, d + ∑ d ∈ T, d = ∑ d ∈ U ∪ img, d := Finset.sum_sdiff hTsub
          rw [Finset.sum_union hdisj, himg_sum, hs] at hsd
          omega
        · have hqLs : q * L + L ≤ s := by omega
          set a := min (SA - L) ((s - L) / q)
          have ha_lo : L ≤ a := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
            have : L * q = q * L := Nat.mul_comm L q
            omega
          have ha_hi : a ≤ SA - L := min_le_left _ _
          have hqa_le : q * a ≤ s - L := by
            have hdiv : a ≤ (s - L) / q := min_le_right _ _
            exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (s - L) q)
          set r := s - q * a
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ SU - L := by
            by_cases hcmp : (s - L) / q ≤ SA - L
            · have ha_eq : a = (s - L) / q := min_eq_right hcmp
              have hmod : s - L = q * ((s - L) / q) + (s - L) % q := (Nat.div_add_mod (s - L) q).symm
              have hrem : (s - L) % q < q := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [ha_eq]; omega
              have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
              omega
            · have ha_eq : a = SA - L := min_eq_left (by omega)
              dsimp only [r]; rw [ha_eq]; omega
          obtain ⟨T1, hT1, hs1'⟩ := hU r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2'⟩ := hA a ha_lo ha_hi
          let T2' := T2.image (· * q)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hTdisj : Disjoint T1 T2' :=
            Finset.disjoint_of_subset_left hT1 (Finset.disjoint_of_subset_right hT2'_sub hdisj)
          have hT2'_sum : ∑ d ∈ T2', d = q * a := by
            have hinj2 : ∀ x ∈ T2, ∀ y ∈ T2, x * q = y * q → x = y := fun x hx y hy =>
              hinj x (hT2 hx) y (hT2 hy)
            rw [Finset.sum_image hinj2, ← Finset.sum_mul, hs2']; ring
          have hTsub : T1 ∪ T2' ⊆ U ∪ img := Finset.union_subset_union hT1 hT2'_sub
          refine ⟨(U ∪ img) \ (T1 ∪ T2'), Finset.sdiff_subset, ?_⟩
          have hsd : ∑ d ∈ (U ∪ img) \ (T1 ∪ T2'), d + ∑ d ∈ T1 ∪ T2', d = ∑ d ∈ U ∪ img, d :=
            Finset.sum_sdiff hTsub
          rw [Finset.sum_union hdisj, himg_sum, Finset.sum_union hTdisj, hs1', hT2'_sum] at hsd
          omega

private lemma cover_mul_prime_pow_sym {M L q : ℕ} (hL : 0 < L) (hq : q.Prime) (hcop : Nat.Coprime q M)
    {A0 : Finset ℕ} (hA0_dvd : ∀ d ∈ A0, d ∣ M ∧ d < M)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ A0, d) + 1)
    (h2L : 2 * L ≤ ∑ d ∈ A0, d)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A0, d) - L → ∃ T ⊆ A0, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∃ Ak : Finset ℕ,
      (∀ d ∈ Ak, d ∣ M * q ^ k ∧ d < M * q ^ k) ∧
      q ^ k * (∑ d ∈ A0, d) ≤ ∑ d ∈ Ak, d ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ Ak, d) - L → ∃ T ⊆ Ak, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    refine ⟨A0, by simpa using hA0_dvd, by simp, hcov⟩
  | succ j ih =>
    obtain ⟨Aj, hAj_dvd, hAj_sum, hAj_cov⟩ := ih
    have hndvd : ∀ u ∈ A0, ¬ q ∣ u := by
      intro u hu hqu
      have hqM : q ∣ M := dvd_trans hqu (hA0_dvd u hu).1
      have hq1 : q ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd (dvd_refl q) hqM
      exact hq.not_dvd_one hq1
    have h2L_Aj : 2 * L ≤ ∑ d ∈ Aj, d := by
      have h1 : 1 ≤ q ^ j := Nat.one_le_pow j q hq.pos
      have h2 : ∑ d ∈ A0, d ≤ q ^ j * (∑ d ∈ A0, d) := Nat.le_mul_of_pos_left _ h1
      omega
    obtain ⟨A', hA'_mem, hA'_sum, hA'_cov⟩ :=
      symCov_mul_prime_disjoint hL hq.two_le hndvd hstep h2L_Aj hcov hAj_cov
    refine ⟨A', ?_, ?_, by rwa [hA'_sum]⟩
    · intro d hd
      have hpow : M * q ^ (j + 1) = (M * q ^ j) * q := by rw [pow_succ]; ring
      rw [hpow]
      rcases hA'_mem d hd with hd0 | ⟨x, hx, rfl⟩
      · have h0 := hA0_dvd d hd0
        have hM_le : M ≤ M * q ^ j := Nat.le_mul_of_pos_right M (Nat.one_le_pow j q hq.pos)
        have hlt : M * q ^ j < (M * q ^ j) * q := by
          have hpos : 0 < M * q ^ j := lt_of_le_of_lt (Nat.zero_le d) (lt_of_lt_of_le h0.2 hM_le)
          exact lt_mul_of_one_lt_right hpos hq.one_lt
        exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h0.1 _) q,
          lt_trans (lt_of_lt_of_le h0.2 hM_le) hlt⟩
      · have hx' := hAj_dvd x hx
        exact ⟨mul_dvd_mul_right hx'.1 q, Nat.mul_lt_mul_of_pos_right hx'.2 hq.pos⟩
    · rw [hA'_sum]
      have hmul : q ^ (j + 1) * (∑ d ∈ A0, d) = q * (q ^ j * (∑ d ∈ A0, d)) := by
        rw [pow_succ']; ring
      rw [hmul]
      have := Nat.mul_le_mul_left q hAj_sum
      omega


private def checkResList (q : ℕ) (R : List ℕ) : Bool :=
  (List.range q).all fun r => R.sublists.any fun T => T.sum % q == r

private lemma res_of_checkResList {q : ℕ} {R : List ℕ} (hnd : R.Nodup)
    (hck : checkResList q R = true) :
    ∀ r < q, ∃ T ⊆ R.toFinset, (∑ d ∈ T, d) % q = r := by
  intro r hr
  unfold checkResList at hck
  rw [List.all_eq_true] at hck
  have h1 := hck r (List.mem_range.mpr hr)
  rw [List.any_eq_true] at h1
  obtain ⟨T, hTmem, hTmod⟩ := h1
  have hTsub : T.Sublist R := List.mem_sublists.mp hTmem
  refine ⟨T.toFinset, ?_, ?_⟩
  · intro x hx; exact List.mem_toFinset.mpr (hTsub.subset (List.mem_toFinset.mp hx))
  · rw [List.sum_toFinset _ (hnd.sublist hTsub), List.map_id']
    exact beq_iff_eq.mp hTmod

private lemma cover_mul_res_step {q M L : ℕ} {R A : Finset ℕ}
    (hq : 2 ≤ q)
    (hR_dvd : ∀ x ∈ R, x ∣ M ∧ x < q * M ∧ ¬ q ∣ x)
    (hR_res : ∀ r < q, ∃ T ⊆ R, (∑ d ∈ T, d) % q = r)
    (hA_dvd : ∀ d ∈ A, d ∣ M ∧ d < M)
    (_hS_ge : 2 * L ≤ ∑ d ∈ A, d)
    (hA_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∣ q * M ∧ d < q * M) ∧
      q * (∑ d ∈ A, d) + ∑ d ∈ R, d = ∑ d ∈ A', d ∧
      ∀ t, q * L + ∑ d ∈ R, d ≤ t → t ≤ (∑ d ∈ A', d) - (q * L + ∑ d ∈ R, d) →
        ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  let Aq : Finset ℕ := A.image (q * ·)
  have hdisj : Disjoint R Aq := by
    rw [Finset.disjoint_left]
    intro x hxR hxAq
    rw [Finset.mem_image] at hxAq
    obtain ⟨d, _, rfl⟩ := hxAq
    exact (hR_dvd _ hxR).2.2 ⟨d, rfl⟩
  have hAq_sum : ∑ d ∈ Aq, d = q * ∑ d ∈ A, d := by
    rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by omega) h), ← Finset.mul_sum]
  refine ⟨R ∪ Aq, ?_, ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_union] at hd
    rcases hd with hR | hAq
    · obtain ⟨hdvd, hlt, _⟩ := hR_dvd d hR
      exact ⟨dvd_mul_of_dvd_right hdvd q, hlt⟩
    · rw [Finset.mem_image] at hAq
      obtain ⟨x, hx, rfl⟩ := hAq
      obtain ⟨hdvd, hlt⟩ := hA_dvd x hx
      exact ⟨Nat.mul_dvd_mul_left q hdvd, Nat.mul_lt_mul_of_pos_left hlt (by omega)⟩
  · rw [Finset.sum_union hdisj, hAq_sum]; ring
  · intro t ht1 ht2
    have hUs : ∑ d ∈ R ∪ Aq, d = q * ∑ d ∈ A, d + ∑ d ∈ R, d := by
      rw [Finset.sum_union hdisj, hAq_sum]; ring
    rw [hUs] at ht2
    have hq_pos : 0 < q := by omega
    obtain ⟨TR, hTR_sub, hTR_mod⟩ := hR_res (t % q) (Nat.mod_lt t hq_pos)
    set u := ∑ d ∈ TR, d
    have hu_le : u ≤ ∑ d ∈ R, d := Finset.sum_le_sum_of_subset hTR_sub
    have ht_div : t = q * (t / q) + t % q := (Nat.div_add_mod t q).symm
    have hu_div : u = q * (u / q) + u % q := (Nat.div_add_mod u q).symm
    have hdiv_le : u / q ≤ t / q := Nat.div_le_div_right (le_trans hu_le (le_trans (Nat.le_add_left _ _) ht1))
    set k := t / q - u / q
    have htk : t = u + q * k := by
      have h1 : q * k + q * (u / q) = q * (t / q) := by
        rw [← mul_add, Nat.sub_add_cancel hdiv_le]
      rw [ht_div, hu_div, hTR_mod]; omega
    have hk_lo : L ≤ k := by
      have h1 : q * L + u ≤ q * k + u := by
        calc q * L + u ≤ q * L + ∑ d ∈ R, d := Nat.add_le_add_left hu_le _
          _ ≤ t := ht1
          _ = q * k + u := by rw [htk]; ring
      have h2 : q * L ≤ q * k := Nat.le_of_add_le_add_right h1
      exact Nat.le_of_mul_le_mul_left h2 hq_pos
    have hk_hi : k ≤ (∑ d ∈ A, d) - L := by
      have h1 : q * k ≤ q * ((∑ d ∈ A, d) - L) := by
        have h2 : (q * ∑ d ∈ A, d + ∑ d ∈ R, d) - (q * L + ∑ d ∈ R, d) = q * ∑ d ∈ A, d - q * L := by omega
        rw [h2] at ht2
        calc q * k ≤ t := by omega
          _ ≤ q * ∑ d ∈ A, d - q * L := ht2
          _ = q * ((∑ d ∈ A, d) - L) := (Nat.mul_sub_left_distrib q (∑ d ∈ A, d) L).symm
      exact Nat.le_of_mul_le_mul_left h1 hq_pos
    obtain ⟨UA, hUA_sub, hUA_sum⟩ := hA_cov k hk_lo hk_hi
    have hdisj_sub : Disjoint TR (UA.image (q * ·)) :=
      Disjoint.mono hTR_sub (Finset.image_subset_image hUA_sub) hdisj
    refine ⟨TR ∪ UA.image (q * ·), Finset.union_subset
      (Finset.Subset.trans hTR_sub Finset.subset_union_left)
      (Finset.Subset.trans (Finset.image_subset_image hUA_sub) Finset.subset_union_right), ?_⟩
    rw [Finset.sum_union hdisj_sub,
        Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hq_pos h),
        ← Finset.mul_sum, hUA_sum]
    exact htk.symm

private lemma cover_mul_res_pow {q c M L : ℕ} {R A : Finset ℕ}
    (hq : 2 ≤ q) (hc_step : (∑ d ∈ R, d) + c ≤ q * c)
    (hR_dvd : ∀ x ∈ R, x ∣ M ∧ x < q * M ∧ ¬ q ∣ x)
    (hR_res : ∀ r < q, ∃ T ⊆ R, (∑ d ∈ T, d) % q = r)
    (hA_dvd : ∀ d ∈ A, d ∣ M ∧ d < M)
    (hS_ge : 2 * (L + c) ≤ ∑ d ∈ A, d)
    (hA_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∀ r : ℕ, ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∣ q ^ r * M ∧ d < q ^ r * M) ∧
      q ^ r * (∑ d ∈ A, d) ≤ ∑ d ∈ A', d ∧
      ∀ t, q ^ r * (L + c) - c ≤ t → t ≤ (∑ d ∈ A', d) - (q ^ r * (L + c) - c) →
        ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  intro r
  induction r with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · simpa using hA_dvd
    · simp
    · intro t ht1 ht2
      have h0 : q ^ 0 * (L + c) - c = L := by simp
      rw [h0] at ht1 ht2
      exact hA_cov t ht1 ht2
  | succ r ih =>
    obtain ⟨A1, hA1_dvd, hA1_sum, hA1_cov⟩ := ih
    have hq_pos : 0 < q := by omega
    have hR_dvd1 : ∀ x ∈ R, x ∣ q ^ r * M ∧ x < q * (q ^ r * M) ∧ ¬ q ∣ x := by
      intro x hx
      obtain ⟨hd, hlt, hnd⟩ := hR_dvd x hx
      have hpow1 : 1 ≤ q ^ r := Nat.one_le_pow r q hq_pos
      refine ⟨dvd_mul_of_dvd_right hd _, ?_, hnd⟩
      calc x < q * M := hlt
        _ = q * (1 * M) := by ring
        _ ≤ q * (q ^ r * M) := Nat.mul_le_mul_left q (Nat.mul_le_mul_right M hpow1)
    have hLr_le : 2 * (q ^ r * (L + c) - c) ≤ ∑ d ∈ A1, d := by
      have h1 : 2 * (q ^ r * (L + c) - c) ≤ q ^ r * (2 * (L + c)) := by
        calc 2 * (q ^ r * (L + c) - c) ≤ 2 * (q ^ r * (L + c)) := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
          _ = q ^ r * (2 * (L + c)) := by ring
      exact le_trans h1 (le_trans (Nat.mul_le_mul_left (q ^ r) hS_ge) hA1_sum)
    obtain ⟨A2, hA2_dvd, hA2_sum, hA2_cov⟩ :=
      cover_mul_res_step hq hR_dvd1 hR_res hA1_dvd hLr_le hA1_cov
    have hpow : q ^ (r + 1) * M = q * (q ^ r * M) := by rw [pow_succ']; ring
    have hLstep : q * (q ^ r * (L + c) - c) + ∑ d ∈ R, d ≤ q ^ (r + 1) * (L + c) - c := by
      have hgec : c ≤ q ^ r * (L + c) := by
        have h1 : 1 ≤ q ^ r := Nat.one_le_pow r q hq_pos
        calc c = 1 * c := by ring
          _ ≤ q ^ r * (L + c) := Nat.mul_le_mul h1 (Nat.le_add_left c L)
      have hmul : q * (q ^ r * (L + c) - c) = q * (q ^ r * (L + c)) - q * c := Nat.mul_sub_left_distrib _ _ _
      have hqmul : q * (q ^ r * (L + c)) = q ^ (r + 1) * (L + c) := by rw [pow_succ']; ring
      have hqc_le : q * c ≤ q ^ (r + 1) * (L + c) := by
        rw [← hqmul]; exact Nat.mul_le_mul_left q hgec
      rw [hmul, hqmul]; omega
    refine ⟨A2, ?_, ?_, ?_⟩
    · rw [hpow]; exact hA2_dvd
    · calc q ^ (r + 1) * ∑ d ∈ A, d = q * (q ^ r * ∑ d ∈ A, d) := by rw [pow_succ']; ring
        _ ≤ q * ∑ d ∈ A1, d := Nat.mul_le_mul_left q hA1_sum
        _ ≤ q * ∑ d ∈ A1, d + ∑ d ∈ R, d := Nat.le_add_right _ _
        _ = ∑ d ∈ A2, d := hA2_sum
    · intro t ht1 ht2
      exact hA2_cov t (le_trans hLstep ht1) (le_trans ht2 (Nat.sub_le_sub_left hLstep _))


private def divs22425 : List ℕ :=
  [7475, 4485, 1725, 1495, 975, 897, 575, 345, 325, 299, 195, 115, 75, 69, 65,
  39, 25, 23, 15, 13, 5, 3, 1]

private lemma seed_22425_ok :
    checkSeed 22425 19239 51 19188 divs22425 = true := by decide +kernel

private def R5_list  : List ℕ := [1, 3, 13]
private def R13_list : List ℕ := [1, 3, 5, 15, 23]
private def R23_list : List ℕ := [1, 3, 5, 13, 39]

private lemma R5_res_ok  : checkResList 5  R5_list  = true := by decide +kernel
private lemma R13_res_ok : checkResList 13 R13_list = true := by decide +kernel
private lemma R23_res_ok : checkResList 23 R23_list = true := by decide +kernel

private lemma mul51_bounds {q hi S : ℕ} (hq : q ≤ hi) (hS : 102 + 51 * hi ≤ S) :
    2 * 51 + q * 51 ≤ S + 1 ∧ 2 * 51 ≤ S := by
  have h1 : q * 51 ≤ hi * 51 := Nat.mul_le_mul_right 51 hq
  clear * - h1 hS; omega

private lemma close_ge51 {e5 e13 e23 e37 e43 p1 a1 p2 a2 p3 a3 Δ : ℕ}
    (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he23 : 1 ≤ e23) (he37 : 1 ≤ e37) (he43 : 1 ≤ e43)
    (hp1_47 : 47 ≤ p1) (hp1_le : p1 ≤ 433) (hp1_p : p1.Prime) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_53 : 53 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_59 : 59 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hn_lt : 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2))
    (hsum_eq : ∑ d ∈ (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3).divisors, d =
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hDelta : ∑ d ∈ (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3).divisors, d =
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hΔ51 : 51 ≤ Δ) :
    (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3).Pseudoperfect := by
  set n := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hn_pos : 0 < n := by positivity
  have h5g  : 25 ≤ 5 ^ e5  := by simpa using Nat.pow_le_pow_right (by decide : 0 < 5)  he5
  have h13g : 13 ≤ 13 ^ e13 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 13) he13
  have h23g : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he23
  have h37g : 37 ≤ 37 ^ e37 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 37) he37
  have h43g : 43 ≤ 43 ^ e43 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43
  have hp1a : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp1_47) ha1
  have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp2_53) ha2
  have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp3_59) ha3
  have hp1g : 47 ≤ p1 ^ a1 := le_trans hp1_47 hp1a
  have hp2g : 53 ≤ p2 ^ a2 := le_trans hp2_53 hp2a
  have hp3g : 59 ≤ p3 ^ a3 := le_trans hp3_59 hp3a
  set r5  := e5  - 2
  set r13 := e13 - 1
  set r23 := e23 - 1
  set Q := 5 ^ r5 * 13 ^ r13 * 23 ^ r23
  set M8_no := 22425 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2
  set M5_no := M8_no * p3 ^ a3
  have h5_eq : 5 ^ e5 = 25 * 5 ^ r5 := by
    have : e5 = 2 + r5 := by clear * - he5; omega
    rw [this, pow_add]; norm_num
  have h13_eq : 13 ^ e13 = 13 * 13 ^ r13 := by
    have : e13 = 1 + r13 := by clear * - he13; omega
    rw [this, pow_add, pow_one]
  have h23_eq : 23 ^ e23 = 23 * 23 ^ r23 := by
    have : e23 = 1 + r23 := by clear * - he23; omega
    rw [this, pow_add, pow_one]
  have hn_eq_Q : n = Q * M5_no := by
    dsimp only [n, Q, M5_no, M8_no]; rw [h5_eq, h13_eq, h23_eq]; ring
  -- Pure-size upper bound p2 ≤ 772,226 (zero enumeration!)
  have hp2_le : p2 ≤ 772235 := by
    by_contra hgt
    have hp2b : 772236 ≤ p2 := by clear * - hgt; omega
    have hB_ge : B0 ≤ 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 := by
      have h1 : 3 * 25 * 13 * 23 * 37 * 43 ≤ 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5g) h13g) h23g) h37g) h43g
      exact le_trans (by decide : B0 ≤ 3 * 25 * 13 * 23 * 37 * 43) h1
    have hle : B0 * 47 * (772236 * 772236) ≤ n := by
      calc B0 * 47 * (772236 * 772236)
          = B0 * 47 * 772236 * 772236 := by ring
        _ ≤ (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43) * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g)
              (le_trans hp2b hp2a)) (le_trans (le_trans hp2b (by clear * - hp23; omega)) hp3a)
        _ = n := rfl
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B0 * 47 * (772236 * 772236)) hle) hn_lt
  -- Lift 37^e37, 43^e43, p1^a1, p2^a2 onto seed 22,425!
  obtain ⟨h0_dvd, h0_sum, h0_cov⟩ := seed_sound seed_22425_ok
  have h0_cov51 : ∀ t, 51 ≤ t → t ≤ (∑ d ∈ divs22425.toFinset, d) - 51 →
      ∃ T ⊆ divs22425.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    h0_cov t ht1 (by rw [h0_sum] at ht2; exact ht2)
  have hcop0 : ∀ {p : ℕ}, p.Prime → 37 ≤ p → Nat.Coprime p 22425 := by
    intro p hp h37p
    have hne : ∀ q : ℕ, q.Prime → q < 37 → Nat.Coprime p q := fun q hq hq37 =>
      (hp.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega)
    have hbase : (22425 : ℕ) = 3 * (5 * 5) * 13 * 23 := by norm_num
    rw [hbase]
    exact Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (hne 3 (by norm_num) (by omega))
          (Nat.Coprime.mul_right (hne 5 (by norm_num) (by omega)) (hne 5 (by norm_num) (by omega))))
        (hne 13 (by norm_num) (by omega)))
      (hne 23 (by norm_num) (by omega))
  have h37_p : Nat.Prime 37 := by norm_num
  have h43_p : Nat.Prime 43 := by norm_num
  have hb1 := mul51_bounds (S := ∑ d ∈ divs22425.toFinset, d) (le_refl 37) (by rw [h0_sum]; decide)
  obtain ⟨A1, hA1_dvd, hA1_sum, hA1_cov⟩ :=
    cover_mul_prime_pow_sym (M := 22425) (L := 51) (q := 37) (by decide) h37_p (hcop0 h37_p le_rfl)
      h0_dvd hb1.1 hb1.2 h0_cov51 e37
  rw [h0_sum] at hA1_sum
  have hS1_ge : 19239 * 37 ≤ ∑ d ∈ A1, d :=
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right 19239 h37g) hA1_sum
  have hcop1 : Nat.Coprime 43 (22425 * 37 ^ e37) :=
    Nat.Coprime.mul_right (hcop0 h43_p (by decide))
      (Nat.Coprime.pow_right e37 ((h43_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq h43_p h37_p).mp hd; omega)))
  have hb2 := mul51_bounds (S := ∑ d ∈ A1, d) (le_refl 43) (le_trans (by decide : 102 + 51 * 43 ≤ 19239 * 37) hS1_ge)
  obtain ⟨A2, hA2_dvd, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (M := 22425 * 37 ^ e37) (L := 51) (q := 43) (by decide) h43_p hcop1
      hA1_dvd hb2.1 hb2.2 hA1_cov e43
  have hS2_ge : 19239 * 37 * 43 ≤ ∑ d ∈ A2, d :=
    le_trans (by rw [mul_comm (19239 * 37) 43]; exact Nat.mul_le_mul h43g hS1_ge) hA2_sum
  have hcop2 : Nat.Coprime p1 (22425 * 37 ^ e37 * 43 ^ e43) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (hcop0 hp1_p (le_trans (by decide) hp1_47))
        (Nat.Coprime.pow_right e37 ((hp1_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp1_p h37_p).mp hd; omega))))
      (Nat.Coprime.pow_right e43 ((hp1_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp1_p h43_p).mp hd; omega)))
  have hb3 := mul51_bounds (S := ∑ d ∈ A2, d) hp1_le (le_trans (by decide : 102 + 51 * 433 ≤ 19239 * 37 * 43) hS2_ge)
  obtain ⟨A3, hA3_dvd, hA3_sum, hA3_cov⟩ :=
    cover_mul_prime_pow_sym (M := 22425 * 37 ^ e37 * 43 ^ e43) (L := 51) (q := p1) (by decide) hp1_p hcop2
      hA2_dvd hb3.1 hb3.2 hA2_cov a1
  have hS3_ge : 19239 * 37 * 43 * 47 ≤ ∑ d ∈ A3, d :=
    le_trans (by rw [mul_comm (19239 * 37 * 43) 47]; exact Nat.mul_le_mul hp1g hS2_ge) hA3_sum
  have hcop3 : Nat.Coprime p2 (22425 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (hcop0 hp2_p (le_trans (by decide) hp2_53))
          (Nat.Coprime.pow_right e37 ((hp2_p.coprime_iff_not_dvd).mpr (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hp2_p h37_p).mp hd; omega))))
        (Nat.Coprime.pow_right e43 ((hp2_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp2_p h43_p).mp hd; omega))))
      (Nat.Coprime.pow_right a1 ((hp2_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hd; omega)))
  have hb4 := mul51_bounds (S := ∑ d ∈ A3, d) hp2_le (le_trans (by decide : 102 + 51 * 772235 ≤ 19239 * 37 * 43 * 47) hS3_ge)
  obtain ⟨A4, hA4_dvd, hA4_sum, hA4_cov⟩ :=
    cover_mul_prime_pow_sym (M := 22425 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1) (L := 51) (q := p2) (by decide) hp2_p hcop3
      hA3_dvd hb4.1 hb4.2 hA3_cov a2
  have hS4_ge : 19239 * 37 * 43 * 47 * 53 ≤ ∑ d ∈ A4, d :=
    le_trans (by rw [mul_comm (19239 * 37 * 43 * 47) 53]; exact Nat.mul_le_mul hp2g hS3_ge) hA4_sum
  -- Exact proportional lower bound 19239 * M8_no ≤ 22425 * ∑ d ∈ A4, d
  have hS4_prop : 19239 * M8_no ≤ 22425 * ∑ d ∈ A4, d := by
    have h1 : 19239 * (22425 * 37 ^ e37) ≤ 22425 * ∑ d ∈ A1, d := by
      calc 19239 * (22425 * 37 ^ e37) = 22425 * (37 ^ e37 * 19239) := by ring
        _ ≤ 22425 * ∑ d ∈ A1, d := Nat.mul_le_mul_left 22425 hA1_sum
    have h2 : 19239 * (22425 * 37 ^ e37 * 43 ^ e43) ≤ 22425 * ∑ d ∈ A2, d := by
      calc 19239 * (22425 * 37 ^ e37 * 43 ^ e43) = 43 ^ e43 * (19239 * (22425 * 37 ^ e37)) := by ring
        _ ≤ 43 ^ e43 * (22425 * ∑ d ∈ A1, d) := Nat.mul_le_mul_left _ h1
        _ = 22425 * (43 ^ e43 * ∑ d ∈ A1, d) := by ring
        _ ≤ 22425 * ∑ d ∈ A2, d := Nat.mul_le_mul_left 22425 hA2_sum
    have h3 : 19239 * (22425 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1) ≤ 22425 * ∑ d ∈ A3, d := by
      calc 19239 * (22425 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1) = p1 ^ a1 * (19239 * (22425 * 37 ^ e37 * 43 ^ e43)) := by ring
        _ ≤ p1 ^ a1 * (22425 * ∑ d ∈ A2, d) := Nat.mul_le_mul_left _ h2
        _ = 22425 * (p1 ^ a1 * ∑ d ∈ A2, d) := by ring
        _ ≤ 22425 * ∑ d ∈ A3, d := Nat.mul_le_mul_left 22425 hA3_sum
    calc 19239 * M8_no = p2 ^ a2 * (19239 * (22425 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1)) := by dsimp only [M8_no]; ring
      _ ≤ p2 ^ a2 * (22425 * ∑ d ∈ A3, d) := Nat.mul_le_mul_left _ h3
      _ = 22425 * (p2 ^ a2 * ∑ d ∈ A3, d) := by ring
      _ ≤ 22425 * ∑ d ∈ A4, d := Nat.mul_le_mul_left 22425 hA4_sum
  -- Pure AM-GM bridge: 102 + 51 * p3 ≤ ∑ d ∈ A4, d (zero M8 enumeration!)
  have hp3_bridge : 102 + 51 * p3 ≤ ∑ d ∈ A4, d := by
    by_contra hlt
    have hS4_lt : ∑ d ∈ A4, d < 102 + 51 * p3 := by clear * - hlt; omega
    have hp3_big : 1495051748 ≤ p3 := by
      have h1 : 19239 * 37 * 43 * 47 * 53 < 102 + 51 * p3 := lt_of_le_of_lt hS4_ge hS4_lt
      clear * - h1; omega
    have hlin : 10000000 * (∑ d ∈ A4, d) < 510000001 * p3 := by clear * - hS4_lt hp3_big; omega
    have hM8_p3 : 192390000000 * M8_no < 22425 * 510000001 * p3 := by
      calc 192390000000 * M8_no = 10000000 * (19239 * M8_no) := by ring
        _ ≤ 10000000 * (22425 * ∑ d ∈ A4, d) := Nat.mul_le_mul_left 10000000 hS4_prop
        _ = 22425 * (10000000 * ∑ d ∈ A4, d) := by ring
        _ < 22425 * (510000001 * p3) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
        _ = 22425 * 510000001 * p3 := by ring
    have hM8_p3_lt : M8_no * p3 < LIMIT := by
      have h1 : M8_no * p3 ≤ M5_no := Nat.mul_le_mul_left M8_no hp3a
      have h2 : M5_no ≤ n := by rw [hn_eq_Q]; exact Nat.le_mul_of_pos_left M5_no (by positivity)
      exact lt_of_le_of_lt (le_trans h1 h2) hn_lt
    have hsq_lt : 192390000000 * (M8_no * M8_no) < 22425 * 510000001 * LIMIT := by
      have hM8_pos : 0 < M8_no := by positivity
      calc 192390000000 * (M8_no * M8_no) = (192390000000 * M8_no) * M8_no := by ring
        _ < (22425 * 510000001 * p3) * M8_no := Nat.mul_lt_mul_of_pos_right hM8_p3 hM8_pos
        _ = 22425 * 510000001 * (M8_no * p3) := by ring
        _ < 22425 * 510000001 * LIMIT := Nat.mul_lt_mul_of_pos_left hM8_p3_lt (by decide)
    have hM8_le : M8_no ≤ 243814802000 := by
      by_contra hbig
      have h1 : 243814802001 ≤ M8_no := by clear * - hbig; omega
      have h2 : 192390000000 * (243814802001 * 243814802001) ≤ 192390000000 * (M8_no * M8_no) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h1)
      exact not_lt_of_ge (le_trans (by dsimp only [LIMIT]; norm_num : 22425 * 510000001 * LIMIT ≤ 192390000000 * (243814802001 * 243814802001)) h2) hsq_lt
    have hp1p2_gt := p1_mul_p2_gt_6833 he5 he13 he23 he37 he43 hp1_47 ha1 hp2_53 ha2 hM8_def
    have hM8_ge : B0 * 6834 ≤ M8_no := by
      have h1 : 22425 * 37 * 43 * (p1 * p2) ≤ M8_no := by
        calc 22425 * 37 * 43 * (p1 * p2) = 22425 * 37 * 43 * p1 * p2 := by ring
          _ ≤ 22425 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 22425 h37g) h43g) hp1a) hp2a
          _ = M8_no := rfl
      have hB0_eq : B0 = 22425 * 37 * 43 := by decide
      calc B0 * 6834 ≤ B0 * (p1 * p2) := Nat.mul_le_mul_left B0 hp1p2_gt
        _ = 22425 * 37 * 43 * (p1 * p2) := by rw [hB0_eq]
        _ ≤ M8_no := h1
    exact not_lt_of_ge (le_trans (by decide : 243814802000 < B0 * 6834) hM8_ge) (Nat.lt_succ_of_le hM8_le)
  have hcop4 : Nat.Coprime p3 M8_no :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right (hcop0 hp3_p (le_trans (by decide) hp3_59))
            (Nat.Coprime.pow_right e37 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq hp3_p h37_p).mp hd; omega))))
          (Nat.Coprime.pow_right e43 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hp3_p h43_p).mp hd; omega))))
        (Nat.Coprime.pow_right a1 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hd; omega))))
      (Nat.Coprime.pow_right a2 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp hd; omega)))
  have hb5 := mul51_bounds (S := ∑ d ∈ A4, d) (le_refl p3) hp3_bridge
  obtain ⟨A5, hA5_dvd, hA5_sum, hA5_cov⟩ :=
    cover_mul_prime_pow_sym (M := M8_no) (L := 51) (q := p3) (by decide) hp3_p hcop4
      hA4_dvd hb5.1 hb5.2 hA4_cov a3
  have hS5_ge : 19239 * 37 * 43 * 47 * 53 * 59 ≤ ∑ d ∈ A5, d :=
    le_trans (by rw [mul_comm (19239 * 37 * 43 * 47 * 53) 59]; exact Nat.mul_le_mul hp3g hS4_ge) hA5_sum
  -- Sub-case 1: Δ ≤ 15,000,000,000 — covered directly by A5!
  by_cases hΔ_sm : Δ ≤ 15000000000
  · have hΔ_hi : Δ ≤ (∑ d ∈ A5, d) - 51 := by
      have hbig : 15000000000 + 51 ≤ ∑ d ∈ A5, d :=
        le_trans (by decide : 15000000000 + 51 ≤ 19239 * 37 * 43 * 47 * 53 * 59) hS5_ge
      clear * - hΔ_sm hbig; omega
    obtain ⟨T, hTsub, hTsum⟩ := hA5_cov Δ hΔ51 hΔ_hi
    refine pseudoperfect_of_complement hn_pos hDelta T ?_ hTsum
    intro d hd
    obtain ⟨hdvd, hlt⟩ := hA5_dvd d (hTsub hd)
    rw [Nat.mem_properDivisors]
    have hle : M5_no ≤ n := by rw [hn_eq_Q]; exact Nat.le_mul_of_pos_left M5_no (by positivity)
    exact ⟨dvd_trans hdvd ⟨Q, by rw [hn_eq_Q]; ring⟩, lt_of_lt_of_le hlt hle⟩
  · -- Sub-case 2: Δ > 15,000,000,000 — lift Q = 5^r5 * 13^r13 * 23^r23 via 3 telescoping c = 5 residue lifts!
    have hΔ_gt : 15000000000 < Δ := by clear * - hΔ_sm; omega
    have hQ_le : Q ≤ 190709193 := by
      by_contra hgt
      have hQbig : 190709194 ≤ Q := by clear * - hgt; omega
      have hM5_ge : B0 * T0 ≤ M5_no := by
        have h1 : 22425 * 37 * 43 * 47 * 53 * 59 ≤ M5_no :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 22425 h37g) h43g) hp1g) hp2g) hp3g
        have h2 : B0 * T0 = 22425 * 37 * 43 * 47 * 53 * 59 := by decide
        rwa [h2]
      have hmul : 190709194 * (B0 * T0) ≤ n := by
        rw [hn_eq_Q]; exact Nat.mul_le_mul hQbig hM5_ge
      exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 190709194 * (B0 * T0)) hmul) hn_lt
    have hBase_M5 : 22425 ∣ M5_no := by
      dsimp only [M5_no, M8_no]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_refl 22425) _) _) _) _) _
    have hM5_gt39 : 39 < M5_no := by
      have h1 : 22425 ≤ M5_no := by
        calc 22425 ≤ 22425 * (37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.le_mul_of_pos_right 22425 (by positivity)
          _ = M5_no := by dsimp only [M5_no, M8_no]; ring
      clear * - h1; omega
    have hR5_sum  : ∑ d ∈ R5_list.toFinset,  d = 17 := by decide +kernel
    have hR13_sum : ∑ d ∈ R13_list.toFinset, d = 47 := by decide +kernel
    have hR23_sum : ∑ d ∈ R23_list.toFinset, d = 61 := by decide +kernel
    have hR5_res  := res_of_checkResList (by decide : R5_list.Nodup)  R5_res_ok
    have hR13_res := res_of_checkResList (by decide : R13_list.Nodup) R13_res_ok
    have hR23_res := res_of_checkResList (by decide : R23_list.Nodup) R23_res_ok
    have hR5_dvd : ∀ x ∈ R5_list.toFinset, x ∣ M5_no ∧ x < 5 * M5_no ∧ ¬ 5 ∣ x := by
      intro x hx
      simp only [R5_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨one_dvd _, by clear * - hM5_gt39; omega, by decide⟩
      · exact ⟨dvd_trans (by decide : 3 ∣ 22425) hBase_M5, by clear * - hM5_gt39; omega, by decide⟩
      · exact ⟨dvd_trans (by decide : 13 ∣ 22425) hBase_M5, by clear * - hM5_gt39; omega, by decide⟩
    have hSA5_big : 2 * 56 * Q ≤ ∑ d ∈ A5, d :=
      le_trans (Nat.mul_le_mul_left (2 * 56) hQ_le)
        (le_trans (by decide : 2 * 56 * 190709193 ≤ 19239 * 37 * 43 * 47 * 53 * 59) hS5_ge)
    have hS_r5 : 2 * (51 + 5) ≤ ∑ d ∈ A5, d := by
      have h1 : 1 ≤ Q := Nat.succ_le_of_lt (by positivity)
      calc 2 * (51 + 5) = 2 * 56 * 1 := by ring
        _ ≤ 2 * 56 * Q := Nat.mul_le_mul_left _ h1
        _ ≤ ∑ d ∈ A5, d := hSA5_big
    obtain ⟨A5r, hA5r_dvd, hA5r_sum, hA5r_cov⟩ :=
      cover_mul_res_pow (q := 5) (c := 5) (M := M5_no) (L := 51) (R := R5_list.toFinset) (A := A5)
        (by decide) (by rw [hR5_sum]; decide) hR5_dvd hR5_res hA5_dvd hS_r5 hA5_cov r5
    have hM5r_gt39 : 39 < 5 ^ r5 * M5_no := lt_of_lt_of_le hM5_gt39 (Nat.le_mul_of_pos_left M5_no (by positivity))
    have hBase_5 : 22425 ∣ 5 ^ r5 * M5_no := dvd_mul_of_dvd_right hBase_M5 _
    have hR13_dvd : ∀ x ∈ R13_list.toFinset, x ∣ 5 ^ r5 * M5_no ∧ x < 13 * (5 ^ r5 * M5_no) ∧ ¬ 13 ∣ x := by
      intro x hx
      simp only [R13_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨one_dvd _, by clear * - hM5r_gt39; omega, by decide⟩
      · exact ⟨dvd_trans (by decide : 3 ∣ 22425) hBase_5, by clear * - hM5r_gt39; omega, by decide⟩
      · exact ⟨dvd_trans (by decide : 5 ∣ 22425) hBase_5, by clear * - hM5r_gt39; omega, by decide⟩
      · exact ⟨dvd_trans (by decide : 15 ∣ 22425) hBase_5, by clear * - hM5r_gt39; omega, by decide⟩
      · exact ⟨dvd_trans (by decide : 23 ∣ 22425) hBase_5, by clear * - hM5r_gt39; omega, by decide⟩
    set L1 := 5 ^ r5 * (51 + 5) - 5
    have hL1_eq : L1 + 5 = 56 * 5 ^ r5 := by
      have hpos : 5 ≤ 5 ^ r5 * 56 := by
        have h1 : 1 ≤ 5 ^ r5 := Nat.one_le_pow r5 5 (by decide)
        calc 5 ≤ 1 * 56 := by decide
          _ ≤ 5 ^ r5 * 56 := Nat.mul_le_mul_right 56 h1
      dsimp only [L1]; clear * - hpos; omega
    have hS_r13 : 2 * (L1 + 5) ≤ ∑ d ∈ A5r, d := by
      have h1 : 1 ≤ Q := Nat.succ_le_of_lt (by positivity)
      rw [hL1_eq]
      calc 2 * (56 * 5 ^ r5) = 5 ^ r5 * (2 * 56 * 1) := by ring
        _ ≤ 5 ^ r5 * (2 * 56 * Q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
        _ ≤ 5 ^ r5 * ∑ d ∈ A5, d := Nat.mul_le_mul_left _ hSA5_big
        _ ≤ ∑ d ∈ A5r, d := hA5r_sum
    obtain ⟨A13, hA13_dvd, hA13_sum, hA13_cov⟩ :=
      cover_mul_res_pow (q := 13) (c := 5) (M := 5 ^ r5 * M5_no) (L := L1) (R := R13_list.toFinset) (A := A5r)
        (by decide) (by rw [hR13_sum]; decide) hR13_dvd hR13_res hA5r_dvd hS_r13 hA5r_cov r13
    have hM13_gt39 : 39 < 13 ^ r13 * (5 ^ r5 * M5_no) :=
      lt_of_lt_of_le hM5r_gt39 (Nat.le_mul_of_pos_left _ (by positivity))
    have hBase_13 : 22425 ∣ 13 ^ r13 * (5 ^ r5 * M5_no) := dvd_mul_of_dvd_right hBase_5 _
    have hR23_dvd : ∀ x ∈ R23_list.toFinset,
        x ∣ 13 ^ r13 * (5 ^ r5 * M5_no) ∧ x < 23 * (13 ^ r13 * (5 ^ r5 * M5_no)) ∧ ¬ 23 ∣ x := by
      intro x hx
      simp only [R23_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨one_dvd _, by clear * - hM13_gt39; omega, by decide⟩
      · exact ⟨dvd_trans (by decide : 3 ∣ 22425) hBase_13, by clear * - hM13_gt39; omega, by decide⟩
      · exact ⟨dvd_trans (by decide : 5 ∣ 22425) hBase_13, by clear * - hM13_gt39; omega, by decide⟩
      · exact ⟨dvd_trans (by decide : 13 ∣ 22425) hBase_13, by clear * - hM13_gt39; omega, by decide⟩
      · exact ⟨dvd_trans (by decide : 39 ∣ 22425) hBase_13, by clear * - hM13_gt39; omega, by decide⟩
    set L2 := 13 ^ r13 * (L1 + 5) - 5
    have hL2_eq : L2 + 5 = 56 * (5 ^ r5 * 13 ^ r13) := by
      have hcomm : 13 ^ r13 * (56 * 5 ^ r5) = 56 * (5 ^ r5 * 13 ^ r13) := by ring
      have hpos : 5 ≤ 56 * (5 ^ r5 * 13 ^ r13) := by
        have h1 : 1 ≤ 5 ^ r5 := Nat.one_le_pow r5 5 (by decide)
        have h2 : 1 ≤ 13 ^ r13 := Nat.one_le_pow r13 13 (by decide)
        have h12 : 1 ≤ 5 ^ r5 * 13 ^ r13 := Nat.mul_le_mul h1 h2
        calc 5 ≤ 56 * 1 := by decide
          _ ≤ 56 * (5 ^ r5 * 13 ^ r13) := Nat.mul_le_mul_left 56 h12
      dsimp only [L2]; rw [hL1_eq, hcomm]; clear * - hpos; omega
    have hS_r23 : 2 * (L2 + 5) ≤ ∑ d ∈ A13, d := by
      have h1 : 1 ≤ Q := Nat.succ_le_of_lt (by positivity)
      rw [hL2_eq]
      calc 2 * (56 * (5 ^ r5 * 13 ^ r13)) = 13 ^ r13 * (5 ^ r5 * (2 * 56 * 1)) := by ring
        _ ≤ 13 ^ r13 * (5 ^ r5 * (2 * 56 * Q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1))
        _ ≤ 13 ^ r13 * (5 ^ r5 * ∑ d ∈ A5, d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSA5_big)
        _ ≤ 13 ^ r13 * ∑ d ∈ A5r, d := Nat.mul_le_mul_left _ hA5r_sum
        _ ≤ ∑ d ∈ A13, d := hA13_sum
    obtain ⟨Af, hAf_dvd, hAf_sum, hAf_cov⟩ :=
      cover_mul_res_pow (q := 23) (c := 5) (M := 13 ^ r13 * (5 ^ r5 * M5_no)) (L := L2)
        (R := R23_list.toFinset) (A := A13)
        (by decide) (by rw [hR23_sum]; decide) hR23_dvd hR23_res hA13_dvd hS_r23 hA13_cov r23
    have hQeq : 23 ^ r23 * (13 ^ r13 * (5 ^ r5 * M5_no)) = n := by rw [hn_eq_Q]; dsimp only [Q]; ring
    have hLf_le : 23 ^ r23 * (L2 + 5) - 5 ≤ 56 * Q := by
      rw [hL2_eq]
      have h1 : 23 ^ r23 * (56 * (5 ^ r5 * 13 ^ r13)) = 56 * Q := by dsimp only [Q]; ring
      rw [h1]; exact Nat.sub_le _ _
    have h56Q_le : 56 * Q ≤ 15000000000 := le_trans (Nat.mul_le_mul_left 56 hQ_le) (by decide)
    have h8M5_le : 8 * M5_no ≤ 10 * ∑ d ∈ A5, d := by
      calc 8 * M5_no = p3 ^ a3 * (8 * M8_no) := by dsimp only [M5_no]; ring
        _ ≤ p3 ^ a3 * (10 * ∑ d ∈ A4, d) := by
            refine Nat.mul_le_mul_left _ ?_
            have h1 : 19239 * (8 * M8_no) ≤ 19239 * (10 * ∑ d ∈ A4, d) := by
              calc 19239 * (8 * M8_no) = 8 * (19239 * M8_no) := by ring
                _ ≤ 8 * (22425 * ∑ d ∈ A4, d) := Nat.mul_le_mul_left 8 hS4_prop
                _ = (8 * 22425) * ∑ d ∈ A4, d := by ring
                _ ≤ (10 * 19239) * ∑ d ∈ A4, d := Nat.mul_le_mul_right _ (by decide)
                _ = 19239 * (10 * ∑ d ∈ A4, d) := by ring
            exact Nat.le_of_mul_le_mul_left h1 (by decide)
        _ = 10 * (p3 ^ a3 * ∑ d ∈ A4, d) := by ring
        _ ≤ 10 * ∑ d ∈ A5, d := Nat.mul_le_mul_left 10 hA5_sum
    have h8n_le : 8 * n ≤ 10 * ∑ d ∈ Af, d := by
      calc 8 * n = 23 ^ r23 * (13 ^ r13 * (5 ^ r5 * (8 * M5_no))) := by rw [hn_eq_Q]; dsimp only [Q]; ring
        _ ≤ 23 ^ r23 * (13 ^ r13 * (5 ^ r5 * (10 * ∑ d ∈ A5, d))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h8M5_le))
        _ = 10 * (23 ^ r23 * (13 ^ r13 * (5 ^ r5 * ∑ d ∈ A5, d))) := by ring
        _ ≤ 10 * (23 ^ r23 * (13 ^ r13 * ∑ d ∈ A5r, d)) :=
            Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA5r_sum))
        _ ≤ 10 * (23 ^ r23 * ∑ d ∈ A13, d) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ hA13_sum)
        _ ≤ 10 * ∑ d ∈ Af, d := Nat.mul_le_mul_left 10 hAf_sum
    have h5Δ : 5 * Δ < n := by
      have h11 := sigma_n_lt_11_5 (e5 := e5) (e13 := e13) (e23 := e23) (e37 := e37) (e43 := e43)
        (a1 := a1) (a2 := a2) (a3 := a3) hp1_47 hp2_53 hp3_59
      have hsig_lt : 5 * ∑ d ∈ n.divisors, d < 11 * n := by rw [hsum_eq]; exact h11
      clear * - hsig_lt hDelta; omega
    have hΔ_lo : 23 ^ r23 * (L2 + 5) - 5 ≤ Δ := le_trans hLf_le (le_trans h56Q_le (le_of_lt hΔ_gt))
    have hΔ_hi : Δ ≤ (∑ d ∈ Af, d) - (23 ^ r23 * (L2 + 5) - 5) := by
      clear * - hLf_le h56Q_le hΔ_gt h8n_le h5Δ; omega
    obtain ⟨T, hTsub, hTsum⟩ := hAf_cov Δ hΔ_lo hΔ_hi
    refine pseudoperfect_of_complement hn_pos hDelta T ?_ hTsum
    intro d hd
    obtain ⟨hdvd, hlt⟩ := hAf_dvd d (hTsub hd)
    rw [hQeq] at hdvd hlt
    exact Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩

/- ### Part 3: Certified `c2_1`/`c2_sq` prime sieves and 6-shard `(e5, e13)` kernel certificate for `Δ ∈ {2, 10}` -/

private lemma dvd_delta_of_dvd {n Δ q : ℕ}
    (hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ) (hqn : q ∣ n) (hqsig : q ∣ ∑ d ∈ n.divisors, d) :
    q ∣ Δ := by
  have h2n : q ∣ 2 * n := dvd_mul_of_dvd_right hqn 2
  rw [hDelta] at hqsig
  exact (Nat.dvd_add_right h2n).mp hqsig

private def sp43 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def ps43 (p : ℕ) : Bool := sp43.all (fun q => p % q != 0)

private lemma prime_ps43 {p : ℕ} (hp : p.Prime) (h47 : 47 ≤ p) : ps43 p = true := by
  unfold ps43
  rw [List.all_eq_true]
  intro q hq
  rw [bne_iff_ne]
  intro hm
  have hq_lt : q < 47 := by
    simp only [sp43, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> decide
  have hq_p : q.Prime := by
    simp only [sp43, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> norm_num
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_p hp).mp (Nat.dvd_of_mod_eq_zero hm)
  clear * - hqp hq_lt h47; omega

private def c1 : List ℕ :=
  [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 421, 431, 433]

private def c2_1 : List ℕ :=
  [61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199,
  211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379,
  397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601,
  607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769,
  787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009,
  1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213,
  1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453,
  1459, 1471, 1483, 1489]

private def c2_sq : List ℕ :=
  [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
  383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
  577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853]

private def coversStep (step : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, cur, [] => if ps43 cur then false else coversStep step fuel (cur + step) []
  | fuel + 1, cur, c :: cs =>
    if cur == c then coversStep step fuel (cur + step) cs
    else if ps43 cur then false
    else coversStep step fuel (cur + step) (c :: cs)

private lemma coversStep_sound (step : ℕ) :
    ∀ fuel cur cs, coversStep step fuel cur cs = true →
      ∀ i < fuel, ps43 (cur + step * i) = true → cur + step * i ∈ cs
  | 0, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | fuel + 1, cur, [], hck, i, hi, hg => by
      unfold coversStep at hck
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero] at hg
        simp only [hg, ↓reduceIte] at hck
        exact absurd hck Bool.false_ne_true
      | succ j =>
        have hng : ps43 cur = false := by cases h : ps43 cur <;> simp_all
        simp only [hng, Bool.false_eq_true, ↓reduceIte] at hck
        have hrew : cur + step * (j + 1) = (cur + step) + step * j := by ring
        rw [hrew] at hg ⊢
        exact coversStep_sound step fuel (cur + step) [] hck j (by omega) hg
  | fuel + 1, cur, c :: cs, hck, i, hi, hg => by
      unfold coversStep at hck
      by_cases heq : cur = c
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte] at hck
        cases i with
        | zero => simp
        | succ j =>
          have hrew : cur + step * (j + 1) = (cur + step) + step * j := by ring
          rw [hrew] at hg ⊢
          exact List.mem_cons_of_mem cur (coversStep_sound step fuel (cur + step) cs hck j (by omega) hg)
      · have hbeq : (cur == c) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hck
        cases i with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero] at hg
          simp only [hg, ↓reduceIte] at hck
          exact absurd hck Bool.false_ne_true
        | succ j =>
          have hng : ps43 cur = false := by cases h : ps43 cur <;> simp_all
          simp only [hng, Bool.false_eq_true, ↓reduceIte] at hck
          have hrew : cur + step * (j + 1) = (cur + step) + step * j := by ring
          rw [hrew] at hg ⊢
          exact coversStep_sound step fuel (cur + step) (c :: cs) hck j (by omega) hg

private lemma cov1_ok     : coversStep 2 194 47 c1 = true    := by decide +kernel
private lemma cov2_1_ok   : coversStep 6 243 55 c2_1 = true  := by decide +kernel
private lemma cov2_sq_ok  : coversStep 2 401 53 c2_sq = true := by decide +kernel

private def sortedGe2 : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, x :: xs => decide (prev ≤ x) && sortedGe2 x xs

private lemma sortedGe2_sound : ∀ prev cs, sortedGe2 prev cs = true →
    cs.Pairwise (· ≤ ·) ∧ (∀ x ∈ cs, prev ≤ x)
  | _, [], _ => ⟨List.Pairwise.nil, fun _ h => absurd h (List.not_mem_nil)⟩
  | prev, x :: xs, h => by
    unfold sortedGe2 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hpw, hall⟩ := sortedGe2_sound x xs h.2
    refine ⟨List.pairwise_cons.mpr ⟨hall, hpw⟩, fun y hy => ?_⟩
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h.1
    · exact le_trans h.1 (hall y hy)

private lemma c2_1_sge2  : sortedGe2 2 c2_1 = true  := by decide +kernel
private lemma c2_sq_sge2 : sortedGe2 2 c2_sq = true := by decide +kernel

private lemma unique_q_of_ge2 {M8 sM8 q a Δ : ℕ} (hdef : sM8 < 2 * M8) (hΔ : Δ < sM8)
    (hq : 2 ≤ q) (ha : 2 ≤ a) (heq : sM8 * sigmaPE q a = 2 * M8 * q ^ a + Δ) :
    q = sM8 / (2 * M8 - sM8) + 1 := by
  set D8 := 2 * M8 - sM8
  have hD8_pos : 0 < D8 := by clear * - hdef; omega
  have h2M8 : 2 * M8 = D8 + sM8 := by clear * - hdef; omega
  have hsig_split : sigmaPE q a = sigmaPE q (a - 1) + q ^ a := by
    have : a = (a - 1) + 1 := by clear * - ha; omega
    conv_lhs => rw [this]
    simp only [sigmaPE]; rw [← this]
  have hkey : D8 * q ^ a + Δ = sM8 * sigmaPE q (a - 1) := by
    rw [hsig_split, mul_add] at heq
    have h2 : 2 * M8 * q ^ a = D8 * q ^ a + sM8 * q ^ a := by rw [h2M8]; ring
    rw [h2] at heq
    clear * - heq; omega
  have hsig_ge : q ^ (a - 1) + 1 ≤ sigmaPE q (a - 1) := by
    have : a - 1 = (a - 2) + 1 := by clear * - ha; omega
    rw [this, sigmaPE]
    have hge1 : 1 ≤ sigmaPE q (a - 2) := le_trans (Nat.one_le_pow _ _ (by clear * - hq; omega)) (pow_le_sigmaPE q (a - 2))
    clear * - hge1; omega
  have hgt : sM8 < D8 * q := by
    have hq_pow : q ^ a = q * q ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by clear * - ha; omega)]
    have hmul : sM8 * q ^ (a - 1) < (D8 * q) * q ^ (a - 1) := by
      have h1 : sM8 * q ^ (a - 1) + sM8 ≤ sM8 * sigmaPE q (a - 1) := by
        calc sM8 * q ^ (a - 1) + sM8 = sM8 * (q ^ (a - 1) + 1) := by ring
          _ ≤ sM8 * sigmaPE q (a - 1) := Nat.mul_le_mul_left sM8 hsig_ge
      rw [← hkey, hq_pow] at h1
      have h2 : D8 * (q * q ^ (a - 1)) = (D8 * q) * q ^ (a - 1) := by ring
      clear * - h1 h2 hΔ; omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hlt : D8 * q < sM8 + D8 := by
    have hsp := sigmaPE_mul_pred_lt (p := q) (by clear * - hq; omega) (a - 1)
    have hpow : q ^ (a - 1 + 1) = q ^ a := by congr 1; clear * - ha; omega
    rw [hpow] at hsp
    have h1 : (D8 * (q - 1)) * q ^ a < sM8 * q ^ a := by
      calc (D8 * (q - 1)) * q ^ a = (q - 1) * (D8 * q ^ a) := by ring
        _ ≤ (q - 1) * (sM8 * sigmaPE q (a - 1)) := Nat.mul_le_mul_left (q - 1) (by clear * - hkey; omega)
        _ = sM8 * (sigmaPE q (a - 1) * (q - 1)) := by ring
        _ < sM8 * q ^ a := Nat.mul_lt_mul_of_pos_left hsp (by clear * - hΔ; omega)
    have h2 : D8 * (q - 1) < sM8 := Nat.lt_of_mul_lt_mul_right h1
    have h3 : D8 * q = D8 * (q - 1) + D8 := by
      have : q = (q - 1) + 1 := by clear * - hq; omega
      conv_lhs => rw [this]
      ring
    clear * - h2 h3; omega
  have hdiv := Nat.div_add_mod sM8 D8
  have hmod := Nat.mod_lt sM8 hD8_pos
  have hlo : D8 * (sM8 / D8) < D8 * q := by clear * - hgt hdiv; omega
  have hhi : D8 * q < D8 * (sM8 / D8 + 2) := by
    have : D8 * (sM8 / D8 + 2) = D8 * (sM8 / D8) + D8 + D8 := by ring
    clear * - hlt hdiv hmod this; omega
  have hq1 : sM8 / D8 < q := Nat.lt_of_mul_lt_mul_left hlo
  have hq2 : q < sM8 / D8 + 2 := Nat.lt_of_mul_lt_mul_left hhi
  clear * - hq1 hq2; omega

private def badMod (s : ℕ) : Bool :=
  s % 3 == 0 || s % 13 == 0 || s % 23 == 0 || s % 37 == 0 || s % 43 == 0

private def checkA3Ge2 (M8 sM8 q Δ : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, qa, sqa =>
    if LIMIT ≤ M8 * qa then true
    else if sM8 * sqa == 2 * M8 * qa + Δ then false
    else
      let qa2 := qa * q
      checkA3Ge2 M8 sM8 q Δ fuel qa2 (sqa + qa2)

private lemma checkA3Ge2_sound {M8 sM8 q Δ : ℕ} (hq : 0 < q) :
    ∀ fuel k, checkA3Ge2 M8 sM8 q Δ fuel (q ^ k) (sigmaPE q k) = true →
      ∀ a, k ≤ a → a < k + fuel → M8 * q ^ a < LIMIT →
        sM8 * sigmaPE q a ≠ 2 * M8 * q ^ a + Δ := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt _; exact absurd hlt (by omega)
  | succ fuel ih =>
    intro k hck a hka hlt hlim
    unfold checkA3Ge2 at hck
    by_cases heq : a = k
    · subst heq
      have hnl : ¬ (LIMIT ≤ M8 * q ^ a) := not_le_of_gt hlim
      simp only [hnl, ↓reduceIte] at hck
      intro hbad
      have hbeq : (sM8 * sigmaPE q a == 2 * M8 * q ^ a + Δ) = true := beq_iff_eq.mpr hbad
      simp only [hbeq, ↓reduceIte] at hck
      exact Bool.false_ne_true hck
    · have hlt_k : k < a := by clear * - hka heq; omega
      have hnl : ¬ (LIMIT ≤ M8 * q ^ k) := not_le_of_gt (lt_of_le_of_lt
        (Nat.mul_le_mul_left M8 (Nat.pow_le_pow_right hq hka)) hlim)
      simp only [hnl, ↓reduceIte] at hck
      have hne : (sM8 * sigmaPE q k == 2 * M8 * q ^ k + Δ) = false := by
        cases h : (sM8 * sigmaPE q k == 2 * M8 * q ^ k + Δ)
        · rfl
        · simp only [h, ↓reduceIte] at hck; exact absurd hck Bool.false_ne_true
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hck
      have hpow : q ^ k * q = q ^ (k + 1) := by rw [pow_succ]
      have hsig : sigmaPE q k + q ^ (k + 1) = sigmaPE q (k + 1) := by simp [sigmaPE]
      rw [hpow, hsig] at hck
      exact ih (k + 1) hck a (by clear * - hlt_k; omega) (by clear * - hlt; omega) hlim

private def checkDelta (M8 sM8 D8 p2 Δ : ℕ) : Bool :=
  let ok1 : Bool :=
    if (sM8 - Δ) % D8 != 0 then true else
    let p3 := (sM8 - Δ) / D8
    if p3 < p2 + 2 || LIMIT ≤ M8 * p3 || !ps43 p3 || badMod (p3 + 1) then true else false
  let ok2 : Bool :=
    let q := sM8 / D8 + 1
    if q < p2 + 2 || LIMIT ≤ M8 * (q * q) then true else
    checkA3Ge2 M8 sM8 q Δ 6 (q * q) (q * q + q + 1)
  ok1 && ok2

private def checkLeaf (M8 sM8 p2 : ℕ) : Bool :=
  if 2 * M8 ≤ sM8 || badMod sM8 then true else
  if sM8 * (p2 + 2) ≤ 2 * M8 * (p2 + 1) then true else
  let D8 := 2 * M8 - sM8
  checkDelta M8 sM8 D8 p2 2 && checkDelta M8 sM8 D8 p2 10

private def checkA2Ge2 (M7 sM7 p2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, spa =>
    let M8 := M7 * pa
    if LIMIT ≤ M8 * (p2 + 2) then true
    else
      let pa2 := pa * p2
      checkLeaf M8 (sM7 * spa) p2 && checkA2Ge2 M7 sM7 p2 fuel pa2 (spa + pa2)

private lemma checkA2Ge2_sound {M7 sM7 p2 : ℕ} (hp2 : 0 < p2) :
    ∀ fuel k, checkA2Ge2 M7 sM7 p2 fuel (p2 ^ k) (sigmaPE p2 k) = true →
      ∀ a, k ≤ a → a < k + fuel → M7 * p2 ^ a * (p2 + 2) < LIMIT →
        checkLeaf (M7 * p2 ^ a) (sM7 * sigmaPE p2 a) p2 = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt _; exact absurd hlt (by omega)
  | succ fuel ih =>
    intro k hck a hka hlt hlim
    unfold checkA2Ge2 at hck; dsimp only at hck
    have hnl : ¬ (LIMIT ≤ M7 * p2 ^ k * (p2 + 2)) := not_le_of_gt (lt_of_le_of_lt
      (Nat.mul_le_mul_right (p2 + 2) (Nat.mul_le_mul_left M7 (Nat.pow_le_pow_right hp2 hka))) hlim)
    simp only [hnl, ↓reduceIte, Bool.and_eq_true] at hck
    by_cases heq : a = k
    · subst heq; exact hck.1
    · have hpow : p2 ^ k * p2 = p2 ^ (k + 1) := by rw [pow_succ]
      have hsig : sigmaPE p2 k + p2 ^ (k + 1) = sigmaPE p2 (k + 1) := by simp [sigmaPE]
      have hnext := hck.2
      rw [hpow, hsig] at hnext
      exact ih (k + 1) hnext a (by clear * - hka heq; omega) (by clear * - hlt; omega) hlim

private def stopP2 (M7 sM7 cur : ℕ) : Bool :=
  LIMIT ≤ M7 * cur * (cur + 2) || sM7 * (cur * (cur + 2)) ≤ 2 * M7 * ((cur - 1) * (cur + 1))

private def stopP2Sq (M7 sM7 cur : ℕ) : Bool :=
  LIMIT ≤ M7 * cur * cur * (cur + 2) || sM7 * (cur * (cur + 2)) ≤ 2 * M7 * ((cur - 1) * (cur + 1))

private lemma ratio_pair_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (a - 1) * (a + 1) * (b * (b + 2)) ≤ a * (a + 2) * ((b - 1) * (b + 1)) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by clear * - ha; omega⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h1 : a' + 1 - 1 = a' := by omega
  have h2 : a' + 1 + d - 1 = a' + d := by omega
  rw [h1, h2]
  have h3 : (a' + 1) * (a' + 1 + 2) * ((a' + d) * (a' + 1 + d + 1)) =
      a' * (a' + 1 + 1) * ((a' + 1 + d) * (a' + 1 + d + 2)) +
      d * (2 * a' * a' + 2 * a' * d + 6 * a' + 3 * d + 6) := by ring
  rw [h3]; exact Nat.le_add_right _ _

private lemma stopP2_false_of_active {M7 sM7 cur p2 : ℕ} (_hM7 : 0 < M7) (_hsM7 : 0 < sM7)
    (hcur : 2 ≤ cur) (hle : cur ≤ p2)
    (hlim : M7 * p2 * (p2 + 2) < LIMIT)
    (hab : 2 * M7 * ((p2 - 1) * (p2 + 1)) < sM7 * (p2 * (p2 + 2))) :
    stopP2 M7 sM7 cur = false := by
  unfold stopP2
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M7 hle) (by clear * - hle; omega)) hlim), ?_⟩
  apply not_le_of_gt
  have hmono := ratio_pair_mono hcur hle
  have hpos1 : 0 < p2 * (p2 + 2) := by
    have : 2 ≤ p2 := le_trans hcur hle; positivity
  have hmul : (2 * M7 * ((cur - 1) * (cur + 1))) * (p2 * (p2 + 2)) <
      (sM7 * (cur * (cur + 2))) * (p2 * (p2 + 2)) := by
    calc (2 * M7 * ((cur - 1) * (cur + 1))) * (p2 * (p2 + 2))
        = (2 * M7) * ((cur - 1) * (cur + 1) * (p2 * (p2 + 2))) := by ring
      _ ≤ (2 * M7) * (cur * (cur + 2) * ((p2 - 1) * (p2 + 1))) := Nat.mul_le_mul_left _ hmono
      _ = (cur * (cur + 2)) * (2 * M7 * ((p2 - 1) * (p2 + 1))) := by ring
      _ < (cur * (cur + 2)) * (sM7 * (p2 * (p2 + 2))) := Nat.mul_lt_mul_of_pos_left hab (by positivity)
      _ = (sM7 * (cur * (cur + 2))) * (p2 * (p2 + 2)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma stopP2Sq_false_of_active {M7 sM7 cur p2 : ℕ} (_hM7 : 0 < M7) (_hsM7 : 0 < sM7)
    (hcur : 2 ≤ cur) (hle : cur ≤ p2)
    (hlim : M7 * p2 * p2 * (p2 + 2) < LIMIT)
    (hab : 2 * M7 * ((p2 - 1) * (p2 + 1)) < sM7 * (p2 * (p2 + 2))) :
    stopP2Sq M7 sM7 cur = false := by
  unfold stopP2Sq
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M7 hle) hle) (by clear * - hle; omega)) hlim), ?_⟩
  apply not_le_of_gt
  have hmono := ratio_pair_mono hcur hle
  have hpos1 : 0 < p2 * (p2 + 2) := by
    have : 2 ≤ p2 := le_trans hcur hle; positivity
  have hmul : (2 * M7 * ((cur - 1) * (cur + 1))) * (p2 * (p2 + 2)) <
      (sM7 * (cur * (cur + 2))) * (p2 * (p2 + 2)) := by
    calc (2 * M7 * ((cur - 1) * (cur + 1))) * (p2 * (p2 + 2))
        = (2 * M7) * ((cur - 1) * (cur + 1) * (p2 * (p2 + 2))) := by ring
      _ ≤ (2 * M7) * (cur * (cur + 2) * ((p2 - 1) * (p2 + 1))) := Nat.mul_le_mul_left _ hmono
      _ = (cur * (cur + 2)) * (2 * M7 * ((p2 - 1) * (p2 + 1))) := by ring
      _ < (cur * (cur + 2)) * (sM7 * (p2 * (p2 + 2))) := Nat.mul_lt_mul_of_pos_left hab (by positivity)
      _ = (sM7 * (cur * (cur + 2))) * (p2 * (p2 + 2)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private def checkList1 (M7 sM7 lo : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if p2 < lo then checkList1 M7 sM7 lo rest
    else if stopP2 M7 sM7 p2 then true
    else checkLeaf (M7 * p2) (sM7 * (p2 + 1)) p2 && checkList1 M7 sM7 lo rest

private lemma checkList1_sound {M7 sM7 lo : ℕ} (hM7 : 0 < M7) (hsM7 : 0 < sM7) :
    ∀ cs : List ℕ, cs.Pairwise (· ≤ ·) → (∀ x ∈ cs, 2 ≤ x) →
      checkList1 M7 sM7 lo cs = true →
      ∀ p2 ∈ cs, lo ≤ p2 → M7 * p2 * (p2 + 2) < LIMIT →
        2 * M7 * ((p2 - 1) * (p2 + 1)) < sM7 * (p2 * (p2 + 2)) →
        checkLeaf (M7 * p2) (sM7 * (p2 + 1)) p2 = true := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ hmem; exact absurd hmem (List.not_mem_nil)
  | cons c rest ih =>
    intro hpw hge2 hck p2 hmem hlo hlim hab
    obtain ⟨hc_le, hpw_r⟩ := List.pairwise_cons.mp hpw
    have hc2 : 2 ≤ c := hge2 c (by simp)
    have hge2_r : ∀ x ∈ rest, 2 ≤ x := fun x hx => hge2 x (List.mem_cons_of_mem c hx)
    unfold checkList1 at hck
    by_cases hlt : c < lo
    · simp only [hlt, ↓reduceIte] at hck
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmr
      · exact absurd hlt (not_lt_of_ge hlo)
      · exact ih hpw_r hge2_r hck p2 hmr hlo hlim hab
    · simp only [hlt, ↓reduceIte] at hck
      have hcp2 : c ≤ p2 := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmr
        · exact le_rfl
        · exact hc_le p2 hmr
      have hst : stopP2 M7 sM7 c = false := stopP2_false_of_active hM7 hsM7 hc2 hcp2 hlim hab
      simp only [hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmr
      · exact hck.1
      · exact ih hpw_r hge2_r hck.2 p2 hmr hlo hlim hab

private def checkListSq (M7 sM7 lo : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if p2 < lo then checkListSq M7 sM7 lo rest
    else if stopP2Sq M7 sM7 p2 then true
    else checkA2Ge2 M7 sM7 p2 5 (p2 * p2) (p2 * p2 + p2 + 1) && checkListSq M7 sM7 lo rest

private lemma checkListSq_sound {M7 sM7 lo : ℕ} (hM7 : 0 < M7) (hsM7 : 0 < sM7) :
    ∀ cs : List ℕ, cs.Pairwise (· ≤ ·) → (∀ x ∈ cs, 2 ≤ x) →
      checkListSq M7 sM7 lo cs = true →
      ∀ p2 ∈ cs, lo ≤ p2 → M7 * p2 * p2 * (p2 + 2) < LIMIT →
        2 * M7 * ((p2 - 1) * (p2 + 1)) < sM7 * (p2 * (p2 + 2)) →
        checkA2Ge2 M7 sM7 p2 5 (p2 * p2) (p2 * p2 + p2 + 1) = true := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ hmem; exact absurd hmem (List.not_mem_nil)
  | cons c rest ih =>
    intro hpw hge2 hck p2 hmem hlo hlim hab
    obtain ⟨hc_le, hpw_r⟩ := List.pairwise_cons.mp hpw
    have hc2 : 2 ≤ c := hge2 c (by simp)
    have hge2_r : ∀ x ∈ rest, 2 ≤ x := fun x hx => hge2 x (List.mem_cons_of_mem c hx)
    unfold checkListSq at hck
    by_cases hlt : c < lo
    · simp only [hlt, ↓reduceIte] at hck
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmr
      · exact absurd hlt (not_lt_of_ge hlo)
      · exact ih hpw_r hge2_r hck p2 hmr hlo hlim hab
    · simp only [hlt, ↓reduceIte] at hck
      have hcp2 : c ≤ p2 := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmr
        · exact le_rfl
        · exact hc_le p2 hmr
      have hst : stopP2Sq M7 sM7 c = false := stopP2Sq_false_of_active hM7 hsM7 hc2 hcp2 hlim hab
      simp only [hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmr
      · exact hck.1
      · exact ih hpw_r hge2_r hck.2 p2 hmr hlo hlim hab

private def mod6Ge (x : ℕ) : ℕ :=
  let r := x % 6
  if r == 1 then x else if r == 0 then x + 1 else x + (7 - r)

private def checkStep6 (M7 sM7 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, cur =>
    if stopP2 M7 sM7 cur then true
    else (if ps43 cur then checkLeaf (M7 * cur) (sM7 * (cur + 1)) cur else true) &&
      checkStep6 M7 sM7 fuel (cur + 6)

private lemma checkStep6_sound {M7 sM7 : ℕ} (hM7 : 0 < M7) (hsM7 : 0 < sM7) :
    ∀ fuel cur, 2 ≤ cur → checkStep6 M7 sM7 fuel cur = true →
      ∀ k, M7 * (cur + 6 * k) * (cur + 6 * k + 2) < LIMIT →
        2 * M7 * ((cur + 6 * k - 1) * (cur + 6 * k + 1)) < sM7 * ((cur + 6 * k) * (cur + 6 * k + 2)) →
        ps43 (cur + 6 * k) = true →
        checkLeaf (M7 * (cur + 6 * k)) (sM7 * (cur + 6 * k + 1)) (cur + 6 * k) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; unfold checkStep6 at h; exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    intro cur hcur hck k hlim hab hps
    unfold checkStep6 at hck
    have hst : stopP2 M7 sM7 cur = false :=
      stopP2_false_of_active hM7 hsM7 hcur (by omega) hlim hab
    simp only [hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at hps ⊢
      have h1 := hck.1
      simp only [hps, ↓reduceIte] at h1
      exact h1
    | succ j =>
      have hrew : cur + 6 * (j + 1) = (cur + 6) + 6 * j := by ring
      rw [hrew] at hlim hab hps ⊢
      exact ih (cur + 6) (by clear * - hcur; omega) hck.2 j hlim hab hps

private def checkM7 (M7 sM7 p1 : ℕ) : Bool :=
  if 2 * M7 ≤ sM7 || badMod sM7 then true else
  let D7 := 2 * M7 - sM7
  let lo0 := sM7 / D7 + 1
  let lo := if p1 + 2 ≤ lo0 then lo0 else p1 + 2
  if stopP2 M7 sM7 lo then true else
  let ok1 :=
    if stopP2 M7 sM7 1511 then checkList1 M7 sM7 lo c2_1
    else checkStep6 M7 sM7 10 (mod6Ge lo)
  let okSq :=
    if stopP2Sq M7 sM7 lo then true
    else stopP2Sq M7 sM7 855 && checkListSq M7 sM7 lo c2_sq
  ok1 && okSq

private def checkA1 (B sB p1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, spa =>
    let M7 := B * pa
    if LIMIT ≤ M7 * (p1 + 2) * (p1 + 4) then true
    else
      let pa2 := pa * p1
      checkM7 M7 (sB * spa) p1 && checkA1 B sB p1 fuel pa2 (spa + pa2)

private lemma checkA1_sound {B sB p1 : ℕ} (hp1 : 0 < p1) :
    ∀ fuel k, checkA1 B sB p1 fuel (p1 ^ k) (sigmaPE p1 k) = true →
      ∀ a, k ≤ a → a < k + fuel → B * p1 ^ a * (p1 + 2) * (p1 + 4) < LIMIT →
        checkM7 (B * p1 ^ a) (sB * sigmaPE p1 a) p1 = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt _; exact absurd hlt (by omega)
  | succ fuel ih =>
    intro k hck a hka hlt hlim
    unfold checkA1 at hck; dsimp only at hck
    have hnl : ¬ (LIMIT ≤ B * p1 ^ k * (p1 + 2) * (p1 + 4)) := not_le_of_gt (lt_of_le_of_lt
      (Nat.mul_le_mul_right (p1 + 4) (Nat.mul_le_mul_right (p1 + 2)
        (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hp1 hka)))) hlim)
    simp only [hnl, ↓reduceIte, Bool.and_eq_true] at hck
    by_cases heq : a = k
    · subst heq; exact hck.1
    · have hpow : p1 ^ k * p1 = p1 ^ (k + 1) := by rw [pow_succ]
      have hsig : sigmaPE p1 k + p1 ^ (k + 1) = sigmaPE p1 (k + 1) := by simp [sigmaPE]
      have hnext := hck.2
      rw [hpow, hsig] at hnext
      exact ih (k + 1) hnext a (by clear * - hka heq; omega) (by clear * - hlt; omega) hlim

private def checkM6 (B sB : ℕ) : Bool :=
  if LIMIT ≤ B * T0 || badMod sB || sB * (47 * 53 * 59) ≤ 2 * B * (46 * 52 * 58) then true else
  c1.all fun p1 =>
    if LIMIT ≤ B * p1 * (p1 + 2) * (p1 + 4) then true else
    if sB * (p1 * (p1 + 2) * (p1 + 4)) ≤ 2 * B * ((p1 - 1) * (p1 + 1) * (p1 + 3)) then true else
    checkA1 B sB p1 6 p1 (p1 + 1)

private def checkE43 (B sB : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, spa =>
    let B' := B * pa
    if LIMIT ≤ B' * T0 then true
    else
      let pa2 := pa * 43
      checkM6 B' (sB * spa) && checkE43 B sB fuel pa2 (spa + pa2)

private lemma checkE43_sound {B sB : ℕ} :
    ∀ fuel k, checkE43 B sB fuel (43 ^ k) (sigmaPE 43 k) = true →
      ∀ e, k ≤ e → e < k + fuel → B * 43 ^ e * T0 < LIMIT →
        checkM6 (B * 43 ^ e) (sB * sigmaPE 43 e) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt _; exact absurd hlt (by omega)
  | succ fuel ih =>
    intro k hck e hke hlt hlim
    unfold checkE43 at hck; dsimp only at hck
    have hnl : ¬ (LIMIT ≤ B * 43 ^ k * T0) := not_le_of_gt (lt_of_le_of_lt
      (Nat.mul_le_mul_right T0 (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0 < 43) hke))) hlim)
    simp only [hnl, ↓reduceIte, Bool.and_eq_true] at hck
    by_cases heq : e = k
    · subst heq; exact hck.1
    · have hpow : 43 ^ k * 43 = 43 ^ (k + 1) := by rw [pow_succ]
      have hsig : sigmaPE 43 k + 43 ^ (k + 1) = sigmaPE 43 (k + 1) := by simp [sigmaPE]
      have hnext := hck.2
      rw [hpow, hsig] at hnext
      exact ih (k + 1) hnext e (by clear * - hke heq; omega) (by clear * - hlt; omega) hlim

private def checkE37 (B sB : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, spa =>
    let B' := B * pa
    if LIMIT ≤ B' * (43 * T0) then true
    else
      let pa2 := pa * 37
      (if badMod (sB * spa) then true else checkE43 B' (sB * spa) 7 43 44) && checkE37 B sB fuel pa2 (spa + pa2)

private lemma checkE37_sound {B sB : ℕ} :
    ∀ fuel k, checkE37 B sB fuel (37 ^ k) (sigmaPE 37 k) = true →
      ∀ e, k ≤ e → e < k + fuel → B * 37 ^ e * (43 * T0) < LIMIT →
        badMod (sB * sigmaPE 37 e) = false →
        checkE43 (B * 37 ^ e) (sB * sigmaPE 37 e) 7 43 44 = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt _ _; exact absurd hlt (by omega)
  | succ fuel ih =>
    intro k hck e hke hlt hlim hbm
    unfold checkE37 at hck; dsimp only at hck
    have hnl : ¬ (LIMIT ≤ B * 37 ^ k * (43 * T0)) := not_le_of_gt (lt_of_le_of_lt
      (Nat.mul_le_mul_right (43 * T0) (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0 < 37) hke))) hlim)
    simp only [hnl, ↓reduceIte, Bool.and_eq_true] at hck
    by_cases heq : e = k
    · subst heq; have h1 := hck.1; rw [hbm] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; exact h1
    · have hpow : 37 ^ k * 37 = 37 ^ (k + 1) := by rw [pow_succ]
      have hsig : sigmaPE 37 k + 37 ^ (k + 1) = sigmaPE 37 (k + 1) := by simp [sigmaPE]
      have hnext := hck.2
      rw [hpow, hsig] at hnext
      exact ih (k + 1) hnext e (by clear * - hke heq; omega) (by clear * - hlt; omega) hlim hbm

private def checkE23 (B sB : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, spa =>
    let B' := B * pa
    if LIMIT ≤ B' * (37 * 43 * T0) then true
    else
      let pa2 := pa * 23
      (if badMod (sB * spa) then true else checkE37 B' (sB * spa) 7 37 38) && checkE23 B sB fuel pa2 (spa + pa2)

private lemma checkE23_sound {B sB : ℕ} :
    ∀ fuel k, checkE23 B sB fuel (23 ^ k) (sigmaPE 23 k) = true →
      ∀ e, k ≤ e → e < k + fuel → B * 23 ^ e * (37 * 43 * T0) < LIMIT →
        badMod (sB * sigmaPE 23 e) = false →
        checkE37 (B * 23 ^ e) (sB * sigmaPE 23 e) 7 37 38 = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt _ _; exact absurd hlt (by omega)
  | succ fuel ih =>
    intro k hck e hke hlt hlim hbm
    unfold checkE23 at hck; dsimp only at hck
    have hnl : ¬ (LIMIT ≤ B * 23 ^ k * (37 * 43 * T0)) := not_le_of_gt (lt_of_le_of_lt
      (Nat.mul_le_mul_right (37 * 43 * T0) (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0 < 23) hke))) hlim)
    simp only [hnl, ↓reduceIte, Bool.and_eq_true] at hck
    by_cases heq : e = k
    · subst heq; have h1 := hck.1; rw [hbm] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; exact h1
    · have hpow : 23 ^ k * 23 = 23 ^ (k + 1) := by rw [pow_succ]
      have hsig : sigmaPE 23 k + 23 ^ (k + 1) = sigmaPE 23 (k + 1) := by simp [sigmaPE]
      have hnext := hck.2
      rw [hpow, hsig] at hnext
      exact ih (k + 1) hnext e (by clear * - hke heq; omega) (by clear * - hlt; omega) hlim hbm

private def checkOnePair (e5 e13 : ℕ) : Bool :=
  let s1 := 4 * sigmaPE 5 e5
  if badMod s1 then true else
  let B2 := 3 * 5 ^ e5 * 13 ^ e13
  let s2 := s1 * sigmaPE 13 e13
  if LIMIT ≤ B2 * (23 * 37 * 43 * T0) || badMod s2 then true else
  checkE23 B2 s2 8 23 24

private lemma shard_2_1  : checkOnePair 2 1 = true := by decide +kernel
private lemma shard_2_3  : checkOnePair 2 3 = true := by decide +kernel
private lemma shard_2_r  : [2, 4, 5, 6, 7, 8].all (checkOnePair 2) = true := by decide +kernel
private lemma shard_4_1  : checkOnePair 4 1 = true := by decide +kernel
private lemma shard_4_r  : [2, 3, 4, 5, 6, 7, 8].all (checkOnePair 4) = true := by decide +kernel
private lemma shard_rest : [3, 5, 6, 7, 8, 9, 10, 11, 12, 13].all
    (fun e5 => [1, 2, 3, 4, 5, 6, 7, 8].all (checkOnePair e5)) = true := by decide +kernel

private lemma checkOnePair_sound {e5 e13 : ℕ}
    (hck : checkOnePair e5 e13 = true)
    (hb1 : badMod (4 * sigmaPE 5 e5) = false)
    (hb2 : badMod (4 * sigmaPE 5 e5 * sigmaPE 13 e13) = false)
    (hlim : 3 * 5 ^ e5 * 13 ^ e13 * (23 * 37 * 43 * T0) < LIMIT) :
    checkE23 (3 * 5 ^ e5 * 13 ^ e13) (4 * sigmaPE 5 e5 * sigmaPE 13 e13) 8 23 24 = true := by
  unfold checkOnePair at hck; dsimp only at hck
  have hnl : decide (LIMIT ≤ 3 * 5 ^ e5 * 13 ^ e13 * (23 * 37 * 43 * T0)) = false :=
    decide_eq_false (not_le_of_gt hlim)
  rw [hb1, hb2, hnl] at hck
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hck
  exact hck

private lemma checkM6_sound {B sB p1 : ℕ}
    (hck : checkM6 B sB = true)
    (hlim0 : B * T0 < LIMIT) (hb : badMod sB = false)
    (hab0 : 2 * B * (46 * 52 * 58) < sB * (47 * 53 * 59))
    (hp1_mem : p1 ∈ c1)
    (hlim1 : B * p1 * (p1 + 2) * (p1 + 4) < LIMIT)
    (hab1 : 2 * B * ((p1 - 1) * (p1 + 1) * (p1 + 3)) < sB * (p1 * (p1 + 2) * (p1 + 4))) :
    checkA1 B sB p1 6 p1 (p1 + 1) = true := by
  unfold checkM6 at hck
  have hskip : (decide (LIMIT ≤ B * T0) || badMod sB || decide (sB * (47 * 53 * 59) ≤ 2 * B * (46 * 52 * 58))) = false := by
    rw [hb, decide_eq_false (not_le_of_gt hlim0), decide_eq_false (not_le_of_gt hab0)]; rfl
  rw [hskip] at hck
  simp only [Bool.false_eq_true, ↓reduceIte] at hck
  have hp1_ck := (List.all_eq_true.mp hck) p1 hp1_mem
  have hnl1 : ¬ (LIMIT ≤ B * p1 * (p1 + 2) * (p1 + 4)) := not_le_of_gt hlim1
  have hnab1 : ¬ (sB * (p1 * (p1 + 2) * (p1 + 4)) ≤ 2 * B * ((p1 - 1) * (p1 + 1) * (p1 + 3))) := not_le_of_gt hab1
  simp only [hnl1, hnab1, ↓reduceIte] at hp1_ck
  exact hp1_ck

private lemma checkM7_leaf_sound {M7 sM7 p1 p2 a2 p3 a3 : ℕ}
    (hM7_pos : 0 < M7) (hsM7_pos : 0 < sM7)
    (hck : checkM7 M7 sM7 p1 = true)
    (hdef : sM7 < 2 * M7) (hbm7 : badMod sM7 = false)
    (hp1_47 : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp2_53 : 53 ≤ p2) (hp2_o : Odd p2)
    (ha2 : 1 ≤ a2) (ha2_le : a2 ≤ 5) (hp23 : p2 + 2 ≤ p3) (hp3a : p3 ≤ p3 ^ a3)
    (hn_lt : M7 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hp2_gt_div : sM7 / (2 * M7 - sM7) + 1 ≤ p2)
    (hp2_lim : M7 * p2 * (p2 + 2) < LIMIT)
    (hp2_ab : 2 * M7 * ((p2 - 1) * (p2 + 1)) < sM7 * (p2 * (p2 + 2)))
    (hp2_ps : ps43 p2 = true)
    (hbm2_of_a1 : a2 = 1 → badMod (p2 + 1) = false) :
    checkLeaf (M7 * p2 ^ a2) (sM7 * sigmaPE p2 a2) p2 = true := by
  unfold checkM7 at hck; dsimp only at hck
  have hskip1 : (decide (2 * M7 ≤ sM7) || badMod sM7) = false := by
    rw [hbm7, decide_eq_false (not_le_of_gt hdef)]; rfl
  rw [hskip1] at hck
  simp only [Bool.false_eq_true, ↓reduceIte] at hck
  set D7 := 2 * M7 - sM7
  set lo0 := sM7 / D7 + 1
  set lo := if p1 + 2 ≤ lo0 then lo0 else p1 + 2
  have hlo_le : lo ≤ p2 := by dsimp only [lo]; split <;> assumption
  have hlo_ge : 2 ≤ lo := by dsimp only [lo]; split <;> (rename_i hcond; clear * - hp1_47 hcond; omega)
  have hst_lo : stopP2 M7 sM7 lo = false := stopP2_false_of_active hM7_pos hsM7_pos hlo_ge hlo_le hp2_lim hp2_ab
  rw [hst_lo] at hck
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
  by_cases ha2_1 : a2 = 1
  · subst ha2_1
    rw [pow_one, show sigmaPE p2 1 = p2 + 1 by simp [sigmaPE]; ring]
    have hbm2 : badMod (p2 + 1) = false := hbm2_of_a1 rfl
    have hp2_mod3_ne0 : p2 % 3 ≠ 0 := by
      have h := (List.all_eq_true.mp hp2_ps) 3 (by simp [sp43])
      exact bne_iff_ne.mp h
    have hp2_succ_ne0 : (p2 + 1) % 3 ≠ 0 := by
      unfold badMod at hbm2
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbm2
      exact hbm2.1.1.1.1
    have hp2_mod3 : p2 % 3 = 1 := by clear * - hp2_mod3_ne0 hp2_succ_ne0; omega
    have hp2_mod6 : p2 % 6 = 1 := by
      rcases hp2_o with ⟨m, hm⟩
      clear * - hp2_mod3 hm; omega
    have hok1 := hck.1
    cases h1511 : stopP2 M7 sM7 1511
    · rw [h1511] at hok1
      simp only [Bool.false_eq_true, ↓reduceIte] at hok1
      set m6 := mod6Ge lo
      have hm6_le : m6 ≤ p2 := by
        dsimp only [m6, mod6Ge]; split <;> rename_i h1
        · exact hlo_le
        · split <;> rename_i h2 <;> simp only [beq_iff_eq] at h1 h2 <;> clear * - hlo_le hp2_mod6 h1 h2 <;> omega
      have hm6_mod6 : m6 % 6 = 1 := by
        dsimp only [m6, mod6Ge]; split <;> rename_i h1
        · simp only [beq_iff_eq] at h1; exact h1
        · split <;> rename_i h2 <;> simp only [beq_iff_eq] at h1 h2 <;> clear * - h1 h2 <;> omega
      have hm6_ge : 2 ≤ m6 := le_trans hlo_ge (by
        dsimp only [m6, mod6Ge]; clear * -; split <;> (try split) <;> omega)
      have hk6 : m6 + 6 * ((p2 - m6) / 6) = p2 := by clear * - hm6_le hm6_mod6 hp2_mod6; omega
      have h := checkStep6_sound hM7_pos hsM7_pos 10 m6 hm6_ge hok1 ((p2 - m6) / 6)
        (by rwa [hk6]) (by rwa [hk6]) (by rwa [hk6])
      rwa [hk6] at h
    · simp only [h1511, ↓reduceIte] at hok1
      have hp2_lt1511 : p2 < 1511 := by
        by_contra hge
        have h1 : 1511 ≤ p2 := by clear * - hge; omega
        have hf := stopP2_false_of_active hM7_pos hsM7_pos (by decide : 2 ≤ 1511) h1 hp2_lim hp2_ab
        rw [h1511] at hf; exact Bool.false_ne_true hf.symm
      have hp2_55 : 55 ≤ p2 := by clear * - hp2_53 hp2_mod6; omega
      have hp2_m1 : p2 ∈ c2_1 := by
        have heq : 55 + 6 * ((p2 - 55) / 6) = p2 := by clear * - hp2_55 hp2_mod6; omega
        have hlt : (p2 - 55) / 6 < 243 := by clear * - hp2_55 hp2_lt1511 hp2_mod6; omega
        rw [← heq]; exact coversStep_sound 6 243 55 c2_1 cov2_1_ok _ hlt (by rw [heq]; exact hp2_ps)
      obtain ⟨hpw1, hge1⟩ := sortedGe2_sound 2 c2_1 c2_1_sge2
      exact checkList1_sound hM7_pos hsM7_pos c2_1 hpw1 hge1 hok1 p2 hp2_m1 hlo_le hp2_lim hp2_ab
  · have ha2_2 : 2 ≤ a2 := by clear * - ha2 ha2_1; omega
    have hp2_sq_lim : M7 * p2 * p2 * (p2 + 2) < LIMIT := by
      have hsq : p2 * p2 ≤ p2 ^ a2 := by
        have : p2 ^ 2 ≤ p2 ^ a2 := Nat.pow_le_pow_right (by clear * - hp2_53; omega) ha2_2
        simpa [sq] using this
      have hle : M7 * p2 * p2 * (p2 + 2) ≤ M7 * p2 ^ a2 * p3 ^ a3 := by
        calc M7 * p2 * p2 * (p2 + 2) = M7 * (p2 * p2) * (p2 + 2) := by ring
          _ ≤ M7 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul_left M7 hsq) (le_trans hp23 hp3a)
      exact lt_of_le_of_lt hle hn_lt
    have hst_sq_lo : stopP2Sq M7 sM7 lo = false :=
      stopP2Sq_false_of_active hM7_pos hsM7_pos hlo_ge hlo_le hp2_sq_lim hp2_ab
    have hokSq := hck.2
    rw [hst_sq_lo] at hokSq
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hokSq
    have hp2_lt855 : p2 < 855 := by
      by_contra hge
      have h1 : 855 ≤ p2 := by clear * - hge; omega
      have hf := stopP2Sq_false_of_active hM7_pos hsM7_pos (by decide : 2 ≤ 855) h1 hp2_sq_lim hp2_ab
      rw [hokSq.1] at hf; exact Bool.false_ne_true hf.symm
    have hp2_msq : p2 ∈ c2_sq := by
      rcases hp2_o with ⟨m, hm⟩
      have heq : 53 + 2 * ((p2 - 53) / 2) = p2 := by clear * - hp2_53 hm; omega
      have hlt : (p2 - 53) / 2 < 401 := by clear * - hp2_53 hp2_lt855 hm; omega
      rw [← heq]; exact coversStep_sound 2 401 53 c2_sq cov2_sq_ok _ hlt (by rw [heq]; exact hp2_ps)
    obtain ⟨hpwS, hgeS⟩ := sortedGe2_sound 2 c2_sq c2_sq_sge2
    have ha2_raw := checkListSq_sound hM7_pos hsM7_pos c2_sq hpwS hgeS hokSq.2 p2 hp2_msq hlo_le hp2_sq_lim hp2_ab
    have ha2_ck : checkA2Ge2 M7 sM7 p2 5 (p2 ^ 2) (sigmaPE p2 2) = true := by
      rw [show p2 ^ 2 = p2 * p2 by ring, show sigmaPE p2 2 = p2 * p2 + p2 + 1 by simp [sigmaPE]; ring]; exact ha2_raw
    have hM8_lt : M7 * p2 ^ a2 * (p2 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hp23 hp3a)) hn_lt
    exact checkA2Ge2_sound (Nat.lt_of_lt_of_le (by decide) hp2_53) 5 2 ha2_ck a2 ha2_2 (by clear * - ha2_le; omega) hM8_lt

private lemma checkLeaf_sound {M8 sM8 p2 Δ : ℕ}
    (hck : checkLeaf M8 sM8 p2 = true)
    (hdef : sM8 < 2 * M8) (hbm : badMod sM8 = false)
    (hab : 2 * M8 * (p2 + 1) < sM8 * (p2 + 2))
    (hΔ : Δ = 2 ∨ Δ = 10) :
    checkDelta M8 sM8 (2 * M8 - sM8) p2 Δ = true := by
  unfold checkLeaf at hck
  have hskip1 : (decide (2 * M8 ≤ sM8) || badMod sM8) = false := by
    rw [hbm, decide_eq_false (not_le_of_gt hdef)]; rfl
  have hnab : ¬ (sM8 * (p2 + 2) ≤ 2 * M8 * (p2 + 1)) := not_le_of_gt hab
  rw [hskip1] at hck
  simp only [Bool.false_eq_true, hnab, ↓reduceIte, Bool.and_eq_true] at hck
  rcases hΔ with rfl | rfl
  · exact hck.1
  · exact hck.2

private lemma checkDelta_sound_a1 {M8 sM8 D8 p2 p3 Δ : ℕ}
    (hck : checkDelta M8 sM8 D8 p2 Δ = true)
    (hp23 : p2 + 2 ≤ p3) (hn_p3 : M8 * p3 < LIMIT)
    (hps3 : ps43 p3 = true) (hbm3 : badMod (p3 + 1) = false)
    (hmod0 : (sM8 - Δ) % D8 = 0) (hdiv_eq : (sM8 - Δ) / D8 = p3) :
    False := by
  unfold checkDelta at hck
  simp only [Bool.and_eq_true] at hck
  have hok1 := hck.1
  rw [hmod0, hdiv_eq, hps3, hbm3] at hok1
  have hskip : (decide (p3 < p2 + 2) || decide (LIMIT ≤ M8 * p3) || !true || false) = false := by
    rw [decide_eq_false (not_lt_of_ge hp23), decide_eq_false (not_le_of_gt hn_p3)]; rfl
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok1
  rw [hskip] at hok1
  simp only [Bool.false_eq_true, ↓reduceIte] at hok1

private lemma checkDelta_sound_ge2 {M8 sM8 p2 p3 a3 Δ : ℕ}
    (hck : checkDelta M8 sM8 (2 * M8 - sM8) p2 Δ = true)
    (hdef : sM8 < 2 * M8) (hsM8_gtΔ : Δ < sM8)
    (hp23 : p2 + 2 ≤ p3) (hp3_59 : 59 ≤ p3)
    (ha3_2 : 2 ≤ a3) (ha3_le : a3 ≤ 5)
    (hn_lt : M8 * p3 ^ a3 < LIMIT)
    (hD_eq : sM8 * sigmaPE p3 a3 = 2 * M8 * p3 ^ a3 + Δ) :
    False := by
  unfold checkDelta at hck
  simp only [Bool.and_eq_true] at hck
  have hq_eq : p3 = sM8 / (2 * M8 - sM8) + 1 :=
    unique_q_of_ge2 hdef hsM8_gtΔ (by clear * - hp3_59; omega) ha3_2 hD_eq
  have hok2 := hck.2
  rw [← hq_eq] at hok2
  have hn_sq : M8 * (p3 * p3) < LIMIT := by
    have hsq : p3 * p3 ≤ p3 ^ a3 := by
      have : p3 ^ 2 ≤ p3 ^ a3 := Nat.pow_le_pow_right (by clear * - hp3_59; omega) ha3_2
      simpa [sq] using this
    exact lt_of_le_of_lt (Nat.mul_le_mul_left M8 hsq) hn_lt
  have hskip : (decide (p3 < p2 + 2) || decide (LIMIT ≤ M8 * (p3 * p3))) = false := by
    rw [decide_eq_false (not_lt_of_ge hp23), decide_eq_false (not_le_of_gt hn_sq)]; rfl
  rw [hskip] at hok2
  simp only [Bool.false_eq_true, ↓reduceIte] at hok2
  have hok2' : checkA3Ge2 M8 sM8 p3 Δ 6 (p3 ^ 2) (sigmaPE p3 2) = true := by
    rw [show p3 ^ 2 = p3 * p3 by ring, show sigmaPE p3 2 = p3 * p3 + p3 + 1 by simp [sigmaPE]; ring]; exact hok2
  exact checkA3Ge2_sound (by clear * - hp3_59; omega) 6 2 hok2' a3 ha3_2 (by clear * - ha3_le; omega) hn_lt hD_eq

private lemma close_delta_2_10
    {e5 e13 e23 e37 e43 p1 a1 p2 a2 p3 a3 Δ : ℕ}
    (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he23 : 1 ≤ e23) (he37 : 1 ≤ e37) (he43 : 1 ≤ e43)
    (hp1_47 : 47 ≤ p1) (hp1_le : p1 ≤ 433) (hp1_p : p1.Prime) (hp1_o : Odd p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_53 : 53 ≤ p2) (hp2_p : p2.Prime) (hp2_o : Odd p2) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_59 : 59 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (h5g : 25 ≤ 5 ^ e5) (h13g : 13 ≤ 13 ^ e13) (h23g : 23 ≤ 23 ^ e23) (h37g : 37 ≤ 37 ^ e37) (h43g : 43 ≤ 43 ^ e43)
    (hp1a : p1 ≤ p1 ^ a1) (hp2a : p2 ≤ p2 ^ a2) (hp3a : p3 ≤ p3 ^ a3)
    (hp1g : 47 ≤ p1 ^ a1) (hp2g : 53 ≤ p2 ^ a2) (hp3g : 59 ≤ p3 ^ a3)
    (hB_ge0 : B0 ≤ 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43)
    (hn_lt : 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hM7_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 <
        2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1))
    (hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 <
        2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2))
    (hAbS : 2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hS_eq : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
        2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (h51 : ¬ (51 ≤ Δ))
    (hΔ_2_10 : Δ = 2 ∨ Δ = 10)
    (hnot_bad : ∀ x : ℕ, x ∣ 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 → badMod x = false) :
    False := by
  set B := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43
  set sB := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43
  set M7 := B * p1 ^ a1
  set sM7 := sB * sigmaPE p1 a1
  set M8 := M7 * p2 ^ a2
  set sM8 := sM7 * sigmaPE p2 a2
  set n := M8 * p3 ^ a3
  set S := sM8 * sigmaPE p3 a3
  -- Pure-size upper bounds on all variable exponents
  have hB_T0_lt : B * T0 < LIMIT := by
    have hT0 : T0 = 47 * 53 * 59 := by decide
    have hle : B * T0 ≤ n := by
      rw [hT0]
      calc B * (47 * 53 * 59) ≤ B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_left B (Nat.mul_le_mul (Nat.mul_le_mul hp1g hp2g) hp3g)
        _ = n := by dsimp only [n, M8, M7]; ring
    exact lt_of_le_of_lt hle hn_lt
  have he5_le : e5 ≤ 13 := by
    by_contra hgt
    have hp : 5 ^ 14 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 3 * 5 ^ 14 * 13 * 23 * 37 * 43 * T0 ≤ B * T0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hp) h13g) h23g) h37g) h43g)
    exact not_lt_of_ge (le_trans (by dsimp only [LIMIT, B0, T0]; norm_num : LIMIT ≤ 3 * 5 ^ 14 * 13 * 23 * 37 * 43 * T0) hle) hB_T0_lt
  have he13_le : e13 ≤ 8 := by
    by_contra hgt
    have hp : 13 ^ 9 ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 3 * 25 * 13 ^ 9 * 23 * 37 * 43 * T0 ≤ B * T0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5g) hp) h23g) h37g) h43g)
    exact not_lt_of_ge (le_trans (by dsimp only [LIMIT, B0, T0]; norm_num : LIMIT ≤ 3 * 25 * 13 ^ 9 * 23 * 37 * 43 * T0) hle) hB_T0_lt
  have he23_le : e23 ≤ 7 := by
    by_contra hgt
    have hp : 23 ^ 8 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 3 * 25 * 13 * 23 ^ 8 * 37 * 43 * T0 ≤ B * T0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5g) h13g) hp) h37g) h43g)
    exact not_lt_of_ge (le_trans (by dsimp only [LIMIT, B0, T0]; norm_num : LIMIT ≤ 3 * 25 * 13 * 23 ^ 8 * 37 * 43 * T0) hle) hB_T0_lt
  have he37_le : e37 ≤ 6 := by
    by_contra hgt
    have hp : 37 ^ 7 ≤ 37 ^ e37 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 3 * 25 * 13 * 23 * 37 ^ 7 * 43 * T0 ≤ B * T0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5g) h13g) h23g) hp) h43g)
    exact not_lt_of_ge (le_trans (by dsimp only [LIMIT, B0, T0]; norm_num : LIMIT ≤ 3 * 25 * 13 * 23 * 37 ^ 7 * 43 * T0) hle) hB_T0_lt
  have he43_le : e43 ≤ 6 := by
    by_contra hgt
    have hp : 43 ^ 7 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 3 * 25 * 13 * 23 * 37 * 43 ^ 7 * T0 ≤ B * T0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5g) h13g) h23g) h37g) hp)
    exact not_lt_of_ge (le_trans (by dsimp only [LIMIT, B0, T0]; norm_num : LIMIT ≤ 3 * 25 * 13 * 23 * 37 * 43 ^ 7 * T0) hle) hB_T0_lt
  have ha1_le : a1 ≤ 5 := by
    by_contra hgt
    have hp : 47 ^ 6 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)) (Nat.pow_le_pow_left hp1_47 a1)
    have hle : B0 * 47 ^ 6 * 53 * 59 ≤ n := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge0 hp) hp2g) hp3g
    exact not_lt_of_ge (le_trans (by dsimp only [LIMIT, B0, T0]; norm_num : LIMIT ≤ B0 * 47 ^ 6 * 53 * 59) hle) hn_lt
  have ha2_le : a2 ≤ 5 := by
    by_contra hgt
    have hp : 53 ^ 6 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)) (Nat.pow_le_pow_left hp2_53 a2)
    have hle : B0 * 47 * 53 ^ 6 * 59 ≤ n := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge0 hp1g) hp) hp3g
    exact not_lt_of_ge (le_trans (by dsimp only [LIMIT, B0, T0]; norm_num : LIMIT ≤ B0 * 47 * 53 ^ 6 * 59) hle) hn_lt
  have ha3_le : a3 ≤ 5 := by
    by_contra hgt
    have hp : 59 ^ 6 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)) (Nat.pow_le_pow_left hp3_59 a3)
    have hle : B0 * 47 * 53 * 59 ^ 6 ≤ n := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge0 hp1g) hp2g) hp
    exact not_lt_of_ge (le_trans (by dsimp only [LIMIT, B0, T0]; norm_num : LIMIT ≤ B0 * 47 * 53 * 59 ^ 6) hle) hn_lt
  have hp1_mem : p1 ∈ c1 := by
    rcases hp1_o with ⟨m, hm⟩
    have heq : 47 + 2 * ((p1 - 47) / 2) = p1 := by clear * - hp1_47 hm; omega
    have hlt : (p1 - 47) / 2 < 194 := by clear * - hp1_47 hp1_le hm; omega
    rw [← heq]; exact coversStep_sound 2 194 47 c1 cov1_ok _ hlt (by rw [heq]; exact prime_ps43 hp1_p hp1_47)
  have hsB_pos : 0 < sB := by
    have h5s  : 1 ≤ sigmaPE 5  e5  := le_trans (Nat.one_le_pow _ _ (by decide)) (pow_le_sigmaPE 5  e5)
    have h13s : 1 ≤ sigmaPE 13 e13 := le_trans (Nat.one_le_pow _ _ (by decide)) (pow_le_sigmaPE 13 e13)
    have h23s : 1 ≤ sigmaPE 23 e23 := le_trans (Nat.one_le_pow _ _ (by decide)) (pow_le_sigmaPE 23 e23)
    have h37s : 1 ≤ sigmaPE 37 e37 := le_trans (Nat.one_le_pow _ _ (by decide)) (pow_le_sigmaPE 37 e37)
    have h43s : 1 ≤ sigmaPE 43 e43 := le_trans (Nat.one_le_pow _ _ (by decide)) (pow_le_sigmaPE 43 e43)
    have h4 : 4 ≤ sB := by
      calc 4 = 4 * 1 * 1 * 1 * 1 * 1 := by ring
        _ ≤ sB := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h5s) h13s) h23s) h37s) h43s
    clear * - h4; omega
  have hsM7_pos : 0 < sM7 :=
    Nat.mul_pos hsB_pos (lt_of_lt_of_le (by decide) (le_trans (Nat.one_le_pow a1 p1 (by clear * - hp1_47; omega)) (pow_le_sigmaPE p1 a1)))
  have hsM8_pos : 0 < sM8 :=
    Nat.mul_pos hsM7_pos (lt_of_lt_of_le (by decide) (le_trans (Nat.one_le_pow a2 p2 (by clear * - hp2_53; omega)) (pow_le_sigmaPE p2 a2)))
  have hM7_pos : 0 < M7 := Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < B0) hB_ge0) (lt_of_lt_of_le (by decide : 0 < 47) hp1g)
  have hd_s1 : 4 * sigmaPE 5 e5 ∣ S := by
    dsimp only [S, sM8, sM7, sB]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _) _
  have hd_s2 : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 ∣ S := by
    dsimp only [S, sM8, sM7, sB]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _
  have hd_s3 : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 ∣ S := by
    dsimp only [S, sM8, sM7, sB]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _
  have hd_s4 : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 ∣ S := by
    dsimp only [S, sM8, sM7, sB]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _
  have hd_sB  : sB ∣ S  := by dsimp only [S, sM8, sM7]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _
  have hd_sM7 : sM7 ∣ S := by dsimp only [S, sM8]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
  have hd_sM8 : sM8 ∣ S := dvd_mul_right _ _
  have hd_s2p : sigmaPE p2 a2 ∣ S := by dsimp only [S, sM8]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd_s3p : sigmaPE p3 a3 ∣ S := dvd_mul_left _ _
  -- Extract checkOnePair e5 e13 = true from the 6 sharded kernel lemmas!
  have hckPair : checkOnePair e5 e13 = true := by
    have he5_c : e5 = 2 ∨ e5 = 4 ∨ e5 ∈ [3, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he5 he5_le; omega
    rcases he5_c with rfl | rfl | hm5
    · have hc : e13 = 1 ∨ e13 = 3 ∨ e13 ∈ [2, 4, 5, 6, 7, 8] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he13 he13_le; omega
      rcases hc with rfl | rfl | hm13
      · exact shard_2_1
      · exact shard_2_3
      · exact (List.all_eq_true.mp shard_2_r) e13 hm13
    · have hc : e13 = 1 ∨ e13 ∈ [2, 3, 4, 5, 6, 7, 8] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he13 he13_le; omega
      rcases hc with rfl | hm13
      · exact shard_4_1
      · exact (List.all_eq_true.mp shard_4_r) e13 hm13
    · have hm13 : e13 ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he13 he13_le; omega
      exact (List.all_eq_true.mp ((List.all_eq_true.mp shard_rest) e5 hm5)) e13 hm13
  have h13_lim : 3 * 5 ^ e5 * 13 ^ e13 * (23 * 37 * 43 * T0) < LIMIT := by
    have hle : 3 * 5 ^ e5 * 13 ^ e13 * (23 * 37 * 43 * T0) ≤ B * T0 := by
      calc 3 * 5 ^ e5 * 13 ^ e13 * (23 * 37 * 43 * T0) = 3 * 5 ^ e5 * 13 ^ e13 * 23 * 37 * 43 * T0 := by ring
        _ ≤ B * T0 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h23g) h37g) h43g)
    exact lt_of_le_of_lt hle hB_T0_lt
  have h23_raw := checkOnePair_sound hckPair (hnot_bad _ hd_s1) (hnot_bad _ hd_s2) h13_lim
  have h23_ck : checkE23 (3 * 5 ^ e5 * 13 ^ e13) (4 * sigmaPE 5 e5 * sigmaPE 13 e13) 8 (23 ^ 1) (sigmaPE 23 1) = true := by
    rw [pow_one, show sigmaPE 23 1 = 24 by decide]; exact h23_raw
  have h23_lim : 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * (37 * 43 * T0) < LIMIT := by
    have hle : 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * (37 * 43 * T0) ≤ B * T0 := by
      calc 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * (37 * 43 * T0) = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 * 43 * T0 := by ring
        _ ≤ B * T0 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h37g) h43g)
    exact lt_of_le_of_lt hle hB_T0_lt
  have h37_raw := checkE23_sound 8 1 h23_ck e23 he23 (by clear * - he23_le; omega) h23_lim (hnot_bad _ hd_s3)
  have h37_ck : checkE37 (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23)
      (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23) 7 (37 ^ 1) (sigmaPE 37 1) = true := by
    rw [pow_one, show sigmaPE 37 1 = 38 by decide]; exact h37_raw
  have h37_lim : 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * (43 * T0) < LIMIT := by
    have hle : 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * (43 * T0) ≤ B * T0 := by
      calc 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * (43 * T0)
          = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 * T0 := by ring
        _ ≤ B * T0 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h43g)
    exact lt_of_le_of_lt hle hB_T0_lt
  have h43_raw := checkE37_sound 7 1 h37_ck e37 he37 (by clear * - he37_le; omega) h37_lim (hnot_bad _ hd_s4)
  have h43_ck : checkE43 (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37)
      (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37) 7 (43 ^ 1) (sigmaPE 43 1) = true := by
    rw [pow_one, show sigmaPE 43 1 = 44 by decide]; exact h43_raw
  have hM6_ck : checkM6 B sB = true :=
    checkE43_sound 7 1 h43_ck e43 he43 (by clear * - he43_le; omega) hB_T0_lt
  have hB_ab0 : 2 * B * (46 * 52 * 58) < sB * (47 * 53 * 59) := by
    have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (ratio_lt_of_ge (b := 47) (p := p1) (a := a1) (by decide) hp1_47)
      (ratio_lt_of_ge (b := 53) (p := p2) (a := a2) (by decide) hp2_53))
      (ratio_lt_of_ge (b := 59) (p := p3) (a := a3) (by decide) hp3_59)
    have hS_lt : (46 * 52 * 58) * S < (sB * (47 * 53 * 59)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      have hm := Nat.mul_lt_mul_of_pos_left hprod hsB_pos
      calc (46 * 52 * 58) * S
          = sB * (((47 - 1) * sigmaPE p1 a1) * ((53 - 1) * sigmaPE p2 a2) * ((59 - 1) * sigmaPE p3 a3)) := by
              dsimp only [S, sM8, sM7]; ring
        _ < sB * ((47 * p1 ^ a1) * (53 * p2 ^ a2) * (59 * p3 ^ a3)) := hm
        _ = (sB * (47 * 53 * 59)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
    have hmul : (2 * B * (46 * 52 * 58)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
        (sB * (47 * 53 * 59)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      calc (2 * B * (46 * 52 * 58)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
          = (46 * 52 * 58) * (2 * n) := by dsimp only [n, M8, M7]; ring
        _ < (46 * 52 * 58) * S := Nat.mul_lt_mul_of_pos_left hAbS (by decide)
        _ < (sB * (47 * 53 * 59)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := hS_lt
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp1_lim : B * p1 * (p1 + 2) * (p1 + 4) < LIMIT := by
    have hle : B * p1 * (p1 + 2) * (p1 + 4) ≤ n := by
      have hp14 : p1 + 4 ≤ p3 := by clear * - hp12 hp23; omega
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1a) (le_trans hp12 hp2a)) (le_trans hp14 hp3a)
    exact lt_of_le_of_lt hle hn_lt
  have hp1_ab : 2 * B * ((p1 - 1) * (p1 + 1) * (p1 + 3)) < sB * (p1 * (p1 + 2) * (p1 + 4)) := by
    have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (ratio_lt_of_ge (b := p1) (p := p1) (a := a1) (by clear * - hp1_47; omega) le_rfl)
      (ratio_lt_of_ge (b := p1 + 2) (p := p2) (a := a2) (by clear * - hp1_47; omega) hp12))
      (ratio_lt_of_ge (b := p1 + 4) (p := p3) (a := a3) (by clear * - hp1_47; omega) (by clear * - hp12 hp23; omega))
    have hS_lt : ((p1 - 1) * (p1 + 1) * (p1 + 3)) * S <
        (sB * (p1 * (p1 + 2) * (p1 + 4))) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      have hm := Nat.mul_lt_mul_of_pos_left hprod hsB_pos
      have h1 : (p1 + 2) - 1 = p1 + 1 := by clear * -; omega
      have h2 : (p1 + 4) - 1 = p1 + 3 := by clear * -; omega
      rw [h1, h2] at hm
      calc ((p1 - 1) * (p1 + 1) * (p1 + 3)) * S
          = sB * (((p1 - 1) * sigmaPE p1 a1) * ((p1 + 1) * sigmaPE p2 a2) * ((p1 + 3) * sigmaPE p3 a3)) := by
              dsimp only [S, sM8, sM7]; ring
        _ < sB * ((p1 * p1 ^ a1) * ((p1 + 2) * p2 ^ a2) * ((p1 + 4) * p3 ^ a3)) := hm
        _ = (sB * (p1 * (p1 + 2) * (p1 + 4))) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
    have hmul : (2 * B * ((p1 - 1) * (p1 + 1) * (p1 + 3))) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
        (sB * (p1 * (p1 + 2) * (p1 + 4))) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      calc (2 * B * ((p1 - 1) * (p1 + 1) * (p1 + 3))) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
          = ((p1 - 1) * (p1 + 1) * (p1 + 3)) * (2 * n) := by dsimp only [n, M8, M7]; ring
        _ < ((p1 - 1) * (p1 + 1) * (p1 + 3)) * S := Nat.mul_lt_mul_of_pos_left hAbS
            (Nat.mul_pos (Nat.mul_pos (by clear * - hp1_47; omega) (by clear * -; omega)) (by clear * -; omega))
        _ < (sB * (p1 * (p1 + 2) * (p1 + 4))) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := hS_lt
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp1_raw := checkM6_sound hM6_ck hB_T0_lt (hnot_bad _ hd_sB) hB_ab0 hp1_mem hp1_lim hp1_ab
  have ha1_ck : checkA1 B sB p1 6 (p1 ^ 1) (sigmaPE p1 1) = true := by
    rw [pow_one, show sigmaPE p1 1 = p1 + 1 by simp [sigmaPE]; ring]; exact hp1_raw
  have hM7_lim : M7 * (p1 + 2) * (p1 + 4) < LIMIT := by
    have hle : M7 * (p1 + 2) * (p1 + 4) ≤ n := by
      have hp14 : p1 + 4 ≤ p3 := by clear * - hp12 hp23; omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 (le_trans hp12 hp2a)) (le_trans hp14 hp3a)
    exact lt_of_le_of_lt hle hn_lt
  have hM7_ck : checkM7 M7 sM7 p1 = true :=
    checkA1_sound (Nat.lt_of_lt_of_le (by decide) hp1_47) 6 1 ha1_ck a1 ha1 (by clear * - ha1_le; omega) hM7_lim
  set D7 := 2 * M7 - sM7
  have hD7_pos : 0 < D7 := by clear * - hM7_def; omega
  have h2M7 : 2 * M7 = D7 + sM7 := by clear * - hM7_def; omega
  have hp2_gt_div : sM7 / D7 + 1 ≤ p2 := by
    have hsig_m : (p2 + 1) * p2 ^ a2 ≤ sigmaPE p2 a2 * p2 := by
      have := sigmaPE_ratio_mono (p := p2) ha2
      rw [show sigmaPE p2 1 = p2 + 1 by simp [sigmaPE]; ring, pow_one] at this; exact this
    have hmul : (sM7 * (p2 + 1)) * p2 ^ a2 < (2 * M7 * p2) * p2 ^ a2 := by
      calc (sM7 * (p2 + 1)) * p2 ^ a2 = sM7 * ((p2 + 1) * p2 ^ a2) := by ring
        _ ≤ sM7 * (sigmaPE p2 a2 * p2) := Nat.mul_le_mul_left sM7 hsig_m
        _ = sM8 * p2 := by dsimp only [sM8]; ring
        _ < (2 * M8) * p2 := Nat.mul_lt_mul_of_pos_right hM8_def (by clear * - hp2_53; omega)
        _ = (2 * M7 * p2) * p2 ^ a2 := by dsimp only [M8]; ring
    have hlt1 : sM7 * (p2 + 1) < 2 * M7 * p2 := Nat.lt_of_mul_lt_mul_right hmul
    have hlt2 : sM7 < D7 * p2 := by
      have h1 : sM7 * (p2 + 1) = sM7 * p2 + sM7 := by ring
      have h2 : 2 * M7 * p2 = D7 * p2 + sM7 * p2 := by rw [h2M7]; ring
      rw [h1, h2] at hlt1; clear * - hlt1; omega
    have hdiv := Nat.div_add_mod sM7 D7
    have hlo : D7 * (sM7 / D7) < D7 * p2 := by clear * - hlt2 hdiv; omega
    have hlt3 : sM7 / D7 < p2 := Nat.lt_of_mul_lt_mul_left hlo
    clear * - hlt3; omega
  have hp2_lim : M7 * p2 * (p2 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M7 hp2a) (le_trans hp23 hp3a)) hn_lt
  have hp2_ab : 2 * M7 * ((p2 - 1) * (p2 + 1)) < sM7 * (p2 * (p2 + 2)) := by
    have hprod := Nat.mul_lt_mul''
      (ratio_lt_of_ge (b := p2) (p := p2) (a := a2) (by clear * - hp2_53; omega) le_rfl)
      (ratio_lt_of_ge (b := p2 + 2) (p := p3) (a := a3) (by clear * - hp2_53; omega) hp23)
    have hS_lt : ((p2 - 1) * (p2 + 1)) * S < (sM7 * (p2 * (p2 + 2))) * (p2 ^ a2 * p3 ^ a3) := by
      have hm := Nat.mul_lt_mul_of_pos_left hprod hsM7_pos
      have h1 : (p2 + 2) - 1 = p2 + 1 := by clear * -; omega
      rw [h1] at hm
      calc ((p2 - 1) * (p2 + 1)) * S
          = sM7 * (((p2 - 1) * sigmaPE p2 a2) * ((p2 + 1) * sigmaPE p3 a3)) := by dsimp only [S, sM8]; ring
        _ < sM7 * ((p2 * p2 ^ a2) * ((p2 + 2) * p3 ^ a3)) := hm
        _ = (sM7 * (p2 * (p2 + 2))) * (p2 ^ a2 * p3 ^ a3) := by ring
    have hmul : (2 * M7 * ((p2 - 1) * (p2 + 1))) * (p2 ^ a2 * p3 ^ a3) <
        (sM7 * (p2 * (p2 + 2))) * (p2 ^ a2 * p3 ^ a3) := by
      calc (2 * M7 * ((p2 - 1) * (p2 + 1))) * (p2 ^ a2 * p3 ^ a3)
          = ((p2 - 1) * (p2 + 1)) * (2 * n) := by dsimp only [n, M8]; ring
        _ < ((p2 - 1) * (p2 + 1)) * S := Nat.mul_lt_mul_of_pos_left hAbS
            (Nat.mul_pos (by clear * - hp2_53; omega) (by clear * -; omega))
        _ < (sM7 * (p2 * (p2 + 2))) * (p2 ^ a2 * p3 ^ a3) := hS_lt
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp2_ps : ps43 p2 = true := prime_ps43 hp2_p (le_trans (by decide : 47 ≤ 53) hp2_53)
  have hbm2_of_a1 : a2 = 1 → badMod (p2 + 1) = false := fun ha2_1 => by
    have : sigmaPE p2 a2 = p2 + 1 := by rw [ha2_1]; simp [sigmaPE]; ring
    rw [← this]; exact hnot_bad _ hd_s2p
  have hleaf : checkLeaf M8 sM8 p2 = true :=
    checkM7_leaf_sound hM7_pos hsM7_pos hM7_ck hM7_def (hnot_bad _ hd_sM7)
      hp1_47 hp12 hp2_53 hp2_o ha2 ha2_le hp23 hp3a hn_lt hp2_gt_div hp2_lim hp2_ab hp2_ps hbm2_of_a1
  have hM8_ab : 2 * M8 * (p2 + 1) < sM8 * (p2 + 2) := by
    have hr := ratio_lt_of_ge (b := p2 + 2) (p := p3) (a := a3) (by clear * - hp2_53; omega) hp23
    have h1 : (p2 + 2) - 1 = p2 + 1 := by clear * -; omega
    rw [h1] at hr
    have hmul : (2 * M8 * (p2 + 1)) * p3 ^ a3 < (sM8 * (p2 + 2)) * p3 ^ a3 := by
      calc (2 * M8 * (p2 + 1)) * p3 ^ a3 = (p2 + 1) * (2 * n) := by dsimp only [n]; ring
        _ < (p2 + 1) * S := Nat.mul_lt_mul_of_pos_left hAbS (by clear * -; omega)
        _ = sM8 * ((p2 + 1) * sigmaPE p3 a3) := by dsimp only [S]; ring
        _ < sM8 * ((p2 + 2) * p3 ^ a3) := Nat.mul_lt_mul_of_pos_left hr hsM8_pos
        _ = (sM8 * (p2 + 2)) * p3 ^ a3 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hok_Δ : checkDelta M8 sM8 (2 * M8 - sM8) p2 Δ = true :=
    checkLeaf_sound hleaf hM8_def (hnot_bad _ hd_sM8) hM8_ab hΔ_2_10
  set D8 := 2 * M8 - sM8
  have hD8_pos : 0 < D8 := by clear * - hM8_def; omega
  have h2M8 : 2 * M8 = D8 + sM8 := by clear * - hM8_def; omega
  by_cases ha3_1 : a3 = 1
  · subst ha3_1
    have hsig3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hD_eq : sM8 * (p3 + 1) = 2 * (M8 * p3) + Δ := by
      have h1 : S = 2 * n + Δ := hS_eq
      dsimp only [S, n] at h1
      rw [hsig3, pow_one] at h1; exact h1
    have hmul : D8 * p3 = sM8 - Δ := by
      have hm : 2 * (M8 * p3) = D8 * p3 + sM8 * p3 := by
        calc 2 * (M8 * p3) = (2 * M8) * p3 := by ring
          _ = (D8 + sM8) * p3 := by rw [h2M8]
          _ = D8 * p3 + sM8 * p3 := by ring
      have hs : sM8 * (p3 + 1) = sM8 * p3 + sM8 := by ring
      rw [hm, hs] at hD_eq
      clear * - hD_eq; omega
    have hmod0 : (sM8 - Δ) % D8 = 0 := by rw [← hmul]; exact Nat.mul_mod_right D8 p3
    have hdiv_eq : (sM8 - Δ) / D8 = p3 := by rw [← hmul]; exact Nat.mul_div_right p3 hD8_pos
    have hps3 : ps43 p3 = true := prime_ps43 hp3_p (le_trans (by decide : 47 ≤ 59) hp3_59)
    have hbm3 : badMod (p3 + 1) = false := by rw [← hsig3]; exact hnot_bad _ hd_s3p
    have hn_p3 : M8 * p3 < LIMIT := by
      have : M8 * p3 = n := by dsimp only [n]; rw [pow_one]
      rwa [this]
    exact checkDelta_sound_a1 hok_Δ hp23 hn_p3 hps3 hbm3 hmod0 hdiv_eq
  · have ha3_2 : 2 ≤ a3 := by clear * - ha3 ha3_1; omega
    have hD_eq : sM8 * sigmaPE p3 a3 = 2 * M8 * p3 ^ a3 + Δ := by
      have h1 : S = 2 * n + Δ := hS_eq
      dsimp only [S, n] at h1
      calc sM8 * sigmaPE p3 a3 = 2 * (M8 * p3 ^ a3) + Δ := h1
        _ = 2 * M8 * p3 ^ a3 + Δ := by ring
    have hsM8_gtΔ : Δ < sM8 := by
      have h5s  : 25 ≤ sigmaPE 5 e5 := le_trans h5g (pow_le_sigmaPE 5 e5)
      have h13s : 1 ≤ sigmaPE 13 e13 := le_trans (Nat.one_le_pow _ _ (by decide)) (pow_le_sigmaPE 13 e13)
      have h23s : 1 ≤ sigmaPE 23 e23 := le_trans (Nat.one_le_pow _ _ (by decide)) (pow_le_sigmaPE 23 e23)
      have h37s : 1 ≤ sigmaPE 37 e37 := le_trans (Nat.one_le_pow _ _ (by decide)) (pow_le_sigmaPE 37 e37)
      have h43s : 1 ≤ sigmaPE 43 e43 := le_trans (Nat.one_le_pow _ _ (by decide)) (pow_le_sigmaPE 43 e43)
      have hp1s : 1 ≤ sigmaPE p1 a1 := le_trans (Nat.one_le_pow a1 p1 (by clear * - hp1_47; omega)) (pow_le_sigmaPE p1 a1)
      have hp2s : 1 ≤ sigmaPE p2 a2 := le_trans (Nat.one_le_pow a2 p2 (by clear * - hp2_53; omega)) (pow_le_sigmaPE p2 a2)
      have h100 : 100 ≤ sM8 := by
        calc 100 = 4 * 25 * 1 * 1 * 1 * 1 * 1 * 1 := by ring
          _ ≤ sM8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h5s) h13s) h23s) h37s) h43s) hp1s) hp2s
      clear * - h100 h51; omega
    exact checkDelta_sound_ge2 hok_Δ hM8_def hsM8_gtΔ hp23 hp3_59 ha3_2 ha3_le hn_lt hD_eq

/- ### Part 4: Main Theorem -/

private theorem h2_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hSlots, hTail, hLen⟩ ⟨hAllPr, hAllPw⟩
  dsimp only
  intro hn_lt hWeird hPrim
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp at hLen
  rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩; rcases y3 with ⟨p3, a3⟩
  simp only [List.foldr] at hTail
  rcases hTail with ⟨hp1_45, hp1_gt2, hp1_p, hp1_o, ha1, hp12, hp2_gt2, hp2_p, hp2_o, ha2, hp23, hp3_gt2, hp3_p, hp3_o, ha3, _⟩
  rcases hSlots with _ | ⟨h3, hSlots⟩
  rcases hSlots with _ | ⟨h5, hSlots⟩
  rcases hSlots with _ | ⟨h13, hSlots⟩
  rcases hSlots with _ | ⟨h23, hSlots⟩
  rcases hSlots with _ | ⟨h37, hSlots⟩
  rcases hSlots with _ | ⟨h43, hSlots⟩
  cases hSlots
  rename_i x3 x5 x13 x23 x37 x43
  rcases x3 with ⟨q3, e3⟩; rcases x5 with ⟨q5, e5⟩; rcases x13 with ⟨q13, e13⟩
  rcases x23 with ⟨q23, e23⟩; rcases x37 with ⟨q37, e37⟩; rcases x43 with ⟨q43, e43⟩
  rcases h3 with ⟨_, hq3, _, he3_eq⟩
  rcases h5 with ⟨_, hq5, he5, _⟩
  rcases h13 with ⟨_, hq13, he13, _⟩
  rcases h23 with ⟨_, hq23, he23, _⟩
  rcases h37 with ⟨_, hq37, he37, _⟩
  rcases h43 with ⟨_, hq43, he43, _⟩
  dsimp only at hq3 he3_eq hq5 he5 hq13 he13 hq23 he23 hq37 he37 hq43 he43
  have he3 : e3 = 1 := (he3_eq rfl).symm
  subst hq3 hq5 hq13 hq23 hq37 hq43 he3
  have hp1_47 : 47 ≤ p1 := prime_ge_47 hp1_45 hp1_p hp1_o
  have hp2_53 : 53 ≤ p2 := prime_ge_53 (by clear * - hp1_47 hp12; omega) hp2_p hp2_o
  have hp3_59 : 59 ≤ p3 := prime_ge_59 (by clear * - hp2_53 hp23; omega) hp3_p hp3_o
  set L : List (ℕ × ℕ) := [(3, 1), (5, e5), (13, e13), (23, e23), (37, e37), (43, e43), (p1, a1), (p2, a2), (p3, a3)]
  set B := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43
  set sB := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43
  set M7 := B * p1 ^ a1
  set sM7 := sB * sigmaPE p1 a1
  set M8 := M7 * p2 ^ a2
  set sM8 := sM7 * sigmaPE p2 a2
  set n := M8 * p3 ^ a3
  set S := sM8 * sigmaPE p3 a3
  have hn_eq : (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod = n := by
    dsimp only [L]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
    dsimp only [n, M8, M7, B]; ring
  change (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod < 10 ^ 21 at hn_lt
  have hLIM_eq : (10 : ℕ) ^ 21 = LIMIT := by norm_num [LIMIT]
  rw [hLIM_eq] at hn_lt
  change Nat.Weird (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod at hWeird
  change ∀ d ∈ (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod.properDivisors, d.Deficient at hPrim
  rw [hn_eq] at hn_lt hWeird hPrim
  have hsum_eq : ∑ d ∈ n.divisors, d = S := by
    have h := sum_divisors_eq_prod_sigmaPE L hAllPr hAllPw
    rw [hn_eq] at h
    rw [h]; dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have h3s : sigmaPE 3 1 = 4 := by decide
    rw [h3s]; dsimp only [S, sM8, sM7, sB]; ring
  rcases hWeird with ⟨hAbund, hNotPP⟩
  rw [Nat.Abundant] at hAbund
  have hn_pos : 0 < n := by positivity
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := by
    have h2 : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; ring
    clear * - hAbund h2; omega
  have hAbS : 2 * n < S := by rw [← hsum_eq]; exact hAb
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ := by clear * - hAb; omega
  have hΔ_pos : 0 < Δ := by clear * - hAb hDelta; omega
  have h5g  : 25 ≤ 5 ^ e5  := by simpa using Nat.pow_le_pow_right (by decide : 0 < 5)  he5
  have h13g : 13 ≤ 13 ^ e13 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 13) he13
  have h23g : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he23
  have h37g : 37 ≤ 37 ^ e37 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 37) he37
  have h43g : 43 ≤ 43 ^ e43 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43
  have hp1a : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp1_47) ha1
  have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp2_53) ha2
  have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hp3_59) ha3
  have hp1g : 47 ≤ p1 ^ a1 := le_trans hp1_47 hp1a
  have hp2g : 53 ≤ p2 ^ a2 := le_trans hp2_53 hp2a
  have hp3g : 59 ≤ p3 ^ a3 := le_trans hp3_59 hp3a
  have hB_ge0 : B0 ≤ B := by
    have h1 : 3 * 25 * 13 * 23 * 37 * 43 ≤ B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5g) h13g) h23g) h37g) h43g
    exact le_trans (by decide : B0 ≤ 3 * 25 * 13 * 23 * 37 * 43) h1
  have hM7_def : sM7 < 2 * M7 := by
    have hM7_pos : 0 < M7 := by positivity
    have hsub : [(3, 1), (5, e5), (13, e13), (23, e23), (37, e37), (43, e43), (p1, a1)].Sublist L := by
      dsimp only [L]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
          (List.Sublist.cons _ (List.Sublist.cons _ List.Sublist.slnil))))))))
    have hd7 := hPrim M7 (by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p2 ^ a2 * p3 ^ a3, by dsimp only [n, M8]; ring⟩, ?_⟩
      have h23p : 2 ≤ p2 ^ a2 * p3 ^ a3 := le_trans (by decide : 2 ≤ 53 * 59) (Nat.mul_le_mul hp2g hp3g)
      calc M7 < M7 * 2 := by clear * - hM7_pos; omega
        _ ≤ M7 * (p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left M7 h23p
        _ = n := by dsimp only [n, M8]; ring)
    have h7eq : ([(3, 1), (5, e5), (13, e13), (23, e23), (37, e37), (43, e43), (p1, a1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod = M7 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]; dsimp only [M7, B]; ring
    have hsum7 : ∑ d ∈ M7.divisors, d = sM7 := by
      have h := sum_divisors_eq_prod_sigmaPE _ (fun x hx => hAllPr x (hsub.subset hx)) (hAllPw.sublist hsub)
      rw [h7eq] at h; rw [h]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have h3s : sigmaPE 3 1 = 4 := by decide
      rw [h3s]; dsimp only [sM7, sB]; ring
    rw [Nat.Deficient] at hd7
    have hsplit : ∑ d ∈ M7.divisors, d = (∑ d ∈ M7.properDivisors, d) + M7 := by
      rw [← Nat.insert_self_properDivisors hM7_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; ring
    clear * - hd7 hsum7 hsplit; omega
  have hM8_def : sM8 < 2 * M8 := by
    have hM8_pos : 0 < M8 := by positivity
    have hsub : [(3, 1), (5, e5), (13, e13), (23, e23), (37, e37), (43, e43), (p1, a1), (p2, a2)].Sublist L := by
      dsimp only [L]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
          (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil))))))))
    have hd8 := hPrim M8 (by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p3 ^ a3, rfl⟩, ?_⟩
      have h3 : 2 ≤ p3 ^ a3 := le_trans (by decide : 2 ≤ 59) hp3g
      calc M8 < M8 * 2 := by clear * - hM8_pos; omega
        _ ≤ M8 * p3 ^ a3 := Nat.mul_le_mul_left M8 h3)
    have h8eq : ([(3, 1), (5, e5), (13, e13), (23, e23), (37, e37), (43, e43), (p1, a1), (p2, a2)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod = M8 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]; dsimp only [M8, M7, B]; ring
    have hsum8 : ∑ d ∈ M8.divisors, d = sM8 := by
      have h := sum_divisors_eq_prod_sigmaPE _ (fun x hx => hAllPr x (hsub.subset hx)) (hAllPw.sublist hsub)
      rw [h8eq] at h; rw [h]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have h3s : sigmaPE 3 1 = 4 := by decide
      rw [h3s]; dsimp only [sM8, sM7, sB]; ring
    rw [Nat.Deficient] at hd8
    have hsplit : ∑ d ∈ M8.divisors, d = (∑ d ∈ M8.properDivisors, d) + M8 := by
      rw [← Nat.insert_self_properDivisors hM8_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; ring
    clear * - hd8 hsum8 hsplit; omega
  -- Uniform cap p1 ≤ 433 and purely symbolic closure of Δ ≥ 51!
  have hp1_le : p1 ≤ 433 := p1_le_433 hp12 hp23 hAbS
  have h51 : ¬ (51 ≤ Δ) := fun hge =>
    hNotPP (close_ge51 he5 he13 he23 he37 he43 hp1_47 hp1_le hp1_p ha1 hp12 hp2_53 hp2_p ha2
      hp23 hp3_59 hp3_p ha3 hn_lt hM8_def hsum_eq hDelta hge)
  -- Modular reduction: 4 ∣ σ(n), Odd n ⇒ Δ ≡ 2 (mod 4); 11 explicit divisor subsets leave Δ ∈ {2, 10}!
  have hOdd_n : Odd n := by
    have ho : ∀ (p e : ℕ), Odd p → Odd (p ^ e) := fun p e hp => Odd.pow hp
    dsimp only [n, M8, M7, B]
    exact (((((((by decide : Odd 3).mul (ho 5 e5 (by decide))).mul (ho 13 e13 (by decide))).mul
      (ho 23 e23 (by decide))).mul (ho 37 e37 (by decide))).mul (ho 43 e43 (by decide))).mul
      (ho p1 a1 hp1_o)).mul (ho p2 a2 hp2_o) |>.mul (ho p3 a3 hp3_o)
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_eq]; dsimp only [S, sM8, sM7, sB]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 4) _) _) _) _) _) _) _) _
  have hΔ_mod4 : Δ % 4 = 2 := by
    clear * - hDelta hOdd_n h4_sig
    rcases hOdd_n with ⟨k, hk⟩
    rcases h4_sig with ⟨m, hm⟩
    omega
  have h3n : 3 ∣ n := by
    dsimp only [n, M8, M7, B]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 3) _) _) _) _) _) _) _) _
  have h5n : 5 ∣ n := by
    have hd : 5 ∣ 5 ^ e5 := by
      have : e5 = (e5 - 1) + 1 := by clear * - he5; omega
      rw [this, pow_add]; exact ⟨5 ^ (e5 - 1), by ring⟩
    dsimp only [n, M8, M7, B]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _) _) _
  have h25n : 25 ∣ n := by
    have hd : 25 ∣ 5 ^ e5 := by
      have : e5 = (e5 - 2) + 2 := by clear * - he5; omega
      rw [this, pow_add]; exact ⟨5 ^ (e5 - 2), by ring⟩
    dsimp only [n, M8, M7, B]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _) _) _
  have h13n : 13 ∣ n := by
    have hd : 13 ∣ 13 ^ e13 := by
      have : e13 = (e13 - 1) + 1 := by clear * - he13; omega
      rw [this, pow_add]; exact ⟨13 ^ (e13 - 1), by ring⟩
    dsimp only [n, M8, M7, B]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _) _
  have h23n : 23 ∣ n := by
    have hd : 23 ∣ 23 ^ e23 := by
      have : e23 = (e23 - 1) + 1 := by clear * - he23; omega
      rw [this, pow_add]; exact ⟨23 ^ (e23 - 1), by ring⟩
    dsimp only [n, M8, M7, B]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _) _
  have h37n : 37 ∣ n := by
    have hd : 37 ∣ 37 ^ e37 := by
      have : e37 = (e37 - 1) + 1 := by clear * - he37; omega
      rw [this, pow_add]; exact ⟨37 ^ (e37 - 1), by ring⟩
    dsimp only [n, M8, M7, B]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hd _) _) _) _) _
  have h43n : 43 ∣ n := by
    have hd : 43 ∣ 43 ^ e43 := by
      have : e43 = (e43 - 1) + 1 := by clear * - he43; omega
      rw [this, pow_add]; exact ⟨43 ^ (e43 - 1), by ring⟩
    dsimp only [n, M8, M7, B]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
  have hn_gt43 : 43 < n := by
    have hBn : B ≤ n := by
      calc B ≤ B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.le_mul_of_pos_right B (by positivity)
        _ = n := by dsimp only [n, M8, M7]; ring
    exact lt_of_lt_of_le (by decide : 43 < B0) (le_trans hB_ge0 hBn)
  have hkill2 : ∀ (a b : ℕ), a ≠ b → a ∣ n → b ∣ n → a < n → b < n → a + b = Δ → False := by
    intro a b hab ha hb hal hbl hsum
    apply hNotPP
    refine pseudoperfect_of_complement hn_pos hDelta {a, b} ?_ (by rw [Finset.sum_pair hab, hsum])
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with rfl | rfl
    · exact ⟨ha, hal⟩
    · exact ⟨hb, hbl⟩
  have hkill4 : ∀ (a b c d : ℕ), a ∣ n → b ∣ n → c ∣ n → d ∣ n →
      a < b → b < c → c < d → d < n → a + b + c + d = Δ → False := by
    intro a b c d ha hb hc hd hab hbc hcd hdl hsum
    apply hNotPP
    refine pseudoperfect_of_complement hn_pos hDelta {a, b, c, d} ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_properDivisors]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨ha, by clear * - hab hbc hcd hdl; omega⟩
      · exact ⟨hb, by clear * - hbc hcd hdl; omega⟩
      · exact ⟨hc, by clear * - hcd hdl; omega⟩
      · exact ⟨hd, hdl⟩
    · have h1 : a ∉ ({b, c, d} : Finset ℕ) := by simp; clear * - hab hbc hcd; omega
      have h2 : b ∉ ({c, d} : Finset ℕ) := by simp; clear * - hbc hcd; omega
      have h3 : c ∉ ({d} : Finset ℕ) := by simp; clear * - hcd; omega
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
      clear * - hsum; omega
  have hΔ_2_10 : Δ = 2 ∨ Δ = 10 := by
    have hcases : Δ = 2 ∨ Δ = 6 ∨ Δ = 10 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 22 ∨ Δ = 26 ∨
        Δ = 30 ∨ Δ = 34 ∨ Δ = 38 ∨ Δ = 42 ∨ Δ = 46 ∨ Δ = 50 := by
      clear * - h51 hΔ_mod4 hΔ_pos; omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact absurd (hkill2 1 5 (by decide) (one_dvd _) h5n (lt_trans (by decide) hn_gt43) (lt_trans (by decide) hn_gt43) h.symm) id
    · exact Or.inr h
    · exact absurd (hkill2 1 13 (by decide) (one_dvd _) h13n (lt_trans (by decide) hn_gt43) (lt_trans (by decide) hn_gt43) h.symm) id
    · exact absurd (hkill2 5 13 (by decide) h5n h13n (lt_trans (by decide) hn_gt43) (lt_trans (by decide) hn_gt43) h.symm) id
    · exact absurd (hkill4 1 3 5 13 (one_dvd _) h3n h5n h13n (by decide) (by decide) (by decide) (lt_trans (by decide) hn_gt43) h.symm) id
    · exact absurd (hkill2 1 25 (by decide) (one_dvd _) h25n (lt_trans (by decide) hn_gt43) (lt_trans (by decide) hn_gt43) h.symm) id
    · exact absurd (hkill2 5 25 (by decide) h5n h25n (lt_trans (by decide) hn_gt43) (lt_trans (by decide) hn_gt43) h.symm) id
    · exact absurd (hkill4 1 3 5 25 (one_dvd _) h3n h5n h25n (by decide) (by decide) (by decide) (lt_trans (by decide) hn_gt43) h.symm) id
    · exact absurd (hkill2 1 37 (by decide) (one_dvd _) h37n (lt_trans (by decide) hn_gt43) (lt_trans (by decide) hn_gt43) h.symm) id
    · exact absurd (hkill2 5 37 (by decide) h5n h37n (lt_trans (by decide) hn_gt43) (lt_trans (by decide) hn_gt43) h.symm) id
    · exact absurd (hkill2 3 43 (by decide) h3n h43n (lt_trans (by decide) hn_gt43) hn_gt43 h.symm) id
    · exact absurd (hkill2 13 37 (by decide) h13n h37n (lt_trans (by decide) hn_gt43) (lt_trans (by decide) hn_gt43) h.symm) id
  -- Now Δ ∈ {2, 10} ⇒ badMod x = false for every divisor x of S!
  have hnot_bad : ∀ x : ℕ, x ∣ S → badMod x = false := by
    intro x hxS
    have hnd : ∀ q : ℕ, q ∣ n → ¬ (q ∣ 2) → ¬ (q ∣ 10) → x % q ≠ 0 := by
      intro q hqn hq2 hq10 hm
      have hqS : q ∣ ∑ d ∈ n.divisors, d := by rw [hsum_eq]; exact dvd_trans (Nat.dvd_of_mod_eq_zero hm) hxS
      have hqd : q ∣ Δ := dvd_delta_of_dvd hDelta hqn hqS
      rcases hΔ_2_10 with h2 | h10
      · rw [h2] at hqd; exact hq2 hqd
      · rw [h10] at hqd; exact hq10 hqd
    unfold badMod
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨hnd 3 h3n (by decide) (by decide), hnd 13 h13n (by decide) (by decide)⟩,
      hnd 23 h23n (by decide) (by decide)⟩, hnd 37 h37n (by decide) (by decide)⟩,
      hnd 43 h43n (by decide) (by decide)⟩
  have hS_eq : S = 2 * n + Δ := by rw [← hsum_eq]; exact hDelta
  exact close_delta_2_10 he5 he13 he23 he37 he43 hp1_47 hp1_le hp1_p hp1_o ha1
    hp12 hp2_53 hp2_p hp2_o ha2 hp23 hp3_59 hp3_p ha3
    h5g h13g h23g h37g h43g hp1a hp2a hp3a hp1g hp2g hp3g
    hB_ge0 hn_lt hM7_def hM8_def hAbS hS_eq h51 hΔ_2_10 hnot_bad

end Erdos470Cutoff45H2v326

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := Erdos470Cutoff45H2v326.h2_proof
