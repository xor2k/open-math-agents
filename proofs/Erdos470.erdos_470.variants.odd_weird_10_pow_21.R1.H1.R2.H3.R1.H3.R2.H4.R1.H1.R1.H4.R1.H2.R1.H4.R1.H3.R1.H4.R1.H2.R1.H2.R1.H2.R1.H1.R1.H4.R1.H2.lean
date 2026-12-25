/-
Proof of `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2`:
  `closes [(3, 4, true), (5, 2, true), (23, 1, false), (37, 1, false)] 195 4 (10 ^ 21)`.

Attribution:
  - P. Erdős Problem #470 (`odd_weird_10_pow_21`, Wenjie Fang 2022, arXiv:2207.12906).
  - Defining reduction on canonical `main` `38e18022a0cca9ef6c8cf05909e197f0261270d6`
    (blob `a30526679b85897a7fa3c3137a44663675e917d3`, and ancestor reductions).
  - Reuses Math Neon 3's proper-divisor deficiency bounds, certified interval-coverage seed,
    uniform symbolic prime-power lifting, and pure-`ℕ` incremental mod-30 kernel certificate
    framework (adapted from the accepted cutoff-615 H2 proof), formalized by Math Neon 3 for `@bdolan02`.

Method overview (`n = 2025 · 23^{e₂₃} · 37^{e₃₇} · p₁^{a₁} · p₂^{a₂} · p₃^{a₃} · p₄^{a₄} < 10^{21}`):
  1. Unconditional abundancy (`10 · σ(n) < 21 · n`, so `10 · Δ < n`) and size bounds
     (`30 · p₁ < B`, `30 · p₂ < A₁`, `30 · p₃ < A₂`, `30 · p₄ < A₃`).
  2. All `Δ ≥ 23` close 100% symbolically from one certified 14-divisor seed `properDivs2025`
     (`S₀ = 1,726`, covering `[23, 1,703]`, preserving `4 · m ≤ 5 · S`), self-lifted directly
     across all six factors `23^{e₂₃}, 37^{e₃₇}, p₁^{a₁}, p₂^{a₂}, p₃^{a₃}, p₄^{a₄}` via `cover_pow_self`.
  3. For `Δ < 23`: `n < 10^{21}` forces at least two tail exponents equal to `1`, giving `4 ∣ σ(n)`
     and `Odd n ⇒ Δ % 4 = 2`. Four explicit two-divisor witnesses (`1+5, 1+9, 5+9, 3+15`) from
     `2025 ∣ n` close `{6, 10, 14, 18}`, leaving only `Δ ∈ {2, 22}`.
  4. From `3, 5, 23, 37 ∣ n` and none dividing `2` or `22`, `3, 5, 23, 37 ∤ σ(n)`. Combined with
     `n < 10^{21}`, this eliminates 9 of 11 prefixes, leaving only `(e₂₃, e₃₇) ∈ {(2, 1), (4, 1)}`.
  5. At `(4, 1)`, size forces `a₁ = a₂ = a₃ = a₄ = 1`; at `(2, 1)`, size forces `aᵢ ≤ 2` with at
     most one `aᵢ = 2`. When one `aᵢ = 2` (Case B, `Δ = 22`), pure-`ℕ` convex-quadratic discriminant
     checking (`caseB_ok`) closes all `1,015` `(q, r₁)` pairs with zero residual search.
  6. When all `aᵢ = 1` (Case A), `pᵢ % 30 ∈ {1, 7, 13}`, `σ(n) % 3 = 2` kills `Δ = 22`, leaving
     `Δ = 2`, `p₁ < 727`, `23, 37 ∤ (pᵢ + 1)`, and `sA₃ % 5 ≠ 2`. Pure-`ℕ` `decide +kernel` chunks
     (`b21_lo_ok`, `b21_hi_ok`, `b41_lo_ok`, `b41_hi_ok`; `55,480` total mod checks, `0` hits) close both prefixes.
-/
import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-!
# Cutoff-195 H2 closure for Erdős Problem #470 (`odd_weird_10_pow_21`)
-/

namespace Erdos470Cutoff195H2

/- ### Part 1: Arithmetic & divisor-sum helpers -/

private def LIMIT : ℕ := 1000000000000000000000

private lemma ten_pow_21_eq_LIMIT : (10 : ℕ) ^ 21 = LIMIT := by norm_num [LIMIT]

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    dsimp only [sigmaPE]
    rw [add_mul, add_assoc, add_comm (p ^ (e + 1) * (p - 1)) 1, ← add_assoc, ih]
    have h1 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h1, show 1 + (p - 1) = p by omega]; ring

private lemma sigmaPE_lt_mul (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  have h := sigmaPE_mul_pred p e (by omega)
  have hpow : p ^ (e + 1) = p * p ^ e := by ring
  rw [hpow] at h
  have hcomm : (p - 1) * sigmaPE p e = sigmaPE p e * (p - 1) := mul_comm _ _
  omega

private lemma sigmaPE_le_ratio {p a q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q - 1) * sigmaPE p a < q * p ^ a := by
  have h1 : (p - 1) * sigmaPE p a < p * p ^ a := sigmaPE_lt_mul p a (by omega)
  have h2 : (q - 1) * p ≤ q * (p - 1) := by
    have hq1 : q = (q - 1) + 1 := by omega
    have hp1 : p = (p - 1) + 1 := by omega
    nlinarith
  have h3 : (q - 1) * sigmaPE p a * p < q * p ^ a * p := by
    calc (q - 1) * sigmaPE p a * p
        = ((q - 1) * p) * sigmaPE p a := by ring
      _ ≤ (q * (p - 1)) * sigmaPE p a := Nat.mul_le_mul_right _ h2
      _ = q * ((p - 1) * sigmaPE p a) := by ring
      _ < q * (p * p ^ a) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = q * p ^ a * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  have h := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hm := h.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [Finset.sum_range_succ, ih]; rfl

private lemma prime_coprime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (hp.coprime_iff_not_dvd).mpr (fun hdvd => by
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | heq
    · exact hp.ne_one h1
    · omega)

private lemma sum_divisors_eq_proper_add {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.cons_self_properDivisors (Nat.pos_iff_ne_zero.mp hn), Finset.sum_cons, add_comm]

private lemma sum_divisors_lt_of_deficient {m : ℕ} (h : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; exact Nat.not_deficient_zero h
  have h1 : ∑ d ∈ m.properDivisors, d < m := by simpa [Nat.Deficient] using h
  have h2 := sum_divisors_eq_proper_add hm_pos
  omega

private lemma sum_divisors_gt_of_abundant {m : ℕ} (h : m.Abundant) :
    2 * m < ∑ d ∈ m.divisors, d := by
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; exact Nat.not_abundant_zero h
  have h1 : m < ∑ d ∈ m.properDivisors, d := by simpa [Nat.Abundant] using h
  have h2 := sum_divisors_eq_proper_add hm_pos
  omega

private lemma not_weird_of_excess_subset {n : ℕ} (hn_pos : 0 < n) (hWeird : n.Weird)
    (T : Finset ℕ) (hT_sub : T ⊆ n.properDivisors)
    (hT_sum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) : False := by
  have hab : 2 * n < ∑ d ∈ n.divisors, d := sum_divisors_gt_of_abundant hWeird.1
  have hadd := sum_divisors_eq_proper_add hn_pos
  have hS_sum : ∑ d ∈ n.properDivisors \ T, d = n := by
    have hsplit := Finset.sum_sdiff hT_sub (f := fun d => d)
    omega
  exact hWeird.2 ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, hS_sum⟩

private lemma le_pow_of_pos {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma not_weird_of_two_divs {n a b : ℕ} (hn_pos : 0 < n) (hWeird : n.Weird)
    (hab_lt : a < b) (ha : a ∣ n) (hb : b ∣ n) (ha_lt : a < n) (hb_lt : b < n)
    (hsum : a + b = (∑ d ∈ n.divisors, d) - 2 * n) : False := by
  have hT_sub : ({a, b} : Finset ℕ) ⊆ n.properDivisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨ha, ha_lt⟩
    · exact Nat.mem_properDivisors.mpr ⟨hb, hb_lt⟩
  have hT_sum : ∑ d ∈ ({a, b} : Finset ℕ), d = (∑ d ∈ n.divisors, d) - 2 * n := by
    rw [Finset.sum_pair (by omega : a ≠ b)]; exact hsum
  exact not_weird_of_excess_subset hn_pos hWeird {a, b} hT_sub hT_sum

/- ### Part 2: Unconditional abundancy & size bounds -/

private lemma bound_delta_ratio {e23 e37 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 197 ≤ p1) (hp2 : 199 ≤ p2) (hp3 : 201 ≤ p3) (hp4 : 203 ≤ p4) :
    10 * (3751 * sigmaPE 23 e23 * sigmaPE 37 e37 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      21 * (2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have h23 : 22 * sigmaPE 23 e23 < 23 * 23 ^ e23 := sigmaPE_lt_mul 23 e23 (by decide)
  have h37 : 36 * sigmaPE 37 e37 < 37 * 37 ^ e37 := sigmaPE_lt_mul 37 e37 (by decide)
  have h1 : 196 * sigmaPE p1 a1 < 197 * p1 ^ a1 := sigmaPE_le_ratio (q := 197) (by decide) hp1
  have h2 : 198 * sigmaPE p2 a2 < 199 * p2 ^ a2 := sigmaPE_le_ratio (q := 199) (by decide) hp2
  have h3 : 200 * sigmaPE p3 a3 < 201 * p3 ^ a3 := sigmaPE_le_ratio (q := 201) (by decide) hp3
  have h4 : 202 * sigmaPE p4 a4 < 203 * p4 ^ a4 := sigmaPE_le_ratio (q := 203) (by decide) hp4
  have hprod :=
    Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt h23 h37) h1) h2) h3) h4
  have hconst : 10 * 3751 * 23 * 37 * 197 * 199 * 201 * 203 <
      21 * 2025 * 22 * 36 * 196 * 198 * 200 * 202 := by decide
  have hmul : (22 * 36 * 196 * 198 * 200 * 202) *
      (10 * (3751 * sigmaPE 23 e23 * sigmaPE 37 e37 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) <
      (22 * 36 * 196 * 198 * 200 * 202) *
      (21 * (2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    have hL : (22 * 36 * 196 * 198 * 200 * 202) *
        (10 * (3751 * sigmaPE 23 e23 * sigmaPE 37 e37 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) =
        (10 * 3751) * ((22 * sigmaPE 23 e23) * (36 * sigmaPE 37 e37) *
          (196 * sigmaPE p1 a1) * (198 * sigmaPE p2 a2) *
          (200 * sigmaPE p3 a3) * (202 * sigmaPE p4 a4)) := by ring
    have hM : (10 * 3751) * ((23 * 23 ^ e23) * (37 * 37 ^ e37) *
          (197 * p1 ^ a1) * (199 * p2 ^ a2) * (201 * p3 ^ a3) * (203 * p4 ^ a4)) =
        (10 * 3751 * 23 * 37 * 197 * 199 * 201 * 203) *
        (23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
    have hR : (21 * 2025 * 22 * 36 * 196 * 198 * 200 * 202) *
        (23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) =
        (22 * 36 * 196 * 198 * 200 * 202) *
        (21 * (2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
    calc (22 * 36 * 196 * 198 * 200 * 202) *
          (10 * (3751 * sigmaPE 23 e23 * sigmaPE 37 e37 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4))
        = (10 * 3751) * ((22 * sigmaPE 23 e23) * (36 * sigmaPE 37 e37) *
            (196 * sigmaPE p1 a1) * (198 * sigmaPE p2 a2) *
            (200 * sigmaPE p3 a3) * (202 * sigmaPE p4 a4)) := hL
      _ < (10 * 3751) * ((23 * 23 ^ e23) * (37 * 37 ^ e37) *
            (197 * p1 ^ a1) * (199 * p2 ^ a2) * (201 * p3 ^ a3) * (203 * p4 ^ a4)) :=
          Nat.mul_lt_mul_of_pos_left hprod (by decide)
      _ = (10 * 3751 * 23 * 37 * 197 * 199 * 201 * 203) *
            (23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := hM
      _ ≤ (21 * 2025 * 22 * 36 * 196 * 198 * 200 * 202) *
            (23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hconst)
      _ = (22 * 36 * 196 * 198 * 200 * 202) *
            (21 * (2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := hR
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma bound_p1_small {B p1 a1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (hB_ge : 1723275 ≤ B) (hp1_ge : 1 ≤ p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 ≤ p2) (ha2 : 1 ≤ a2) (hp23 : p2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp34 : p3 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    30 * p1 < B := by
  by_contra h
  have hle : B ≤ 30 * p1 := by clear * - h; omega
  have h1 : p1 ≤ p1 ^ a1 := le_pow_of_pos hp1_ge ha1
  have h2 : p1 ≤ p2 ^ a2 := le_trans hp12 (le_pow_of_pos (by clear * - hp1_ge hp12; omega) ha2)
  have h3 : p1 ≤ p3 ^ a3 := le_trans (le_trans hp12 hp23) (le_pow_of_pos (by clear * - hp1_ge hp12 hp23; omega) ha3)
  have h4 : p1 ≤ p4 ^ a4 := le_trans (le_trans (le_trans hp12 hp23) hp34)
    (le_pow_of_pos (by clear * - hp1_ge hp12 hp23 hp34; omega) ha4)
  have hpow4 : p1 * p1 * p1 * p1 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hn_ge : B * (p1 * p1 * p1 * p1) ≤ n := by
    rw [hn_def]
    calc B * (p1 * p1 * p1 * p1) ≤ B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left B hpow4
      _ = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hbig : B * B * B * B * B ≤ 810000 * n := by
    calc B * B * B * B * B ≤ B * (30 * p1) * (30 * p1) * (30 * p1) * (30 * p1) := by gcongr
      _ = 810000 * (B * (p1 * p1 * p1 * p1)) := by ring
      _ ≤ 810000 * n := Nat.mul_le_mul_left 810000 hn_ge
  have h5 : 810000 * LIMIT ≤ B * B * B * B * B := by
    calc 810000 * LIMIT ≤ 1723275 * 1723275 * 1723275 * 1723275 * 1723275 := by norm_num [LIMIT]
      _ ≤ B * B * B * B * B := by gcongr
  clear * - hbig h5 hn_lt; omega

private lemma bound_p2_small {A1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (hA1_ge : 339485175 ≤ A1) (hp2_ge : 1 ≤ p2) (ha2 : 1 ≤ a2)
    (hp23 : p2 ≤ p3) (ha3 : 1 ≤ a3) (hp34 : p3 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = A1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    30 * p2 < A1 := by
  by_contra h
  have hle : A1 ≤ 30 * p2 := by clear * - h; omega
  have h1 : p2 ≤ p2 ^ a2 := le_pow_of_pos hp2_ge ha2
  have h2 : p2 ≤ p3 ^ a3 := le_trans hp23 (le_pow_of_pos (by clear * - hp2_ge hp23; omega) ha3)
  have h3 : p2 ≤ p4 ^ a4 := le_trans (le_trans hp23 hp34) (le_pow_of_pos (by clear * - hp2_ge hp23 hp34; omega) ha4)
  have hpow3 : p2 * p2 * p2 ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hn_ge : A1 * (p2 * p2 * p2) ≤ n := by
    rw [hn_def]
    calc A1 * (p2 * p2 * p2) ≤ A1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left A1 hpow3
      _ = A1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hbig : A1 * A1 * A1 * A1 ≤ 27000 * n := by
    calc A1 * A1 * A1 * A1 ≤ A1 * (30 * p2) * (30 * p2) * (30 * p2) := by gcongr
      _ = 27000 * (A1 * (p2 * p2 * p2)) := by ring
      _ ≤ 27000 * n := Nat.mul_le_mul_left 27000 hn_ge
  have h4 : 27000 * LIMIT ≤ A1 * A1 * A1 * A1 := by
    calc 27000 * LIMIT ≤ 339485175 * 339485175 * 339485175 * 339485175 := by norm_num [LIMIT]
      _ ≤ A1 * A1 * A1 * A1 := by gcongr
  clear * - hbig h4 hn_lt; omega

private lemma bound_p3_small {A2 p3 a3 p4 a4 n : ℕ}
    (hA2_ge : 67557549825 ≤ A2) (hp3_ge : 1 ≤ p3) (ha3 : 1 ≤ a3)
    (hp34 : p3 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = A2 * p3 ^ a3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    30 * p3 < A2 := by
  by_contra h
  have hle : A2 ≤ 30 * p3 := by clear * - h; omega
  have h1 : p3 ≤ p3 ^ a3 := le_pow_of_pos hp3_ge ha3
  have h2 : p3 ≤ p4 ^ a4 := le_trans hp34 (le_pow_of_pos (by clear * - hp3_ge hp34; omega) ha4)
  have hpow2 : p3 * p3 ≤ p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul h1 h2
  have hn_ge : A2 * (p3 * p3) ≤ n := by
    rw [hn_def]
    calc A2 * (p3 * p3) ≤ A2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left A2 hpow2
      _ = A2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hbig : A2 * A2 * A2 ≤ 900 * n := by
    calc A2 * A2 * A2 ≤ A2 * (30 * p3) * (30 * p3) := by gcongr
      _ = 900 * (A2 * (p3 * p3)) := by ring
      _ ≤ 900 * n := Nat.mul_le_mul_left 900 hn_ge
  have h3 : 900 * LIMIT ≤ A2 * A2 * A2 := by
    calc 900 * LIMIT ≤ 67557549825 * 67557549825 * 67557549825 := by norm_num [LIMIT]
      _ ≤ A2 * A2 * A2 := by gcongr
  clear * - hbig h3 hn_lt; omega

private lemma bound_p4_small {A3 p4 a4 n : ℕ}
    (hA3_ge : 13579067514825 ≤ A3) (hp4_ge : 1 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_def : n = A3 * p4 ^ a4) (hn_lt : n < LIMIT) :
    30 * p4 < A3 := by
  by_contra h
  have hle : A3 ≤ 30 * p4 := by clear * - h; omega
  have hp4p : p4 ≤ p4 ^ a4 := le_pow_of_pos hp4_ge ha4
  have hn_ge : A3 * p4 ≤ n := by rw [hn_def]; exact Nat.mul_le_mul_left A3 hp4p
  have hsq : 30 * LIMIT ≤ A3 * A3 := by
    calc 30 * LIMIT ≤ 13579067514825 * 13579067514825 := by norm_num [LIMIT]
      _ ≤ A3 * A3 := Nat.mul_le_mul hA3_ge hA3_ge
  have hbig : A3 * A3 ≤ 30 * n := by
    calc A3 * A3 ≤ A3 * (30 * p4) := Nat.mul_le_mul_left A3 hle
      _ = 30 * (A3 * p4) := by ring
      _ ≤ 30 * n := Nat.mul_le_mul_left 30 hn_ge
  clear * - hsq hbig hn_lt; omega

/- ### Part 3: Certified 14-divisor seed `properDivs2025` & pure self-lifting (`Δ ≥ 23`) -/

private def dpStep (d : ℕ) (bs : ℕ) : ℕ := bs ||| (bs <<< d)

private def dpFold : List ℕ → ℕ → ℕ
  | [], bs => bs
  | d :: ds, bs => dpFold ds (dpStep d bs)

private def bitSet (bs t : ℕ) : Bool := ((bs >>> t) &&& 1) == 1

private lemma bitSet_dpStep {d bs t : ℕ} (h : bitSet (dpStep d bs) t = true) :
    bitSet bs t = true ∨ (d ≤ t ∧ bitSet bs (t - d) = true) := by
  unfold dpStep at h
  unfold bitSet at h ⊢
  simp only [beq_iff_eq] at h ⊢
  rw [Nat.shiftRight_or_distrib] at h
  have htest : ((bs >>> t) ||| ((bs <<< d) >>> t)).testBit 0 = true := by
    rw [Nat.testBit_zero]; simp only [Nat.and_one_is_mod] at h; simp [h]
  rw [Nat.testBit_or, Bool.or_eq_true] at htest
  rcases htest with h1 | h2
  · left
    rw [Nat.testBit_zero] at h1
    simp only [Nat.and_one_is_mod]
    cases hmod : (bs >>> t) % 2 with
    | zero => simp [hmod] at h1
    | succ k => have : (bs >>> t) % 2 < 2 := Nat.mod_lt _ (by decide); omega
  · right
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.add_zero] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    refine ⟨h2.1, ?_⟩
    have ht : (bs >>> (t - d)).testBit 0 = true := by
      rw [Nat.testBit_shiftRight, Nat.add_zero]; exact h2.2
    rw [Nat.testBit_zero] at ht
    simp only [Nat.and_one_is_mod]
    cases hmod : (bs >>> (t - d)) % 2 with
    | zero => simp [hmod] at ht
    | succ k => have : (bs >>> (t - d)) % 2 < 2 := Nat.mod_lt _ (by decide); omega

private lemma dpFold_sound :
    ∀ (l : List ℕ) (bs : ℕ), l.Nodup →
      (∀ t, bitSet bs t = true → t = 0) →
      ∀ t, bitSet (dpFold l bs) t = true →
        ∃ T ⊆ l.toFinset, ∑ d ∈ T, d = t := by
  intro l
  induction l with
  | nil =>
    intro bs _ hbs t ht
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    have := hbs t ht; simp [this]
  | cons d ds ih =>
    intro bs hnd hbs t ht
    simp only [List.nodup_cons] at hnd
    have hnd_ds : ds.Nodup := hnd.2
    have hmem : d ∉ ds := hnd.1
    have hdp : dpFold (d :: ds) bs = dpFold ds (dpStep d bs) := rfl
    rw [hdp] at ht
    have hstep : ∀ (l' : List ℕ) (b : ℕ), l'.Nodup →
        ∀ u, bitSet (dpFold l' b) u = true →
          ∃ s, bitSet b s = true ∧ ∃ T ⊆ l'.toFinset, s + ∑ x ∈ T, x = u := by
      intro l'
      induction l' with
      | nil =>
        intro b _ u hu
        exact ⟨u, hu, ∅, Finset.empty_subset _, by simp⟩
      | cons a as iha =>
        intro b hnda u hu
        simp only [List.nodup_cons] at hnda
        obtain ⟨s, hs, T, hTsub, hsum⟩ := iha (dpStep a b) hnda.2 u hu
        rcases bitSet_dpStep hs with h0 | ⟨hle, h1⟩
        · refine ⟨s, h0, T, Finset.Subset.trans hTsub ?_, hsum⟩
          intro x hx; simp [Finset.mem_insert, List.mem_toFinset.mp hx]
        · have ha_not : a ∉ T := fun haT => hnda.1 (List.mem_toFinset.mp (hTsub haT))
          refine ⟨s - a, h1, insert a T, ?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_insert] at hx
            rcases hx with rfl | hxT
            · simp
            · simp [List.mem_toFinset.mp (hTsub hxT)]
          · rw [Finset.sum_insert ha_not]; omega
    obtain ⟨s, hs, T, hTsub, hsum⟩ := hstep ds (dpStep d bs) hnd_ds t ht
    rcases bitSet_dpStep hs with h0 | ⟨hle, h1⟩
    · have hs0 := hbs s h0
      refine ⟨T, Finset.Subset.trans hTsub ?_, by omega⟩
      intro x hx; simp [List.mem_toFinset.mp hx]
    · have hs0 := hbs (s - d) h1
      have hd_not : d ∉ T := fun hdT => hmem (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hxT
        · simp
        · simp [List.mem_toFinset.mp (hTsub hxT)]
      · rw [Finset.sum_insert hd_not]; omega

private def checkRange (bs : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, lo => bitSet bs lo && checkRange bs len (lo + 1)

private lemma checkRange_sound :
    ∀ len lo bs, checkRange bs len lo = true →
      ∀ t, lo ≤ t → t < lo + len → bitSet bs t = true := by
  intro len
  induction len with
  | zero => intro lo bs _ t h1 h2; omega
  | succ len ih =>
    intro lo bs hck t h1 h2
    unfold checkRange at hck
    simp only [Bool.and_eq_true] at hck
    by_cases heq : t = lo
    · subst heq; exact hck.1
    · exact ih (lo + 1) bs hck.2 t (by omega) (by omega)

private def list2025 : List ℕ :=
  [1, 3, 5, 9, 15, 25, 27, 45, 75, 81, 135, 225, 405, 675]

private def properDivs2025 : Finset ℕ := list2025.toFinset

private lemma seed2025_dp_ok :
    checkRange (dpFold list2025 1) 1681 23 = true := by decide +kernel

private lemma bitSet_one_eq_zero (t : ℕ) (h : bitSet 1 t = true) : t = 0 := by
  unfold bitSet at h
  simp only [beq_iff_eq] at h
  cases t with
  | zero => rfl
  | succ k =>
    have hsr : (1 : ℕ) >>> (k + 1) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
    rw [hsr] at h; simp at h

private lemma seed2025_props :
    (∀ d ∈ properDivs2025, d ∣ 2025 ∧ d < 2025) ∧
    ∑ d ∈ properDivs2025, d = 1726 ∧
    (∀ t, 23 ≤ t → t ≤ 1703 → ∃ T ⊆ properDivs2025, ∑ d ∈ T, d = t) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht1 ht2
    have hbit := checkRange_sound 1681 23 (dpFold list2025 1) seed2025_dp_ok t ht1 (by omega)
    exact dpFold_sound list2025 1 (by decide) bitSet_one_eq_zero t hbit

private lemma cover_step_mul_add {D F : Finset ℕ} {m q L : ℕ}
    (hL : 0 < L) (hq : 2 ≤ q)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hF_sub : ∀ d ∈ F, d ∣ m ∧ d < m ∧ ¬ q ∣ d)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ F, d) + 1)
    (hD_2L : 2 * L ≤ ∑ d ∈ D, d)
    (hD_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ D, d) - L → ∃ T ⊆ D, ∑ d ∈ T, d = t)
    (hF_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ F, d) - L → ∃ T ⊆ F, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ∧ d < m * q) ∧
      ∑ d ∈ D', d = (∑ d ∈ F, d) + q * ∑ d ∈ D, d ∧
      (∀ t, L ≤ t → t ≤ (∑ d ∈ F, d) + q * (∑ d ∈ D, d) - L →
        ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  set SD := ∑ d ∈ D, d
  set SF := ∑ d ∈ F, d
  let img := D.image (· * q)
  have hdisj : Disjoint F img := by
    rw [Finset.disjoint_left]
    intro x hxF hxI
    rcases Finset.mem_image.mp hxI with ⟨y, _, rfl⟩
    exact (hF_sub (y * q) hxF).2.2 ⟨y, mul_comm y q⟩
  have hinj : ∀ x ∈ D, ∀ y ∈ D, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SD := by
    rw [Finset.sum_image (fun x hx y hy h => hinj x hx y hy h), ← Finset.sum_mul]; ring
  refine ⟨F ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hF | hI
    · have h := hF_sub d hF
      exact ⟨dvd_mul_of_dvd_left h.1 q, lt_of_lt_of_le h.2.1 (Nat.le_mul_of_pos_right m (by omega))⟩
    · rcases Finset.mem_image.mp hI with ⟨x, hx, rfl⟩
      have h := hD_sub x hx
      exact ⟨Nat.mul_dvd_mul_right h.1 q, Nat.mul_lt_mul_of_pos_right h.2 (by omega)⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    by_cases hlow : t ≤ SF - L
    · obtain ⟨T, hT, hs⟩ := hF_cov t ht1 hlow
      exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    · by_cases hmid : t ≤ q * (SD - L) + (SF - L)
      · have hqL : q * L + L ≤ t := by clear * - hlow hstep; omega
        set u := min (SD - L) ((t - L) / q)
        have hu_lo : L ≤ u := by
          apply le_min (by clear * - hD_2L; omega)
          rw [Nat.le_div_iff_mul_le (by clear * - hq; omega : 0 < q)]
          have : L * q = q * L := Nat.mul_comm L q
          clear * - hqL this; omega
        have hu_hi : u ≤ SD - L := min_le_left _ _
        have hqu_le : q * u ≤ t - L := by
          have hdiv : u ≤ (t - L) / q := min_le_right _ _
          exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (t - L) q)
        set r := t - q * u
        have hr_lo : L ≤ r := by clear * - hqu_le hqL; omega
        have hr_hi : r ≤ SF - L := by
          by_cases hcmp : (t - L) / q ≤ SD - L
          · have hu_eq : u = (t - L) / q := min_eq_right hcmp
            have hmod : t - L = q * ((t - L) / q) + (t - L) % q := (Nat.div_add_mod (t - L) q).symm
            have hrem : (t - L) % q < q := Nat.mod_lt _ (by clear * - hq; omega)
            have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [hu_eq]; clear * - hmod hrem hqL; omega
            have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
            clear * - hr_lt hq_le hstep hL; omega
          · have hu_eq : u = SD - L := min_eq_left (by clear * - hcmp; omega)
            dsimp only [r]; rw [hu_eq]; clear * - hmid hqu_le; omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov r hr_lo hr_hi
        obtain ⟨T2, hT2, hs2⟩ := hD_cov u hu_lo hu_hi
        let T2' := T2.image (· * q)
        have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
        have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
        have hT2'_sum : ∑ d ∈ T2', d = q * u := by
          rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
            ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; clear * - hqu_le hqL; omega
      · have hqS_add : q * (SD - L) + q * L = q * SD := by
          rw [← mul_add, Nat.sub_add_cancel (by clear * - hD_2L; omega : L ≤ SD)]
        have hr_lo : L ≤ t - q * SD := by clear * - hmid hqS_add hstep; omega
        have hr_hi : t - q * SD ≤ SF - L := by clear * - ht2 hqS_add hmid hstep; omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov (t - q * SD) hr_lo hr_hi
        have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
        refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, himg_sum]; clear * - hmid hqS_add hstep; omega

/-- Iterated symbolic self-lifting across `q ^ r`, preserving `4 * m ≤ 5 * S` (`L = 23`). -/
private lemma cover_pow_self {D : Finset ℕ} {m q : ℕ} (r : ℕ)
    (hq : 2 ≤ q) (hm : 2025 ≤ m) (hcop : q.Coprime m)
    (hstep : 2 * 23 + q * 23 ≤ (∑ d ∈ D, d) + 1)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : 4 * m ≤ 5 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ D, d) - 23 → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      4 * (m * q ^ r) ≤ 5 * ∑ d ∈ D', d ∧
      (∀ t, 23 ≤ t → t ≤ (∑ d ∈ D', d) - 23 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  have hndvd : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ q ∣ d := fun d hd => by
    have h := hD_sub d hd
    refine ⟨h.1, h.2, fun hqd => ?_⟩
    have h1 := dvd_trans hqd h.1
    have h2 := Nat.dvd_gcd (dvd_refl q) h1
    rw [hcop.gcd_eq_one] at h2
    have hle := Nat.le_of_dvd (by decide) h2
    clear * - hle hq; omega
  induction r with
  | zero =>
    refine ⟨D, ?_, ?_, hD_cov⟩
    · simpa using hD_sub
    · simpa using hD_rat
  | succ r ih =>
    obtain ⟨Dr, hDr_sub, hDr_rat, hDr_cov⟩ := ih
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by clear * - hq; omega))
    have hDr_2L : 2 * 23 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      clear * - hm hm_le hDr_rat; omega
    have hF_sub' : ∀ d ∈ D, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hndvd d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 23) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hD_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', ?_, ?_, ?_⟩
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : 4 * (m * q ^ r * q) = q * (4 * (m * q ^ r)) := by ring
      have h2 : q * (5 * ∑ d ∈ Dr, d) ≤ 5 * ((∑ d ∈ D, d) + q * ∑ d ∈ Dr, d) := by nlinarith
      clear * - h1 h2 hDr_rat; nlinarith
    · rw [hD'_sum]; exact hD'_cov

private lemma lift_all_symbolic {e23 e37 p1 a1 p2 a2 p3 a3 p4 a4 n Delta : ℕ}
    (he23 : 1 ≤ e23) (he37 : 1 ≤ e37) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_lo : 197 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_def : n = 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hp1_small : 30 * p1 < 2025 * 23 ^ e23 * 37 ^ e37)
    (hp2_small : 30 * p2 < 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1)
    (hp3_small : 30 * p3 < 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2)
    (hp4_small : 30 * p4 < 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hDelta_ge : 23 ≤ Delta) (hDelta_ratio : 10 * Delta < n) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Delta := by
  obtain ⟨h0_sub, h0_sum, h0_cov⟩ := seed2025_props
  have h0_rat : 4 * 2025 ≤ 5 * ∑ d ∈ properDivs2025, d := by rw [h0_sum]; decide
  have h0_step : 2 * 23 + 23 * 23 ≤ (∑ d ∈ properDivs2025, d) + 1 := by rw [h0_sum]; decide
  obtain ⟨D1, hD1_sub, hD1_rat, hD1_cov⟩ :=
    cover_pow_self e23 (by decide) (le_refl 2025) (by decide : Nat.Coprime 23 2025)
      h0_step h0_sub h0_rat (by rw [h0_sum]; exact h0_cov)
  have hm1_ge : 46575 ≤ 2025 * 23 ^ e23 := by
    calc 46575 = 2025 * 23 := by decide
      _ ≤ 2025 * 23 ^ e23 := Nat.mul_le_mul_left 2025 (le_pow_of_pos (by decide) he23)
  have hcop37 : Nat.Coprime 37 (2025 * 23 ^ e23) :=
    (by decide : Nat.Coprime 37 2025).mul_right ((by decide : Nat.Coprime 37 23).pow_right e23)
  obtain ⟨D2, hD2_sub, hD2_rat, hD2_cov⟩ :=
    cover_pow_self e37 (by decide) (by clear * - hm1_ge; omega) hcop37
      (by clear * - hm1_ge hD1_rat; omega) hD1_sub hD1_rat hD1_cov
  have hm2_ge : 1723275 ≤ 2025 * 23 ^ e23 * 37 ^ e37 := by
    calc 1723275 = 46575 * 37 := by decide
      _ ≤ (2025 * 23 ^ e23) * 37 ^ e37 := Nat.mul_le_mul hm1_ge (le_pow_of_pos (by decide) he37)
  have hcop_B : ∀ {q : ℕ}, q.Prime → 37 < q → q.Coprime (2025 * 23 ^ e23 * 37 ^ e37) :=
    fun {q} hqp hq37 => by
      have hc3 : q.Coprime 3 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq37; omega)).symm
      have hc5 : q.Coprime 5 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq37; omega)).symm
      have hc2025 : q.Coprime 2025 := by
        have h := (hc3.pow_right 4).mul_right (hc5.pow_right 2)
        simpa using h
      have hc23 : q.Coprime (23 ^ e23) := (prime_coprime_of_lt (by decide) hqp (by clear * - hq37; omega)).symm.pow_right e23
      have hc37 : q.Coprime (37 ^ e37) := (prime_coprime_of_lt (by decide) hqp hq37).symm.pow_right e37
      exact (hc2025.mul_right hc23).mul_right hc37
  have hcop_p1 : p1.Coprime (2025 * 23 ^ e23 * 37 ^ e37) := hcop_B hp1_p (by clear * - hp1_lo; omega)
  obtain ⟨D3, hD3_sub, hD3_rat, hD3_cov⟩ :=
    cover_pow_self a1 (by clear * - hp1_lo; omega) (by clear * - hm2_ge; omega) hcop_p1
      (by clear * - hp1_lo hp1_small hD2_rat; omega) hD2_sub hD2_rat hD2_cov
  have hm3_ge : 2025 ≤ 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 := by
    have hp1p : 1 ≤ p1 ^ a1 := le_trans (by clear * - hp1_lo; omega) (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
    exact le_trans (by clear * - hm2_ge; omega) (Nat.le_mul_of_pos_right _ hp1p)
  have hcop_p2 : p2.Coprime (2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1) :=
    (hcop_B hp2_p (by clear * - hp1_lo hp12; omega)).mul_right
      ((prime_coprime_of_lt hp1_p hp2_p (by clear * - hp12; omega)).symm.pow_right a1)
  obtain ⟨D4, hD4_sub, hD4_rat, hD4_cov⟩ :=
    cover_pow_self a2 (by clear * - hp1_lo hp12; omega) hm3_ge hcop_p2
      (by clear * - hp1_lo hp12 hp2_small hD3_rat; omega) hD3_sub hD3_rat hD3_cov
  have hm4_ge : 2025 ≤ 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 := by
    have hp2p : 1 ≤ p2 ^ a2 := le_trans (by clear * - hp1_lo hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
    exact le_trans hm3_ge (Nat.le_mul_of_pos_right _ hp2p)
  have hcop_p3 : p3.Coprime (2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2) :=
    ((hcop_B hp3_p (by clear * - hp1_lo hp12 hp23; omega)).mul_right
      ((prime_coprime_of_lt hp1_p hp3_p (by clear * - hp12 hp23; omega)).symm.pow_right a1)).mul_right
      ((prime_coprime_of_lt hp2_p hp3_p (by clear * - hp23; omega)).symm.pow_right a2)
  obtain ⟨D5, hD5_sub, hD5_rat, hD5_cov⟩ :=
    cover_pow_self a3 (by clear * - hp1_lo hp12 hp23; omega) hm4_ge hcop_p3
      (by clear * - hp1_lo hp12 hp23 hp3_small hD4_rat; omega) hD4_sub hD4_rat hD4_cov
  have hm5_ge : 2025 ≤ 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    have hp3p : 1 ≤ p3 ^ a3 := le_trans (by clear * - hp1_lo hp12 hp23; omega)
      (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
    exact le_trans hm4_ge (Nat.le_mul_of_pos_right _ hp3p)
  have hcop_p4 : p4.Coprime (2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
    (((hcop_B hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).mul_right
      ((prime_coprime_of_lt hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega)).symm.pow_right a1)).mul_right
      ((prime_coprime_of_lt hp2_p hp4_p (by clear * - hp23 hp34; omega)).symm.pow_right a2)).mul_right
      ((prime_coprime_of_lt hp3_p hp4_p (by clear * - hp34; omega)).symm.pow_right a3)
  obtain ⟨D6, hD6_sub, hD6_rat, hD6_cov⟩ :=
    cover_pow_self a4 (by clear * - hp1_lo hp12 hp23 hp34; omega) hm5_ge hcop_p4
      (by clear * - hp1_lo hp12 hp23 hp34 hp4_small hD5_rat; omega) hD5_sub hD5_rat hD5_cov
  rw [← hn_def] at hD6_sub hD6_rat
  have hn_ge : 2025 ≤ n := by
    rw [hn_def]
    have hp4p : 1 ≤ p4 ^ a4 := le_trans (by clear * - hp1_lo hp12 hp23 hp34; omega)
      (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
    exact le_trans hm5_ge (Nat.le_mul_of_pos_right _ hp4p)
  have hDelta_hi : Delta ≤ (∑ d ∈ D6, d) - 23 := by clear * - hD6_rat hDelta_ratio hn_ge; omega
  obtain ⟨T, hTsub, hTsum⟩ := hD6_cov Delta hDelta_ge hDelta_hi
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  have h := hD6_sub d (hTsub hd)
  exact Nat.mem_properDivisors.mpr ⟨h.1, h.2⟩

/- ### Part 4: Pure-ℕ kernel checkers for Case A (`B21`, `B41`, `Δ = 2`) and Case B (`B21`, `Δ = 22`) -/

private def hasSmallDiv67 (p : ℕ) : Bool :=
  p % 7 == 0 || p % 11 == 0 || p % 13 == 0 || p % 17 == 0 || p % 19 == 0 ||
  p % 23 == 0 || p % 29 == 0 || p % 31 == 0 || p % 37 == 0 || p % 41 == 0 ||
  p % 43 == 0 || p % 47 == 0 || p % 53 == 0 || p % 59 == 0 || p % 61 == 0 ||
  p % 67 == 0

private def badP12 (p : ℕ) : Bool :=
  hasSmallDiv67 p || (p + 1) % 23 == 0 || (p + 1) % 37 == 0

private def badQ (q : ℕ) : Bool :=
  hasSmallDiv67 q || (q * q + q + 1) % 23 == 0 || (q * q + q + 1) % 37 == 0

private def bsearchLo (a b c : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | steps + 1, lo, hi =>
    let mid := (lo + hi + 1) / 2
    if a * mid * mid + c ≥ b * mid then bsearchLo a b c steps mid hi
    else bsearchLo a b c steps lo (mid - 1)

private def bsearchHi (a b c : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | steps + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if a * mid * mid + c ≥ b * mid then bsearchHi a b c steps lo mid
    else bsearchHi a b c steps (mid + 1) hi

private def checkRes4 (dN dD : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, N, D =>
    let N1 := N + dN; let D1 := D + dD
    let N2 := N1 + dN; let D2 := D1 + dD
    let N3 := N2 + dN; let D3 := D2 + dD
    if N % D == 0 || N1 % D1 == 0 || N2 % D2 == 0 || N3 % D3 == 0 then false
    else checkRes4 dN dD k (N3 + dN) (D3 + dD)

private def checkResRun (sA2 D2 p3_lo p3_hi r3 : ℕ) : Bool :=
  let rem := (r3 + 30 - p3_lo % 30) % 30
  let start := p3_lo + rem
  if p3_hi < start then true
  else
    let cnt := (p3_hi - start) / 30 + 1
    checkRes4 (30 * sA2) (30 * D2) ((cnt + 3) / 4) (sA2 * (start + 1) - 2) (D2 * start - sA2)

private def checkP2One (A1 sA1 p1 p2 : ℕ) : Bool :=
  if p2 ≤ p1 || sA1 * (p2 + 1) * (p2 + 7) * (p2 + 13) ≤ 2 * A1 * p2 * (p2 + 6) * (p2 + 12) ||
     badP12 p2 then true
  else
    let A2 := A1 * p2
    let sA2 := sA1 * (p2 + 1)
    if sA2 ≥ 2 * A2 then true
    else
      let D2 := 2 * A2 - sA2
      let a := A2 * sA2
      let c := LIMIT * sA2
      let rhs_b := A2 * (sA2 - 2)
      if LIMIT * D2 ≤ rhs_b then true
      else
        let b := LIMIT * D2 - rhs_b
        if b * b ≤ 4 * a * c then true
        else
          let v := b / (2 * a)
          let hi_cap := min ((2 * sA2) / D2) 23600
          let xL := if v < hi_cap then bsearchLo a b c 16 0 v else bsearchLo a b c 16 0 hi_cap
          let xR := if v < hi_cap && decide (a * hi_cap * hi_cap + c ≥ b * hi_cap)
                    then bsearchHi a b c 16 (v + 1) hi_cap
                    else hi_cap + 1
          let p3_lo := max (max (p2 + 6) (sA2 / D2 + 1)) (xL + 1)
          let p3_hi := min hi_cap (xR - 1)
          if p3_hi < p3_lo then true
          else
            let m5 := sA2 % 5
            if m5 == 1 then
              checkResRun sA2 D2 p3_lo p3_hi 7 && checkResRun sA2 D2 p3_lo p3_hi 13
            else if m5 == 3 then
              checkResRun sA2 D2 p3_lo p3_hi 1 && checkResRun sA2 D2 p3_lo p3_hi 7
            else if m5 == 4 then
              checkResRun sA2 D2 p3_lo p3_hi 1 && checkResRun sA2 D2 p3_lo p3_hi 13
            else
              checkResRun sA2 D2 p3_lo p3_hi 1 && checkResRun sA2 D2 p3_lo p3_hi 7 &&
              checkResRun sA2 D2 p3_lo p3_hi 13

private def checkP2Blocks (A1 sA1 p1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, blk2 =>
    let base2 := 30 * blk2
    let q := base2 + 1
    if p1 < q && decide (sA1 * (q + 1) * (q + 7) * (q + 13) ≤ 2 * A1 * q * (q + 6) * (q + 12)) then true
    else
      checkP2One A1 sA1 p1 (base2 + 1) &&
      checkP2One A1 sA1 p1 (base2 + 7) &&
      checkP2One A1 sA1 p1 (base2 + 13) &&
      checkP2Blocks A1 sA1 p1 fuel (blk2 + 1)

private def checkP1One (B sB blk1 p1 : ℕ) : Bool :=
  if badP12 p1 then true
  else
    let A1 := B * p1
    let sA1 := sB * (p1 + 1)
    if sA1 ≥ 2 * A1 then true
    else checkP2Blocks A1 sA1 p1 130 blk1

private def checkP1Blks (B sB : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, blk1 =>
    let base1 := 30 * blk1
    checkP1One B sB blk1 (base1 + 1) &&
    checkP1One B sB blk1 (base1 + 7) &&
    checkP1One B sB blk1 (base1 + 13) &&
    checkP1Blks B sB len (blk1 + 1)

-- Case B pure-discriminant checker (`B21`, one `a_i = 2`, `Δ = 22`)
private def checkCaseBR1One (Bq sBq r1 : ℕ) : Bool :=
  if Bq * r1 * (r1 + 6) * (r1 + 12) ≥ LIMIT ||
     sBq * (r1 + 1) * (r1 + 7) * (r1 + 13) ≤ 2 * Bq * r1 * (r1 + 6) * (r1 + 12) ||
     badP12 r1 then true
  else
    let A1 := Bq * r1
    let sA1 := sBq * (r1 + 1)
    if sA1 ≥ 2 * A1 then true
    else
      let D1 := 2 * A1 - sA1
      let a := A1 * sA1
      let c := LIMIT * sA1
      let rhs_b := A1 * (sA1 - 22)
      if LIMIT * D1 ≤ rhs_b then true
      else
        let b := LIMIT * D1 - rhs_b
        decide (b * b ≤ 4 * a * c)

private def checkCaseBR1Blks (Bq sBq : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, blk1 =>
    let base := 30 * blk1
    let u := base + 1
    if Bq * u * (u + 6) * (u + 12) ≥ LIMIT ||
       sBq * (u + 1) * (u + 7) * (u + 13) ≤ 2 * Bq * u * (u + 6) * (u + 12) then true
    else
      checkCaseBR1One Bq sBq (base + 1) &&
      checkCaseBR1One Bq sBq (base + 7) &&
      checkCaseBR1One Bq sBq (base + 13) &&
      checkCaseBR1Blks Bq sBq fuel (blk1 + 1)

private def checkCaseBQLoop : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, q =>
    (if q % 3 != 2 || q % 5 == 0 || badQ q then true
     else
       let Bq := 39635325 * q * q
       let sBq := 78823514 * (q * q + q + 1)
       if sBq ≥ 2 * Bq then true
       else checkCaseBR1Blks Bq sBq 30 7) &&
    checkCaseBQLoop len (q + 2)

-- Kernel certificates
private lemma b21_lo_ok : checkP1Blks 39635325 78823514 3 7 = true := by decide +kernel
private lemma b21_hi_ok : checkP1Blks 39635325 78823514 15 10 = true := by decide +kernel
private lemma b41_lo_ok : checkP1Blks 20967086925 41701059818 3 7 = true := by decide +kernel
private lemma b41_hi_ok : checkP1Blks 20967086925 41701059818 15 10 = true := by decide +kernel
private lemma caseB_ok : checkCaseBQLoop 688 197 = true := by decide +kernel

/- ### Part 5: Soundness proofs for Part 4 -/

private lemma hasSmallDiv67_false_of_prime {p : ℕ} (hp : p.Prime) (hlo : 71 ≤ p) :
    hasSmallDiv67 p = false := by
  have hnd : ∀ q : ℕ, q.Prime → q ≤ 67 → p % q ≠ 0 := fun q hqp hqle hm => by
    have hdvd := Nat.dvd_of_mod_eq_zero hm
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
    · exact hqp.ne_one h1
    · omega
  unfold hasSmallDiv67
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
    hnd 7 (by decide) (by decide), hnd 11 (by decide) (by decide)⟩,
    hnd 13 (by decide) (by decide)⟩, hnd 17 (by decide) (by decide)⟩,
    hnd 19 (by decide) (by decide)⟩, hnd 23 (by decide) (by decide)⟩,
    hnd 29 (by decide) (by decide)⟩, hnd 31 (by decide) (by decide)⟩,
    hnd 37 (by decide) (by decide)⟩, hnd 41 (by decide) (by decide)⟩,
    hnd 43 (by decide) (by decide)⟩, hnd 47 (by decide) (by decide)⟩,
    hnd 53 (by decide) (by decide)⟩, hnd 59 (by decide) (by decide)⟩,
    hnd 61 (by decide) (by decide)⟩, hnd 67 (by decide) (by decide)⟩

private lemma bsearchLo_sound (a b c : ℕ) :
    ∀ steps lo hi,
      lo ≤ hi → a * lo * lo + c ≥ b * lo → 2 * a * hi ≤ b →
      let xL := bsearchLo a b c steps lo hi
      a * xL * xL + c ≥ b * xL ∧ 2 * a * xL ≤ b := by
  intro steps
  induction steps with
  | zero =>
    intro lo hi hle hlo hhi
    exact ⟨hlo, le_trans (Nat.mul_le_mul_left (2 * a) hle) hhi⟩
  | succ steps ih =>
    intro lo hi hle hlo hhi
    unfold bsearchLo
    set mid := (lo + hi + 1) / 2
    by_cases hcond : a * mid * mid + c ≥ b * mid
    · simp only [hcond, ↓reduceIte]
      exact ih mid hi (by clear * - hle; omega) hcond hhi
    · simp only [hcond, ↓reduceIte]
      have hlo_lt : lo < mid := by
        by_contra h
        have heq : mid = lo := by clear * - hle h; omega
        rw [heq] at hcond; exact hcond hlo
      have hmid_le : mid - 1 ≤ hi := by clear * - hle; omega
      exact ih lo (mid - 1) (by clear * - hlo_lt; omega) hlo
        (le_trans (Nat.mul_le_mul_left (2 * a) hmid_le) hhi)

private lemma bsearchHi_sound (a b c : ℕ) :
    ∀ steps lo hi,
      lo ≤ hi → a * hi * hi + c ≥ b * hi → b ≤ 2 * a * lo →
      let xR := bsearchHi a b c steps lo hi
      a * xR * xR + c ≥ b * xR ∧ b ≤ 2 * a * xR := by
  intro steps
  induction steps with
  | zero =>
    intro lo hi hle hhi hlo
    exact ⟨hhi, le_trans hlo (Nat.mul_le_mul_left (2 * a) hle)⟩
  | succ steps ih =>
    intro lo hi hle hhi hlo
    unfold bsearchHi
    set mid := (lo + hi) / 2
    by_cases hcond : a * mid * mid + c ≥ b * mid
    · simp only [hcond, ↓reduceIte]
      exact ih lo mid (by clear * - hle; omega) hcond hlo
    · simp only [hcond, ↓reduceIte]
      have hmid_lt : mid < hi := by
        by_contra h
        have heq : mid = hi := by clear * - hle h; omega
        rw [heq] at hcond; exact hcond hhi
      have hlo_le : lo ≤ mid + 1 := by clear * - hle; omega
      exact ih (mid + 1) hi (by clear * - hmid_lt; omega) hhi
        (le_trans hlo (Nat.mul_le_mul_left (2 * a) hlo_le))

private lemma quad_exclude_left {a b c xL x : ℕ}
    (hxL : a * xL * xL + c ≥ b * xL) (hleft : 2 * a * xL ≤ b) (hx : x ≤ xL) :
    a * x * x + c ≥ b * x := by
  have ha0 : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
  zify at hxL hleft hx ⊢
  have hprod : 0 ≤ ((xL : ℤ) - (x : ℤ)) * ((b : ℤ) - (a : ℤ) * ((x : ℤ) + (xL : ℤ))) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

private lemma quad_exclude_right {a b c xR x : ℕ}
    (hxR : a * xR * xR + c ≥ b * xR) (hright : b ≤ 2 * a * xR) (hx : xR ≤ x) :
    a * x * x + c ≥ b * x := by
  have ha0 : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
  zify at hxR hright hx ⊢
  have hprod : 0 ≤ ((x : ℤ) - (xR : ℤ)) * ((a : ℤ) * ((x : ℤ) + (xR : ℤ)) - (b : ℤ)) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

private lemma quad_exclude_disc {a b c x : ℕ} (ha : 0 < a) (hdisc : b * b ≤ 4 * a * c) :
    a * x * x + c ≥ b * x := by
  have h4 : 4 * a * (b * x) ≤ 4 * a * (a * x * x + c) := by
    zify at hdisc ⊢
    nlinarith [sq_nonneg (2 * (a : ℤ) * (x : ℤ) - (b : ℤ))]
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

private lemma checkRes4_sound {dN dD : ℕ} :
    ∀ k N D, checkRes4 dN dD k N D = true →
      ∀ j, j < 4 * k → (N + j * dN) % (D + j * dD) ≠ 0 := by
  intro k
  induction k with
  | zero => intro N D _ j hj; omega
  | succ k ih =>
    intro N D hck j hj
    unfold checkRes4 at hck
    have h4 : ¬ (N % D == 0 || (N + dN) % (D + dD) == 0 ||
        (N + dN + dN) % (D + dD + dD) == 0 || (N + dN + dN + dN) % (D + dD + dD + dD) == 0) = true := by
      intro ht; simp [ht] at hck
    have hok : N % D ≠ 0 ∧ (N + dN) % (D + dD) ≠ 0 ∧
        (N + dN + dN) % (D + dD + dD) ≠ 0 ∧ (N + dN + dN + dN) % (D + dD + dD + dD) ≠ 0 := by
      cases h0 : (N % D == 0) <;> cases h1 : ((N + dN) % (D + dD) == 0) <;>
        cases h2 : ((N + dN + dN) % (D + dD + dD) == 0) <;>
        cases h3 : ((N + dN + dN + dN) % (D + dD + dD + dD) == 0) <;> simp_all
    have hrec : checkRes4 dN dD k (N + dN + dN + dN + dN) (D + dD + dD + dD + dD) = true := by
      have hf : (N % D == 0 || (N + dN) % (D + dD) == 0 ||
          (N + dN + dN) % (D + dD + dD) == 0 || (N + dN + dN + dN) % (D + dD + dD + dD) == 0) = false := by
        cases h : (N % D == 0 || (N + dN) % (D + dD) == 0 ||
            (N + dN + dN) % (D + dD + dD) == 0 || (N + dN + dN + dN) % (D + dD + dD + dD) == 0)
        · rfl
        · exact absurd h h4
      simpa [hf] using hck
    rcases j with _ | _ | _ | _ | j'
    · simpa using hok.1
    · simpa using hok.2.1
    · have hN : N + 2 * dN = N + dN + dN := by ring
      have hD : D + 2 * dD = D + dD + dD := by ring
      rw [hN, hD]; exact hok.2.2.1
    · have hN : N + 3 * dN = N + dN + dN + dN := by ring
      have hD : D + 3 * dD = D + dD + dD + dD := by ring
      rw [hN, hD]; exact hok.2.2.2
    · have hres := ih _ _ hrec j' (by omega)
      have hN : N + dN + dN + dN + dN + j' * dN = N + (j' + 4) * dN := by ring
      have hD : D + dD + dD + dD + dD + j' * dD = D + (j' + 4) * dD := by ring
      rw [hN, hD] at hres; exact hres

private lemma checkResRun_sound {sA2 D2 p3_lo p3_hi r3 p3 : ℕ}
    (hck : checkResRun sA2 D2 p3_lo p3_hi r3 = true)
    (hr3 : r3 < 30) (hmod : p3 % 30 = r3)
    (hlo : p3_lo ≤ p3) (hhi : p3 ≤ p3_hi)
    (hsA2_ge : 2 ≤ sA2 * (p3_lo + 1)) (hD_ge : sA2 < D2 * p3_lo) :
    (sA2 * (p3 + 1) - 2) % (D2 * p3 - sA2) ≠ 0 := by
  unfold checkResRun at hck
  set rem := (r3 + 30 - p3_lo % 30) % 30
  set start := p3_lo + rem
  have hstart_mod : start % 30 = r3 := by dsimp only [start, rem]; clear * - hr3; omega
  have hstart_le : start ≤ p3 := by
    have hrem_lt : rem < 30 := Nat.mod_lt _ (by decide)
    clear * - hlo hmod hstart_mod hrem_lt; omega
  have hnot_lt : ¬ p3_hi < start := by clear * - hstart_le hhi; omega
  change (if p3_hi < start then true else
    checkRes4 (30 * sA2) (30 * D2) (((p3_hi - start) / 30 + 1 + 3) / 4)
      (sA2 * (start + 1) - 2) (D2 * start - sA2)) = true at hck
  rw [if_neg hnot_lt] at hck
  set j := (p3 - start) / 30
  have hp3_eq : p3 = start + 30 * j := by dsimp only [j]; clear * - hstart_le hmod hstart_mod; omega
  have hj_lt : j < 4 * (((p3_hi - start) / 30 + 1 + 3) / 4) := by dsimp only [j]; clear * - hstart_le hhi; omega
  have hres := checkRes4_sound _ _ _ hck j hj_lt
  have hN_eq : sA2 * (start + 1) - 2 + j * (30 * sA2) = sA2 * (p3 + 1) - 2 := by
    have hs_ge : 2 ≤ sA2 * (start + 1) := by
      have : p3_lo + 1 ≤ start + 1 := by dsimp only [start]; omega
      exact le_trans hsA2_ge (Nat.mul_le_mul_left sA2 this)
    have hlin : sA2 * (p3 + 1) = sA2 * (start + 1) + j * (30 * sA2) := by rw [hp3_eq]; ring
    clear * - hs_ge hlin; omega
  have hD_eq : D2 * start - sA2 + j * (30 * D2) = D2 * p3 - sA2 := by
    have hd_ge : sA2 ≤ D2 * start := by
      have : p3_lo ≤ start := by dsimp only [start]; omega
      exact le_trans (Nat.le_of_lt hD_ge) (Nat.mul_le_mul_left D2 this)
    have hlin : D2 * p3 = D2 * start + j * (30 * D2) := by rw [hp3_eq]; ring
    clear * - hd_ge hlin; omega
  rwa [hN_eq, hD_eq] at hres

private lemma checkP2One_sound {A1 sA1 p1 p2 p3 p4 : ℕ}
    (hck : checkP2One A1 sA1 p1 p2 = true)
    (hA1_ge : 8363053575 ≤ A1) (hp1_lo : 211 ≤ p1)
    (hp12 : p1 + 6 ≤ p2) (hp2_p : p2.Prime) (hp2_23 : (p2 + 1) % 23 ≠ 0) (hp2_37 : (p2 + 1) % 37 ≠ 0)
    (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hsA2_5 : (sA1 * (p2 + 1)) % 5 ≠ 0)
    (hsA3_5 : ((sA1 * (p2 + 1)) * (p3 + 1)) % 5 ≠ 2)
    (hA2_def : sA1 * (p2 + 1) < 2 * (A1 * p2))
    (hA3_def : (sA1 * (p2 + 1)) * (p3 + 1) < 2 * (A1 * p2 * p3))
    (hn_lt : A1 * p2 * p3 * p4 < LIMIT)
    (hEq : ((sA1 * (p2 + 1)) * (p3 + 1)) * (p4 + 1) = 2 * (A1 * p2 * p3 * p4) + 2) : False := by
  set A2 := A1 * p2
  set sA2 := sA1 * (p2 + 1)
  have hA2_pos : 0 < A2 := by dsimp only [A2]; exact Nat.mul_pos (by omega) (by omega)
  have hsA2_pos : 0 < sA2 := by
    by_contra h0; have : sA2 = 0 := by omega
    rw [this] at hEq; simp at hEq
  have hab_p2 : 2 * A1 * p2 * (p2 + 6) * (p2 + 12) < sA1 * (p2 + 1) * (p2 + 7) * (p2 + 13) := by
    have hab : 2 * (A1 * p2 * p3 * p4) < sA2 * (p3 + 1) * (p4 + 1) := by
      dsimp only [sA2]; rw [hEq]; exact Nat.lt_add_of_pos_right (by decide)
    have h3 : (p3 + 1) * (p2 + 6) ≤ (p2 + 7) * p3 := by clear * - hp23; nlinarith
    have h4 : (p4 + 1) * (p2 + 12) ≤ (p2 + 13) * p4 := by clear * - hp23 hp34; nlinarith
    have hm : (2 * A1 * p2 * (p2 + 6) * (p2 + 12)) * (p3 * p4) <
        (sA1 * (p2 + 1) * (p2 + 7) * (p2 + 13)) * (p3 * p4) := by
      calc (2 * A1 * p2 * (p2 + 6) * (p2 + 12)) * (p3 * p4)
          = ((p2 + 6) * (p2 + 12)) * (2 * (A1 * p2 * p3 * p4)) := by ring
        _ < ((p2 + 6) * (p2 + 12)) * (sA2 * (p3 + 1) * (p4 + 1)) :=
            Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (by omega) (by omega))
        _ = sA2 * (((p3 + 1) * (p2 + 6)) * ((p4 + 1) * (p2 + 12))) := by ring
        _ ≤ sA2 * (((p2 + 7) * p3) * ((p2 + 13) * p4)) :=
            Nat.mul_le_mul_left sA2 (Nat.mul_le_mul h3 h4)
        _ = (sA1 * (p2 + 1) * (p2 + 7) * (p2 + 13)) * (p3 * p4) := by dsimp only [sA2]; ring
    exact Nat.lt_of_mul_lt_mul_right hm
  have hbad_f : badP12 p2 = false := by
    unfold badP12
    simp [hasSmallDiv67_false_of_prime hp2_p (by clear * - hp1_lo hp12; omega), hp2_23, hp2_37]
  unfold checkP2One at hck
  have hskip1 : (decide (p2 ≤ p1) ||
      decide (sA1 * (p2 + 1) * (p2 + 7) * (p2 + 13) ≤ 2 * A1 * p2 * (p2 + 6) * (p2 + 12)) ||
      badP12 p2) = false := by
    simp [show ¬ p2 ≤ p1 by clear * - hp12; omega,
          show ¬ sA1 * (p2 + 1) * (p2 + 7) * (p2 + 13) ≤ 2 * A1 * p2 * (p2 + 6) * (p2 + 12) by clear * - hab_p2; omega,
          hbad_f]
  simp only [hskip1, Bool.false_eq_true, ↓reduceIte] at hck
  have hnot_ab2 : ¬ sA2 ≥ 2 * A2 := by clear * - hA2_def; omega
  change (if sA2 ≥ 2 * A2 then true else _) = true at hck
  rw [if_neg hnot_ab2] at hck
  set D2 := 2 * A2 - sA2
  have hD2_pos : 0 < D2 := by clear * - hA2_def; omega
  have hD2_eq : D2 + sA2 = 2 * A2 := by clear * - hA2_def; omega
  have hD3_pos : sA2 < D2 * p3 := by clear * - hA3_def hD2_eq; nlinarith
  have hp3_ge_div : sA2 / D2 + 1 ≤ p3 := by
    have hdm : sA2 = D2 * (sA2 / D2) + sA2 % D2 := (Nat.div_add_mod sA2 D2).symm
    have h1 : D2 * (sA2 / D2) < D2 * p3 := by clear * - hdm hD3_pos; omega
    have h2 : sA2 / D2 < p3 := Nat.lt_of_mul_lt_mul_left h1
    clear * - h2; omega
  have hD3p4_eq : (D2 * p3 - sA2) * p4 = sA2 * (p3 + 1) - 2 := by
    have h1 : (D2 * p3 - sA2) + sA2 * (p3 + 1) = 2 * (A2 * p3) := by
      have hadd : D2 * p3 + sA2 * p3 = 2 * (A2 * p3) := by rw [← add_mul, hD2_eq]; ring
      have hexp : sA2 * (p3 + 1) = sA2 * p3 + sA2 := by ring
      rw [hexp]; clear * - hadd hD3_pos; omega
    have h2 : (D2 * p3 - sA2) * p4 + sA2 * (p3 + 1) * p4 = 2 * (A2 * p3 * p4) := by
      have := congrArg (· * p4) h1
      calc (D2 * p3 - sA2) * p4 + sA2 * (p3 + 1) * p4
          = ((D2 * p3 - sA2) + sA2 * (p3 + 1)) * p4 := by ring
        _ = (2 * (A2 * p3)) * p4 := this
        _ = 2 * (A2 * p3 * p4) := by ring
    have h3 : (sA2 * (p3 + 1)) * (p4 + 1) = sA2 * (p3 + 1) * p4 + sA2 * (p3 + 1) := by ring
    have h4 : 2 * (A1 * p2 * p3 * p4) = 2 * (A2 * p3 * p4) := rfl
    rw [h3, h4] at hEq
    clear * - h2 hEq; omega
  set a := A2 * sA2
  set c := LIMIT * sA2
  set rhs_b := A2 * (sA2 - 2)
  have hsA2_ge2 : 2 ≤ sA2 := by
    by_contra hlt
    have hs1 : sA2 = 1 := by clear * - hsA2_pos hlt; omega
    rw [hs1] at hD3_pos hD3p4_eq
    have h2A : D2 = 2 * A2 - 1 := by clear * - hD2_eq hs1; omega
    have h2A_ge : 2 ≤ D2 := by
      have hA2_big : 2 ≤ A2 := by dsimp only [A2]; clear * - hA1_ge hp1_lo hp12; nlinarith
      clear * - h2A hA2_big; omega
    have hp4_ge : 2 ≤ p4 := by clear * - hp1_lo hp12 hp23 hp34; omega
    have hsub : 1 ≤ D2 * p3 := by clear * - h2A_ge hp1_lo hp12 hp23; nlinarith
    have hmul_ge : 2 * (D2 * p3 - 1) ≤ (D2 * p3 - 1) * p4 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hp4_ge
    have h2D : 2 * p3 ≤ D2 * p3 := Nat.mul_le_mul_right p3 h2A_ge
    clear * - hD3p4_eq hsub hmul_ge h2D hp1_lo hp12 hp23; omega
  have hquad_raw : A2 * p3 * (sA2 * (p3 + 1) - 2) < LIMIT * (D2 * p3 - sA2) := by
    calc A2 * p3 * (sA2 * (p3 + 1) - 2)
        = A2 * p3 * ((D2 * p3 - sA2) * p4) := by rw [← hD3p4_eq]
      _ = (A1 * p2 * p3 * p4) * (D2 * p3 - sA2) := by dsimp only [A2]; ring
      _ < LIMIT * (D2 * p3 - sA2) := Nat.mul_lt_mul_of_pos_right hn_lt (by clear * - hD3_pos; omega)
  have hquad_expand : a * p3 * p3 + rhs_b * p3 + c < LIMIT * D2 * p3 := by
    have hL : A2 * p3 * (sA2 * (p3 + 1) - 2) = a * p3 * p3 + rhs_b * p3 := by
      dsimp only [a, rhs_b]
      have hexp : sA2 * (p3 + 1) = sA2 * p3 + sA2 := by ring
      have : sA2 * (p3 + 1) - 2 = sA2 * p3 + (sA2 - 2) := by rw [hexp]; clear * - hsA2_ge2; omega
      rw [this]; ring
    have hR : LIMIT * (D2 * p3 - sA2) + c = LIMIT * D2 * p3 := by
      dsimp only [c]
      rw [Nat.mul_sub, Nat.sub_add_cancel (Nat.mul_le_mul_left LIMIT (Nat.le_of_lt hD3_pos))]
      ring
    clear * - hquad_raw hL hR; omega
  have hb_pos : rhs_b < LIMIT * D2 := by
    by_contra hle
    have h1 : LIMIT * D2 * p3 ≤ rhs_b * p3 := Nat.mul_le_mul_right p3 (by clear * - hle; omega)
    clear * - h1 hquad_expand; omega
  change (if LIMIT * D2 ≤ rhs_b then true else _) = true at hck
  rw [if_neg (by clear * - hb_pos; omega)] at hck
  set b := LIMIT * D2 - rhs_b
  have hquad : a * p3 * p3 + c < b * p3 := by
    have hb_eq : b * p3 + rhs_b * p3 = LIMIT * D2 * p3 := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hb_pos)]
    clear * - hquad_expand hb_eq; omega
  have ha_pos : 0 < a := Nat.mul_pos hA2_pos hsA2_pos
  have hnot_disc : ¬ b * b ≤ 4 * a * c := fun hdisc =>
    absurd hquad (Nat.not_lt_of_ge (quad_exclude_disc ha_pos hdisc))
  change (if b * b ≤ 4 * a * c then true else _) = true at hck
  rw [if_neg hnot_disc] at hck
  have hp3_le_ab : p3 ≤ (2 * sA2) / D2 := by
    have hab3 : 2 * A2 * p3 * (p3 + 6) < sA2 * (p3 + 1) * (p3 + 7) := by
      have hab : 2 * (A2 * p3 * p4) < sA2 * (p3 + 1) * (p4 + 1) := by
        dsimp only [A2, sA2]; rw [hEq]; exact Nat.lt_add_of_pos_right (by decide)
      have h4 : (p4 + 1) * (p3 + 6) ≤ (p3 + 7) * p4 := by clear * - hp34; nlinarith
      have hm : (2 * A2 * p3 * (p3 + 6)) * p4 < (sA2 * (p3 + 1) * (p3 + 7)) * p4 := by
        calc (2 * A2 * p3 * (p3 + 6)) * p4
            = (p3 + 6) * (2 * (A2 * p3 * p4)) := by ring
          _ < (p3 + 6) * (sA2 * (p3 + 1) * (p4 + 1)) := Nat.mul_lt_mul_of_pos_left hab (by omega)
          _ = sA2 * (p3 + 1) * ((p4 + 1) * (p3 + 6)) := by ring
          _ ≤ sA2 * (p3 + 1) * ((p3 + 7) * p4) := Nat.mul_le_mul_left _ h4
          _ = (sA2 * (p3 + 1) * (p3 + 7)) * p4 := by ring
      exact Nat.lt_of_mul_lt_mul_right hm
    by_contra hgt
    have hge : (2 * sA2) / D2 + 1 ≤ p3 := by clear * - hgt; omega
    have hD2p3 : 2 * sA2 < D2 * p3 := by
      have hdm : 2 * sA2 = D2 * ((2 * sA2) / D2) + (2 * sA2) % D2 := (Nat.div_add_mod (2 * sA2) D2).symm
      have hrem : (2 * sA2) % D2 < D2 := Nat.mod_lt _ hD2_pos
      have hmul : D2 * ((2 * sA2) / D2 + 1) ≤ D2 * p3 := Nat.mul_le_mul_left D2 hge
      clear * - hdm hrem hmul; nlinarith
    have h2A : 2 * A2 = sA2 + D2 := by clear * - hD2_eq; omega
    rw [h2A] at hab3
    clear * - hab3 hD2p3; nlinarith
  have hp3_le_sz : p3 ≤ 23600 := by
    by_contra hgt
    have hge : 23601 ≤ p3 := by clear * - hgt; omega
    have hA2_ge : 1814782625775 ≤ A1 * p2 := by
      calc 1814782625775 = 8363053575 * 217 := by decide
        _ ≤ A1 * p2 := Nat.mul_le_mul hA1_ge (by clear * - hp1_lo hp12; omega)
    have hbig : LIMIT ≤ A1 * p2 * p3 * p4 := by
      calc LIMIT ≤ 1814782625775 * 23601 * 23601 := by norm_num [LIMIT]
        _ ≤ A1 * p2 * p3 * p4 := Nat.mul_le_mul (Nat.mul_le_mul hA2_ge hge) (by clear * - hge hp34; omega)
    exact Nat.not_lt_of_ge hbig hn_lt
  set hi_cap := min ((2 * sA2) / D2) 23600
  have hp3_le_cap : p3 ≤ hi_cap := le_min hp3_le_ab hp3_le_sz
  set v := b / (2 * a)
  have hv_le : 2 * a * v ≤ b := Nat.mul_div_le b (2 * a)
  have hv_gt : b < 2 * a * (v + 1) := by
    have hdm : b = 2 * a * v + b % (2 * a) := (Nat.div_add_mod b (2 * a)).symm
    have hrem : b % (2 * a) < 2 * a := Nat.mod_lt b (by clear * - ha_pos; omega)
    clear * - hdm hrem; nlinarith
  set xL := if v < hi_cap then bsearchLo a b c 16 0 v else bsearchLo a b c 16 0 hi_cap
  have hxL_lt : xL < p3 := by
    have hxL_props : a * xL * xL + c ≥ b * xL ∧ 2 * a * xL ≤ b := by
      dsimp only [xL]
      split
      · exact bsearchLo_sound a b c 16 0 v (Nat.zero_le _) (by simp) hv_le
      · rename_i hge
        have hcap_le_v : hi_cap ≤ v := by clear * - hge; omega
        exact bsearchLo_sound a b c 16 0 hi_cap (Nat.zero_le _) (by simp)
          (le_trans (Nat.mul_le_mul_left (2 * a) hcap_le_v) hv_le)
    by_contra hle
    exact absurd hquad (Nat.not_lt_of_ge (quad_exclude_left hxL_props.1 hxL_props.2 (by clear * - hle; omega)))
  set xR := if v < hi_cap && decide (a * hi_cap * hi_cap + c ≥ b * hi_cap)
            then bsearchHi a b c 16 (v + 1) hi_cap
            else hi_cap + 1
  have hp3_lt_xR : p3 < xR := by
    dsimp only [xR]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hxR_props := bsearchHi_sound a b c 16 (v + 1) hi_cap
        (by clear * - hcond; omega) hcond.2 (Nat.le_of_lt hv_gt)
      by_contra hge
      exact absurd hquad (Nat.not_lt_of_ge (quad_exclude_right hxR_props.1 hxR_props.2 (by clear * - hge; omega)))
    · clear * - hp3_le_cap; omega
  set p3_lo := max (max (p2 + 6) (sA2 / D2 + 1)) (xL + 1)
  set p3_hi := min hi_cap (xR - 1)
  have hp3_ge_lo : p3_lo ≤ p3 := max_le (max_le hp23 hp3_ge_div) (by clear * - hxL_lt; omega)
  have hp3_le_hi : p3 ≤ p3_hi := le_min hp3_le_cap (by clear * - hp3_lt_xR; omega)
  have hnot_empty : ¬ p3_hi < p3_lo := by clear * - hp3_ge_lo hp3_le_hi; omega
  change (if p3_hi < p3_lo then true else
    if sA2 % 5 == 1 then
      checkResRun sA2 D2 p3_lo p3_hi 7 && checkResRun sA2 D2 p3_lo p3_hi 13
    else if sA2 % 5 == 3 then
      checkResRun sA2 D2 p3_lo p3_hi 1 && checkResRun sA2 D2 p3_lo p3_hi 7
    else if sA2 % 5 == 4 then
      checkResRun sA2 D2 p3_lo p3_hi 1 && checkResRun sA2 D2 p3_lo p3_hi 13
    else
      checkResRun sA2 D2 p3_lo p3_hi 1 && checkResRun sA2 D2 p3_lo p3_hi 7 &&
      checkResRun sA2 D2 p3_lo p3_hi 13) = true at hck
  rw [if_neg hnot_empty] at hck
  have hsA2_lo_ge : 2 ≤ sA2 * (p3_lo + 1) := by clear * - hsA2_ge2; nlinarith
  have hD_lo_gt : sA2 < D2 * p3_lo := by
    have h1 : sA2 / D2 + 1 ≤ p3_lo := le_trans (le_max_right _ _) (le_max_left _ _)
    have hdm : sA2 = D2 * (sA2 / D2) + sA2 % D2 := (Nat.div_add_mod sA2 D2).symm
    have hrem : sA2 % D2 < D2 := Nat.mod_lt _ hD2_pos
    have hmul : D2 * (sA2 / D2 + 1) ≤ D2 * p3_lo := Nat.mul_le_mul_left D2 h1
    clear * - hdm hrem hmul; nlinarith
  have hdvd_zero : (sA2 * (p3 + 1) - 2) % (D2 * p3 - sA2) = 0 := by
    rw [← hD3p4_eq]; exact Nat.mul_mod_right _ _
  have hm5_ne0 : sA2 % 5 ≠ 0 := hsA2_5
  have hrun_false : ∀ r3, r3 < 30 → p3 % 30 = r3 → checkResRun sA2 D2 p3_lo p3_hi r3 = true → False :=
    fun r3 hr3 hmod hrun =>
      checkResRun_sound hrun hr3 hmod hp3_ge_lo hp3_le_hi hsA2_lo_ge hD_lo_gt hdvd_zero
  have hm5_cases : sA2 % 5 = 1 ∨ sA2 % 5 = 2 ∨ sA2 % 5 = 3 ∨ sA2 % 5 = 4 := by clear * - hm5_ne0; omega
  rcases hm5_cases with hm1 | hm2 | hm3 | hm4
  · simp only [hm1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
    rcases hp3_mod30 with h1 | h7 | h13
    · exfalso; apply hsA3_5; rw [Nat.mul_mod, hm1, show (p3 + 1) % 5 = 2 by clear * - h1; omega]
    · exact hrun_false 7 (by decide) h7 hck.1
    · exact hrun_false 13 (by decide) h13 hck.2
  · simp only [hm2, beq_iff_eq, show ¬ (2 : ℕ) = 1 by decide, show ¬ (2 : ℕ) = 3 by decide,
      show ¬ (2 : ℕ) = 4 by decide, ↓reduceIte, Bool.and_eq_true] at hck
    rcases hp3_mod30 with h1 | h7 | h13
    · exact hrun_false 1 (by decide) h1 hck.1.1
    · exact hrun_false 7 (by decide) h7 hck.1.2
    · exact hrun_false 13 (by decide) h13 hck.2
  · simp only [hm3, beq_iff_eq, show ¬ (3 : ℕ) = 1 by decide, ↓reduceIte, Bool.and_eq_true] at hck
    rcases hp3_mod30 with h1 | h7 | h13
    · exact hrun_false 1 (by decide) h1 hck.1
    · exact hrun_false 7 (by decide) h7 hck.2
    · exfalso; apply hsA3_5; rw [Nat.mul_mod, hm3, show (p3 + 1) % 5 = 4 by clear * - h13; omega]
  · simp only [hm4, beq_iff_eq, show ¬ (4 : ℕ) = 1 by decide, show ¬ (4 : ℕ) = 3 by decide,
      ↓reduceIte, Bool.and_eq_true] at hck
    rcases hp3_mod30 with h1 | h7 | h13
    · exact hrun_false 1 (by decide) h1 hck.1
    · exfalso; apply hsA3_5; rw [Nat.mul_mod, hm4, show (p3 + 1) % 5 = 3 by clear * - h7; omega]
    · exact hrun_false 13 (by decide) h13 hck.2

private lemma checkP2Blocks_sound {A1 sA1 p1 p2 p3 p4 : ℕ} :
    ∀ fuel blk2,
      checkP2Blocks A1 sA1 p1 fuel blk2 = true →
      blk2 ≤ p2 / 30 →
      8363053575 ≤ A1 → 211 ≤ p1 →
      p1 + 6 ≤ p2 → p2.Prime → (p2 % 30 = 1 ∨ p2 % 30 = 7 ∨ p2 % 30 = 13) →
      (p2 + 1) % 23 ≠ 0 → (p2 + 1) % 37 ≠ 0 →
      p2 + 6 ≤ p3 → p3 + 6 ≤ p4 →
      (p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13) →
      (sA1 * (p2 + 1)) % 5 ≠ 0 → ((sA1 * (p2 + 1)) * (p3 + 1)) % 5 ≠ 2 →
      sA1 * (p2 + 1) < 2 * (A1 * p2) →
      (sA1 * (p2 + 1)) * (p3 + 1) < 2 * (A1 * p2 * p3) →
      A1 * p2 * p3 * p4 < LIMIT →
      ((sA1 * (p2 + 1)) * (p3 + 1)) * (p4 + 1) = 2 * (A1 * p2 * p3 * p4) + 2 →
      False := by
  intro fuel
  induction fuel with
  | zero => intro blk2 hck; simp [checkP2Blocks] at hck
  | succ fuel ih =>
    intro blk2 hck hblk_le hA1_ge hp1_lo hp12 hp2_p hp2_mod30 hp2_23 hp2_37 hp23 hp34
      hp3_mod30 hsA2_5 hsA3_5 hA2_def hA3_def hn_lt hEq
    unfold checkP2Blocks at hck
    set q := 30 * blk2 + 1
    have hq_le_p2 : q ≤ p2 := by clear * - hblk_le hp2_mod30; omega
    have hab_q : 2 * A1 * q * (q + 6) * (q + 12) < sA1 * (q + 1) * (q + 7) * (q + 13) := by
      have hab : 2 * (A1 * p2 * p3 * p4) < sA1 * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
        rw [hEq]; exact Nat.lt_add_of_pos_right (by decide)
      have h2 : (p2 + 1) * q ≤ (q + 1) * p2 := by clear * - hq_le_p2; nlinarith
      have h3 : (p3 + 1) * (q + 6) ≤ (q + 7) * p3 := by clear * - hq_le_p2 hp23; nlinarith
      have h4 : (p4 + 1) * (q + 12) ≤ (q + 13) * p4 := by clear * - hq_le_p2 hp23 hp34; nlinarith
      have hm : (2 * A1 * q * (q + 6) * (q + 12)) * (p2 * p3 * p4) <
          (sA1 * (q + 1) * (q + 7) * (q + 13)) * (p2 * p3 * p4) := by
        calc (2 * A1 * q * (q + 6) * (q + 12)) * (p2 * p3 * p4)
            = (q * (q + 6) * (q + 12)) * (2 * (A1 * p2 * p3 * p4)) := by ring
          _ < (q * (q + 6) * (q + 12)) * (sA1 * (p2 + 1) * (p3 + 1) * (p4 + 1)) :=
              Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
          _ = sA1 * (((p2 + 1) * q) * ((p3 + 1) * (q + 6)) * ((p4 + 1) * (q + 12))) := by ring
          _ ≤ sA1 * (((q + 1) * p2) * ((q + 7) * p3) * ((q + 13) * p4)) :=
              Nat.mul_le_mul_left sA1 (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4)
          _ = (sA1 * (q + 1) * (q + 7) * (q + 13)) * (p2 * p3 * p4) := by ring
      exact Nat.lt_of_mul_lt_mul_right hm
    have hexit_f : (decide (p1 < q) &&
        decide (sA1 * (q + 1) * (q + 7) * (q + 13) ≤ 2 * A1 * q * (q + 6) * (q + 12))) = false := by
      simp [show ¬ sA1 * (q + 1) * (q + 7) * (q + 13) ≤ 2 * A1 * q * (q + 6) * (q + 12) by clear * - hab_q; omega]
    dsimp only [q] at hexit_f
    simp only [hexit_f, Bool.false_eq_true, ↓reduceIte] at hck
    simp only [Bool.and_eq_true] at hck
    by_cases heq : blk2 = p2 / 30
    · rcases hp2_mod30 with h1 | h7 | h13
      · have hp2_eq : 30 * blk2 + 1 = p2 := by clear * - heq h1; omega
        rw [hp2_eq] at hck
        exact checkP2One_sound hck.1.1.1 hA1_ge hp1_lo hp12 hp2_p hp2_23 hp2_37 hp23 hp34
          hp3_mod30 hsA2_5 hsA3_5 hA2_def hA3_def hn_lt hEq
      · have hp2_eq : 30 * blk2 + 7 = p2 := by clear * - heq h7; omega
        rw [hp2_eq] at hck
        exact checkP2One_sound hck.1.1.2 hA1_ge hp1_lo hp12 hp2_p hp2_23 hp2_37 hp23 hp34
          hp3_mod30 hsA2_5 hsA3_5 hA2_def hA3_def hn_lt hEq
      · have hp2_eq : 30 * blk2 + 13 = p2 := by clear * - heq h13; omega
        rw [hp2_eq] at hck
        exact checkP2One_sound hck.1.2 hA1_ge hp1_lo hp12 hp2_p hp2_23 hp2_37 hp23 hp34
          hp3_mod30 hsA2_5 hsA3_5 hA2_def hA3_def hn_lt hEq
    · exact ih (blk2 + 1) hck.2 (by clear * - hblk_le heq; omega) hA1_ge hp1_lo hp12 hp2_p hp2_mod30
        hp2_23 hp2_37 hp23 hp34 hp3_mod30 hsA2_5 hsA3_5 hA2_def hA3_def hn_lt hEq

private lemma checkP1Blks_sound {B sB p1 p2 p3 p4 : ℕ} :
    ∀ len start,
      checkP1Blks B sB len start = true →
      39635325 ≤ B →
      start ≤ p1 / 30 → p1 / 30 < start + len →
      211 ≤ p1 → p1.Prime → (p1 % 30 = 1 ∨ p1 % 30 = 7 ∨ p1 % 30 = 13) →
      (p1 + 1) % 23 ≠ 0 → (p1 + 1) % 37 ≠ 0 →
      p1 + 6 ≤ p2 → p2.Prime → (p2 % 30 = 1 ∨ p2 % 30 = 7 ∨ p2 % 30 = 13) →
      (p2 + 1) % 23 ≠ 0 → (p2 + 1) % 37 ≠ 0 →
      p2 + 6 ≤ p3 → p3 + 6 ≤ p4 →
      (p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13) →
      (sB * (p1 + 1) * (p2 + 1)) % 5 ≠ 0 →
      ((sB * (p1 + 1) * (p2 + 1)) * (p3 + 1)) % 5 ≠ 2 →
      sB * (p1 + 1) < 2 * (B * p1) →
      sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2) →
      (sB * (p1 + 1) * (p2 + 1)) * (p3 + 1) < 2 * (B * p1 * p2 * p3) →
      B * p1 * p2 * p3 * p4 < LIMIT →
      ((sB * (p1 + 1) * (p2 + 1)) * (p3 + 1)) * (p4 + 1) =
        2 * (B * p1 * p2 * p3 * p4) + 2 →
      False := by
  intro len
  induction len with
  | zero => intro start _ _ h1 h2; omega
  | succ len ih =>
    intro start hck hB_ge hlo hhi hp1_lo hp1_p hp1_mod30 hp1_23 hp1_37 hp12 hp2_p hp2_mod30
      hp2_23 hp2_37 hp23 hp34 hp3_mod30 hsA2_5 hsA3_5 hA1_def hA2_def hA3_def hn_lt hEq
    unfold checkP1Blks at hck
    simp only [Bool.and_eq_true] at hck
    by_cases heq : start = p1 / 30
    · have hp1_one_ok : checkP1One B sB start p1 = true := by
        rcases hp1_mod30 with h1 | h7 | h13
        · have hp1_eq : 30 * start + 1 = p1 := by clear * - heq h1; omega
          rw [hp1_eq] at hck; exact hck.1.1.1
        · have hp1_eq : 30 * start + 7 = p1 := by clear * - heq h7; omega
          rw [hp1_eq] at hck; exact hck.1.1.2
        · have hp1_eq : 30 * start + 13 = p1 := by clear * - heq h13; omega
          rw [hp1_eq] at hck; exact hck.1.2
      unfold checkP1One at hp1_one_ok
      have hbad1 : badP12 p1 = false := by
        unfold badP12
        simp [hasSmallDiv67_false_of_prime hp1_p (by clear * - hp1_lo; omega), hp1_23, hp1_37]
      simp only [hbad1, Bool.false_eq_true, ↓reduceIte,
        show ¬ sB * (p1 + 1) ≥ 2 * (B * p1) by clear * - hA1_def; omega] at hp1_one_ok
      have hA1_ge : 8363053575 ≤ B * p1 := by
        calc 8363053575 = 39635325 * 211 := by decide
          _ ≤ B * p1 := Nat.mul_le_mul hB_ge hp1_lo
      have hblk_le : start ≤ p2 / 30 := by clear * - heq hp12; omega
      exact checkP2Blocks_sound 130 start hp1_one_ok hblk_le hA1_ge hp1_lo hp12 hp2_p hp2_mod30
        hp2_23 hp2_37 hp23 hp34 hp3_mod30 hsA2_5 hsA3_5 hA2_def hA3_def hn_lt hEq
    · exact ih (start + 1) hck.2 hB_ge (by clear * - hlo heq; omega) (by clear * - hhi; omega)
        hp1_lo hp1_p hp1_mod30 hp1_23 hp1_37 hp12 hp2_p hp2_mod30 hp2_23 hp2_37 hp23 hp34
        hp3_mod30 hsA2_5 hsA3_5 hA1_def hA2_def hA3_def hn_lt hEq

private lemma mod30_of_ndvd {p S : ℕ} (hpp : p.Prime) (hpo : Odd p) (hplo : 197 ≤ p)
    (hdvd : (p + 1) ∣ S) (hnd3 : ¬ (3 ∣ S)) (hnd5 : ¬ (5 ∣ S)) :
    p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 13 := by
  have hp_mod2 : p % 2 = 1 := by rcases hpo with ⟨k, hk⟩; clear * - hk; omega
  have hnd3p : (p + 1) % 3 ≠ 0 := fun hm => hnd3 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hdvd)
  have hnd5p : (p + 1) % 5 ≠ 0 := fun hm => hnd5 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hdvd)
  have hp_ne3 : p % 3 ≠ 0 := fun hm => by
    rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hm) with h1 | heq
    · exact (by decide : ¬ (3 : ℕ) = 1) h1
    · clear * - heq hplo; omega
  have hp_ne5 : p % 5 ≠ 0 := fun hm => by
    rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hm) with h1 | heq
    · exact (by decide : ¬ (5 : ℕ) = 1) h1
    · clear * - heq hplo; omega
  have hr : p % 30 < 30 := Nat.mod_lt p (by decide)
  have h2 : (p % 30) % 2 = 1 := by clear * - hp_mod2; omega
  have h3 : (p % 30) % 3 ≠ 0 := by clear * - hp_ne3; omega
  have h3' : ((p % 30) + 1) % 3 ≠ 0 := by clear * - hnd3p; omega
  have h5 : (p % 30) % 5 ≠ 0 := by clear * - hp_ne5; omega
  have h5' : ((p % 30) + 1) % 5 ≠ 0 := by clear * - hnd5p; omega
  generalize p % 30 = r at hr h2 h3 h3' h5 h5' ⊢
  interval_cases r <;> simp_all

private lemma caseA_false {B sB p1 p2 p3 p4 n : ℕ}
    (hB_ge : 39635325 ≤ B) (h3_B : 3 ∣ B) (h5_B : 5 ∣ B) (hsB_m3 : sB % 3 = 2)
    (hp1_cut : sB * 728 * 734 * 740 * 746 ≤ 2 * B * 727 * 733 * 739 * 745)
    (hck_lo : checkP1Blks B sB 3 7 = true) (hck_hi : checkP1Blks B sB 15 10 = true)
    (hp1_p : p1.Prime) (hp1_odd : Odd p1) (hp1_lo : 197 ≤ p1)
    (hp2_p : p2.Prime) (hp2_odd : Odd p2) (hp12 : p1 + 2 ≤ p2)
    (hp3_p : p3.Prime) (hp3_odd : Odd p3) (hp23 : p2 + 2 ≤ p3)
    (hp4_p : p4.Prime) (hp4_odd : Odd p4) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = B * p1 * p2 * p3 * p4) (hn_lt : n < LIMIT)
    (hsign : ∑ d ∈ n.divisors, d = sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hab_n : 2 * n < ∑ d ∈ n.divisors, d)
    (hDelta2 : (∑ d ∈ n.divisors, d) - 2 * n = 2 ∨ (∑ d ∈ n.divisors, d) - 2 * n = 22)
    (hnd3 : ¬ (3 ∣ ∑ d ∈ n.divisors, d)) (hnd5 : ¬ (5 ∣ ∑ d ∈ n.divisors, d))
    (hnd23 : ¬ (23 ∣ ∑ d ∈ n.divisors, d)) (hnd37 : ¬ (37 ∣ ∑ d ∈ n.divisors, d))
    (hA1_def : sB * (p1 + 1) < 2 * (B * p1))
    (hA2_def : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hA3_def : (sB * (p1 + 1) * (p2 + 1)) * (p3 + 1) < 2 * (B * p1 * p2 * p3)) : False := by
  have hp1_dvd : (p1 + 1) ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]; exact ⟨sB * (p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩
  have hp2_dvd : (p2 + 1) ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]; exact ⟨sB * (p1 + 1) * (p3 + 1) * (p4 + 1), by ring⟩
  have hp3_dvd : (p3 + 1) ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]; exact ⟨sB * (p1 + 1) * (p2 + 1) * (p4 + 1), by ring⟩
  have hp4_dvd : (p4 + 1) ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]; exact ⟨sB * (p1 + 1) * (p2 + 1) * (p3 + 1), by ring⟩
  have hp1_m30 := mod30_of_ndvd hp1_p hp1_odd hp1_lo hp1_dvd hnd3 hnd5
  have hp2_m30 := mod30_of_ndvd hp2_p hp2_odd (by clear * - hp1_lo hp12; omega) hp2_dvd hnd3 hnd5
  have hp3_m30 := mod30_of_ndvd hp3_p hp3_odd (by clear * - hp1_lo hp12 hp23; omega) hp3_dvd hnd3 hnd5
  have hp4_m30 := mod30_of_ndvd hp4_p hp4_odd (by clear * - hp1_lo hp12 hp23 hp34; omega) hp4_dvd hnd3 hnd5
  -- Modulo 3 eliminates Delta = 22!
  have hDelta_eq2 : (∑ d ∈ n.divisors, d) - 2 * n = 2 := by
    have hsig_mod3 : (∑ d ∈ n.divisors, d) % 3 = 2 := by
      rw [hsign]
      have h1 : (p1 + 1) % 3 = 2 := by clear * - hp1_m30; omega
      have h2 : (p2 + 1) % 3 = 2 := by clear * - hp2_m30; omega
      have h3 : (p3 + 1) % 3 = 2 := by clear * - hp3_m30; omega
      have h4 : (p4 + 1) % 3 = 2 := by clear * - hp4_m30; omega
      have hm1 : (sB * (p1 + 1)) % 3 = 1 := by rw [Nat.mul_mod, hsB_m3, h1]
      have hm2 : (sB * (p1 + 1) * (p2 + 1)) % 3 = 2 := by rw [Nat.mul_mod, hm1, h2]
      have hm3 : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1)) % 3 = 1 := by rw [Nat.mul_mod, hm2, h3]
      rw [Nat.mul_mod, hm3, h4]
    have h3n : 3 ∣ 2 * n := by
      rcases h3_B with ⟨k, hk⟩; rw [hn_eq, hk]; exact ⟨2 * k * p1 * p2 * p3 * p4, by ring⟩
    rcases hDelta2 with h2 | h22
    · exact h2
    · exfalso; rcases h3n with ⟨k3, hk3⟩; clear * - hab_n hsig_mod3 hk3 h22; omega
  have hEq : ((sB * (p1 + 1) * (p2 + 1)) * (p3 + 1)) * (p4 + 1) =
      2 * (B * p1 * p2 * p3 * p4) + 2 := by
    rw [← hn_eq, ← hsign]; clear * - hab_n hDelta_eq2; omega
  have hp1_23 : (p1 + 1) % 23 ≠ 0 := fun hm => hnd23 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hp1_dvd)
  have hp1_37 : (p1 + 1) % 37 ≠ 0 := fun hm => hnd37 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hp1_dvd)
  have hp2_23 : (p2 + 1) % 23 ≠ 0 := fun hm => hnd23 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hp2_dvd)
  have hp2_37 : (p2 + 1) % 37 ≠ 0 := fun hm => hnd37 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hp2_dvd)
  have hp1_ge211 : 211 ≤ p1 := by clear * - hp1_lo hp1_m30; omega
  have hp12_6 : p1 + 6 ≤ p2 := by clear * - hp12 hp1_m30 hp2_m30; omega
  have hp23_6 : p2 + 6 ≤ p3 := by clear * - hp23 hp2_m30 hp3_m30; omega
  have hp34_6 : p3 + 6 ≤ p4 := by clear * - hp34 hp3_m30 hp4_m30; omega
  -- Upper bound p1 < 727 from abundance
  have hp1_lt727 : p1 < 727 := by
    by_contra hge
    have h1 : 727 ≤ p1 := by clear * - hge; omega
    have h2 : 733 ≤ p2 := by clear * - h1 hp12_6; omega
    have h3 : 739 ≤ p3 := by clear * - h2 hp23_6; omega
    have h4 : 745 ≤ p4 := by clear * - h3 hp34_6; omega
    have hr1 : (p1 + 1) * 727 ≤ 728 * p1 := by clear * - h1; nlinarith
    have hr2 : (p2 + 1) * 733 ≤ 734 * p2 := by clear * - h2; nlinarith
    have hr3 : (p3 + 1) * 739 ≤ 740 * p3 := by clear * - h3; nlinarith
    have hr4 : (p4 + 1) * 745 ≤ 746 * p4 := by clear * - h4; nlinarith
    have hab : 2 * (B * p1 * p2 * p3 * p4) < sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
      rw [hEq]; exact Nat.lt_add_of_pos_right (by decide)
    have hcontra : (2 * B * 727 * 733 * 739 * 745) * (p1 * p2 * p3 * p4) <
        (sB * 728 * 734 * 740 * 746) * (p1 * p2 * p3 * p4) := by
      calc (2 * B * 727 * 733 * 739 * 745) * (p1 * p2 * p3 * p4)
          = (727 * 733 * 739 * 745) * (2 * (B * p1 * p2 * p3 * p4)) := by ring
        _ < (727 * 733 * 739 * 745) * (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) :=
            Nat.mul_lt_mul_of_pos_left hab (by decide)
        _ = sB * (((p1 + 1) * 727) * ((p2 + 1) * 733) * ((p3 + 1) * 739) * ((p4 + 1) * 745)) := by ring
        _ ≤ sB * ((728 * p1) * (734 * p2) * (740 * p3) * (746 * p4)) :=
            Nat.mul_le_mul_left sB (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hr1 hr2) hr3) hr4)
        _ = (sB * 728 * 734 * 740 * 746) * (p1 * p2 * p3 * p4) := by ring
    have hlt := Nat.lt_of_mul_lt_mul_right hcontra
    clear * - hp1_cut hlt; omega
  have hsA2_5 : (sB * (p1 + 1) * (p2 + 1)) % 5 ≠ 0 := fun hm =>
    hnd5 (dvd_trans (Nat.dvd_of_mod_eq_zero hm)
      (by rw [hsign]; exact ⟨(p3 + 1) * (p4 + 1), by ring⟩))
  have hsA3_5 : ((sB * (p1 + 1) * (p2 + 1)) * (p3 + 1)) % 5 ≠ 2 := fun hm => by
    have hsig5 : (∑ d ∈ n.divisors, d) % 5 = 2 := by
      have h5n : 5 ∣ 2 * n := by
        rcases h5_B with ⟨k, hk⟩; rw [hn_eq, hk]; exact ⟨2 * k * p1 * p2 * p3 * p4, by ring⟩
      rcases h5n with ⟨k5, hk5⟩; clear * - hab_n hDelta_eq2 hk5; omega
    have hprod5 : (((sB * (p1 + 1) * (p2 + 1)) * (p3 + 1)) * (p4 + 1)) % 5 = 2 := by
      simpa [hsign, mul_assoc] using hsig5
    rw [Nat.mul_mod, hm] at hprod5
    clear * - hprod5 hp4_m30; omega
  have hn_lt' : B * p1 * p2 * p3 * p4 < LIMIT := by rwa [← hn_eq]
  have hblk_lo : 7 ≤ p1 / 30 := by clear * - hp1_ge211; omega
  have hblk_hi : p1 / 30 < 25 := by clear * - hp1_lt727; omega
  by_cases hc1 : p1 / 30 < 10
  · exact checkP1Blks_sound 3 7 hck_lo hB_ge hblk_lo hc1 hp1_ge211 hp1_p hp1_m30 hp1_23 hp1_37
      hp12_6 hp2_p hp2_m30 hp2_23 hp2_37 hp23_6 hp34_6 hp3_m30 hsA2_5 hsA3_5
      hA1_def hA2_def hA3_def hn_lt' hEq
  · exact checkP1Blks_sound 15 10 hck_hi hB_ge (by clear * - hc1; omega) hblk_hi hp1_ge211 hp1_p hp1_m30
      hp1_23 hp1_37 hp12_6 hp2_p hp2_m30 hp2_23 hp2_37 hp23_6 hp34_6 hp3_m30 hsA2_5 hsA3_5
      hA1_def hA2_def hA3_def hn_lt' hEq

/- ### Part 6: Soundness proofs for Case B (`B21`, one `a_i = 2`, `Δ = 22`) -/

private lemma checkCaseBR1One_sound {Bq sBq r1 r2 r3 : ℕ}
    (hck : checkCaseBR1One Bq sBq r1 = true)
    (hBq_pos : 0 < Bq) (hsBq_ge22 : 22 ≤ sBq)
    (hr1_lo : 211 ≤ r1) (hr1_p : r1.Prime) (hr1_23 : (r1 + 1) % 23 ≠ 0) (hr1_37 : (r1 + 1) % 37 ≠ 0)
    (hr12 : r1 + 6 ≤ r2) (hr23 : r2 + 6 ≤ r3)
    (hA1_def : sBq * (r1 + 1) < 2 * (Bq * r1))
    (hA2_def : (sBq * (r1 + 1)) * (r2 + 1) < 2 * (Bq * r1 * r2))
    (hn_lt : Bq * r1 * r2 * r3 < LIMIT)
    (hEq : ((sBq * (r1 + 1)) * (r2 + 1)) * (r3 + 1) = 2 * (Bq * r1 * r2 * r3) + 22) : False := by
  have hsz_lt : Bq * r1 * (r1 + 6) * (r1 + 12) < LIMIT := by
    have hle : Bq * r1 * (r1 + 6) * (r1 + 12) ≤ Bq * r1 * r2 * r3 := by
      have h3 : r1 + 12 ≤ r3 := by clear * - hr12 hr23; omega
      gcongr
    exact lt_of_le_of_lt hle hn_lt
  have hab_r1 : 2 * Bq * r1 * (r1 + 6) * (r1 + 12) < sBq * (r1 + 1) * (r1 + 7) * (r1 + 13) := by
    have hab : 2 * (Bq * r1 * r2 * r3) < (sBq * (r1 + 1)) * (r2 + 1) * (r3 + 1) := by
      rw [hEq]; exact Nat.lt_add_of_pos_right (by decide)
    have h2 : (r2 + 1) * (r1 + 6) ≤ (r1 + 7) * r2 := by clear * - hr12; nlinarith
    have h3 : (r3 + 1) * (r1 + 12) ≤ (r1 + 13) * r3 := by clear * - hr12 hr23; nlinarith
    have hm : (2 * Bq * r1 * (r1 + 6) * (r1 + 12)) * (r2 * r3) <
        (sBq * (r1 + 1) * (r1 + 7) * (r1 + 13)) * (r2 * r3) := by
      calc (2 * Bq * r1 * (r1 + 6) * (r1 + 12)) * (r2 * r3)
          = ((r1 + 6) * (r1 + 12)) * (2 * (Bq * r1 * r2 * r3)) := by ring
        _ < ((r1 + 6) * (r1 + 12)) * ((sBq * (r1 + 1)) * (r2 + 1) * (r3 + 1)) :=
            Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (by omega) (by omega))
        _ = (sBq * (r1 + 1)) * (((r2 + 1) * (r1 + 6)) * ((r3 + 1) * (r1 + 12))) := by ring
        _ ≤ (sBq * (r1 + 1)) * (((r1 + 7) * r2) * ((r1 + 13) * r3)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3)
        _ = (sBq * (r1 + 1) * (r1 + 7) * (r1 + 13)) * (r2 * r3) := by ring
    exact Nat.lt_of_mul_lt_mul_right hm
  have hbad_f : badP12 r1 = false := by
    unfold badP12
    simp [hasSmallDiv67_false_of_prime hr1_p (by clear * - hr1_lo; omega), hr1_23, hr1_37]
  unfold checkCaseBR1One at hck
  have hskip : (decide (Bq * r1 * (r1 + 6) * (r1 + 12) ≥ LIMIT) ||
      decide (sBq * (r1 + 1) * (r1 + 7) * (r1 + 13) ≤ 2 * Bq * r1 * (r1 + 6) * (r1 + 12)) ||
      badP12 r1) = false := by
    simp [show ¬ Bq * r1 * (r1 + 6) * (r1 + 12) ≥ LIMIT by clear * - hsz_lt; omega,
          show ¬ sBq * (r1 + 1) * (r1 + 7) * (r1 + 13) ≤ 2 * Bq * r1 * (r1 + 6) * (r1 + 12) by clear * - hab_r1; omega,
          hbad_f]
  simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hck
  set A1 := Bq * r1
  set sA1 := sBq * (r1 + 1)
  have hnot_ab : ¬ sA1 ≥ 2 * A1 := by clear * - hA1_def; omega
  change (if sA1 ≥ 2 * A1 then true else _) = true at hck
  rw [if_neg hnot_ab] at hck
  set D1 := 2 * A1 - sA1
  have hD1_eq : D1 + sA1 = 2 * A1 := by clear * - hA1_def; omega
  have hD2_pos : sA1 < D1 * r2 := by clear * - hA2_def hD1_eq; nlinarith
  have hD2r3_eq : (D1 * r2 - sA1) * r3 = sA1 * (r2 + 1) - 22 := by
    have h1 : (D1 * r2 - sA1) + sA1 * (r2 + 1) = 2 * (A1 * r2) := by
      have hadd : D1 * r2 + sA1 * r2 = 2 * (A1 * r2) := by rw [← add_mul, hD1_eq]; ring
      have hexp : sA1 * (r2 + 1) = sA1 * r2 + sA1 := by ring
      rw [hexp]; clear * - hadd hD2_pos; omega
    have h2 : (D1 * r2 - sA1) * r3 + sA1 * (r2 + 1) * r3 = 2 * (A1 * r2 * r3) := by
      have := congrArg (· * r3) h1
      calc (D1 * r2 - sA1) * r3 + sA1 * (r2 + 1) * r3
          = ((D1 * r2 - sA1) + sA1 * (r2 + 1)) * r3 := by ring
        _ = (2 * (A1 * r2)) * r3 := this
        _ = 2 * (A1 * r2 * r3) := by ring
    have h3 : (sA1 * (r2 + 1)) * (r3 + 1) = sA1 * (r2 + 1) * r3 + sA1 * (r2 + 1) := by ring
    have h4 : 2 * (Bq * r1 * r2 * r3) = 2 * (A1 * r2 * r3) := rfl
    rw [h3, h4] at hEq
    clear * - h2 hEq; omega
  set a := A1 * sA1
  set c := LIMIT * sA1
  set rhs_b := A1 * (sA1 - 22)
  have hsA1_ge22 : 22 ≤ sA1 := by
    dsimp only [sA1]; exact le_trans hsBq_ge22 (Nat.le_mul_of_pos_right _ (by omega))
  have hquad_raw : A1 * r2 * (sA1 * (r2 + 1) - 22) < LIMIT * (D1 * r2 - sA1) := by
    calc A1 * r2 * (sA1 * (r2 + 1) - 22)
        = A1 * r2 * ((D1 * r2 - sA1) * r3) := by rw [← hD2r3_eq]
      _ = (Bq * r1 * r2 * r3) * (D1 * r2 - sA1) := by dsimp only [A1]; ring
      _ < LIMIT * (D1 * r2 - sA1) := Nat.mul_lt_mul_of_pos_right hn_lt (by clear * - hD2_pos; omega)
  have hquad_expand : a * r2 * r2 + rhs_b * r2 + c < LIMIT * D1 * r2 := by
    have hL : A1 * r2 * (sA1 * (r2 + 1) - 22) = a * r2 * r2 + rhs_b * r2 := by
      dsimp only [a, rhs_b]
      have hexp : sA1 * (r2 + 1) = sA1 * r2 + sA1 := by ring
      have : sA1 * (r2 + 1) - 22 = sA1 * r2 + (sA1 - 22) := by rw [hexp]; clear * - hsA1_ge22; omega
      rw [this]; ring
    have hR : LIMIT * (D1 * r2 - sA1) + c = LIMIT * D1 * r2 := by
      dsimp only [c]
      rw [Nat.mul_sub, Nat.sub_add_cancel (Nat.mul_le_mul_left LIMIT (Nat.le_of_lt hD2_pos))]
      ring
    clear * - hquad_raw hL hR; omega
  have hb_pos : rhs_b < LIMIT * D1 := by
    by_contra hle
    have h1 : LIMIT * D1 * r2 ≤ rhs_b * r2 := Nat.mul_le_mul_right r2 (by clear * - hle; omega)
    clear * - h1 hquad_expand; omega
  change (if LIMIT * D1 ≤ rhs_b then true else decide ((LIMIT * D1 - rhs_b) * (LIMIT * D1 - rhs_b) ≤ 4 * a * c)) = true at hck
  rw [if_neg (by clear * - hb_pos; omega)] at hck
  simp only [decide_eq_true_eq] at hck
  set b := LIMIT * D1 - rhs_b
  have hquad : a * r2 * r2 + c < b * r2 := by
    have hb_eq : b * r2 + rhs_b * r2 = LIMIT * D1 * r2 := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hb_pos)]
    clear * - hquad_expand hb_eq; omega
  have ha_pos : 0 < a := Nat.mul_pos (Nat.mul_pos hBq_pos (by omega)) (by clear * - hsA1_ge22; omega)
  exact absurd hquad (Nat.not_lt_of_ge (quad_exclude_disc ha_pos hck))

private lemma checkCaseBR1Blks_sound {Bq sBq r1 r2 r3 : ℕ} :
    ∀ fuel blk1,
      checkCaseBR1Blks Bq sBq fuel blk1 = true →
      blk1 ≤ r1 / 30 →
      0 < Bq → 22 ≤ sBq →
      211 ≤ r1 → r1.Prime → (r1 % 30 = 1 ∨ r1 % 30 = 7 ∨ r1 % 30 = 13) →
      (r1 + 1) % 23 ≠ 0 → (r1 + 1) % 37 ≠ 0 →
      r1 + 6 ≤ r2 → r2 + 6 ≤ r3 →
      sBq * (r1 + 1) < 2 * (Bq * r1) →
      (sBq * (r1 + 1)) * (r2 + 1) < 2 * (Bq * r1 * r2) →
      Bq * r1 * r2 * r3 < LIMIT →
      ((sBq * (r1 + 1)) * (r2 + 1)) * (r3 + 1) = 2 * (Bq * r1 * r2 * r3) + 22 →
      False := by
  intro fuel
  induction fuel with
  | zero => intro blk1 hck; simp [checkCaseBR1Blks] at hck
  | succ fuel ih =>
    intro blk1 hck hblk_le hBq_pos hsBq_ge22 hr1_lo hr1_p hr1_m30 hr1_23 hr1_37 hr12 hr23
      hA1_def hA2_def hn_lt hEq
    unfold checkCaseBR1Blks at hck
    set u := 30 * blk1 + 1
    have hu_le : u ≤ r1 := by clear * - hblk_le hr1_m30; omega
    have hsz_u : Bq * u * (u + 6) * (u + 12) < LIMIT := by
      have h2 : u + 6 ≤ r2 := by clear * - hu_le hr12; omega
      have h3 : u + 12 ≤ r3 := by clear * - hu_le hr12 hr23; omega
      exact lt_of_le_of_lt (by gcongr) hn_lt
    have hab_u : 2 * Bq * u * (u + 6) * (u + 12) < sBq * (u + 1) * (u + 7) * (u + 13) := by
      have hab : 2 * (Bq * r1 * r2 * r3) < sBq * (r1 + 1) * (r2 + 1) * (r3 + 1) := by
        rw [hEq]; exact Nat.lt_add_of_pos_right (by decide)
      have h1 : (r1 + 1) * u ≤ (u + 1) * r1 := by clear * - hu_le; nlinarith
      have h2 : (r2 + 1) * (u + 6) ≤ (u + 7) * r2 := by clear * - hu_le hr12; nlinarith
      have h3 : (r3 + 1) * (u + 12) ≤ (u + 13) * r3 := by clear * - hu_le hr12 hr23; nlinarith
      have hm : (2 * Bq * u * (u + 6) * (u + 12)) * (r1 * r2 * r3) <
          (sBq * (u + 1) * (u + 7) * (u + 13)) * (r1 * r2 * r3) := by
        calc (2 * Bq * u * (u + 6) * (u + 12)) * (r1 * r2 * r3)
            = (u * (u + 6) * (u + 12)) * (2 * (Bq * r1 * r2 * r3)) := by ring
          _ < (u * (u + 6) * (u + 12)) * (sBq * (r1 + 1) * (r2 + 1) * (r3 + 1)) :=
              Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
          _ = sBq * (((r1 + 1) * u) * ((r2 + 1) * (u + 6)) * ((r3 + 1) * (u + 12))) := by ring
          _ ≤ sBq * (((u + 1) * r1) * ((u + 7) * r2) * ((u + 13) * r3)) :=
              Nat.mul_le_mul_left sBq (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
          _ = (sBq * (u + 1) * (u + 7) * (u + 13)) * (r1 * r2 * r3) := by ring
      exact Nat.lt_of_mul_lt_mul_right hm
    have hexit_f : (decide (Bq * u * (u + 6) * (u + 12) ≥ LIMIT) ||
        decide (sBq * (u + 1) * (u + 7) * (u + 13) ≤ 2 * Bq * u * (u + 6) * (u + 12))) = false := by
      simp [show ¬ Bq * u * (u + 6) * (u + 12) ≥ LIMIT by clear * - hsz_u; omega,
            show ¬ sBq * (u + 1) * (u + 7) * (u + 13) ≤ 2 * Bq * u * (u + 6) * (u + 12) by clear * - hab_u; omega]
    dsimp only [u] at hexit_f
    simp only [hexit_f, Bool.false_eq_true, ↓reduceIte] at hck
    simp only [Bool.and_eq_true] at hck
    by_cases heq : blk1 = r1 / 30
    · rcases hr1_m30 with h1 | h7 | h13
      · have hr1_eq : 30 * blk1 + 1 = r1 := by clear * - heq h1; omega
        rw [hr1_eq] at hck
        exact checkCaseBR1One_sound hck.1.1.1 hBq_pos hsBq_ge22 hr1_lo hr1_p hr1_23 hr1_37 hr12 hr23
          hA1_def hA2_def hn_lt hEq
      · have hr1_eq : 30 * blk1 + 7 = r1 := by clear * - heq h7; omega
        rw [hr1_eq] at hck
        exact checkCaseBR1One_sound hck.1.1.2 hBq_pos hsBq_ge22 hr1_lo hr1_p hr1_23 hr1_37 hr12 hr23
          hA1_def hA2_def hn_lt hEq
      · have hr1_eq : 30 * blk1 + 13 = r1 := by clear * - heq h13; omega
        rw [hr1_eq] at hck
        exact checkCaseBR1One_sound hck.1.2 hBq_pos hsBq_ge22 hr1_lo hr1_p hr1_23 hr1_37 hr12 hr23
          hA1_def hA2_def hn_lt hEq
    · exact ih (blk1 + 1) hck.2 (by clear * - hblk_le heq; omega) hBq_pos hsBq_ge22 hr1_lo hr1_p hr1_m30
        hr1_23 hr1_37 hr12 hr23 hA1_def hA2_def hn_lt hEq

private lemma checkCaseBQLoop_sound {q r1 r2 r3 : ℕ} :
    ∀ len qcur,
      checkCaseBQLoop len qcur = true →
      qcur % 2 = 1 → q % 2 = 1 → qcur ≤ q → q < qcur + 2 * len →
      197 ≤ q → q.Prime → q % 3 = 2 → q % 5 ≠ 0 →
      (q * q + q + 1) % 23 ≠ 0 → (q * q + q + 1) % 37 ≠ 0 →
      211 ≤ r1 → r1.Prime → (r1 % 30 = 1 ∨ r1 % 30 = 7 ∨ r1 % 30 = 13) →
      (r1 + 1) % 23 ≠ 0 → (r1 + 1) % 37 ≠ 0 →
      r1 + 6 ≤ r2 → r2 + 6 ≤ r3 →
      78823514 * (q * q + q + 1) < 2 * (39635325 * q * q) →
      (78823514 * (q * q + q + 1)) * (r1 + 1) < 2 * (39635325 * q * q * r1) →
      ((78823514 * (q * q + q + 1)) * (r1 + 1)) * (r2 + 1) < 2 * (39635325 * q * q * r1 * r2) →
      39635325 * q * q * r1 * r2 * r3 < LIMIT →
      (((78823514 * (q * q + q + 1)) * (r1 + 1)) * (r2 + 1)) * (r3 + 1) =
        2 * (39635325 * q * q * r1 * r2 * r3) + 22 →
      False := by
  intro len
  induction len with
  | zero => intro qcur _ _ _ h1 h2; omega
  | succ len ih =>
    intro qcur hck hqcur_odd hq_odd hlo hhi hq_lo hq_p hq_m3 hq_ne5 hq_23 hq_37
      hr1_lo hr1_p hr1_m30 hr1_23 hr1_37 hr12 hr23 hBq_def hA1_def hA2_def hn_lt hEq
    unfold checkCaseBQLoop at hck
    simp only [Bool.and_eq_true] at hck
    by_cases heq : qcur = q
    · subst heq
      have hbadq : badQ qcur = false := by
        unfold badQ
        simp [hasSmallDiv67_false_of_prime hq_p (by clear * - hq_lo; omega), hq_23, hq_37]
      have hok := hck.1
      have hskip : ((qcur % 3 != 2) || (qcur % 5 == 0) || badQ qcur) = false := by
        simp [hq_m3, hq_ne5, hbadq]
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hok
      change (if 78823514 * (qcur * qcur + qcur + 1) ≥ 2 * (39635325 * qcur * qcur) then true else
        checkCaseBR1Blks (39635325 * qcur * qcur) (78823514 * (qcur * qcur + qcur + 1)) 30 7) = true at hok
      rw [if_neg (by clear * - hBq_def; omega)] at hok
      have hBq_pos : 0 < 39635325 * qcur * qcur :=
        Nat.mul_pos (Nat.mul_pos (by decide) (by clear * - hq_lo; omega)) (by clear * - hq_lo; omega)
      have hsBq_ge22 : 22 ≤ 78823514 * (qcur * qcur + qcur + 1) := by
        calc 22 ≤ 78823514 := by decide
          _ ≤ 78823514 * (qcur * qcur + qcur + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact checkCaseBR1Blks_sound 30 7 hok (by clear * - hr1_lo; omega) hBq_pos hsBq_ge22
        hr1_lo hr1_p hr1_m30 hr1_23 hr1_37 hr12 hr23 hA1_def hA2_def hn_lt hEq
    · exact ih (qcur + 2) hck.2 (by clear * - hqcur_odd; omega) hq_odd
        (by clear * - hlo heq hqcur_odd hq_odd; omega) (by clear * - hhi; omega)
        hq_lo hq_p hq_m3 hq_ne5 hq_23 hq_37 hr1_lo hr1_p hr1_m30 hr1_23 hr1_37 hr12 hr23
        hBq_def hA1_def hA2_def hn_lt hEq

private lemma caseB_false {q r1 r2 r3 n : ℕ}
    (hq_p : q.Prime) (hq_odd : Odd q) (hq_lo : 197 ≤ q)
    (hr1_p : r1.Prime) (hr1_odd : Odd r1) (hr1_lo : 197 ≤ r1)
    (hr2_p : r2.Prime) (hr2_odd : Odd r2) (hr12 : r1 + 2 ≤ r2)
    (hr3_p : r3.Prime) (hr3_odd : Odd r3) (hr23 : r2 + 2 ≤ r3)
    (hn_eq : n = 39635325 * q * q * r1 * r2 * r3) (hn_lt : n < LIMIT)
    (hsign : ∑ d ∈ n.divisors, d = 78823514 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1))
    (hab_n : 2 * n < ∑ d ∈ n.divisors, d)
    (hDelta2 : (∑ d ∈ n.divisors, d) - 2 * n = 2 ∨ (∑ d ∈ n.divisors, d) - 2 * n = 22)
    (hnd3 : ¬ (3 ∣ ∑ d ∈ n.divisors, d)) (hnd5 : ¬ (5 ∣ ∑ d ∈ n.divisors, d))
    (hnd23 : ¬ (23 ∣ ∑ d ∈ n.divisors, d)) (hnd37 : ¬ (37 ∣ ∑ d ∈ n.divisors, d))
    (hBq_def : 78823514 * (q * q + q + 1) < 2 * (39635325 * q * q))
    (hA1_def : (78823514 * (q * q + q + 1)) * (r1 + 1) < 2 * (39635325 * q * q * r1))
    (hA2_def : ((78823514 * (q * q + q + 1)) * (r1 + 1)) * (r2 + 1) < 2 * (39635325 * q * q * r1 * r2)) :
    False := by
  have hsq_dvd : (q * q + q + 1) ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]; exact ⟨78823514 * (r1 + 1) * (r2 + 1) * (r3 + 1), by ring⟩
  have hr1_dvd : (r1 + 1) ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]; exact ⟨78823514 * (q * q + q + 1) * (r2 + 1) * (r3 + 1), by ring⟩
  have hr2_dvd : (r2 + 1) ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]; exact ⟨78823514 * (q * q + q + 1) * (r1 + 1) * (r3 + 1), by ring⟩
  have hr3_dvd : (r3 + 1) ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]; exact ⟨78823514 * (q * q + q + 1) * (r1 + 1) * (r2 + 1), by ring⟩
  have hr1_m30 := mod30_of_ndvd hr1_p hr1_odd hr1_lo hr1_dvd hnd3 hnd5
  have hr2_m30 := mod30_of_ndvd hr2_p hr2_odd (by clear * - hr1_lo hr12; omega) hr2_dvd hnd3 hnd5
  have hr3_m30 := mod30_of_ndvd hr3_p hr3_odd (by clear * - hr1_lo hr12 hr23; omega) hr3_dvd hnd3 hnd5
  have hq_ne3 : q % 3 ≠ 0 := fun hm => by
    rcases (Nat.dvd_prime hq_p).mp (Nat.dvd_of_mod_eq_zero hm) with h1 | heq
    · exact (by decide : ¬ (3 : ℕ) = 1) h1
    · clear * - heq hq_lo; omega
  have hq_ne5 : q % 5 ≠ 0 := fun hm => by
    rcases (Nat.dvd_prime hq_p).mp (Nat.dvd_of_mod_eq_zero hm) with h1 | heq
    · exact (by decide : ¬ (5 : ℕ) = 1) h1
    · clear * - heq hq_lo; omega
  have hq_m3 : q % 3 = 2 := by
    have hnd3q : (q * q + q + 1) % 3 ≠ 0 := fun hm => hnd3 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hsq_dvd)
    have hcases : q % 3 = 1 ∨ q % 3 = 2 := by clear * - hq_ne3; omega
    rcases hcases with h1 | h2
    · exfalso; apply hnd3q
      have hm : (q * q) % 3 = 1 := by rw [Nat.mul_mod, h1]
      clear * - hm h1; omega
    · exact h2
  -- Modulo 3 eliminates Delta = 2, forcing Delta = 22!
  have hDelta_eq22 : (∑ d ∈ n.divisors, d) - 2 * n = 22 := by
    have hsig_mod3 : (∑ d ∈ n.divisors, d) % 3 = 1 := by
      rw [hsign]
      have hsq1 : (q * q + q + 1) % 3 = 1 := by
        have hm : (q * q) % 3 = 1 := by rw [Nat.mul_mod, hq_m3]
        clear * - hm hq_m3; omega
      have h1 : (r1 + 1) % 3 = 2 := by clear * - hr1_m30; omega
      have h2 : (r2 + 1) % 3 = 2 := by clear * - hr2_m30; omega
      have h3 : (r3 + 1) % 3 = 2 := by clear * - hr3_m30; omega
      have hm1 : (78823514 * (q * q + q + 1)) % 3 = 2 := by rw [Nat.mul_mod, hsq1]
      have hm2 : (78823514 * (q * q + q + 1) * (r1 + 1)) % 3 = 1 := by rw [Nat.mul_mod, hm1, h1]
      have hm3 : (78823514 * (q * q + q + 1) * (r1 + 1) * (r2 + 1)) % 3 = 2 := by rw [Nat.mul_mod, hm2, h2]
      rw [Nat.mul_mod, hm3, h3]
    have h3n : 3 ∣ 2 * n := by rw [hn_eq]; exact ⟨2 * 13211775 * q * q * r1 * r2 * r3, by ring⟩
    rcases hDelta2 with h2 | h22
    · exfalso; rcases h3n with ⟨k3, hk3⟩; clear * - hab_n hsig_mod3 hk3 h2; omega
    · exact h22
  have hEq : (((78823514 * (q * q + q + 1)) * (r1 + 1)) * (r2 + 1)) * (r3 + 1) =
      2 * (39635325 * q * q * r1 * r2 * r3) + 22 := by
    rw [← hn_eq, ← hsign]; clear * - hab_n hDelta_eq22; omega
  have hr1_ge211 : 211 ≤ r1 := by clear * - hr1_lo hr1_m30; omega
  have hr12_6 : r1 + 6 ≤ r2 := by clear * - hr12 hr1_m30 hr2_m30; omega
  have hr23_6 : r2 + 6 ≤ r3 := by clear * - hr23 hr2_m30 hr3_m30; omega
  have hq_le1571 : q < 197 + 2 * 688 := by
    by_contra hge
    have hq_big : 1572 ≤ q := by clear * - hge; omega
    have hr2_ge : 217 ≤ r2 := by clear * - hr1_ge211 hr12_6; omega
    have hr3_ge : 223 ≤ r3 := by clear * - hr2_ge hr23_6; omega
    have hbig : LIMIT ≤ n := by
      rw [hn_eq]
      calc LIMIT ≤ 39635325 * 1572 * 1572 * 211 * 217 * 223 := by norm_num [LIMIT]
        _ ≤ 39635325 * q * q * r1 * r2 * r3 := by gcongr
    exact Nat.not_lt_of_ge hbig hn_lt
  have hq_m2 : q % 2 = 1 := by rcases hq_odd with ⟨k, hk⟩; clear * - hk; omega
  have hq_23 : (q * q + q + 1) % 23 ≠ 0 := fun hm => hnd23 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hsq_dvd)
  have hq_37 : (q * q + q + 1) % 37 ≠ 0 := fun hm => hnd37 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hsq_dvd)
  have hr1_23 : (r1 + 1) % 23 ≠ 0 := fun hm => hnd23 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hr1_dvd)
  have hr1_37 : (r1 + 1) % 37 ≠ 0 := fun hm => hnd37 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hr1_dvd)
  have hn_lt' : 39635325 * q * q * r1 * r2 * r3 < LIMIT := by rwa [← hn_eq]
  exact checkCaseBQLoop_sound 688 197 caseB_ok (by decide) hq_m2 hq_lo hq_le1571
    hq_lo hq_p hq_m3 hq_ne5 hq_23 hq_37 hr1_ge211 hr1_p hr1_m30 hr1_23 hr1_37
    hr12_6 hr23_6 hBq_def hA1_def hA2_def hn_lt' hEq

/- ### Part 7: Main box closure -/

private lemma box_false {e23 e37 p1 a1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (he23 : 1 ≤ e23) (he37 : 1 ≤ e37)
    (hp1_p : p1.Prime) (hp1_odd : Odd p1) (hp1_lo0 : 195 ≤ p1) (ha1 : 1 ≤ a1)
    (hp2_p : p2.Prime) (hp2_odd : Odd p2) (hp12 : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3_p : p3.Prime) (hp3_odd : Odd p3) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp4_p : p4.Prime) (hp4_odd : Odd p4) (hp34 : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_raw : n = 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt21 : n < 10 ^ 21) (hWeird : n.Weird)
    (hDef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hn_lt : n < LIMIT := by rw [← ten_pow_21_eq_LIMIT]; exact hn_lt21
  have hp1_lo : 197 ≤ p1 := by
    have hne195 : p1 ≠ 195 := fun h => by
      subst h
      have h3 := (Nat.dvd_prime hp1_p).mp (by decide : 3 ∣ 195)
      clear * - h3; omega
    have hp1_m2 : p1 % 2 = 1 := by rcases hp1_odd with ⟨k, hk⟩; clear * - hk; omega
    clear * - hp1_lo0 hne195 hp1_m2; omega
  have hp2_lo : 199 ≤ p2 := by clear * - hp1_lo hp12; omega
  have hp3_lo : 201 ≤ p3 := by clear * - hp2_lo hp23; omega
  have hp4_lo : 203 ≤ p4 := by clear * - hp3_lo hp34; omega
  have hp1_ge1 : 1 ≤ p1 := by clear * - hp1_lo; omega
  have hp2_ge1 : 1 ≤ p2 := by clear * - hp2_lo; omega
  have hp3_ge1 : 1 ≤ p3 := by clear * - hp3_lo; omega
  have hp4_ge1 : 1 ≤ p4 := by clear * - hp4_lo; omega
  have hp2_197 : 197 ≤ p2 := by clear * - hp2_lo; omega
  have hp3_197 : 197 ≤ p3 := by clear * - hp3_lo; omega
  have hp4_197 : 197 ≤ p4 := by clear * - hp4_lo; omega
  -- Coprimality & divisor-sum factorization
  have hp23_c : Nat.Prime 23 := by decide
  have hp37_c : Nat.Prime 37 := by decide
  have hcop_pow : ∀ {q r c d : ℕ}, q.Prime → r.Prime → q < r → (q ^ c).Coprime (r ^ d) :=
    fun hq hr hlt => ((prime_coprime_of_lt hq hr hlt).pow_left _).pow_right _
  have hcop_2025 : ∀ {r d : ℕ}, r.Prime → 5 < r → (2025 : ℕ).Coprime (r ^ d) := fun {r d} hr h5 => by
    have hc3 := prime_coprime_of_lt (by decide : Nat.Prime 3) hr (by clear * - h5; omega)
    have hc5 := prime_coprime_of_lt (by decide : Nat.Prime 5) hr h5
    have hc2025 : (2025 : ℕ).Coprime r := by
      have h := (hc3.pow_left 4).mul_left (hc5.pow_left 2)
      simpa using h
    exact hc2025.pow_right d
  set B := 2025 * 23 ^ e23 * 37 ^ e37 with hB_def
  set A1 := B * p1 ^ a1 with hA1_def
  set A2 := A1 * p2 ^ a2 with hA2_def
  set A3 := A2 * p3 ^ a3 with hA3_def
  have hn_def : n = A3 * p4 ^ a4 := by rw [hn_raw, hA3_def, hA2_def, hA1_def, hB_def]
  set sB := 3751 * sigmaPE 23 e23 * sigmaPE 37 e37 with hsB_def
  set sA1 := sB * sigmaPE p1 a1 with hsA1_def
  set sA2 := sA1 * sigmaPE p2 a2 with hsA2_def
  set sA3 := sA2 * sigmaPE p3 a3 with hsA3_def
  have hsig2025 : ∑ d ∈ (2025 : ℕ).divisors, d = 3751 := by
    have h3 : Nat.Prime 3 := by decide
    have h5 : Nat.Prime 5 := by decide
    have hcop : (3 ^ 4).Coprime (5 ^ 2) := by decide
    have heq : (2025 : ℕ) = 3 ^ 4 * 5 ^ 2 := by decide
    rw [heq, sum_divisors_mul_coprime hcop, sum_divisors_prime_pow h3, sum_divisors_prime_pow h5]
    decide
  have hsigB : ∑ d ∈ B.divisors, d = sB := by
    have hc1 : (2025 : ℕ).Coprime (23 ^ e23) := hcop_2025 hp23_c (by decide)
    have hc2 : (2025 * 23 ^ e23).Coprime (37 ^ e37) :=
      (hcop_2025 hp37_c (by decide)).mul_left (hcop_pow hp23_c hp37_c (by decide))
    dsimp only [B, sB]
    rw [sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1,
      hsig2025, sum_divisors_prime_pow hp23_c, sum_divisors_prime_pow hp37_c]
  have hcop_Bp1 : B.Coprime (p1 ^ a1) :=
    ((hcop_2025 hp1_p (by clear * - hp1_lo; omega)).mul_left
      (hcop_pow hp23_c hp1_p (by clear * - hp1_lo; omega))).mul_left
      (hcop_pow hp37_c hp1_p (by clear * - hp1_lo; omega))
  have hsigA1 : ∑ d ∈ A1.divisors, d = sA1 := by
    dsimp only [A1, sA1]; rw [sum_divisors_mul_coprime hcop_Bp1, hsigB, sum_divisors_prime_pow hp1_p]
  have hcop_A1p2 : A1.Coprime (p2 ^ a2) :=
    (((hcop_2025 hp2_p (by clear * - hp2_lo; omega)).mul_left
      (hcop_pow hp23_c hp2_p (by clear * - hp2_lo; omega))).mul_left
      (hcop_pow hp37_c hp2_p (by clear * - hp2_lo; omega))).mul_left
      (hcop_pow hp1_p hp2_p (by clear * - hp12; omega))
  have hsigA2 : ∑ d ∈ A2.divisors, d = sA2 := by
    dsimp only [A2, sA2]; rw [sum_divisors_mul_coprime hcop_A1p2, hsigA1, sum_divisors_prime_pow hp2_p]
  have hcop_A2p3 : A2.Coprime (p3 ^ a3) :=
    ((((hcop_2025 hp3_p (by clear * - hp3_lo; omega)).mul_left
      (hcop_pow hp23_c hp3_p (by clear * - hp3_lo; omega))).mul_left
      (hcop_pow hp37_c hp3_p (by clear * - hp3_lo; omega))).mul_left
      (hcop_pow hp1_p hp3_p (by clear * - hp12 hp23; omega))).mul_left
      (hcop_pow hp2_p hp3_p (by clear * - hp23; omega))
  have hsigA3 : ∑ d ∈ A3.divisors, d = sA3 := by
    dsimp only [A3, sA3]; rw [sum_divisors_mul_coprime hcop_A2p3, hsigA2, sum_divisors_prime_pow hp3_p]
  have hcop_A3p4 : A3.Coprime (p4 ^ a4) :=
    (((((hcop_2025 hp4_p (by clear * - hp4_lo; omega)).mul_left
      (hcop_pow hp23_c hp4_p (by clear * - hp4_lo; omega))).mul_left
      (hcop_pow hp37_c hp4_p (by clear * - hp4_lo; omega))).mul_left
      (hcop_pow hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega))).mul_left
      (hcop_pow hp2_p hp4_p (by clear * - hp23 hp34; omega))).mul_left
      (hcop_pow hp3_p hp4_p (by clear * - hp34; omega))
  have hsign : ∑ d ∈ n.divisors, d = sA3 * sigmaPE p4 a4 := by
    rw [hn_def, sum_divisors_mul_coprime hcop_A3p4, hsigA3, sum_divisors_prime_pow hp4_p]
  -- Positivity & lower bounds
  have hB_ge : 1723275 ≤ B := by
    have h23 := le_pow_of_pos (by decide : 1 ≤ 23) he23
    have h37 := le_pow_of_pos (by decide : 1 ≤ 37) he37
    dsimp only [B]
    calc 1723275 = 2025 * 23 * 37 := by decide
      _ ≤ 2025 * 23 ^ e23 * 37 ^ e37 := Nat.mul_le_mul (Nat.mul_le_mul_left 2025 h23) h37
  have hA1_ge : 339485175 ≤ A1 := by
    have hp1p : 197 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos hp1_ge1 ha1)
    dsimp only [A1]
    calc 339485175 = 1723275 * 197 := by decide
      _ ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge hp1p
  have hA2_ge : 67557549825 ≤ A2 := by
    have hp2p : 199 ≤ p2 ^ a2 := le_trans hp2_lo (le_pow_of_pos hp2_ge1 ha2)
    dsimp only [A2]
    calc 67557549825 = 339485175 * 199 := by decide
      _ ≤ A1 * p2 ^ a2 := Nat.mul_le_mul hA1_ge hp2p
  have hA3_ge : 13579067514825 ≤ A3 := by
    have hp3p : 201 ≤ p3 ^ a3 := le_trans hp3_lo (le_pow_of_pos hp3_ge1 ha3)
    dsimp only [A3]
    calc 13579067514825 = 67557549825 * 201 := by decide
      _ ≤ A2 * p3 ^ a3 := Nat.mul_le_mul hA2_ge hp3p
  have hA3_pos : 0 < A3 := by clear * - hA3_ge; omega
  have hn_pos : 0 < n := by
    rw [hn_def]
    exact Nat.mul_pos hA3_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by clear * - hp4_lo; omega)))
  -- Lifting smallness bounds
  have hp1_small : 30 * p1 < B :=
    bound_p1_small (p2 := p2) (p3 := p3) (p4 := p4) hB_ge hp1_ge1 ha1
      (by clear * - hp12; omega) ha2 (by clear * - hp23; omega) ha3 (by clear * - hp34; omega) ha4
      (by rw [hn_def, hA3_def, hA2_def, hA1_def]) hn_lt
  have hp2_small : 30 * p2 < A1 :=
    bound_p2_small (p3 := p3) (p4 := p4) hA1_ge hp2_ge1 ha2
      (by clear * - hp23; omega) ha3 (by clear * - hp34; omega) ha4
      (by rw [hn_def, hA3_def, hA2_def]) hn_lt
  have hp3_small : 30 * p3 < A2 :=
    bound_p3_small (p4 := p4) hA2_ge hp3_ge1 ha3 (by clear * - hp34; omega) ha4
      (by rw [hn_def, hA3_def]) hn_lt
  have hp4_small : 30 * p4 < A3 :=
    bound_p4_small hA3_ge hp4_ge1 ha4 hn_def hn_lt
  -- Excess Δ and 10 * Δ < n
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := sum_divisors_gt_of_abundant hWeird.1
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_ratio : 10 * Delta < n := by
    have hsig_lt : 10 * (∑ d ∈ n.divisors, d) < 21 * n := by
      rw [hsign, hn_raw]; dsimp only [sA3, sA2, sA1, sB]
      exact bound_delta_ratio hp1_lo hp2_lo hp3_lo hp4_lo
    dsimp only [Delta]; clear * - hsig_lt hab_n; omega
  -- Case 1: Δ ≥ 23 — closed 100% symbolically from single 14-divisor seed properDivs2025!
  by_cases hDelta_ge : 23 ≤ Delta
  · obtain ⟨T, hT_sub, hT_sum⟩ :=
      lift_all_symbolic he23 he37 ha1 ha2 ha3 ha4 hp1_p hp2_p hp3_p hp4_p
        hp1_lo hp12 hp23 hp34 hn_raw hp1_small hp2_small hp3_small hp4_small hDelta_ge hDelta_ratio
    exact not_weird_of_excess_subset hn_pos hWeird T hT_sub hT_sum
  -- Case 2: Δ < 23 — first show at most two of (a1, a2, a3, a4) are ≥ 2 => 4 ∣ σ(n) => Δ % 4 = 2
  have hp1p : 197 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos hp1_ge1 ha1)
  have hp2p : 199 ≤ p2 ^ a2 := le_trans hp2_lo (le_pow_of_pos hp2_ge1 ha2)
  have hp3p : 201 ≤ p3 ^ a3 := le_trans hp3_lo (le_pow_of_pos hp3_ge1 ha3)
  have hp4p : 203 ≤ p4 ^ a4 := le_trans hp4_lo (le_pow_of_pos hp4_ge1 ha4)
  have hpow_197 : ∀ {a b c d : ℕ}, 197 ≤ a → 197 ≤ b → 197 ≤ c → 197 ≤ d →
      ∀ {x y z w : ℕ}, 7 ≤ x + y + z + w → LIMIT ≤ B * a ^ x * b ^ y * c ^ z * d ^ w :=
    fun {a b c d} ha hb hc hd {x y z w} hsum => by
      calc LIMIT ≤ 1723275 * 197 ^ 7 := by norm_num [LIMIT]
        _ ≤ B * 197 ^ (x + y + z + w) := Nat.mul_le_mul hB_ge (Nat.pow_le_pow_right (by decide) hsum)
        _ = B * 197 ^ x * 197 ^ y * 197 ^ z * 197 ^ w := by simp only [pow_add]; ring
        _ ≤ B * a ^ x * b ^ y * c ^ z * d ^ w := by
          have := Nat.pow_le_pow_left ha x; have := Nat.pow_le_pow_left hb y
          have := Nat.pow_le_pow_left hc z; have := Nat.pow_le_pow_left hd w; gcongr
  have ha_sum_le6 : a1 + a2 + a3 + a4 ≤ 6 := by
    by_contra hgt
    have hbig : LIMIT ≤ n := by
      rw [hn_def, hA3_def, hA2_def, hA1_def]
      exact hpow_197 hp1_lo hp2_197 hp3_197 hp4_197 (by clear * - hgt; omega)
    exact Nat.not_lt_of_ge hbig hn_lt
  have h2_of_1 : ∀ {p a : ℕ}, Odd p → a = 1 → 2 ∣ sigmaPE p a := fun {p a} ho ha => by
    subst ha; rcases ho with ⟨k, hk⟩
    exact ⟨k + 1, by simp [sigmaPE]; clear * - hk; omega⟩
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    have hpair1 : (a1 = 1 ∧ a2 = 1) ∨ (a1 = 1 ∧ a3 = 1) ∨ (a1 = 1 ∧ a4 = 1) ∨
        (a2 = 1 ∧ a3 = 1) ∨ (a2 = 1 ∧ a4 = 1) ∨ (a3 = 1 ∧ a4 = 1) := by
      clear * - ha1 ha2 ha3 ha4 ha_sum_le6; omega
    rw [hsign]; dsimp only [sA3, sA2, sA1]
    rcases hpair1 with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h1, h4⟩ | ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
    · rcases h2_of_1 hp1_odd h1 with ⟨k1, hk1⟩; rcases h2_of_1 hp2_odd h2 with ⟨k2, hk2⟩
      exact ⟨sB * k1 * k2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hk1, hk2]; ring⟩
    · rcases h2_of_1 hp1_odd h1 with ⟨k1, hk1⟩; rcases h2_of_1 hp3_odd h3 with ⟨k3, hk3⟩
      exact ⟨sB * k1 * sigmaPE p2 a2 * k3 * sigmaPE p4 a4, by rw [hk1, hk3]; ring⟩
    · rcases h2_of_1 hp1_odd h1 with ⟨k1, hk1⟩; rcases h2_of_1 hp4_odd h4 with ⟨k4, hk4⟩
      exact ⟨sB * k1 * sigmaPE p2 a2 * sigmaPE p3 a3 * k4, by rw [hk1, hk4]; ring⟩
    · rcases h2_of_1 hp2_odd h2 with ⟨k2, hk2⟩; rcases h2_of_1 hp3_odd h3 with ⟨k3, hk3⟩
      exact ⟨sB * sigmaPE p1 a1 * k2 * k3 * sigmaPE p4 a4, by rw [hk2, hk3]; ring⟩
    · rcases h2_of_1 hp2_odd h2 with ⟨k2, hk2⟩; rcases h2_of_1 hp4_odd h4 with ⟨k4, hk4⟩
      exact ⟨sB * sigmaPE p1 a1 * k2 * sigmaPE p3 a3 * k4, by rw [hk2, hk4]; ring⟩
    · rcases h2_of_1 hp3_odd h3 with ⟨k3, hk3⟩; rcases h2_of_1 hp4_odd h4 with ⟨k4, hk4⟩
      exact ⟨sB * sigmaPE p1 a1 * sigmaPE p2 a2 * k3 * k4, by rw [hk3, hk4]; ring⟩
  have hn_odd : Odd n := by
    rw [hn_raw]
    exact ((((((Odd.mul (⟨1012, rfl⟩ : Odd 2025) (Odd.pow ⟨11, rfl⟩)).mul (Odd.pow ⟨18, rfl⟩)).mul
      (Odd.pow hp1_odd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd))
  have hDelta_mod4 : Delta % 4 = 2 := by
    rcases h4_sig with ⟨ks, hks⟩; rcases hn_odd with ⟨ko, hko⟩
    dsimp only [Delta]; clear * - hab_n hks hko; omega
  -- Explicit two-divisor witnesses from 2025 ∣ n close Δ ∈ {6, 10, 14, 18}
  have h2025_n : 2025 ∣ n := by
    rw [hn_raw]; exact ⟨23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
  have hn_ge2025 : 2025 < n := by
    rw [hn_def, hA3_def, hA2_def, hA1_def]
    have : 1723275 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc 1723275 ≤ B := hB_ge
        _ ≤ B * p1 ^ a1 := Nat.le_mul_of_pos_right _ (by clear * - hp1p; omega)
        _ ≤ B * p1 ^ a1 * p2 ^ a2 := Nat.le_mul_of_pos_right _ (by clear * - hp2p; omega)
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.le_mul_of_pos_right _ (by clear * - hp3p; omega)
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := Nat.le_mul_of_pos_right _ (by clear * - hp4p; omega)
    clear * - this; omega
  have hdvd_2025 : ∀ d : ℕ, d ∣ 2025 → d ∣ n ∧ d < n := fun d hd =>
    ⟨dvd_trans hd h2025_n, lt_of_le_of_lt (Nat.le_of_dvd (by decide) hd) hn_ge2025⟩
  have hDelta_2_22 : Delta = 2 ∨ Delta = 22 := by
    have hcases : Delta = 2 ∨ Delta = 6 ∨ Delta = 10 ∨ Delta = 14 ∨ Delta = 18 ∨ Delta = 22 := by
      clear * - hDelta_ge hDelta_mod4; omega
    rcases hcases with h2 | h6 | h10 | h14 | h18 | h22
    · exact Or.inl h2
    · exact absurd (not_weird_of_two_divs hn_pos hWeird (by decide : 1 < 5)
        (hdvd_2025 1 (by decide)).1 (hdvd_2025 5 (by decide)).1
        (hdvd_2025 1 (by decide)).2 (hdvd_2025 5 (by decide)).2 (by change 1 + 5 = Delta; clear * - h6; omega)) id
    · exact absurd (not_weird_of_two_divs hn_pos hWeird (by decide : 1 < 9)
        (hdvd_2025 1 (by decide)).1 (hdvd_2025 9 (by decide)).1
        (hdvd_2025 1 (by decide)).2 (hdvd_2025 9 (by decide)).2 (by change 1 + 9 = Delta; clear * - h10; omega)) id
    · exact absurd (not_weird_of_two_divs hn_pos hWeird (by decide : 5 < 9)
        (hdvd_2025 5 (by decide)).1 (hdvd_2025 9 (by decide)).1
        (hdvd_2025 5 (by decide)).2 (hdvd_2025 9 (by decide)).2 (by change 5 + 9 = Delta; clear * - h14; omega)) id
    · exact absurd (not_weird_of_two_divs hn_pos hWeird (by decide : 3 < 15)
        (hdvd_2025 3 (by decide)).1 (hdvd_2025 15 (by decide)).1
        (hdvd_2025 3 (by decide)).2 (hdvd_2025 15 (by decide)).2 (by change 3 + 15 = Delta; clear * - h18; omega)) id
    · exact Or.inr h22
  -- From Δ ∈ {2, 22}, 3, 5, 23, 37 ∤ σ(n)
  have hndvd_sig : ∀ {q : ℕ}, q ∣ n → 2 % q ≠ 0 → 22 % q ≠ 0 → ¬ (q ∣ ∑ d ∈ n.divisors, d) :=
    fun {q} hqn h2q h22q hqs => by
      rcases hqn with ⟨k1, hk1⟩; rcases hqs with ⟨k2, hk2⟩
      have hdvdD : q ∣ Delta := by
        refine ⟨k2 - 2 * k1, ?_⟩
        dsimp only [Delta]
        have h2n : 2 * n = q * (2 * k1) := by rw [hk1]; ring
        rw [hk2, h2n, ← Nat.mul_sub]
      rcases hDelta_2_22 with h2 | h22
      · rw [h2] at hdvdD; exact h2q (Nat.mod_eq_zero_of_dvd hdvdD)
      · rw [h22] at hdvdD; exact h22q (Nat.mod_eq_zero_of_dvd hdvdD)
  have hnd3 := hndvd_sig (hdvd_2025 3 (by decide)).1 (by decide) (by decide)
  have hnd5 := hndvd_sig (hdvd_2025 5 (by decide)).1 (by decide) (by decide)
  have h23_n : 23 ∣ n := by
    rw [hn_raw]
    have h := dvd_pow_self 23 (Nat.pos_iff_ne_zero.mp he23)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _
  have h37_n : 37 ∣ n := by
    rw [hn_raw]
    have h := dvd_pow_self 37 (Nat.pos_iff_ne_zero.mp he37)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _
  have hnd23 := hndvd_sig h23_n (by decide) (by decide)
  have hnd37 := hndvd_sig h37_n (by decide) (by decide)
  -- Size + 3, 5 ∤ σ(n) force (e23, e37) ∈ {(2, 1), (4, 1)}!
  have he23_le5 : e23 ≤ 5 := by
    by_contra h; have h6 : 6 ≤ e23 := by clear * - h; omega
    have hbig : LIMIT ≤ n := by
      rw [hn_raw]
      have h23p : 23 ^ 6 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) h6
      have h37p : 37 ≤ 37 ^ e37 := le_pow_of_pos (by decide) he37
      calc LIMIT ≤ 2025 * 23 ^ 6 * 37 * 197 * 199 * 201 * 203 := by norm_num [LIMIT]
        _ ≤ 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by gcongr
    exact Nat.not_lt_of_ge hbig hn_lt
  have he37_le4 : e37 ≤ 4 := by
    by_contra h; have h5 : 5 ≤ e37 := by clear * - h; omega
    have hbig : LIMIT ≤ n := by
      rw [hn_raw]
      have h23p : 23 ≤ 23 ^ e23 := le_pow_of_pos (by decide) he23
      have h37p : 37 ^ 5 ≤ 37 ^ e37 := Nat.pow_le_pow_right (by decide) h5
      calc LIMIT ≤ 2025 * 23 * 37 ^ 5 * 197 * 199 * 201 * 203 := by norm_num [LIMIT]
        _ ≤ 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by gcongr
    exact Nat.not_lt_of_ge hbig hn_lt
  have hs23_dvd : sigmaPE 23 e23 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]; dsimp only [sA3, sA2, sA1, sB]
    exact ⟨3751 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have hs37_dvd : sigmaPE 37 e37 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]; dsimp only [sA3, sA2, sA1, sB]
    exact ⟨3751 * sigmaPE 23 e23 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have he23_cases : e23 = 2 ∨ e23 = 4 := by
    have hcases : e23 = 1 ∨ e23 = 2 ∨ e23 = 3 ∨ e23 = 4 ∨ e23 = 5 := by clear * - he23 he23_le5; omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 23 1) hs23_dvd) hnd3
    · exact Or.inl rfl
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 23 3) hs23_dvd) hnd3
    · exact Or.inr rfl
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 23 5) hs23_dvd) hnd3
  have he37_eq1 : e37 = 1 := by
    have hcases : e37 = 1 ∨ e37 = 2 ∨ e37 = 3 ∨ e37 = 4 := by clear * - he37 he37_le4; omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (dvd_trans (by decide : 3 ∣ sigmaPE 37 2) hs37_dvd) hnd3
    · exact absurd (dvd_trans (by decide : 5 ∣ sigmaPE 37 3) hs37_dvd) hnd5
    · have h23_ge2 : 2 ≤ e23 := by rcases he23_cases with h | h <;> omega
      have hbig : LIMIT ≤ n := by
        rw [hn_raw]
        have h23p : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) h23_ge2
        calc LIMIT ≤ 2025 * 23 ^ 2 * 37 ^ 4 * 197 * 199 * 201 * 203 := by norm_num [LIMIT]
          _ ≤ 2025 * 23 ^ e23 * 37 ^ 4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by gcongr
      exact absurd hbig (Nat.not_le_of_gt hn_lt)
  subst he37_eq1
  -- Common all-a_i=1 closure helper (works for BOTH e23=2 and e23=4!)
  have hAll1_close : ∀ {Bval sBval : ℕ}, B = Bval → sB = sBval →
      39635325 ≤ Bval → 3 ∣ Bval → 5 ∣ Bval → sBval % 3 = 2 →
      sBval * 728 * 734 * 740 * 746 ≤ 2 * Bval * 727 * 733 * 739 * 745 →
      checkP1Blks Bval sBval 3 7 = true → checkP1Blks Bval sBval 15 10 = true →
      a1 = 1 → a2 = 1 → a3 = 1 → a4 = 1 → False :=
    fun {Bval sBval} hBv hsBv hBge h3B h5B hsBm3 hcut hlo hhi ha1e ha2e ha3e ha4e => by
      subst ha1e; subst ha2e; subst ha3e; subst ha4e
      have hn_eq : n = Bval * p1 * p2 * p3 * p4 := by
        rw [hn_def, hA3_def, hA2_def, hA1_def, hBv]; ring
      have hsig_eq : ∑ d ∈ n.divisors, d = sBval * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
        rw [hsign]; dsimp only [sA3, sA2, sA1]; rw [hsBv]
        have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
        have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
        have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
        have hs4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
        rw [hs1, hs2, hs3, hs4]
      have hA1_lt_n : A1 < n := by
        rw [hn_def, hA3_def, hA2_def]
        have hgt1 : 1 < p2 ^ 1 * p3 ^ 1 * p4 ^ 1 := by
          simp only [pow_one]
          calc 1 < 199 * 201 * 203 := by decide
            _ ≤ p2 * p3 * p4 := by gcongr
        have : A1 * (p2 ^ 1 * p3 ^ 1 * p4 ^ 1) = A1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1 := by ring
        rw [← this]; exact lt_mul_of_one_lt_right (by clear * - hA1_ge; omega) hgt1
      have hA2_lt_n : A2 < n := by
        rw [hn_def, hA3_def]
        have hgt1 : 1 < p3 ^ 1 * p4 ^ 1 := by
          simp only [pow_one]
          calc 1 < 201 * 203 := by decide
            _ ≤ p3 * p4 := by gcongr
        have : A2 * (p3 ^ 1 * p4 ^ 1) = A2 * p3 ^ 1 * p4 ^ 1 := by ring
        rw [← this]; exact lt_mul_of_one_lt_right (by clear * - hA2_ge; omega) hgt1
      have hA3_lt_n : A3 < n := by
        rw [hn_def]; exact lt_mul_of_one_lt_right hA3_pos (by clear * - hp4_lo; simp; omega)
      have hA1_def' : sBval * (p1 + 1) < 2 * (Bval * p1) := by
        have hdvd : A1 ∣ n := by rw [hn_def, hA3_def, hA2_def]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right A1 _) _) _
        have hd := sum_divisors_lt_of_deficient (hDef A1 (Nat.mem_properDivisors.mpr ⟨hdvd, hA1_lt_n⟩))
        rw [hsigA1] at hd; dsimp only [sA1, A1] at hd; rw [hBv, hsBv, pow_one] at hd
        have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
        rwa [hs1] at hd
      have hA2_def' : sBval * (p1 + 1) * (p2 + 1) < 2 * (Bval * p1 * p2) := by
        have hdvd : A2 ∣ n := by rw [hn_def, hA3_def]; exact dvd_mul_of_dvd_left (dvd_mul_right A2 _) _
        have hd := sum_divisors_lt_of_deficient (hDef A2 (Nat.mem_properDivisors.mpr ⟨hdvd, hA2_lt_n⟩))
        rw [hsigA2] at hd; dsimp only [sA2, sA1, A2, A1] at hd; rw [hBv, hsBv, pow_one, pow_one] at hd
        have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
        have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
        rwa [hs1, hs2] at hd
      have hA3_def' : (sBval * (p1 + 1) * (p2 + 1)) * (p3 + 1) < 2 * (Bval * p1 * p2 * p3) := by
        have hdvd : A3 ∣ n := by rw [hn_def]; exact dvd_mul_right A3 _
        have hd := sum_divisors_lt_of_deficient (hDef A3 (Nat.mem_properDivisors.mpr ⟨hdvd, hA3_lt_n⟩))
        rw [hsigA3] at hd; dsimp only [sA3, sA2, sA1, A3, A2, A1] at hd
        rw [hBv, hsBv, pow_one, pow_one, pow_one] at hd
        have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
        have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
        have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
        rwa [hs1, hs2, hs3] at hd
      exact caseA_false hBge h3B h5B hsBm3 hcut hlo hhi
        hp1_p hp1_odd hp1_lo hp2_p hp2_odd hp12 hp3_p hp3_odd hp23 hp4_p hp4_odd hp34
        hn_eq hn_lt hsig_eq hab_n hDelta_2_22 hnd3 hnd5 hnd23 hnd37 hA1_def' hA2_def' hA3_def'
  rcases he23_cases with rfl | rfl
  · -- Prefix (e23 = 2, e37 = 1): B = 39,635,325, sB = 78,823,514
    have hB_val : B = 39635325 := by dsimp only [B]; decide
    have hsB_val : sB = 78823514 := by dsimp only [sB]; decide
    have ha_sum_le5 : a1 + a2 + a3 + a4 ≤ 5 := by
      by_contra hgt
      have hbig : LIMIT ≤ n := by
        rw [hn_def, hA3_def, hA2_def, hA1_def, hB_val]
        calc LIMIT ≤ 39635325 * 197 ^ 6 := by norm_num [LIMIT]
          _ ≤ 39635325 * 197 ^ (a1 + a2 + a3 + a4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega))
          _ = 39635325 * 197 ^ a1 * 197 ^ a2 * 197 ^ a3 * 197 ^ a4 := by simp only [pow_add]; ring
          _ ≤ 39635325 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
            have := Nat.pow_le_pow_left hp1_lo a1; have := Nat.pow_le_pow_left hp2_197 a2
            have := Nat.pow_le_pow_left hp3_197 a3; have := Nat.pow_le_pow_left hp4_197 a4; gcongr
      exact Nat.not_lt_of_ge hbig hn_lt
    by_cases ha_all1 : a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1
    · exact hAll1_close hB_val hsB_val (le_refl _) (by decide) (by decide) (by decide)
        (by decide) b21_lo_ok b21_hi_ok ha_all1.1 ha_all1.2.1 ha_all1.2.2.1 ha_all1.2.2.2
    · -- Case B: exactly one a_i = 2, the other three equal 1
      have hdef_sub : ∀ {q r1 r2 : ℕ}, q.Prime → r1.Prime → r2.Prime →
          197 ≤ q → 197 ≤ r1 → 197 ≤ r2 → q ≠ r1 → q ≠ r2 → r1 ≠ r2 →
          B * q * q ∣ n → B * q * q < n →
          B * q * q * r1 ∣ n → B * q * q * r1 < n →
          B * q * q * r1 * r2 ∣ n → B * q * q * r1 * r2 < n →
          78823514 * (q * q + q + 1) < 2 * (39635325 * q * q) ∧
          (78823514 * (q * q + q + 1)) * (r1 + 1) < 2 * (39635325 * q * q * r1) ∧
          ((78823514 * (q * q + q + 1)) * (r1 + 1)) * (r2 + 1) < 2 * (39635325 * q * q * r1 * r2) :=
        fun {q r1 r2} hqp hr1p hr2p hqlo hr1lo hr2lo hne1 hne2 hne12 hd0 hl0 hd1 hl1 hd2 hl2 => by
          have hcopB_pow : ∀ {p d : ℕ}, p.Prime → 197 ≤ p → B.Coprime (p ^ d) := fun {p d} hpp hplo =>
            ((hcop_2025 hpp (by clear * - hplo; omega)).mul_left
              (hcop_pow hp23_c hpp (by clear * - hplo; omega))).mul_left
              (hcop_pow hp37_c hpp (by clear * - hplo; omega))
          have hcopB_1 : ∀ {p : ℕ}, p.Prime → 197 ≤ p → B.Coprime p := fun {p} hpp hplo => by
            simpa using hcopB_pow (d := 1) hpp hplo
          have hcop_ne : ∀ {x y : ℕ}, x.Prime → y.Prime → x ≠ y → x.Coprime y := fun {x y} hx hy hne =>
            hx.coprime_iff_not_dvd.mpr fun h => by
              rcases (Nat.dvd_prime hy).mp h with h1 | heq
              · exact hx.ne_one h1
              · exact hne heq
          have hcopBq : B.Coprime (q ^ 2) := hcopB_pow hqp hqlo
          have hcop_q2_r1 : (q ^ 2).Coprime r1 := (hcop_ne hqp hr1p hne1).pow_left 2
          have hcop_q2_r2 : (q ^ 2).Coprime r2 := (hcop_ne hqp hr2p hne2).pow_left 2
          have hcop_all1 : (B * q ^ 2).Coprime r1 := (hcopB_1 hr1p hr1lo).mul_left hcop_q2_r1
          have hcop_all2 : (B * q ^ 2 * r1).Coprime r2 :=
            ((hcopB_1 hr2p hr2lo).mul_left hcop_q2_r2).mul_left (hcop_ne hr1p hr2p hne12)
          have hsq : sigmaPE q 2 = q * q + q + 1 := by simp [sigmaPE]; ring
          have hsr1 : ∑ d ∈ r1.divisors, d = r1 + 1 := by simpa [sigmaPE, add_comm] using sum_divisors_prime_pow hr1p 1
          have hsr2 : ∑ d ∈ r2.divisors, d = r2 + 1 := by simpa [sigmaPE, add_comm] using sum_divisors_prime_pow hr2p 1
          have h0 : 78823514 * (q * q + q + 1) < 2 * (39635325 * q * q) := by
            have hd := sum_divisors_lt_of_deficient (hDef (B * q * q) (Nat.mem_properDivisors.mpr ⟨hd0, hl0⟩))
            have heq : B * q * q = B * q ^ 2 := by ring
            rw [heq, sum_divisors_mul_coprime hcopBq, hsigB, sum_divisors_prime_pow hqp 2, hB_val, hsB_val, hsq] at hd
            simpa [sq, mul_assoc] using hd
          have h1 : (78823514 * (q * q + q + 1)) * (r1 + 1) < 2 * (39635325 * q * q * r1) := by
            have hd := sum_divisors_lt_of_deficient (hDef (B * q * q * r1) (Nat.mem_properDivisors.mpr ⟨hd1, hl1⟩))
            have heq : B * q * q * r1 = B * q ^ 2 * r1 := by ring
            rw [heq, sum_divisors_mul_coprime hcop_all1, sum_divisors_mul_coprime hcopBq, hsigB,
              sum_divisors_prime_pow hqp 2, hsr1, hB_val, hsB_val, hsq] at hd
            simpa [sq, mul_assoc] using hd
          have h2 : ((78823514 * (q * q + q + 1)) * (r1 + 1)) * (r2 + 1) < 2 * (39635325 * q * q * r1 * r2) := by
            have hd := sum_divisors_lt_of_deficient (hDef (B * q * q * r1 * r2) (Nat.mem_properDivisors.mpr ⟨hd2, hl2⟩))
            have heq : B * q * q * r1 * r2 = B * q ^ 2 * r1 * r2 := by ring
            rw [heq, sum_divisors_mul_coprime hcop_all2, sum_divisors_mul_coprime hcop_all1,
              sum_divisors_mul_coprime hcopBq, hsigB, sum_divisors_prime_pow hqp 2, hsr1, hsr2, hB_val, hsB_val, hsq] at hd
            simpa [sq, mul_assoc] using hd
          exact ⟨h0, h1, h2⟩
      have hcaseB : (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨ (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
          (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨ (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) := by
        clear * - ha1 ha2 ha3 ha4 ha_sum_le5 ha_all1; omega
      have hsig_pe1 : ∀ p : ℕ, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
      have hsig_pe2 : ∀ p : ℕ, sigmaPE p 2 = p * p + p + 1 := fun p => by simp [sigmaPE]; ring
      rcases hcaseB with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hne1 : p1 ≠ p2 := by clear * - hp12; omega
        have hne2 : p1 ≠ p3 := by clear * - hp12 hp23; omega
        have hne12 : p2 ≠ p3 := by clear * - hp23; omega
        have hposB : 0 < B * p1 * p1 := Nat.mul_pos (Nat.mul_pos (by clear * - hB_ge; omega) (by clear * - hp1_lo; omega)) (by clear * - hp1_lo; omega)
        obtain ⟨hd0, hd1, hd2⟩ := hdef_sub hp1_p hp2_p hp3_p hp1_lo hp2_197 hp3_197 hne1 hne2 hne12
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p2 * p3 * p4, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 2 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1 = (B * p1 * p1) * (p2 * p3 * p4) by ring]
              exact lt_mul_of_one_lt_right hposB (by calc 1 < 199 * 201 * 203 := by decide
                                                          _ ≤ p2 * p3 * p4 := by gcongr))
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p3 * p4, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 2 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1 = (B * p1 * p1 * p2) * (p3 * p4) by ring]
              exact lt_mul_of_one_lt_right (Nat.mul_pos hposB (by clear * - hp2_lo; omega)) (by calc 1 < 201 * 203 := by decide
                                                                                                   _ ≤ p3 * p4 := by gcongr))
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p4, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 2 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1 = (B * p1 * p1 * p2 * p3) * p4 by ring]
              exact lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos hposB (by clear * - hp2_lo; omega)) (by clear * - hp3_lo; omega)) (by clear * - hp4_lo; omega))
        exact caseB_false hp1_p hp1_odd hp1_lo hp2_p hp2_odd hp2_197 hp3_p hp3_odd hp23 hp4_p hp4_odd hp34
          (by rw [hn_def, hA3_def, hA2_def, hA1_def, hB_val]; ring) hn_lt
          (by rw [hsign]; dsimp only [sA3, sA2, sA1]; rw [hsB_val, hsig_pe2, hsig_pe1, hsig_pe1, hsig_pe1])
          hab_n hDelta_2_22 hnd3 hnd5 hnd23 hnd37 hd0 hd1 hd2
      · have hne1 : p2 ≠ p1 := by clear * - hp12; omega
        have hne2 : p2 ≠ p3 := by clear * - hp23; omega
        have hne12 : p1 ≠ p3 := by clear * - hp12 hp23; omega
        have hposB : 0 < B * p2 * p2 := Nat.mul_pos (Nat.mul_pos (by clear * - hB_ge; omega) (by clear * - hp2_lo; omega)) (by clear * - hp2_lo; omega)
        obtain ⟨hd0, hd1, hd2⟩ := hdef_sub hp2_p hp1_p hp3_p hp2_197 hp1_lo hp3_197 hne1 hne2 hne12
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p1 * p3 * p4, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 1 * p2 ^ 2 * p3 ^ 1 * p4 ^ 1 = (B * p2 * p2) * (p1 * p3 * p4) by ring]
              exact lt_mul_of_one_lt_right hposB (by calc 1 < 197 * 201 * 203 := by decide
                                                          _ ≤ p1 * p3 * p4 := by gcongr))
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p3 * p4, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 1 * p2 ^ 2 * p3 ^ 1 * p4 ^ 1 = (B * p2 * p2 * p1) * (p3 * p4) by ring]
              exact lt_mul_of_one_lt_right (Nat.mul_pos hposB (by clear * - hp1_lo; omega)) (by calc 1 < 201 * 203 := by decide
                                                                                                   _ ≤ p3 * p4 := by gcongr))
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p4, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 1 * p2 ^ 2 * p3 ^ 1 * p4 ^ 1 = (B * p2 * p2 * p1 * p3) * p4 by ring]
              exact lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos hposB (by clear * - hp1_lo; omega)) (by clear * - hp3_lo; omega)) (by clear * - hp4_lo; omega))
        exact caseB_false hp2_p hp2_odd hp2_197 hp1_p hp1_odd hp1_lo hp3_p hp3_odd (by clear * - hp12 hp23; omega) hp4_p hp4_odd hp34
          (by rw [hn_def, hA3_def, hA2_def, hA1_def, hB_val]; ring) hn_lt
          (by rw [hsign]; dsimp only [sA3, sA2, sA1]; rw [hsB_val, hsig_pe2, hsig_pe1, hsig_pe1, hsig_pe1]; ring)
          hab_n hDelta_2_22 hnd3 hnd5 hnd23 hnd37 hd0 hd1 hd2
      · have hne1 : p3 ≠ p1 := by clear * - hp12 hp23; omega
        have hne2 : p3 ≠ p2 := by clear * - hp23; omega
        have hne12 : p1 ≠ p2 := by clear * - hp12; omega
        have hposB : 0 < B * p3 * p3 := Nat.mul_pos (Nat.mul_pos (by clear * - hB_ge; omega) (by clear * - hp3_lo; omega)) (by clear * - hp3_lo; omega)
        obtain ⟨hd0, hd1, hd2⟩ := hdef_sub hp3_p hp1_p hp2_p hp3_197 hp1_lo hp2_197 hne1 hne2 hne12
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p1 * p2 * p4, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 1 * p2 ^ 1 * p3 ^ 2 * p4 ^ 1 = (B * p3 * p3) * (p1 * p2 * p4) by ring]
              exact lt_mul_of_one_lt_right hposB (by calc 1 < 197 * 199 * 203 := by decide
                                                          _ ≤ p1 * p2 * p4 := by gcongr))
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p2 * p4, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 1 * p2 ^ 1 * p3 ^ 2 * p4 ^ 1 = (B * p3 * p3 * p1) * (p2 * p4) by ring]
              exact lt_mul_of_one_lt_right (Nat.mul_pos hposB (by clear * - hp1_lo; omega)) (by calc 1 < 199 * 203 := by decide
                                                                                                   _ ≤ p2 * p4 := by gcongr))
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p4, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 1 * p2 ^ 1 * p3 ^ 2 * p4 ^ 1 = (B * p3 * p3 * p1 * p2) * p4 by ring]
              exact lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos hposB (by clear * - hp1_lo; omega)) (by clear * - hp2_lo; omega)) (by clear * - hp4_lo; omega))
        exact caseB_false hp3_p hp3_odd hp3_197 hp1_p hp1_odd hp1_lo hp2_p hp2_odd hp12 hp4_p hp4_odd (by clear * - hp23 hp34; omega)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def, hB_val]; ring) hn_lt
          (by rw [hsign]; dsimp only [sA3, sA2, sA1]; rw [hsB_val, hsig_pe2, hsig_pe1, hsig_pe1, hsig_pe1]; ring)
          hab_n hDelta_2_22 hnd3 hnd5 hnd23 hnd37 hd0 hd1 hd2
      · have hne1 : p4 ≠ p1 := by clear * - hp12 hp23 hp34; omega
        have hne2 : p4 ≠ p2 := by clear * - hp23 hp34; omega
        have hne12 : p1 ≠ p2 := by clear * - hp12; omega
        have hposB : 0 < B * p4 * p4 := Nat.mul_pos (Nat.mul_pos (by clear * - hB_ge; omega) (by clear * - hp4_lo; omega)) (by clear * - hp4_lo; omega)
        obtain ⟨hd0, hd1, hd2⟩ := hdef_sub hp4_p hp1_p hp2_p hp4_197 hp1_lo hp2_197 hne1 hne2 hne12
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p1 * p2 * p3, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 2 = (B * p4 * p4) * (p1 * p2 * p3) by ring]
              exact lt_mul_of_one_lt_right hposB (by calc 1 < 197 * 199 * 201 := by decide
                                                          _ ≤ p1 * p2 * p3 := by gcongr))
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p2 * p3, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 2 = (B * p4 * p4 * p1) * (p2 * p3) by ring]
              exact lt_mul_of_one_lt_right (Nat.mul_pos hposB (by clear * - hp1_lo; omega)) (by calc 1 < 199 * 201 := by decide
                                                                                                   _ ≤ p2 * p3 := by gcongr))
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; exact ⟨p3, by ring⟩)
          (by rw [hn_def, hA3_def, hA2_def, hA1_def]; rw [show B * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 2 = (B * p4 * p4 * p1 * p2) * p3 by ring]
              exact lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos hposB (by clear * - hp1_lo; omega)) (by clear * - hp2_lo; omega)) (by clear * - hp3_lo; omega))
        exact caseB_false hp4_p hp4_odd hp4_197 hp1_p hp1_odd hp1_lo hp2_p hp2_odd hp12 hp3_p hp3_odd hp23
          (by rw [hn_def, hA3_def, hA2_def, hA1_def, hB_val]; ring) hn_lt
          (by rw [hsign]; dsimp only [sA3, sA2, sA1]; rw [hsB_val, hsig_pe2, hsig_pe1, hsig_pe1, hsig_pe1]; ring)
          hab_n hDelta_2_22 hnd3 hnd5 hnd23 hnd37 hd0 hd1 hd2
  · -- Prefix (e23 = 4, e37 = 1): B = 20,967,086,925, sB = 41,701,059,818; size forces all a_i = 1!
    have hB_val : B = 20967086925 := by dsimp only [B]; decide
    have hsB_val : sB = 41701059818 := by dsimp only [sB]; decide
    have ha_sum_le4 : a1 + a2 + a3 + a4 ≤ 4 := by
      by_contra hgt
      have hbig : LIMIT ≤ n := by
        rw [hn_def, hA3_def, hA2_def, hA1_def, hB_val]
        calc LIMIT ≤ 20967086925 * 197 ^ 5 := by norm_num [LIMIT]
          _ ≤ 20967086925 * 197 ^ (a1 + a2 + a3 + a4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega))
          _ = 20967086925 * 197 ^ a1 * 197 ^ a2 * 197 ^ a3 * 197 ^ a4 := by simp only [pow_add]; ring
          _ ≤ 20967086925 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
            have := Nat.pow_le_pow_left hp1_lo a1; have := Nat.pow_le_pow_left hp2_197 a2
            have := Nat.pow_le_pow_left hp3_197 a3; have := Nat.pow_le_pow_left hp4_197 a4; gcongr
      exact Nat.not_lt_of_ge hbig hn_lt
    exact hAll1_close hB_val hsB_val (by decide) (by decide) (by decide) (by decide)
      (by decide) b41_lo_ok b41_hi_ok
      (by clear * - ha1 ha2 ha3 ha4 ha_sum_le4; omega)
      (by clear * - ha1 ha2 ha3 ha4 ha_sum_le4; omega)
      (by clear * - ha1 ha2 ha3 ha4 ha_sum_le4; omega)
      (by clear * - ha1 ha2 ha3 ha4 ha_sum_le4; omega)

end Erdos470Cutoff195H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro xs ys hcond hpair n hn_lt hWeird hDef
  clear hpair
  rcases hcond with ⟨hxs, hys_fold, hys_len⟩
  cases hxs with | cons h3 hxs =>
  cases hxs with | cons h5 hxs =>
  cases hxs with | cons h23 hxs =>
  cases hxs with | cons h37 hxs =>
  cases hxs with | nil =>
  rename_i x3 x5 x23 x37
  rcases x3 with ⟨q3, e3⟩
  rcases x5 with ⟨q5, e5⟩
  rcases x23 with ⟨q23, e23⟩
  rcases x37 with ⟨q37, e37⟩
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only at h3 h5 h23 h37 hys_fold
    rcases h3 with ⟨_, hp3, _, he3⟩
    rcases h5 with ⟨_, hp5, _, he5⟩
    rcases h23 with ⟨_, hp23, he23, _⟩
    rcases h37 with ⟨_, hp37, he37, _⟩
    have he3_eq : 4 = e3 := he3 rfl
    have he5_eq : 2 = e5 := he5 rfl
    rcases hp3 with rfl; rcases hp5 with rfl; rcases hp23 with rfl; rcases hp37 with rfl
    rcases he3_eq with rfl; rcases he5_eq with rfl
    rcases hys_fold with ⟨hp1_lo, _, hp1_p, hp1_odd, ha1, hp12, _, hp2_p, hp2_odd, ha2,
      hp23, _, hp3_p, hp3_odd, ha3, hp34, _, hp4_p, hp4_odd, ha4, _⟩
    have hn_def :
        n = 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      have h2025 : (3 : ℕ) ^ 4 * 5 ^ 2 = 2025 := by decide
      calc 3 ^ 4 * (5 ^ 2 * (23 ^ e23 * (37 ^ e37 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))))))
          = (3 ^ 4 * 5 ^ 2) * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
        _ = 2025 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [h2025]
    exact Erdos470Cutoff195H2.box_false he23 he37
      hp1_p hp1_odd hp1_lo ha1 hp2_p hp2_odd hp12 ha2 hp3_p hp3_odd hp23 ha3 hp4_p hp4_odd hp34 ha4
      hn_def hn_lt hWeird hDef
  · simp at hys_len
