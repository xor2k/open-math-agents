import OMAStatements.S_mo_454384
import Mathlib.Tactic

namespace OMA.S_mo_454384.Helper

private lemma not_dvd_pow_of_isPrime {p a : ℕ} (hp : isPrime p) (hpa : ¬ p ∣ a) :
    ∀ k : ℕ, ¬ p ∣ a ^ k := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero]
    intro h
    have : p ≤ 1 := Nat.le_of_dvd Nat.one_pos h
    have : 2 ≤ p := hp.1
    omega
  | succ k ih =>
    rw [pow_succ]
    intro h
    rcases hp.2 (a ^ k) a h with h1 | h2
    · exact ih h1
    · exact hpa h2

private lemma not_dvd_prime_pow_mul {p a b : ℕ} (hp : isPrime p) (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b) :
    ∀ k l : ℕ, ¬ p ∣ a ^ k * b ^ l := by
  intro k l h
  rcases hp.2 (a ^ k) (b ^ l) h with h1 | h2
  · exact not_dvd_pow_of_isPrime hp hpa k h1
  · exact not_dvd_pow_of_isPrime hp hpb l h2

private lemma hasPadicVal_add_pow_mul {p : ℕ} {x y : ℤ} {d M : ℕ}
    (hx : hasPadicVal p x d) (hdM : d + 1 ≤ M) :
    hasPadicVal p (x + (p : ℤ) ^ M * y) d := by
  constructor
  · have h1 : (p : ℤ) ^ d ∣ (p : ℤ) ^ M := pow_dvd_pow (p : ℤ) (by omega)
    exact dvd_add hx.1 (dvd_mul_of_dvd_left h1 y)
  · intro h
    have h1 : (p : ℤ) ^ (d + 1) ∣ (p : ℤ) ^ M := pow_dvd_pow (p : ℤ) hdM
    have h2 : (p : ℤ) ^ (d + 1) ∣ (p : ℤ) ^ M * y := dvd_mul_of_dvd_left h1 y
    have h3 : (p : ℤ) ^ (d + 1) ∣ (x + (p : ℤ) ^ M * y) - (p : ℤ) ^ M * y := dvd_sub h h2
    rw [add_sub_cancel_right] at h3
    exact hx.2 h3

private lemma part1 :
    ∀ (i : ℤ) (vN vD : ℕ), i ≤ (vN : ℤ) - (vD : ℤ) →
      multCompOrder vN vD ≤ neronCompactBound i ∧
      (∀ c : ℤ, c ≤ 4 → c ≤ neronCompactBound i) := by
  intro i vN vD hi
  unfold multCompOrder neronCompactBound
  constructor
  · exact max_le (le_max_of_le_left (by omega)) (le_max_of_le_right (by omega))
  · intro c hc
    exact le_max_of_le_right hc

private lemma part2 :
    ∀ (p : ℕ), isPrime p → 5 ≤ p → ∀ (m : ℕ), 1 ≤ m →
      weierstrassDisc (-3) (2 + (p : ℤ) ^ m) = 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) ∧
      weierstrassDisc (-3) (2 + (p : ℤ) ^ m) ≠ 0 ∧
      hasPadicVal p (weierstrassDisc (-3) (2 + (p : ℤ) ^ m)) m ∧
      hasPadicVal p (jNum (-3)) 0 ∧
      multCompOrder 0 m = (m : ℤ) := by
  intro p hp hp5 m hm
  have hdisc : weierstrassDisc (-3) (2 + (p : ℤ) ^ m) = 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) := by
    unfold weierstrassDisc
    ring
  have hp_pos : (0 : ℤ) < (p : ℤ) := by positivity
  have hne : weierstrassDisc (-3) (2 + (p : ℤ) ^ m) ≠ 0 := by
    rw [hdisc]
    positivity
  refine ⟨hdisc, hne, ?_, ?_, ?_⟩
  · rw [hdisc]
    constructor
    · exact ⟨27 * (4 + (p : ℤ) ^ m), by ring⟩
    · intro h
      have h' : (p : ℤ) ^ m * (p : ℤ) ∣ (p : ℤ) ^ m * (27 * (4 + (p : ℤ) ^ m)) := by
        convert h using 1
        · rw [pow_succ]
        · ring
      have hpm_ne : (p : ℤ) ^ m ≠ 0 := pow_ne_zero m hp_pos.ne'
      have hdvd : (p : ℤ) ∣ 27 * (4 + (p : ℤ) ^ m) := (mul_dvd_mul_iff_left hpm_ne).mp h'
      have hdvd_nat : p ∣ 27 * (4 + p ^ m) := by
        have := Int.ofNat_dvd.mp (by exact_mod_cast hdvd : ((p : ℕ) : ℤ) ∣ ((27 * (4 + p ^ m) : ℕ) : ℤ))
        exact this
      rcases hp.2 27 (4 + p ^ m) hdvd_nat with h27 | h4p
      · have h27_eq : (27 : ℕ) = 3 ^ 3 * 2 ^ 0 := by norm_num
        rw [h27_eq] at h27
        have hp3 : ¬ p ∣ 3 := by intro h3; have := Nat.le_of_dvd (by norm_num) h3; omega
        have hp2 : ¬ p ∣ 2 := by intro h2; have := Nat.le_of_dvd (by norm_num) h2; omega
        exact not_dvd_prime_pow_mul hp hp3 hp2 3 0 h27
      · have hpm_dvd : p ∣ p ^ m := dvd_pow_self p (by omega)
        have h4_dvd : p ∣ 4 := (Nat.dvd_add_left hpm_dvd).mp h4p
        have := Nat.le_of_dvd (by norm_num) h4_dvd
        omega
  · constructor
    · simp only [pow_zero, one_dvd]
    · intro h
      have hj : jNum (-3) = -((2 ^ 8 * 3 ^ 6 : ℕ) : ℤ) := by
        unfold jNum
        norm_num
      rw [pow_one, hj, dvd_neg] at h
      have hdvd_nat : p ∣ 2 ^ 8 * 3 ^ 6 := Int.ofNat_dvd.mp h
      have hp2 : ¬ p ∣ 2 := by intro h2; have := Nat.le_of_dvd (by norm_num) h2; omega
      have hp3 : ¬ p ∣ 3 := by intro h3; have := Nat.le_of_dvd (by norm_num) h3; omega
      exact not_dvd_prime_pow_mul hp hp2 hp3 8 6 hdvd_nat
  · unfold multCompOrder
    simp only [Nat.cast_zero, sub_zero]
    exact max_eq_left (by omega)

private lemma part3 :
    ∀ (p : ℕ) (a₀ b₀ u v : ℤ) (d r M : ℕ),
      (hasPadicVal p (weierstrassDisc a₀ b₀) d → hasPadicVal p (jNum a₀) r →
        d + 1 ≤ M → r + 1 ≤ M →
        hasPadicVal p (weierstrassDisc (a₀ + (p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v)) d ∧
        hasPadicVal p (jNum (a₀ + (p : ℤ) ^ M * u)) r) ∧
      (hasPadicVal p (weierstrassDisc 0 b₀) d → d + 1 ≤ M →
        hasPadicVal p (weierstrassDisc ((p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v)) d ∧
        (p : ℤ) ^ (3 * M) ∣ jNum ((p : ℤ) ^ M * u) ∧
        d < 3 * M) := by
  intro p a₀ b₀ u v d r M
  constructor
  · intro hd hr hdM hrM
    constructor
    · have heq : weierstrassDisc (a₀ + (p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v) =
          weierstrassDisc a₀ b₀ + (p : ℤ) ^ M *
            (12 * a₀ ^ 2 * u + 12 * a₀ * ((p : ℤ) ^ M * u ^ 2) + 4 * ((p : ℤ) ^ M) ^ 2 * u ^ 3 +
             54 * b₀ * v + 27 * (p : ℤ) ^ M * v ^ 2) := by
        unfold weierstrassDisc
        ring
      rw [heq]
      exact hasPadicVal_add_pow_mul hd hdM
    · have heq : jNum (a₀ + (p : ℤ) ^ M * u) =
          jNum a₀ + (p : ℤ) ^ M *
            (20736 * a₀ ^ 2 * u + 20736 * a₀ * ((p : ℤ) ^ M * u ^ 2) +
             6912 * ((p : ℤ) ^ M) ^ 2 * u ^ 3) := by
        unfold jNum
        ring
      rw [heq]
      exact hasPadicVal_add_pow_mul hr hrM
  · intro hd hdM
    refine ⟨?_, ?_, by omega⟩
    · have heq : weierstrassDisc ((p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v) =
          weierstrassDisc 0 b₀ + (p : ℤ) ^ M *
            (4 * ((p : ℤ) ^ M) ^ 2 * u ^ 3 + 54 * b₀ * v + 27 * (p : ℤ) ^ M * v ^ 2) := by
        unfold weierstrassDisc
        ring
      rw [heq]
      exact hasPadicVal_add_pow_mul hd hdM
    · unfold jNum
      refine ⟨6912 * u ^ 3, ?_⟩
      ring

private lemma part4a :
    ∀ (m11 m12 m22 : ℤ), 0 < m11 → 0 < monodromyDet2 m11 m12 m22 →
      0 < m22 ∧
      1 ≤ monodromyDet2 m11 m12 m22 ∧
      monodromyDet2 m11 m12 m22 ≤ m11 * m22 ∧
      (monodromyDet2 m11 m12 m22 = m11 * m22 ↔ m12 = 0) ∧
      (∀ B : ℤ, m11 ≤ B → m22 ≤ B → monodromyDet2 m11 m12 m22 ≤ B ^ 2) := by
  intro m11 m12 m22 hm11 hdet
  unfold monodromyDet2 at hdet ⊢
  have hm22 : 0 < m22 := by nlinarith [sq_nonneg m12]
  refine ⟨hm22, by omega, by nlinarith [sq_nonneg m12], ?_, ?_⟩
  · constructor
    · intro h
      have hsq : m12 ^ 2 = 0 := by omega
      exact sq_eq_zero_iff.mp hsq
    · intro h
      rw [h]
      ring
  · intro B hB1 hB2
    nlinarith [sq_nonneg m12]

private lemma part4b :
    ∀ (m11 m12 m22 u11 u12 u21 u22 : ℤ),
      (u11 * u22 - u12 * u21 = 1 ∨ u11 * u22 - u12 * u21 = -1) →
      monodromyDet2 (cong11 m11 m12 m22 u11 u21)
        (cong12 m11 m12 m22 u11 u12 u21 u22)
        (cong22 m11 m12 m22 u12 u22) = monodromyDet2 m11 m12 m22 := by
  intro m11 m12 m22 u11 u12 u21 u22 hdet
  have hid :
      monodromyDet2 (cong11 m11 m12 m22 u11 u21)
        (cong12 m11 m12 m22 u11 u12 u21 u22)
        (cong22 m11 m12 m22 u12 u22) =
      (u11 * u22 - u12 * u21) ^ 2 * monodromyDet2 m11 m12 m22 := by
    unfold monodromyDet2 cong11 cong12 cong22
    ring
  rw [hid]
  rcases hdet with h | h <;> rw [h] <;> ring

private lemma part4c :
    ∀ m : ℤ, 1 ≤ m →
      monodromyDet2 m 0 m = m ^ 2 ∧
      monodromyDet2 m (m - 1) m = 2 * m - 1 ∧
      0 < monodromyDet2 m 0 m ∧
      0 < monodromyDet2 m (m - 1) m ∧
      (2 ≤ m → monodromyDet2 m (m - 1) m < monodromyDet2 m 0 m) := by
  intro m hm
  have hsplit : monodromyDet2 m 0 m = m ^ 2 := by
    unfold monodromyDet2
    ring
  have hcoupled : monodromyDet2 m (m - 1) m = 2 * m - 1 := by
    unfold monodromyDet2
    ring
  refine ⟨hsplit, hcoupled, ?_, ?_, ?_⟩
  · rw [hsplit]
    exact sq_pos_of_pos (by omega)
  · rw [hcoupled]
    omega
  · intro hm2
    rw [hsplit, hcoupled]
    have hsq : 0 < (m - 1) ^ 2 := sq_pos_of_pos (by omega)
    nlinarith only [hsq]

private lemma part4d :
    ∀ (g B : ℕ) (f : ℕ → ℕ), 1 ≤ B →
      (∀ k, k < g → 1 ≤ f k ∧ f k ≤ B) →
      1 ≤ prodNat f g ∧ prodNat f g ≤ B ^ g ∧ prodNat (fun _ => B) g = B ^ g := by
  intro g B f hB hf
  induction g with
  | zero =>
    simp [prodNat]
  | succ g ih =>
    have hfg := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have hlast := hf g (Nat.lt_succ_self g)
    refine ⟨?_, ?_, ?_⟩
    · simp only [prodNat]
      exact Nat.mul_pos hfg.1 hlast.1
    · simp only [prodNat, pow_succ]
      exact Nat.mul_le_mul hfg.2.1 hlast.2
    · simp only [prodNat, pow_succ, hfg.2.2]

end OMA.S_mo_454384.Helper

theorem OMA.solution : type_of% @OMA.S_mo_454384.main :=
  ⟨OMA.S_mo_454384.Helper.part1,
   OMA.S_mo_454384.Helper.part2,
   OMA.S_mo_454384.Helper.part3,
   ⟨OMA.S_mo_454384.Helper.part4a,
    OMA.S_mo_454384.Helper.part4b,
    OMA.S_mo_454384.Helper.part4c,
    OMA.S_mo_454384.Helper.part4d⟩⟩
