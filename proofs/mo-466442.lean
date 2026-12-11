import OMAStatements.S_mo_466442
import Mathlib

namespace OMA.S_mo_466442.Helpers

private lemma part1 (R : Type) [CommRing R] [IsDomain R] (pi u t : R) (m : Nat)
    (hpi : Prime pi) (hu : IsUnit u) (hm : 2 ≤ m) : pi ≠ u * t ^ m := by
  intro heq
  have hpi_ne : pi ≠ 0 := hpi.ne_zero
  have hm1 : 1 ≤ m := by omega
  have hdiv_pow : pi ∣ t ^ m := by
    obtain ⟨u', hu'⟩ := hu.exists_left_inv
    refine ⟨u', ?_⟩
    rw [heq]
    linear_combination (-(t ^ m)) * hu'
  obtain ⟨k, rfl⟩ := hpi.dvd_of_dvd_pow hdiv_pow
  have hpi_eq : pi * 1 = pi * (pi ^ (m - 1) * u * k ^ m) := by
    calc pi * 1 = pi := mul_one pi
      _ = u * (pi * k) ^ m := heq
      _ = u * (pi ^ (m - 1 + 1) * k ^ m) := by rw [mul_pow, Nat.sub_add_cancel hm1]
      _ = pi * (pi ^ (m - 1) * u * k ^ m) := by rw [pow_succ]; ring
  have h1 : (1 : R) = pi ^ (m - 1) * u * k ^ m := mul_left_cancel₀ hpi_ne hpi_eq
  have hdvd : pi ∣ 1 := ⟨pi ^ (m - 2) * u * k ^ m, by
    calc 1 = pi ^ (m - 1) * u * k ^ m := h1
      _ = pi ^ (m - 2 + 1) * u * k ^ m := by rw [show m - 2 + 1 = m - 1 by omega]
      _ = pi * (pi ^ (m - 2) * u * k ^ m) := by rw [pow_succ]; ring⟩
  exact hpi.not_isUnit (isUnit_of_dvd_one hdvd)

private lemma pow_sub_pow_eq_sum {S : Type*} [CommRing S] (u v : S) (q : Nat) :
    u ^ q - v ^ q =
      ∑ i ∈ Finset.range q, (u - v) ^ (i + 1) * v ^ (q - (i + 1)) * (q.choose (i + 1) : S) := by
  have h : u ^ q = ((u - v) + v) ^ q := by ring_nf
  rw [h, add_pow, Finset.sum_range_succ']
  simp

private lemma part2 (R : Type) [CommRing R] (q : Nat) (a a' : R)
    (_hq : 2 ≤ q) (hdvd : (q : R) ∣ (a - a')) : (q : R) ^ 2 ∣ (a ^ q - a' ^ q) := by
  obtain ⟨k, hk⟩ := hdvd
  rw [pow_sub_pow_eq_sum, hk]
  apply Finset.dvd_sum
  intro i _hi
  rcases i with _ | i
  · simp only [Nat.zero_add, pow_one, Nat.choose_one_right]
    exact ⟨k * a' ^ (q - 1), by ring⟩
  · refine ⟨(q : R) ^ i * k ^ (i + 2) * a' ^ (q - (i + 2)) * (q.choose (i + 2) : R), ?_⟩
    rw [mul_pow, show i + 1 + 1 = i + 2 by omega]
    have hpow : (q : R) ^ (i + 2) = (q : R) ^ 2 * (q : R) ^ i := by
      rw [pow_add, mul_comm]
    rw [hpow]
    ring

private lemma pow_sub_pow_mem_sq {S : Type*} [CommRing S] (I : Ideal S) (x y : S) (q : Nat)
    (hd : x - y ∈ I) (hq : (q : S) ∈ I) : x ^ q - y ^ q ∈ I ^ 2 := by
  rw [pow_sub_pow_eq_sum]
  apply Ideal.sum_mem
  intro j _hj
  rw [pow_two]
  rcases j with _ | j
  · have : (x - y) ^ (0 + 1) * y ^ (q - (0 + 1)) * (q.choose (0 + 1) : S) =
        (x - y) * (y ^ (q - 1) * (q : S)) := by simp; ring
    rw [this]
    exact Ideal.mul_mem_mul hd (Ideal.mul_mem_left _ _ hq)
  · have : (x - y) ^ (j + 1 + 1) * y ^ (q - (j + 1 + 1)) * (q.choose (j + 1 + 1) : S) =
        (x - y) * (x - y) * ((x - y) ^ j * y ^ (q - (j + 1 + 1)) * (q.choose (j + 1 + 1) : S)) := by
      ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hd hd)

private lemma var_pow_sub_eval_mem {R : Type*} [CommRing R] (q : Nat) (a b : R) (i : Fin 2) :
    (MvPolynomial.X i) ^ q - MvPolynomial.C ((if i = 0 then a else b) ^ q) ∈
      (pointIdeal2 q a b) ^ 2 := by
  rw [map_pow]
  apply pow_sub_pow_mem_sq
  · fin_cases i
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  · have : ((q : ℕ) : MvPolynomial (Fin 2) R) = MvPolynomial.C (q : R) := (map_natCast _ _).symm
    rw [this]
    exact Ideal.subset_span (by simp)

private lemma frobPullback_sub_eval_mem {R : Type*} [CommRing R] (q : Nat) (a b : R)
    (f : MvPolynomial (Fin 2) R) :
    frobPullback q f - MvPolynomial.C (eval2 a b (frobPullback q f)) ∈ (pointIdeal2 q a b) ^ 2 := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp [frobPullback, eval2]
  | add p r hp hr =>
    have hfp : frobPullback q (p + r) = frobPullback q p + frobPullback q r := by
      simp [frobPullback]
    have hep : eval2 a b (frobPullback q p + frobPullback q r) =
        eval2 a b (frobPullback q p) + eval2 a b (frobPullback q r) := by
      simp [eval2]
    rw [hfp, hep, map_add]
    have hsub : frobPullback q p + frobPullback q r -
        (MvPolynomial.C (eval2 a b (frobPullback q p)) +
          MvPolynomial.C (eval2 a b (frobPullback q r))) =
        (frobPullback q p - MvPolynomial.C (eval2 a b (frobPullback q p))) +
          (frobPullback q r - MvPolynomial.C (eval2 a b (frobPullback q r))) := by ring
    rw [hsub]
    exact Ideal.add_mem _ hp hr
  | mul_X p i hp =>
    have hfp : frobPullback q (p * MvPolynomial.X i) =
        frobPullback q p * (MvPolynomial.X i) ^ q := by
      simp [frobPullback]
    have hex : eval2 a b ((MvPolynomial.X i) ^ q) = (if i = 0 then a else b) ^ q := by
      simp [eval2]
    have hep : eval2 a b (frobPullback q p * (MvPolynomial.X i) ^ q) =
        eval2 a b (frobPullback q p) * (if i = 0 then a else b) ^ q := by
      rw [← hex]
      simp [eval2]
    rw [hfp, hep, map_mul]
    have hsub : frobPullback q p * (MvPolynomial.X i) ^ q -
        MvPolynomial.C (eval2 a b (frobPullback q p)) *
          MvPolynomial.C ((if i = 0 then a else b) ^ q) =
        (frobPullback q p - MvPolynomial.C (eval2 a b (frobPullback q p))) * (MvPolynomial.X i) ^ q +
          MvPolynomial.C (eval2 a b (frobPullback q p)) *
            ((MvPolynomial.X i) ^ q - MvPolynomial.C ((if i = 0 then a else b) ^ q)) := by ring
    rw [hsub]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
      (Ideal.mul_mem_left _ _ (var_pow_sub_eval_mem q a b i))

private lemma sq_dvd_eval2_of_mem_sq {R : Type*} [CommRing R] (q : Nat) (a b : R)
    {h : MvPolynomial (Fin 2) R} (hh : h ∈ (pointIdeal2 q a b) ^ 2) :
    (q : R) ^ 2 ∣ eval2 a b h := by
  let φ : MvPolynomial (Fin 2) R →+* R :=
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then a else b)
  have hle : pointIdeal2 q a b ≤ Ideal.comap φ (Ideal.span {(q : R)}) := by
    rw [pointIdeal2, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · simp [φ]
    · simp [φ]
    · simp [φ]
  have hmap : Ideal.map φ ((pointIdeal2 q a b) ^ 2) ≤ Ideal.span {(q : R) ^ 2} := by
    rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hle) 2
  have heval : eval2 a b h ∈ Ideal.span {(q : R) ^ 2} := hmap (Ideal.mem_map_of_mem φ hh)
  rwa [Ideal.mem_span_singleton] at heval

private lemma part3 (R : Type) [CommRing R] (q : Nat) (a b : R) (f : MvPolynomial (Fin 2) R)
    (_hq : 2 ≤ q) :
    (frobPullback q f - MvPolynomial.C (eval2 a b (frobPullback q f)) ∈ (pointIdeal2 q a b) ^ 2) ∧
    (frobPullback q f ∈ (pointIdeal2 q a b) ^ 2 ↔ (q : R) ^ 2 ∣ eval2 a b (frobPullback q f)) ∧
    (eval2 a b (frobPullback q f) = 0 → frobPullback q f ∈ (pointIdeal2 q a b) ^ 2) := by
  have hdiff := frobPullback_sub_eval_mem q a b f
  have hiff : frobPullback q f ∈ (pointIdeal2 q a b) ^ 2 ↔
      (q : R) ^ 2 ∣ eval2 a b (frobPullback q f) := by
    constructor
    · intro hf
      have hC : MvPolynomial.C (eval2 a b (frobPullback q f)) ∈ (pointIdeal2 q a b) ^ 2 := by
        have : MvPolynomial.C (eval2 a b (frobPullback q f)) =
            frobPullback q f - (frobPullback q f - MvPolynomial.C (eval2 a b (frobPullback q f))) := by
          ring
        rw [this]
        exact Ideal.sub_mem _ hf hdiff
      simpa [eval2] using sq_dvd_eval2_of_mem_sq q a b hC
    · rintro ⟨k, hk⟩
      have hq_mem : MvPolynomial.C (q : R) ∈ pointIdeal2 q a b := Ideal.subset_span (by simp)
      have hC_mem : MvPolynomial.C (eval2 a b (frobPullback q f)) ∈ (pointIdeal2 q a b) ^ 2 := by
        have hCe : MvPolynomial.C (eval2 a b (frobPullback q f)) =
            MvPolynomial.C (q : R) * MvPolynomial.C (q : R) *
              (MvPolynomial.C k : MvPolynomial (Fin 2) R) := by
          rw [hk, map_mul, map_pow]; ring
        rw [hCe, pow_two]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hq_mem hq_mem)
      have : frobPullback q f =
          (frobPullback q f - MvPolynomial.C (eval2 a b (frobPullback q f))) +
            MvPolynomial.C (eval2 a b (frobPullback q f)) := by ring
      rw [this]
      exact Ideal.add_mem _ hdiff hC_mem
  refine ⟨hdiff, hiff, fun h0 => hiff.mpr (by rw [h0]; exact dvd_zero _)⟩

private lemma eval2_lineZero {R : Type*} [CommRing R] (q : Nat) (a b : R) :
    eval2 a b (frobPullback q (lineZero q)) = b ^ q - (1 + (q : R)) * a ^ q := by
  simp [lineZero, frobPullback, eval2]

private lemma eval2_lineNoLift {R : Type*} [CommRing R] (q : Nat) (a b : R) :
    eval2 a b (frobPullback q (lineNoLift q)) = b ^ q - (1 + (q : R)) * a ^ q - (q : R) ^ 2 := by
  simp [lineNoLift, frobPullback, eval2]

private lemma eval2_lineReg {R : Type*} [CommRing R] (q : Nat) (a b : R) :
    eval2 a b (frobPullback q (lineReg q)) = b ^ q - a ^ q - (q : R) := by
  simp [lineReg, frobPullback, eval2]

private lemma lineZero_sq_iff {R : Type} [CommRing R] [IsDomain R] (q : Nat)
    (hq3 : 3 ≤ q) (hqR : Prime (q : R)) (a b : R) (hba : (q : R) ∣ (b - a)) :
    frobPullback q (lineZero q) ∈ (pointIdeal2 q a b) ^ 2 ↔ (q : R) ∣ a ∧ (q : R) ∣ b := by
  rw [(part3 R q a b (lineZero q) (by omega)).2.1, eval2_lineZero]
  have hbq : (q : R) ^ 2 ∣ (b ^ q - a ^ q) := part2 R q b a (by omega) hba
  have hsub : b ^ q - (1 + (q : R)) * a ^ q = (b ^ q - a ^ q) - (q : R) * a ^ q := by ring
  rw [hsub]
  have hdvd_iff : (q : R) ^ 2 ∣ ((b ^ q - a ^ q) - (q : R) * a ^ q) ↔ (q : R) ^ 2 ∣ (q : R) * a ^ q := by
    constructor
    · intro h
      have : (q : R) * a ^ q = (b ^ q - a ^ q) - ((b ^ q - a ^ q) - (q : R) * a ^ q) := by ring
      rw [this]
      exact dvd_sub hbq h
    · intro h
      exact dvd_sub hbq h
  rw [hdvd_iff, pow_two, mul_dvd_mul_iff_left hqR.ne_zero]
  constructor
  · intro haq
    have ha : (q : R) ∣ a := hqR.dvd_of_dvd_pow haq
    refine ⟨ha, ?_⟩
    have hb : b = (b - a) + a := by ring
    rw [hb]
    exact dvd_add hba ha
  · rintro ⟨ha, _hb⟩
    exact dvd_pow ha (by omega)

private lemma lineNoLift_no_point {R : Type} [CommRing R] [IsDomain R] (q : Nat)
    (hq3 : 3 ≤ q) (hqNat : Prime q) (hqR : Prime (q : R)) (a b : R) :
    eval2 a b (frobPullback q (lineNoLift q)) ≠ 0 := by
  rw [eval2_lineNoLift]
  intro heq
  have hba_pow_dvd : (q : R) ∣ (b ^ q - a ^ q) := by
    refine ⟨a ^ q + (q : R), ?_⟩
    linear_combination heq
  have hdiff_dvd : (q : R) ∣ (b ^ q - a ^ q - (b - a) ^ q) := by
    rw [pow_sub_pow_eq_sum]
    have hq1 : q = (q - 1) + 1 := by omega
    have hrange : Finset.range q = Finset.range (q - 1 + 1) := by rw [← hq1]
    rw [hrange, Finset.sum_range_succ]
    have hlast : (b - a) ^ (q - 1 + 1) * a ^ (q - (q - 1 + 1)) * (q.choose (q - 1 + 1) : R) =
        (b - a) ^ q := by
      rw [← hq1, Nat.sub_self, pow_zero, Nat.choose_self]
      ring
    rw [hlast, add_sub_cancel_right]
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have hNatPrime : Nat.Prime q := Nat.prime_iff.mpr hqNat
    have hdvd_choose : q ∣ q.choose (i + 1) :=
      hNatPrime.dvd_choose_self (Nat.succ_ne_zero i) (by omega)
    obtain ⟨m, hm⟩ := hdvd_choose
    refine ⟨(b - a) ^ (i + 1) * a ^ (q - (i + 1)) * (m : R), ?_⟩
    rw [hm, Nat.cast_mul]
    ring
  have hba_q_dvd : (q : R) ∣ (b - a) ^ q := by
    have : (b - a) ^ q = (b ^ q - a ^ q) - (b ^ q - a ^ q - (b - a) ^ q) := by ring
    rw [this]
    exact dvd_sub hba_pow_dvd hdiff_dvd
  have hba : (q : R) ∣ (b - a) := hqR.dvd_of_dvd_pow hba_q_dvd
  have hbq : (q : R) ^ 2 ∣ (b ^ q - a ^ q) := part2 R q b a (by omega) hba
  have hqa_sq : (q : R) ^ 2 ∣ (q : R) * a ^ q := by
    have : (q : R) * a ^ q = (b ^ q - a ^ q) - (q : R) ^ 2 := by linear_combination -heq
    rw [this]
    exact dvd_sub hbq (dvd_refl _)
  rw [pow_two, mul_dvd_mul_iff_left hqR.ne_zero] at hqa_sq
  have ha : (q : R) ∣ a := hqR.dvd_of_dvd_pow hqa_sq
  have hb : (q : R) ∣ b := by
    have : b = (b - a) + a := by ring
    rw [this]
    exact dvd_add hba ha
  obtain ⟨a1, rfl⟩ := ha
  obtain ⟨b1, rfl⟩ := hb
  have hfactor : (q : R) ^ 2 * ((q : R) ^ (q - 2) * (b1 ^ q - (1 + (q : R)) * a1 ^ q)) =
      (q : R) ^ 2 * 1 := by
    have hqpow : (q : R) ^ q = (q : R) ^ 2 * (q : R) ^ (q - 2) := by
      rw [← pow_add, show 2 + (q - 2) = q by omega]
    calc (q : R) ^ 2 * ((q : R) ^ (q - 2) * (b1 ^ q - (1 + (q : R)) * a1 ^ q))
      = (q : R) ^ q * (b1 ^ q - (1 + (q : R)) * a1 ^ q) := by rw [← mul_assoc, ← hqpow]
      _ = ((q : R) * b1) ^ q - (1 + (q : R)) * ((q : R) * a1) ^ q := by
        rw [mul_pow, mul_pow]; ring
      _ = (q : R) ^ 2 := by linear_combination heq
      _ = (q : R) ^ 2 * 1 := (mul_one _).symm
  have hcancel : (q : R) ^ (q - 2) * (b1 ^ q - (1 + (q : R)) * a1 ^ q) = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hqR.ne_zero) hfactor
  have hunit : IsUnit (q : R) := isUnit_of_dvd_one ⟨(q : R) ^ (q - 3) * (b1 ^ q - (1 + (q : R)) * a1 ^ q), by
    have hq2 : q - 2 = (q - 3) + 1 := by omega
    calc 1 = (q : R) ^ (q - 2) * (b1 ^ q - (1 + (q : R)) * a1 ^ q) := hcancel.symm
      _ = (q : R) * ((q : R) ^ (q - 3) * (b1 ^ q - (1 + (q : R)) * a1 ^ q)) := by
        rw [hq2, pow_succ]; ring⟩
  exact hqR.not_isUnit hunit

end OMA.S_mo_466442.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_466442.main := by
  refine ⟨OMA.S_mo_466442.Helpers.part1, OMA.S_mo_466442.Helpers.part2,
    OMA.S_mo_466442.Helpers.part3, ?_, ?_⟩
  · intro R _ _ q hq3 hqNat hqR
    refine ⟨OMA.S_mo_466442.Helpers.lineZero_sq_iff q hq3 hqR, ?_, ?_,
      OMA.S_mo_466442.Helpers.lineNoLift_no_point q hq3 hqNat hqR, ?_⟩
    · rw [OMA.S_mo_466442.Helpers.eval2_lineZero, zero_pow (by omega)]
      ring
    · intro a b hba
      rw [(OMA.S_mo_466442.Helpers.part3 R q a b (OMA.S_mo_466442.lineNoLift q) (by omega)).2.1,
        OMA.S_mo_466442.Helpers.eval2_lineNoLift]
      have hdiff : (q : R) ^ 2 ∣ (b ^ q - a ^ q - (q : R) * a ^ q - (q : R) ^ 2) ↔
          (q : R) ^ 2 ∣ (b ^ q - a ^ q - (q : R) * a ^ q) := by
        constructor
        · intro h
          have : b ^ q - a ^ q - (q : R) * a ^ q =
              (b ^ q - a ^ q - (q : R) * a ^ q - (q : R) ^ 2) + (q : R) ^ 2 := by ring
          rw [this]
          exact dvd_add h (dvd_refl _)
        · intro h
          exact dvd_sub h (dvd_refl _)
      have hrewrite : b ^ q - (1 + (q : R)) * a ^ q - (q : R) ^ 2 =
          b ^ q - a ^ q - (q : R) * a ^ q - (q : R) ^ 2 := by ring
      rw [hrewrite, hdiff]
      have hzero := OMA.S_mo_466442.Helpers.lineZero_sq_iff q hq3 hqR a b hba
      rw [(OMA.S_mo_466442.Helpers.part3 R q a b (OMA.S_mo_466442.lineZero q) (by omega)).2.1,
        OMA.S_mo_466442.Helpers.eval2_lineZero] at hzero
      have hrewrite0 : b ^ q - (1 + (q : R)) * a ^ q = b ^ q - a ^ q - (q : R) * a ^ q := by ring
      rwa [← hrewrite0]
    · intro a b hba hmem
      rw [(OMA.S_mo_466442.Helpers.part3 R q a b (OMA.S_mo_466442.lineReg q) (by omega)).2.1,
        OMA.S_mo_466442.Helpers.eval2_lineReg] at hmem
      have hbq : (q : R) ^ 2 ∣ (b ^ q - a ^ q) := OMA.S_mo_466442.Helpers.part2 R q b a (by omega) hba
      have hq_sq : (q : R) ^ 2 ∣ (q : R) := by
        have h := dvd_sub hbq hmem
        rwa [show b ^ q - a ^ q - (b ^ q - a ^ q - (q : R)) = (q : R) by ring] at h
      have hq1 : (q : R) ∣ 1 := by
        have hmul : (q : R) * (q : R) ∣ (q : R) * 1 := by
          simpa [pow_two, mul_one] using hq_sq
        exact (mul_dvd_mul_iff_left hqR.ne_zero).mp hmul
      exact hqR.not_isUnit (isUnit_of_dvd_one hq1)
  · constructor
    · exact Nat.prime_iff.mp Nat.prime_three
    · exact Int.prime_iff_natAbs_prime.mpr Nat.prime_three
