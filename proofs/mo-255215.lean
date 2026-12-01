import OMAStatements.S_mo_255215

/-!
Proof of the $q$-Narayana type B polynomial inversion identity.
-/

namespace Mo255215

open OMA.S_mo_255215 Finset BigOperators Polynomial

/-! ### Step 1: $q$-integers, $q$-factorials, and $q$-binomial coefficients -/

noncomputable def qInt (q : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, q ^ i

noncomputable def qFact (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => qFact q n * qInt q (n + 1)

lemma qInt_zero (q : ℝ) : qInt q 0 = 0 := by simp [qInt]

lemma qInt_one (q : ℝ) : qInt q 1 = 1 := by simp [qInt]

lemma qInt_succ (q : ℝ) (n : ℕ) : qInt q (n + 1) = qInt q n + q ^ n := by
  simp [qInt, Finset.sum_range_succ]

lemma qInt_succ' (q : ℝ) (n : ℕ) : qInt q (n + 1) = 1 + q * qInt q n := by
  simp only [qInt, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

lemma qInt_add (q : ℝ) (a b : ℕ) : qInt q (a + b) = qInt q a + q ^ a * qInt q b := by
  induction b with
  | zero => simp [qInt_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, qInt_succ, ih, qInt_succ, pow_add]
    ring

lemma qInt_at_one (n : ℕ) : qInt 1 n = n := by
  simp [qInt]

lemma mul_qInt (q : ℝ) (n : ℕ) : (q - 1) * qInt q n = q ^ n - 1 := by
  induction n with
  | zero => simp [qInt_zero]
  | succ n ih =>
    rw [qInt_succ, mul_add, ih, pow_succ]
    ring

lemma qInt_pos {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) : 0 < qInt q n := by
  unfold qInt
  refine Finset.sum_pos (fun i _ => pow_pos hq i) ⟨0, Finset.mem_range.mpr hn⟩

lemma qFact_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < qFact q n := by
  induction n with
  | zero => simp [qFact]
  | succ n ih => exact mul_pos ih (qInt_pos hq (Nat.succ_pos n))

lemma tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => simp
  | succ d =>
    have h1 : (d + 1 + 1) * (d + 1) = (d + 1) * d + 2 * (d + 1) := by ring
    rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by norm_num)]

lemma card_mul_sub_one_div_two_le_sum (S : Finset ℕ) :
    S.card * (S.card - 1) / 2 ≤ S.sum id := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h c ih =>
    cases c with
    | zero => simp
    | succ c' =>
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      have hS_sub : S ⊆ range (m + 1) := fun x hx =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S x hx))
      have hc_le : c' + 1 ≤ m + 1 := by
        calc c' + 1 = S.card := hcard.symm
          _ ≤ (range (m + 1)).card := Finset.card_le_card hS_sub
          _ = m + 1 := Finset.card_range _
      have hc'_le_m : c' ≤ m := by omega
      have herase_card : (S.erase m).card = c' := by
        rw [Finset.card_erase_of_mem hm_mem, hcard]
        omega
      have ih_res := ih c' (Nat.lt_succ_self c') (S.erase m) herase_card
      have hsum_eq : S.sum id = (S.erase m).sum id + m := by
        rw [← Finset.add_sum_erase S id hm_mem, id, add_comm]
      have htri := tri_succ c'
      rw [Nat.add_sub_cancel]
      omega

lemma qbinomAt_eval (n k : ℕ) (q : ℝ) :
    qbinomAt n k q = ∑ S ∈ powersetCard k (range n), q ^ (S.sum id - k * (k - 1) / 2) := by
  unfold qbinomAt qbinom
  rw [Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Polynomial.eval₂_monomial]
  simp

lemma qbinomAt_zero (n : ℕ) (q : ℝ) : qbinomAt n 0 q = 1 := by
  simp [qbinomAt_eval]

lemma qbinomAt_eq_zero_of_lt {n k : ℕ} (h : n < k) (q : ℝ) : qbinomAt n k q = 0 := by
  rw [qbinomAt_eval, Finset.powersetCard_eq_empty.mpr (by simpa using h)]
  simp

lemma qbinomAt_self (n : ℕ) (q : ℝ) : qbinomAt n n q = 1 := by
  rw [qbinomAt_eval]
  have hsub : powersetCard n (range n) = {range n} := by
    have hcard : (range n).card = n := Finset.card_range n
    simpa [hcard] using Finset.powersetCard_self (range n)
  rw [hsub, Finset.sum_singleton]
  have hsum : (range n).sum id = n * (n - 1) / 2 := by
    simpa [id] using Finset.sum_range_id n
  rw [hsum, Nat.sub_self, pow_zero]

lemma qbinomAt_pascal (n k : ℕ) (q : ℝ) :
    qbinomAt (n + 1) (k + 1) q = qbinomAt n (k + 1) q + q ^ (n - k) * qbinomAt n k q := by
  rw [qbinomAt_eval, qbinomAt_eval, qbinomAt_eval]
  have hnot : n ∉ range n := by simp
  have hrange : range (n + 1) = insert n (range n) := by
    rw [Finset.range_add_one]
  rw [hrange, Finset.powersetCard_succ_insert hnot]
  have hdisj : Disjoint (powersetCard (k + 1) (range n))
      ((powersetCard k (range n)).image (insert n)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rw [Finset.mem_powersetCard] at hS1
    rw [Finset.mem_image] at hS2
    rcases hS2 with ⟨T, _, rfl⟩
    exact hnot (hS1.1 (Finset.mem_insert_self n T))
  rw [Finset.sum_union hdisj, Finset.sum_image]
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_powersetCard] at hT
    have hnT : n ∉ T := fun h => hnot (hT.1 h)
    have hk_le_n : k ≤ n := by
      calc k = T.card := hT.2.symm
        _ ≤ (range n).card := Finset.card_le_card hT.1
        _ = n := Finset.card_range n
    have hsum_ins : (insert n T).sum id = T.sum id + n := by
      rw [Finset.sum_insert hnT, id, add_comm]
    have hcard_bound : k * (k - 1) / 2 ≤ T.sum id := by
      have := card_mul_sub_one_div_two_le_sum T
      rwa [hT.2] at this
    have htri := tri_succ k
    have hexp : (insert n T).sum id - (k + 1) * (k + 1 - 1) / 2 =
        (n - k) + (T.sum id - k * (k - 1) / 2) := by
      rw [Nat.add_sub_cancel, hsum_ins, htri]
      omega
    rw [hexp, pow_add]
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
    have h1 : n ∉ T₁ := fun h => hnot (hT₁.1 h)
    have h2 : n ∉ T₂ := fun h => hnot (hT₂.1 h)
    have h3 := congrArg (fun S => S.erase n) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h3

lemma qbinomAt_mul_qFact {n k : ℕ} (hk : k ≤ n) (q : ℝ) :
    qbinomAt n k q * qFact q k * qFact q (n - k) = qFact q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [qbinomAt_zero, qFact]
  | succ n ih =>
    cases k with
    | zero =>
      simp [qbinomAt_zero, qFact]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp [qbinomAt_self, qFact]
      · have hk_le : k ≤ n := by omega
        have hk1_le : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [qbinomAt_pascal, hsub]
        have h1 : qbinomAt n (k + 1) q * qFact q (k + 1) * qFact q (n - k) =
            qFact q n * qInt q (n - k) := by
          have ih1 := ih hk1_le
          have hfact1 : qFact q (k + 1) = qFact q k * qInt q (k + 1) := rfl
          have hfact2 : qFact q (n - k) = qFact q (n - (k + 1)) * qInt q (n - k) := by
            conv_lhs => rw [hsub2, qFact, ← hsub2]
          calc qbinomAt n (k + 1) q * qFact q (k + 1) * qFact q (n - k)
              = (qbinomAt n (k + 1) q * qFact q (k + 1) * qFact q (n - (k + 1))) * qInt q (n - k) := by
                rw [hfact2]; ring
            _ = qFact q n * qInt q (n - k) := by rw [ih1]
        have h2 : q ^ (n - k) * qbinomAt n k q * qFact q (k + 1) * qFact q (n - k) =
            qFact q n * (q ^ (n - k) * qInt q (k + 1)) := by
          have hk_fact : qFact q (k + 1) = qFact q k * qInt q (k + 1) := rfl
          calc q ^ (n - k) * qbinomAt n k q * qFact q (k + 1) * qFact q (n - k)
              = (qbinomAt n k q * qFact q k * qFact q (n - k)) * (q ^ (n - k) * qInt q (k + 1)) := by
                rw [hk_fact]; ring
            _ = qFact q n * (q ^ (n - k) * qInt q (k + 1)) := by rw [ih hk_le]
        calc (qbinomAt n (k + 1) q + q ^ (n - k) * qbinomAt n k q) * qFact q (k + 1) * qFact q (n - k)
            = qbinomAt n (k + 1) q * qFact q (k + 1) * qFact q (n - k) +
              q ^ (n - k) * qbinomAt n k q * qFact q (k + 1) * qFact q (n - k) := by ring
          _ = qFact q n * (qInt q (n - k) + q ^ (n - k) * qInt q (k + 1)) := by rw [h1, h2]; ring
          _ = qFact q n * qInt q (n + 1) := by
            rw [← qInt_add, show n - k + (k + 1) = n + 1 by omega]
          _ = qFact q (n + 1) := rfl

lemma qbinomAt_pos {n k : ℕ} (hk : k ≤ n) {q : ℝ} (hq : 0 < q) : 0 < qbinomAt n k q := by
  have h := qbinomAt_mul_qFact hk q
  have h1 : 0 < qFact q k := qFact_pos hq k
  have h2 : 0 < qFact q (n - k) := qFact_pos hq (n - k)
  have h3 : 0 < qFact q n := qFact_pos hq n
  have h12 : 0 < qFact q k * qFact q (n - k) := mul_pos h1 h2
  nlinarith

lemma qbinomAt_symm {n k : ℕ} (hk : k ≤ n) {q : ℝ} (hq : 0 < q) :
    qbinomAt n (n - k) q = qbinomAt n k q := by
  have h1 := qbinomAt_mul_qFact hk q
  have h2 := qbinomAt_mul_qFact (Nat.sub_le n k) q
  rw [Nat.sub_sub_self hk] at h2
  have hk_pos : 0 < qFact q k := qFact_pos hq k
  have hnk_pos : 0 < qFact q (n - k) := qFact_pos hq (n - k)
  have hmul : (qbinomAt n (n - k) q - qbinomAt n k q) * (qFact q k * qFact q (n - k)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hmul with h | h
  · linarith
  · exfalso; linarith [mul_pos hk_pos hnk_pos]

lemma prod_one_add_pow_mul (n : ℕ) (q u : ℝ) :
    ∏ i ∈ range n, (1 + q ^ i * u) =
      ∑ a ∈ range (n + 1), q ^ (a * (a - 1) / 2) * qbinomAt n a q * u ^ a := by
  induction n with
  | zero => simp [qbinomAt_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    rw [mul_add, mul_one, Finset.sum_mul]
    have hsplit1 :
        ∑ a ∈ range (n + 1), q ^ (a * (a - 1) / 2) * qbinomAt n a q * u ^ a =
          1 + ∑ a ∈ range n, q ^ ((a + 1) * a / 2) * qbinomAt n (a + 1) q * u ^ (a + 1) := by
      rw [Finset.sum_range_succ']
      simp [qbinomAt_zero, add_comm]
    have hsplit2 :
        ∑ a ∈ range (n + 1), q ^ (a * (a - 1) / 2) * qbinomAt n a q * u ^ a * (q ^ n * u) =
          ∑ a ∈ range n, q ^ n * q ^ (a * (a - 1) / 2) * qbinomAt n a q * u ^ (a + 1) +
            q ^ ((n + 1) * n / 2) * u ^ (n + 1) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [pow_succ]
        ring
      · rw [qbinomAt_self, pow_succ]
        have htri := tri_succ n
        rw [htri, pow_add]
        ring
    rw [hsplit1, hsplit2]
    have hrhs :
        ∑ a ∈ range (n + 2), q ^ (a * (a - 1) / 2) * qbinomAt (n + 1) a q * u ^ a =
          1 + (∑ a ∈ range n, q ^ ((a + 1) * a / 2) * qbinomAt (n + 1) (a + 1) q * u ^ (a + 1) +
            q ^ ((n + 1) * n / 2) * u ^ (n + 1)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp [qbinomAt_zero, qbinomAt_self]
      ring
    rw [hrhs]
    have hsum :
        ∑ a ∈ range n, q ^ ((a + 1) * a / 2) * qbinomAt n (a + 1) q * u ^ (a + 1) +
          ∑ a ∈ range n, q ^ n * q ^ (a * (a - 1) / 2) * qbinomAt n a q * u ^ (a + 1) =
        ∑ a ∈ range n, q ^ ((a + 1) * a / 2) * qbinomAt (n + 1) (a + 1) q * u ^ (a + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have han : a < n := Finset.mem_range.mp ha
      have htri := tri_succ a
      have hexp : n + a * (a - 1) / 2 = (a + 1) * a / 2 + (n - a) := by omega
      rw [qbinomAt_pascal]
      calc q ^ ((a + 1) * a / 2) * qbinomAt n (a + 1) q * u ^ (a + 1) +
            q ^ n * q ^ (a * (a - 1) / 2) * qbinomAt n a q * u ^ (a + 1)
          = q ^ ((a + 1) * a / 2) * qbinomAt n (a + 1) q * u ^ (a + 1) +
            q ^ (n + a * (a - 1) / 2) * qbinomAt n a q * u ^ (a + 1) := by
            rw [pow_add]; ring
        _ = q ^ ((a + 1) * a / 2) * (qbinomAt n (a + 1) q + q ^ (n - a) * qbinomAt n a q) * u ^ (a + 1) := by
            rw [hexp, pow_add]; ring
    linarith

/-! ### Step 2: Explicit formula and 3-term recurrence for $A_{k,m}$ -/

noncomputable def b (q : ℝ) (k m j : ℕ) : ℝ :=
  (qInt q k / qInt q m) * qbinomAt (m + j - 1) j q * qbinomAt (k - 1 - j) (m - 1) q

lemma b_eq_zero_of_gt {q : ℝ} {k m j : ℕ} (hm2 : 2 ≤ m) (hgt : k < m + j) :
    b q k m j = 0 := by
  unfold b
  have hlt : k - 1 - j < m - 1 := by omega
  rw [qbinomAt_eq_zero_of_lt hlt, mul_zero]

lemma b_zero {q : ℝ} (hq : 0 < q) {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    b q k m 0 = qbinomAt k m q := by
  unfold b
  simp only [Nat.add_zero, Nat.sub_zero, qbinomAt_zero, mul_one]
  have hm_pos : 0 < qInt q m := qInt_pos hq hm1
  have hf_k : qFact q k = qFact q (k - 1) * qInt q k := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, qFact, ← hk1]
  have hf_m : qFact q m = qFact q (m - 1) * qInt q m := by
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm', qFact, ← hm']
  have h1 := qbinomAt_mul_qFact hmk q
  have h2 := qbinomAt_mul_qFact (show m - 1 ≤ k - 1 by omega) q
  rw [show k - 1 - (m - 1) = k - m by omega] at h2
  have hfm1 : 0 < qFact q (m - 1) := qFact_pos hq (m - 1)
  have hfkm : 0 < qFact q (k - m) := qFact_pos hq (k - m)
  field_simp [hm_pos.ne']
  have hprod : qInt q k * qbinomAt (k - 1) (m - 1) q * qFact q (m - 1) * qFact q (k - m) =
      qbinomAt k m q * qInt q m * qFact q (m - 1) * qFact q (k - m) := by
    calc qInt q k * qbinomAt (k - 1) (m - 1) q * qFact q (m - 1) * qFact q (k - m)
        = qInt q k * (qbinomAt (k - 1) (m - 1) q * qFact q (m - 1) * qFact q (k - m)) := by ring
      _ = qInt q k * qFact q (k - 1) := by rw [h2]
      _ = qFact q k := by rw [hf_k]; ring
      _ = qbinomAt k m q * qFact q m * qFact q (k - m) := h1.symm
      _ = qbinomAt k m q * qInt q m * qFact q (m - 1) * qFact q (k - m) := by rw [hf_m]; ring
  have hden : 0 < qFact q (m - 1) * qFact q (k - m) := mul_pos hfm1 hfkm
  nlinarith

lemma b_one (q : ℝ) (k j : ℕ) :
    b q k 1 j = qInt q k := by
  unfold b
  rw [qInt_one, div_one, Nat.sub_self, qbinomAt_zero, mul_one]
  rw [show 1 + j - 1 = j by omega, qbinomAt_self, mul_one]

lemma qbinomAt_mul_c {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) (t q : ℝ) (hq : 0 < q) :
    qbinomAt k m q * c k (k - m) t q =
      ∑ j ∈ range (k - m + 1), b q k m j * q ^ ((m + 1) * j) * t ^ j := by
  have hlt : k - m < k := by omega
  unfold c
  rw [dif_pos hlt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ k - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : k + 1 - (k - m) = m + 1 := by omega
  have h2 : k + j - (k - m) - 1 = m + j - 1 := by omega
  rw [h1, h2]
  have hqkm_pos : 0 < qbinomAt (k - 1) j q := qbinomAt_pos (by omega) hq
  have hqm_pos : 0 < qInt q m := qInt_pos hq hm1
  have hqFact_km : qbinomAt (k - 1) j q * qFact q j * qFact q (k - 1 - j) = qFact q (k - 1) :=
    qbinomAt_mul_qFact (by omega) q
  have hqFact_k : qbinomAt k m q * qFact q m * qFact q (k - m) = qFact q k :=
    qbinomAt_mul_qFact hmk q
  have hqFact_kj : qbinomAt (k - m) j q * qFact q j * qFact q (k - m - j) = qFact q (k - m) :=
    qbinomAt_mul_qFact hj_le q
  have hqFact_kmj : qbinomAt (k - 1 - j) (m - 1) q * qFact q (m - 1) * qFact q (k - m - j) =
      qFact q (k - 1 - j) := by
    have := qbinomAt_mul_qFact (show m - 1 ≤ k - 1 - j by omega) q
    rwa [show k - 1 - j - (m - 1) = k - m - j by omega] at this
  have hf_k : qFact q k = qFact q (k - 1) * qInt q k := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', qFact, ← hk']
  have hf_m : qFact q m = qFact q (m - 1) * qInt q m := by
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm', qFact, ← hm']
  have hcore : qbinomAt k m q * qbinomAt (k - m) j q * qInt q m =
      qInt q k * qbinomAt (k - 1) j q * qbinomAt (k - 1 - j) (m - 1) q := by
    have hpos : 0 < qFact q j * qFact q (m - 1) * qFact q (k - m - j) * qFact q (k - 1 - j) := by
      have := qFact_pos hq j
      have := qFact_pos hq (m - 1)
      have := qFact_pos hq (k - m - j)
      have := qFact_pos hq (k - 1 - j)
      positivity
    have heq :
        (qbinomAt k m q * qbinomAt (k - m) j q * qInt q m) *
          (qFact q j * qFact q (m - 1) * qFact q (k - m - j) * qFact q (k - 1 - j)) =
        (qInt q k * qbinomAt (k - 1) j q * qbinomAt (k - 1 - j) (m - 1) q) *
          (qFact q j * qFact q (m - 1) * qFact q (k - m - j) * qFact q (k - 1 - j)) := by
      calc (qbinomAt k m q * qbinomAt (k - m) j q * qInt q m) *
            (qFact q j * qFact q (m - 1) * qFact q (k - m - j) * qFact q (k - 1 - j))
          = (qbinomAt k m q * (qFact q (m - 1) * qInt q m) *
              (qbinomAt (k - m) j q * qFact q j * qFact q (k - m - j))) * qFact q (k - 1 - j) := by ring
        _ = (qbinomAt k m q * qFact q m * qFact q (k - m)) * qFact q (k - 1 - j) := by
            rw [hf_m, hqFact_kj]
        _ = qFact q k * qFact q (k - 1 - j) := by rw [hqFact_k]
        _ = qInt q k * qFact q (k - 1) * qFact q (k - 1 - j) := by rw [hf_k]; ring
        _ = qInt q k * (qbinomAt (k - 1) j q * qFact q j * qFact q (k - 1 - j)) * qFact q (k - 1 - j) := by
            rw [hqFact_km]
        _ = qInt q k * qbinomAt (k - 1) j q * qFact q j * qFact q (k - 1 - j) *
              (qbinomAt (k - 1 - j) (m - 1) q * qFact q (m - 1) * qFact q (k - m - j)) := by
            rw [hqFact_kmj]; ring
        _ = (qInt q k * qbinomAt (k - 1) j q * qbinomAt (k - 1 - j) (m - 1) q) *
              (qFact q j * qFact q (m - 1) * qFact q (k - m - j) * qFact q (k - 1 - j)) := by ring
    exact mul_right_cancel₀ hpos.ne' heq
  unfold b
  field_simp [hqkm_pos.ne', hqm_pos.ne']
  calc qbinomAt k m q * qbinomAt (k - m) j q * qbinomAt (m + j - 1) j q * t ^ j * qInt q m
      = (qbinomAt k m q * qbinomAt (k - m) j q * qInt q m) * qbinomAt (m + j - 1) j q * t ^ j := by ring
    _ = (qInt q k * qbinomAt (k - 1) j q * qbinomAt (k - 1 - j) (m - 1) q) *
          qbinomAt (m + j - 1) j q * t ^ j := by rw [hcore]
    _ = qbinomAt (m + j - 1) j q * qbinomAt (k - 1) j q * t ^ j * qInt q k *
          qbinomAt (k - 1 - j) (m - 1) q := by ring

lemma qInt_core_id (q : ℝ) {k m j : ℕ}
    (hm2 : 2 ≤ m) (hmk : m ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ k - m) :
    qInt q (k + 1) * qInt q (m + j - 1) * qInt q (k - j) =
      q ^ (k + 1 - m - j) * qInt q k * qInt q m * qInt q (m - 1) +
      qInt q k * qInt q (m + j - 1) * qInt q (k - j - m + 1) +
      q ^ m * qInt q k * qInt q j * qInt q (k - j) -
      q ^ m * qInt q (k - 1) * qInt q j * qInt q (k - j - m + 1) := by
  by_cases hq1 : q = 1
  · subst hq1
    simp only [qInt_at_one, one_pow, one_mul]
    simp only [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ m + j),
        Nat.cast_sub (by omega : j ≤ k), Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_sub (by omega : m ≤ k - j), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  · have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    have hden : (q - 1) ^ 3 ≠ 0 := pow_ne_zero 3 hq1'
    apply mul_right_cancel₀ hden
    have hmul : ∀ n, (q - 1) * qInt q n = q ^ n - 1 := mul_qInt q
    set Y := q ^ (m - 1)
    set Z := q ^ (j - 1)
    set W := q ^ (k + 1 - m - j)
    have hqm : q ^ m = q * Y := by
      rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hqj : q ^ j = q * Z := by
      rw [show j = (j - 1) + 1 by omega, pow_succ']
    have hqmj1 : q ^ (m + j - 1) = q * Y * Z := by
      rw [show m + j - 1 = 1 + (m - 1) + (j - 1) by omega, pow_add, pow_add, pow_one]
    have hqkj : q ^ (k - j) = Y * W := by
      rw [show k - j = (m - 1) + (k + 1 - m - j) by omega, pow_add]
    have hqkjm : q ^ (k - j - m + 1) = W := by
      congr 1; omega
    have hqk1 : q ^ (k - 1) = Y * Z * W := by
      rw [show k - 1 = (m - 1) + (j - 1) + (k + 1 - m - j) by omega, pow_add, pow_add]
    have hqk : q ^ k = q * Y * Z * W := by
      rw [show k = (k - 1) + 1 by omega, pow_succ', hqk1]; ring
    have hqk_succ : q ^ (k + 1) = q ^ 2 * Y * Z * W := by
      rw [pow_succ', hqk]; ring
    calc (qInt q (k + 1) * qInt q (m + j - 1) * qInt q (k - j)) * (q - 1) ^ 3
        = ((q - 1) * qInt q (k + 1)) * ((q - 1) * qInt q (m + j - 1)) *
            ((q - 1) * qInt q (k - j)) := by ring
      _ = (q ^ (k + 1) - 1) * (q ^ (m + j - 1) - 1) * (q ^ (k - j) - 1) := by
          rw [hmul, hmul, hmul]
      _ = (q ^ 2 * Y * Z * W - 1) * (q * Y * Z - 1) * (Y * W - 1) := by
          rw [hqk_succ, hqmj1, hqkj]
      _ = W * (q * Y * Z * W - 1) * (q * Y - 1) * (Y - 1) +
          (q * Y * Z * W - 1) * (q * Y * Z - 1) * (W - 1) +
          q * Y * (q * Y * Z * W - 1) * (q * Z - 1) * (Y * W - 1) -
          q * Y * (Y * Z * W - 1) * (q * Z - 1) * (W - 1) := by ring
      _ = (q ^ (k + 1 - m - j) * (q ^ k - 1) * (q ^ m - 1) * (q ^ (m - 1) - 1) +
            (q ^ k - 1) * (q ^ (m + j - 1) - 1) * (q ^ (k - j - m + 1) - 1) +
            q ^ m * (q ^ k - 1) * (q ^ j - 1) * (q ^ (k - j) - 1) -
            q ^ m * (q ^ (k - 1) - 1) * (q ^ j - 1) * (q ^ (k - j - m + 1) - 1)) := by
          rw [hqk, hqm, hqmj1, hqkjm, hqj, hqkj, hqk1]
      _ = (q ^ (k + 1 - m - j) * ((q - 1) * qInt q k) * ((q - 1) * qInt q m) *
            ((q - 1) * qInt q (m - 1)) +
          ((q - 1) * qInt q k) * ((q - 1) * qInt q (m + j - 1)) *
            ((q - 1) * qInt q (k - j - m + 1)) +
          q ^ m * ((q - 1) * qInt q k) * ((q - 1) * qInt q j) * ((q - 1) * qInt q (k - j)) -
          q ^ m * ((q - 1) * qInt q (k - 1)) * ((q - 1) * qInt q j) *
            ((q - 1) * qInt q (k - j - m + 1))) := by
          rw [← hmul k, ← hmul m, ← hmul (m - 1), ← hmul (m + j - 1),
              ← hmul (k - j - m + 1), ← hmul j, ← hmul (k - j), ← hmul (k - 1)]
      _ = (q ^ (k + 1 - m - j) * qInt q k * qInt q m * qInt q (m - 1) +
            qInt q k * qInt q (m + j - 1) * qInt q (k - j - m + 1) +
            q ^ m * qInt q k * qInt q j * qInt q (k - j) -
            q ^ m * qInt q (k - 1) * qInt q j * qInt q (k - j - m + 1)) * (q - 1) ^ 3 := by ring

lemma qbinomAt_ratio_succ {n r : ℕ} (hr : r ≤ n) {q : ℝ} (hq : 0 < q) :
    qbinomAt (n + 1) (r + 1) q * qInt q (r + 1) = qbinomAt n r q * qInt q (n + 1) := by
  have h1 := qbinomAt_mul_qFact (show r + 1 ≤ n + 1 by omega) q
  have h2 := qbinomAt_mul_qFact hr q
  rw [Nat.add_sub_add_right] at h1
  have hfn : qFact q (n + 1) = qFact q n * qInt q (n + 1) := rfl
  have hfr : qFact q (r + 1) = qFact q r * qInt q (r + 1) := rfl
  have hpos : 0 < qFact q r * qFact q (n - r) := mul_pos (qFact_pos hq r) (qFact_pos hq (n - r))
  have heq : (qbinomAt (n + 1) (r + 1) q * qInt q (r + 1)) * (qFact q r * qFact q (n - r)) =
      (qbinomAt n r q * qInt q (n + 1)) * (qFact q r * qFact q (n - r)) := by
    calc (qbinomAt (n + 1) (r + 1) q * qInt q (r + 1)) * (qFact q r * qFact q (n - r))
        = qbinomAt (n + 1) (r + 1) q * (qFact q r * qInt q (r + 1)) * qFact q (n - r) := by ring
      _ = qbinomAt (n + 1) (r + 1) q * qFact q (r + 1) * qFact q (n - r) := by rw [← hfr]
      _ = qFact q (n + 1) := h1
      _ = qFact q n * qInt q (n + 1) := hfn
      _ = (qbinomAt n r q * qFact q r * qFact q (n - r)) * qInt q (n + 1) := by rw [h2]
      _ = (qbinomAt n r q * qInt q (n + 1)) * (qFact q r * qFact q (n - r)) := by ring
  exact mul_right_cancel₀ hpos.ne' heq

lemma qbinomAt_ratio_top {n r : ℕ} (hr : r ≤ n) {q : ℝ} (hq : 0 < q) :
    qbinomAt (n + 1) r q * qInt q (n + 1 - r) = qbinomAt n r q * qInt q (n + 1) := by
  have h1 := qbinomAt_mul_qFact (show r ≤ n + 1 by omega) q
  have h2 := qbinomAt_mul_qFact hr q
  have hfn : qFact q (n + 1) = qFact q n * qInt q (n + 1) := rfl
  have hsub : n + 1 - r = (n - r) + 1 := by omega
  have hfs : qFact q (n + 1 - r) = qFact q (n - r) * qInt q (n + 1 - r) := by
    conv_lhs => rw [hsub, qFact, ← hsub]
  have hpos : 0 < qFact q r * qFact q (n - r) := mul_pos (qFact_pos hq r) (qFact_pos hq (n - r))
  have heq : (qbinomAt (n + 1) r q * qInt q (n + 1 - r)) * (qFact q r * qFact q (n - r)) =
      (qbinomAt n r q * qInt q (n + 1)) * (qFact q r * qFact q (n - r)) := by
    calc (qbinomAt (n + 1) r q * qInt q (n + 1 - r)) * (qFact q r * qFact q (n - r))
        = qbinomAt (n + 1) r q * qFact q r * (qFact q (n - r) * qInt q (n + 1 - r)) := by ring
      _ = qbinomAt (n + 1) r q * qFact q r * qFact q (n + 1 - r) := by rw [← hfs]
      _ = qFact q (n + 1) := h1
      _ = qFact q n * qInt q (n + 1) := hfn
      _ = (qbinomAt n r q * qFact q r * qFact q (n - r)) * qInt q (n + 1) := by rw [h2]
      _ = (qbinomAt n r q * qInt q (n + 1)) * (qFact q r * qFact q (n - r)) := by ring
  exact mul_right_cancel₀ hpos.ne' heq

lemma qbinomAt_pascal' {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    qbinomAt (n + 1) (k + 1) q = q ^ (k + 1) * qbinomAt n (k + 1) q + qbinomAt n k q := by
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · have h1 := qbinomAt_mul_qFact (show k + 1 ≤ n + 1 by omega) q
    have h2 := qbinomAt_mul_qFact (show k + 1 ≤ n by omega) q
    have h3 := qbinomAt_mul_qFact (show k ≤ n by omega) q
    rw [Nat.add_sub_add_right] at h1
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfn : qFact q (n + 1) = qFact q n * qInt q (n + 1) := rfl
    have hfk : qFact q (k + 1) = qFact q k * qInt q (k + 1) := rfl
    have hfs : qFact q (n - k) = qFact q (n - (k + 1)) * qInt q (n - k) := by
      conv_lhs => rw [hsub, qFact, ← hsub]
    have hpos : 0 < qFact q (k + 1) * qFact q (n - k) :=
      mul_pos (qFact_pos hq (k + 1)) (qFact_pos hq (n - k))
    have heq :
        qbinomAt (n + 1) (k + 1) q * (qFact q (k + 1) * qFact q (n - k)) =
          (q ^ (k + 1) * qbinomAt n (k + 1) q + qbinomAt n k q) *
            (qFact q (k + 1) * qFact q (n - k)) := by
      calc qbinomAt (n + 1) (k + 1) q * (qFact q (k + 1) * qFact q (n - k))
          = qbinomAt (n + 1) (k + 1) q * qFact q (k + 1) * qFact q (n - k) := by ring
        _ = qFact q (n + 1) := h1
        _ = qFact q n * qInt q (n + 1) := hfn
        _ = qFact q n * (qInt q (k + 1) + q ^ (k + 1) * qInt q (n - k)) := by
            rw [← qInt_add, show k + 1 + (n - k) = n + 1 by omega]
        _ = qFact q n * qInt q (k + 1) + q ^ (k + 1) * qFact q n * qInt q (n - k) := by ring
        _ = (qbinomAt n k q * qFact q k * qFact q (n - k)) * qInt q (k + 1) +
              q ^ (k + 1) * (qbinomAt n (k + 1) q * qFact q (k + 1) * qFact q (n - (k + 1))) *
                qInt q (n - k) := by rw [h3, h2]
        _ = (q ^ (k + 1) * qbinomAt n (k + 1) q + qbinomAt n k q) *
              (qFact q (k + 1) * qFact q (n - k)) := by
            conv_rhs => rw [hfk, hfs]
            conv_lhs => rw [hfk, hfs]
            ring
    exact mul_right_cancel₀ hpos.ne' heq
  · rw [qbinomAt_self, qbinomAt_self, qbinomAt_eq_zero_of_lt (Nat.lt_succ_self k)]
    ring
  · rw [qbinomAt_eq_zero_of_lt (by omega), qbinomAt_eq_zero_of_lt (by omega),
        qbinomAt_eq_zero_of_lt hgt]
    ring

lemma b_top {q : ℝ} (hq : 0 < q) {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    b q k m (k - m) = qbinomAt k m q := by
  unfold b
  rw [show m + (k - m) - 1 = k - 1 by omega]
  rw [show k - 1 - (k - m) = m - 1 by omega, qbinomAt_self, mul_one]
  have hm_pos : 0 < qInt q m := qInt_pos hq hm1
  have hf_k : qFact q k = qFact q (k - 1) * qInt q k := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', qFact, ← hk']
  have hf_m : qFact q m = qFact q (m - 1) * qInt q m := by
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm', qFact, ← hm']
  have h1 := qbinomAt_mul_qFact hmk q
  have h2 := qbinomAt_mul_qFact (show k - m ≤ k - 1 by omega) q
  rw [show k - 1 - (k - m) = m - 1 by omega] at h2
  have hpos : 0 < qFact q (k - m) * qFact q (m - 1) :=
    mul_pos (qFact_pos hq (k - m)) (qFact_pos hq (m - 1))
  field_simp [hm_pos.ne']
  have heq :
      (qInt q k * qbinomAt (k - 1) (k - m) q) * (qFact q (k - m) * qFact q (m - 1)) =
        (qInt q m * qbinomAt k m q) * (qFact q (k - m) * qFact q (m - 1)) := by
    calc (qInt q k * qbinomAt (k - 1) (k - m) q) * (qFact q (k - m) * qFact q (m - 1))
        = qInt q k * (qbinomAt (k - 1) (k - m) q * qFact q (k - m) * qFact q (m - 1)) := by ring
      _ = qInt q k * qFact q (k - 1) := by rw [h2]
      _ = qFact q k := by rw [hf_k]; ring
      _ = qbinomAt k m q * qFact q m * qFact q (k - m) := h1.symm
      _ = (qInt q m * qbinomAt k m q) * (qFact q (k - m) * qFact q (m - 1)) := by rw [hf_m]; ring
  exact mul_right_cancel₀ hpos.ne' heq

lemma b_mul_qInt {q : ℝ} (hq : 0 < q) {k m : ℕ} (hm1 : 1 ≤ m) (j : ℕ) :
    b q k m j * qInt q m =
      qInt q k * qbinomAt (m + j - 1) j q * qbinomAt (k - 1 - j) (m - 1) q := by
  unfold b
  have hm_pos : 0 < qInt q m := qInt_pos hq hm1
  field_simp [hm_pos.ne']

lemma b_rec {q : ℝ} (hq : 0 < q) {k m j : ℕ}
    (hm2 : 2 ≤ m) (hmk : m ≤ k) (hj : j ≤ k + 1 - m) :
    b q (k + 1) m j =
      q ^ (k + 1 - m - j) * b q k (m - 1) j + b q k m j +
        if j = 0 then 0 else q ^ m * (b q k m (j - 1) - b q (k - 1) m (j - 1)) := by
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, add_zero, Nat.sub_zero]
    rw [b_zero hq (by omega) (by omega), b_zero hq (by omega) (by omega), b_zero hq (by omega) hmk]
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm', qbinomAt_pascal]
    rw [← hm', show k - (m - 1) = k + 1 - m by omega]
    ring
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    rw [if_neg hj0]
    by_cases hj_top : j = k + 1 - m
    · subst hj_top
      have hb1 : b q k m (k + 1 - m) = 0 := b_eq_zero_of_gt hm2 (by omega)
      have hb2 : b q (k - 1) m (k + 1 - m - 1) = 0 := b_eq_zero_of_gt hm2 (by omega)
      rw [hb1, hb2, add_zero, sub_zero, Nat.sub_self, pow_zero, one_mul]
      rw [show k + 1 - m - 1 = k - m by omega]
      rw [show (k + 1) - m = (k + 1) - m from rfl]
      rw [b_top hq (by omega) (by omega)]
      have h_b1 : b q k (m - 1) (k + 1 - m) = qbinomAt k (m - 1) q := by
        have := b_top hq (show 1 ≤ m - 1 by omega) (show m - 1 ≤ k by omega)
        rwa [show k - (m - 1) = k + 1 - m by omega] at this
      rw [h_b1, b_top hq (by omega) hmk]
      have hm' : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm', qbinomAt_pascal' hq]
      rw [← hm']
      ring
    · have hj_le : j ≤ k - m := by omega
      have hm_pos : 0 < qInt q m := qInt_pos hq (by omega)
      have hm1_pos : 0 < qInt q (m - 1) := qInt_pos hq (by omega)
      set Den := qInt q m * qFact q j * qFact q (m - 1) * qFact q (m - 1) * qFact q (k + 1 - m - j)
      have hDen_pos : 0 < Den := by
        have := qFact_pos hq j
        have := qFact_pos hq (m - 1)
        have := qFact_pos hq (k + 1 - m - j)
        positivity
      apply mul_right_cancel₀ hDen_pos.ne'
      have hfm : qFact q (m - 1) = qFact q (m - 2) * qInt q (m - 1) := by
        have hm' : m - 1 = (m - 2) + 1 := by omega
        conv_lhs => rw [hm', qFact, ← hm']
      have hfj : qFact q j = qFact q (j - 1) * qInt q j := by
        have hj' : j = (j - 1) + 1 := by omega
        conv_lhs => rw [hj', qFact, ← hj']
      have hfs : qFact q (k + 1 - m - j) = qFact q (k - m - j) * qInt q (k - j - m + 1) := by
        have hs' : k + 1 - m - j = (k - m - j) + 1 := by omega
        conv_lhs => rw [hs', qFact, show k - m - j + 1 = k - j - m + 1 by omega]
      have hf_mj : qFact q (m + j - 1) = qFact q (m + j - 2) * qInt q (m + j - 1) := by
        have h' : m + j - 1 = (m + j - 2) + 1 := by omega
        conv_lhs => rw [h', qFact, ← h']
      have hf_kj : qFact q (k - j) = qFact q (k - 1 - j) * qInt q (k - j) := by
        have h' : k - j = (k - 1 - j) + 1 := by omega
        conv_lhs => rw [h', qFact, ← h']
      have hq1 := qbinomAt_mul_qFact (show j ≤ m + j - 1 by omega) q
      rw [show m + j - 1 - j = m - 1 by omega] at hq1
      have hq2 := qbinomAt_mul_qFact (show m - 1 ≤ k - j by omega) q
      rw [show k - j - (m - 1) = k + 1 - m - j by omega] at hq2
      have hq3 := qbinomAt_mul_qFact (show j ≤ m + j - 2 by omega) q
      rw [show m + j - 2 - j = m - 2 by omega] at hq3
      have hq4 := qbinomAt_mul_qFact (show m - 2 ≤ k - 1 - j by omega) q
      rw [show k - 1 - j - (m - 2) = k + 1 - m - j by omega] at hq4
      have hq5 := qbinomAt_mul_qFact (show m - 1 ≤ k - 1 - j by omega) q
      rw [show k - 1 - j - (m - 1) = k - m - j by omega] at hq5
      have hq6 := qbinomAt_mul_qFact (show j - 1 ≤ m + j - 2 by omega) q
      rw [show m + j - 2 - (j - 1) = m - 1 by omega] at hq6
      have hb_lhs := b_mul_qInt hq (show 1 ≤ m by omega) j (k := k + 1)
      rw [show k + 1 - 1 - j = k - j by omega] at hb_lhs
      have hb_t1 := b_mul_qInt hq (show 1 ≤ m - 1 by omega) j (k := k)
      rw [show m - 1 + j - 1 = m + j - 2 by omega, show m - 1 - 1 = m - 2 by omega] at hb_t1
      have hb_t2 := b_mul_qInt hq (show 1 ≤ m by omega) j (k := k)
      have hb_t3 := b_mul_qInt hq (show 1 ≤ m by omega) (j - 1) (k := k)
      rw [show m + (j - 1) - 1 = m + j - 2 by omega, show k - 1 - (j - 1) = k - j by omega] at hb_t3
      have hb_t4 := b_mul_qInt hq (show 1 ≤ m by omega) (j - 1) (k := k - 1)
      rw [show m + (j - 1) - 1 = m + j - 2 by omega, show k - 1 - 1 - (j - 1) = k - 1 - j by omega] at hb_t4
      have hLHS :
          b q (k + 1) m j * Den =
            (qInt q (k + 1) * qInt q (m + j - 1) * qInt q (k - j)) *
              (qFact q (m + j - 2) * qFact q (k - 1 - j)) := by
        have hstep1 :
            b q (k + 1) m j * Den =
              (b q (k + 1) m j * qInt q m) * qFact q j * qFact q (m - 1) * qFact q (m - 1) *
                qFact q (k + 1 - m - j) := by dsimp [Den]; ring
        rw [hstep1, hb_lhs]
        have hstep2 :
            qInt q (k + 1) * qbinomAt (m + j - 1) j q * qbinomAt (k - j) (m - 1) q *
                qFact q j * qFact q (m - 1) * qFact q (m - 1) * qFact q (k + 1 - m - j) =
              qInt q (k + 1) * (qbinomAt (m + j - 1) j q * qFact q j * qFact q (m - 1)) *
                (qbinomAt (k - j) (m - 1) q * qFact q (m - 1) * qFact q (k + 1 - m - j)) := by ring
        rw [hstep2, hq1, hq2, hf_mj, hf_kj]
        ring
      have hT1' :
          (q ^ (k + 1 - m - j) * b q k (m - 1) j) * Den =
            (q ^ (k + 1 - m - j) * qInt q k * qInt q m * qInt q (m - 1)) *
              (qFact q (m + j - 2) * qFact q (k - 1 - j)) := by
        have hstep1 :
            (q ^ (k + 1 - m - j) * b q k (m - 1) j) * Den =
              q ^ (k + 1 - m - j) * qInt q m * (b q k (m - 1) j * qInt q (m - 1)) *
                qInt q (m - 1) * qFact q j * qFact q (m - 2) * qFact q (m - 2) *
                qFact q (k + 1 - m - j) := by dsimp [Den]; rw [hfm]; ring
        rw [hstep1, hb_t1]
        have hstep2 :
            q ^ (k + 1 - m - j) * qInt q m *
                (qInt q k * qbinomAt (m + j - 2) j q * qbinomAt (k - 1 - j) (m - 2) q) *
                qInt q (m - 1) * qFact q j * qFact q (m - 2) * qFact q (m - 2) *
                qFact q (k + 1 - m - j) =
              q ^ (k + 1 - m - j) * qInt q k * qInt q m * qInt q (m - 1) *
                (qbinomAt (m + j - 2) j q * qFact q j * qFact q (m - 2)) *
                (qbinomAt (k - 1 - j) (m - 2) q * qFact q (m - 2) * qFact q (k + 1 - m - j)) := by ring
        rw [hstep2, hq3, hq4]
        ring
      have hT2 :
          b q k m j * Den =
            (qInt q k * qInt q (m + j - 1) * qInt q (k - j - m + 1)) *
              (qFact q (m + j - 2) * qFact q (k - 1 - j)) := by
        have hstep1 :
            b q k m j * Den =
              (b q k m j * qInt q m) * qFact q j * qFact q (m - 1) * qFact q (m - 1) *
                qFact q (k + 1 - m - j) := by dsimp [Den]; ring
        rw [hstep1, hb_t2, hfs]
        have hstep2 :
            qInt q k * qbinomAt (m + j - 1) j q * qbinomAt (k - 1 - j) (m - 1) q *
                qFact q j * qFact q (m - 1) * qFact q (m - 1) *
                (qFact q (k - m - j) * qInt q (k - j - m + 1)) =
              qInt q k * (qbinomAt (m + j - 1) j q * qFact q j * qFact q (m - 1)) *
                (qbinomAt (k - 1 - j) (m - 1) q * qFact q (m - 1) * qFact q (k - m - j)) *
                qInt q (k - j - m + 1) := by ring
        rw [hstep2, hq1, hq5, hf_mj]
        ring
      have hT3 :
          (q ^ m * b q k m (j - 1)) * Den =
            (q ^ m * qInt q k * qInt q j * qInt q (k - j)) *
              (qFact q (m + j - 2) * qFact q (k - 1 - j)) := by
        have hstep1 :
            (q ^ m * b q k m (j - 1)) * Den =
              q ^ m * (b q k m (j - 1) * qInt q m) * qFact q j * qFact q (m - 1) *
                qFact q (m - 1) * qFact q (k + 1 - m - j) := by dsimp [Den]; ring
        rw [hstep1, hb_t3, hfj]
        have hstep2 :
            q ^ m * (qInt q k * qbinomAt (m + j - 2) (j - 1) q * qbinomAt (k - j) (m - 1) q) *
                (qFact q (j - 1) * qInt q j) * qFact q (m - 1) * qFact q (m - 1) *
                qFact q (k + 1 - m - j) =
              q ^ m * qInt q k * qInt q j *
                (qbinomAt (m + j - 2) (j - 1) q * qFact q (j - 1) * qFact q (m - 1)) *
                (qbinomAt (k - j) (m - 1) q * qFact q (m - 1) * qFact q (k + 1 - m - j)) := by ring
        rw [hstep2, hq6, hq2, hf_kj]
        ring
      have hT4 :
          (q ^ m * b q (k - 1) m (j - 1)) * Den =
            (q ^ m * qInt q (k - 1) * qInt q j * qInt q (k - j - m + 1)) *
              (qFact q (m + j - 2) * qFact q (k - 1 - j)) := by
        have hstep1 :
            (q ^ m * b q (k - 1) m (j - 1)) * Den =
              q ^ m * (b q (k - 1) m (j - 1) * qInt q m) * qFact q j * qFact q (m - 1) *
                qFact q (m - 1) * qFact q (k + 1 - m - j) := by dsimp [Den]; ring
        rw [hstep1, hb_t4, hfj, hfs]
        have hstep2 :
            q ^ m * (qInt q (k - 1) * qbinomAt (m + j - 2) (j - 1) q * qbinomAt (k - 1 - j) (m - 1) q) *
                (qFact q (j - 1) * qInt q j) * qFact q (m - 1) * qFact q (m - 1) *
                (qFact q (k - m - j) * qInt q (k - j - m + 1)) =
              q ^ m * qInt q (k - 1) * qInt q j * qInt q (k - j - m + 1) *
                (qbinomAt (m + j - 2) (j - 1) q * qFact q (j - 1) * qFact q (m - 1)) *
                (qbinomAt (k - 1 - j) (m - 1) q * qFact q (m - 1) * qFact q (k - m - j)) := by ring
        rw [hstep2, hq6, hq5]
        ring
      have hcore := qInt_core_id q hm2 hmk hj1 hj_le
      calc b q (k + 1) m j * Den
          = (qInt q (k + 1) * qInt q (m + j - 1) * qInt q (k - j)) *
              (qFact q (m + j - 2) * qFact q (k - 1 - j)) := hLHS
        _ = (q ^ (k + 1 - m - j) * qInt q k * qInt q m * qInt q (m - 1) +
              qInt q k * qInt q (m + j - 1) * qInt q (k - j - m + 1) +
              q ^ m * qInt q k * qInt q j * qInt q (k - j) -
              q ^ m * qInt q (k - 1) * qInt q j * qInt q (k - j - m + 1)) *
              (qFact q (m + j - 2) * qFact q (k - 1 - j)) := by rw [hcore]
        _ = (q ^ (k + 1 - m - j) * b q k (m - 1) j) * Den + b q k m j * Den +
              ((q ^ m * b q k m (j - 1)) * Den - (q ^ m * b q (k - 1) m (j - 1)) * Den) := by
            rw [hT1', hT2, hT3, hT4]; ring
        _ = (q ^ (k + 1 - m - j) * b q k (m - 1) j + b q k m j +
              q ^ m * (b q k m (j - 1) - b q (k - 1) m (j - 1))) * Den := by ring

noncomputable def A (t q : ℝ) (k m : ℕ) : ℝ :=
  if m ≤ k then
    (-1 : ℝ) ^ (k - m) * q ^ ((k - m) * (k - m - 1) / 2) * qbinomAt k m q * c k (k - m) t q
  else 0

lemma A_zero {t q : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    A t q k 0 = (-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * (1 + q ^ k * t ^ k) := by
  unfold A c
  rw [if_pos (Nat.zero_le k), Nat.sub_zero, dif_neg (lt_irrefl k), dif_neg (by omega),
      qbinomAt_zero, mul_one]

lemma tri_pred {k : ℕ} (hk : 1 ≤ k) :
    k * (k - 1) / 2 = (k - 1) * (k - 2) / 2 + (k - 1) := by
  have hk1 : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk1, Nat.add_sub_cancel]
  rw [tri_succ (k - 1), show k - 1 - 1 = k - 2 by omega]

lemma A_self (t q : ℝ) (k : ℕ) : A t q k k = 1 := by
  unfold A
  rw [if_pos le_rfl, Nat.sub_self, pow_zero, one_mul, Nat.zero_mul, Nat.zero_div, pow_zero,
      one_mul, qbinomAt_self, one_mul]
  cases k with
  | zero => simp [c]
  | succ k => simp [c, qbinomAt_zero, pow_zero]

lemma A_rec {t q : ℝ} (hq : 0 < q) {k m : ℕ} (hk : 2 ≤ k) (hm : m ≤ k + 1) :
    A t q (k + 1) m =
      (if m = 0 then 0 else q ^ (k + 1 - m) * A t q k (m - 1)) -
        q ^ (k - m) * (1 + q ^ (2 * m + 1) * t) * A t q k m -
        q ^ (2 * k) * t * A t q (k - 1) m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [↓reduceIte, Nat.sub_zero, mul_zero, zero_add, pow_one, zero_sub]
    rw [A_zero (by omega), A_zero (by omega), A_zero (by omega)]
    have htri1 : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
      rw [Nat.add_sub_cancel]; exact tri_succ k
    have htri2 : k * (k - 1) / 2 = (k - 1) * (k - 1 - 1) / 2 + (k - 1) := by
      simpa [show k - 1 - 1 = k - 2 by omega] using tri_pred (show 1 ≤ k by omega)
    have hpow1 : q ^ ((k + 1) * (k + 1 - 1) / 2) = q ^ k * q ^ (k * (k - 1) / 2) := by
      rw [htri1, pow_add]; ring
    have hpow2 : q ^ (2 * k) * q ^ ((k - 1) * (k - 1 - 1) / 2) =
        q * q ^ k * q ^ (k * (k - 1) / 2) := by
      have hexp : 2 * k + (k - 1) * (k - 1 - 1) / 2 = 1 + k + k * (k - 1) / 2 := by omega
      rw [← pow_add, hexp, pow_add, pow_add, pow_one]
    have hpow_t : t ^ (k + 1) = t * t ^ k := pow_succ' t k
    have hpow_t1 : t * t ^ (k - 1) = t ^ k := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hpow_q : q ^ (k + 1) = q * q ^ k := pow_succ' q k
    have hpow_q1 : q * q ^ (k - 1) = q ^ k := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hsign1 : (-1 : ℝ) ^ (k + 1) = - (-1 : ℝ) ^ k := by rw [pow_succ]; ring
    have hsign2 : (-1 : ℝ) ^ (k - 1) = - (-1 : ℝ) ^ k := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, pow_succ]
      ring
    rw [hsign1, hsign2, hpow1, hpow_q, hpow_t]
    calc - (-1 : ℝ) ^ k * (q ^ k * q ^ (k * (k - 1) / 2)) * (1 + q * q ^ k * (t * t ^ k))
        = - q ^ k * (1 + q * t) * ((-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * (1 + q ^ k * t ^ k)) +
            (-1 : ℝ) ^ k * (q * q ^ k * q ^ (k * (k - 1) / 2)) *
              (t + (q * q ^ (k - 1)) * (t * t ^ (k - 1)) / q) := by
            rw [hpow_q1, hpow_t1]
            have hq0 : q ≠ 0 := hq.ne'
            field_simp [hq0]
            ring
      _ = - q ^ k * (1 + q * t) * ((-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * (1 + q ^ k * t ^ k)) +
            (-1 : ℝ) ^ k * (q * q ^ k * q ^ (k * (k - 1) / 2)) *
              (t + q ^ (k - 1) * (t * t ^ (k - 1))) := by
            have hq0 : q ≠ 0 := hq.ne'
            congr 2; field_simp [hq0]
      _ = - (q ^ k * (1 + q * t) * ((-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * (1 + q ^ k * t ^ k))) -
            q ^ (2 * k) * t * (- (-1 : ℝ) ^ k * q ^ ((k - 1) * (k - 1 - 1) / 2) *
              (1 + q ^ (k - 1) * t ^ (k - 1))) := by
            have : q ^ (2 * k) * t * (- (-1 : ℝ) ^ k * q ^ ((k - 1) * (k - 1 - 1) / 2) *
                (1 + q ^ (k - 1) * t ^ (k - 1))) =
                - (-1 : ℝ) ^ k * (q ^ (2 * k) * q ^ ((k - 1) * (k - 1 - 1) / 2)) *
                  (t + q ^ (k - 1) * (t * t ^ (k - 1))) := by ring
            rw [this, hpow2]; ring
  · by_cases hm_top : m = k + 1
    · subst hm_top
      rw [if_neg hm0, Nat.sub_self, Nat.add_sub_cancel, pow_zero, one_mul, A_self, A_self]
      have h1 : A t q k (k + 1) = 0 := by unfold A; rw [if_neg (by omega)]
      have h2 : A t q (k - 1) (k + 1) = 0 := by unfold A; rw [if_neg (by omega)]
      rw [h1, h2]
      ring
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hmk : m ≤ k := by omega
      rw [if_neg hm0]
      by_cases hm_one : m = 1
      · subst hm_one
        have hA_k0 : A t q k 0 = (-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * (1 + q ^ k * t ^ k) :=
          A_zero (by omega)
        set S : ℕ → ℝ := fun n => ∑ j ∈ range n, q ^ (2 * j) * t ^ j
        have hS_succ : ∀ n, S (n + 1) = S n + q ^ (2 * n) * t ^ n := fun n =>
          Finset.sum_range_succ _ n
        have hS_shift : ∀ n, S (n + 1) = 1 + q ^ 2 * t * S n := fun n => by
          dsimp [S]
          rw [Finset.sum_range_succ']
          simp only [mul_zero, pow_zero, one_mul, Finset.mul_sum]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add, pow_succ']
          ring
        have hA_succ : A t q (k + 1) 1 =
            (-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * (qInt q (k + 1) * S (k + 1)) := by
          unfold A
          rw [if_pos (by omega), mul_assoc (_ * _),
              qbinomAt_mul_c (by omega) (by omega) t q hq, show k + 1 - 1 = k by omega]
          congr 1
          dsimp [S]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [b_one q (k + 1) j]
          ring
        have hA_k1 : A t q k 1 =
            (-1 : ℝ) ^ (k - 1) * q ^ ((k - 1) * (k - 2) / 2) * (qInt q k * S k) := by
          unfold A
          rw [if_pos hmk, mul_assoc (_ * _), qbinomAt_mul_c (by omega) hmk t q hq,
              show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega]
          congr 1
          dsimp [S]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [b_one q k j]
          ring
        have hA_km1 : A t q (k - 1) 1 =
            (-1 : ℝ) ^ (k - 2) * q ^ ((k - 2) * (k - 3) / 2) * (qInt q (k - 1) * S (k - 1)) := by
          unfold A
          rw [if_pos (by omega), mul_assoc (_ * _), qbinomAt_mul_c (by omega) (by omega) t q hq,
              show k - 1 - 1 - 1 = k - 3 by omega, show k - 1 - 1 + 1 = k - 1 by omega,
              show k - 1 - 1 = k - 2 by omega]
          congr 1
          dsimp [S]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [b_one q (k - 1) j]
          ring
        rw [hA_succ, hA_k0, hA_k1, hA_km1]
        have hsign1 : (-1 : ℝ) ^ (k - 1) = - (-1 : ℝ) ^ k := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hk1, pow_succ]
          ring
        have hsign2 : (-1 : ℝ) ^ (k - 2) = (-1 : ℝ) ^ k := by
          have hk2 : k = (k - 2) + 2 := by omega
          conv_rhs => rw [hk2, pow_add]
          norm_num
        have hpow1 : q ^ (k - 1) * q ^ ((k - 1) * (k - 2) / 2) = q ^ (k * (k - 1) / 2) := by
          rw [← pow_add, add_comm, ← tri_pred (show 1 ≤ k by omega)]
        have hpow2 : q ^ (2 * k) * q ^ ((k - 2) * (k - 3) / 2) = q ^ 3 * q ^ (k * (k - 1) / 2) := by
          have htriA : k * (k - 1) / 2 = (k - 1) * (k - 2) / 2 + (k - 1) := tri_pred (by omega)
          have htriB : (k - 1) * (k - 2) / 2 = (k - 2) * (k - 3) / 2 + (k - 2) := by
            simpa [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] using
              tri_pred (show 1 ≤ k - 1 by omega)
          have hexp : 2 * k + (k - 2) * (k - 3) / 2 = 3 + k * (k - 1) / 2 := by omega
          rw [← pow_add, hexp, pow_add]
        have hqint_k : qInt q (k + 1) = qInt q k + q ^ k := qInt_succ q k
        have hqint_k' : qInt q (k + 1) = 1 + q * qInt q k := qInt_succ' q k
        have hqint_km : qInt q k = qInt q (k - 1) + q ^ (k - 1) := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, qInt_succ]
        have hSk1 : S k = 1 + q ^ 2 * t * S (k - 1) := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, hS_shift]
        have hSk2 : S k + q ^ (2 * k) * t ^ k = 1 + q ^ 2 * t * S k := by
          rw [← hS_succ k, hS_shift k]
        have hq_k1 : q * q ^ (k - 1) = q ^ k := by
          rw [← pow_succ', show k - 1 + 1 = k by omega]
        have hinner :
            qInt q (k + 1) * S (k + 1) =
              q ^ k * (1 + q ^ k * t ^ k) + (1 + q ^ 3 * t) * (qInt q k * S k) -
                q ^ 3 * t * (qInt q (k - 1) * S (k - 1)) := by
          rw [hS_succ k]
          have h1 : q ^ 3 * t * S (k - 1) = q * (S k - 1) := by
            rw [hSk1]; ring
          have h2 : q ^ 3 * t * S k = q * (S k + q ^ (2 * k) * t ^ k - 1) := by
            rw [hSk2]; ring
          calc qInt q (k + 1) * (S k + q ^ (2 * k) * t ^ k)
              = (qInt q k + q ^ k) * S k + (1 + q * qInt q k) * (q ^ (2 * k) * t ^ k) := by
                rw [mul_add]; congr 1
                · rw [hqint_k]
                · rw [hqint_k']
            _ = q ^ k + q ^ (2 * k) * t ^ k + qInt q k * S k +
                  qInt q k * (q * (S k + q ^ (2 * k) * t ^ k - 1)) -
                  qInt q (k - 1) * (q * (S k - 1)) +
                  (qInt q (k - 1) - qInt q k) * (q * (S k - 1)) +
                  q ^ k * (S k - 1) := by ring
            _ = q ^ k + q ^ (2 * k) * t ^ k + qInt q k * S k +
                  qInt q k * (q ^ 3 * t * S k) -
                  qInt q (k - 1) * (q ^ 3 * t * S (k - 1)) +
                  (- q ^ (k - 1)) * (q * (S k - 1)) + q ^ k * (S k - 1) := by
                rw [← h1, ← h2, hqint_km]; ring
            _ = q ^ k * (1 + q ^ k * t ^ k) + (1 + q ^ 3 * t) * (qInt q k * S k) -
                  q ^ 3 * t * (qInt q (k - 1) * S (k - 1)) := by
                have : (- q ^ (k - 1)) * (q * (S k - 1)) = - (q * q ^ (k - 1)) * (S k - 1) := by ring
                rw [this, hq_k1]; ring
        calc (-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * (qInt q (k + 1) * S (k + 1))
            = (-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) *
                (q ^ k * (1 + q ^ k * t ^ k) + (1 + q ^ 3 * t) * (qInt q k * S k) -
                  q ^ 3 * t * (qInt q (k - 1) * S (k - 1))) := by rw [hinner]
          _ = q ^ k * ((-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * (1 + q ^ k * t ^ k)) +
                (1 + q ^ 3 * t) * ((-1 : ℝ) ^ k * (q ^ (k - 1) * q ^ ((k - 1) * (k - 2) / 2))) *
                  (qInt q k * S k) -
                t * ((-1 : ℝ) ^ k * (q ^ (2 * k) * q ^ ((k - 2) * (k - 3) / 2))) *
                  (qInt q (k - 1) * S (k - 1)) := by
              rw [hpow1, hpow2]; ring
          _ = q ^ (k + 1 - 1) * ((-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * (1 + q ^ k * t ^ k)) -
                q ^ (k - 1) * (1 + q ^ (2 * 1 + 1) * t) *
                  ((-1 : ℝ) ^ (k - 1) * q ^ ((k - 1) * (k - 2) / 2) * (qInt q k * S k)) -
                q ^ (2 * k) * t *
                  ((-1 : ℝ) ^ (k - 2) * q ^ ((k - 2) * (k - 3) / 2) * (qInt q (k - 1) * S (k - 1))) := by
              rw [hsign1, hsign2, Nat.add_sub_cancel]; ring
      · have hm2 : 2 ≤ m := by omega
        set pref := (-1 : ℝ) ^ (k + 1 - m) * q ^ ((k + 1 - m) * (k - m) / 2)
        have hA_succ : A t q (k + 1) m =
            pref * ∑ j ∈ range (k + 2 - m), b q (k + 1) m j * q ^ ((m + 1) * j) * t ^ j := by
          unfold A
          rw [if_pos (by omega), mul_assoc (_ * _),
              qbinomAt_mul_c hm1 (by omega) t q hq,
              show k + 1 - m - 1 = k - m by omega, show k + 1 - m + 1 = k + 2 - m by omega]
        have hA_km1 : A t q k (m - 1) =
            pref * ∑ j ∈ range (k + 2 - m), b q k (m - 1) j * q ^ (m * j) * t ^ j := by
          unfold A
          rw [if_pos (by omega), mul_assoc (_ * _),
              qbinomAt_mul_c (by omega) (by omega) t q hq,
              show k - (m - 1) = k + 1 - m by omega, show k + 1 - m - 1 = k - m by omega,
              show k + 1 - m + 1 = k + 2 - m by omega, show m - 1 + 1 = m by omega]
        have hA_km : A t q k m =
            (-1 : ℝ) ^ (k - m) * q ^ ((k - m) * (k - m - 1) / 2) *
              ∑ j ∈ range (k + 1 - m), b q k m j * q ^ ((m + 1) * j) * t ^ j := by
          unfold A
          rw [if_pos hmk, mul_assoc (_ * _), qbinomAt_mul_c hm1 hmk t q hq,
              show k - m + 1 = k + 1 - m by omega]
        have hA_prev : q ^ (2 * k) * t * A t q (k - 1) m =
            pref * ∑ j ∈ range (k + 2 - m),
                (if j = 0 then 0 else q ^ m * b q (k - 1) m (j - 1)) * q ^ ((m + 1) * j) * t ^ j := by
          by_cases hmk1 : m ≤ k - 1
          · unfold A
            rw [if_pos hmk1, mul_assoc (_ * _), qbinomAt_mul_c hm1 hmk1 t q hq]
            have hsign : (-1 : ℝ) ^ (k - 1 - m) = (-1 : ℝ) ^ (k + 1 - m) := by
              rw [show k + 1 - m = (k - 1 - m) + 2 by omega, pow_add]; norm_num
            have htriA : (k + 1 - m) * (k - m) / 2 =
                (k - m) * (k - m - 1) / 2 + (k - m) := by
              rw [show k + 1 - m = (k - m) + 1 by omega]; exact tri_succ (k - m)
            have htriB : (k - m) * (k - m - 1) / 2 =
                (k - 1 - m) * (k - 1 - m - 1) / 2 + (k - 1 - m) := by
              simpa [show k - m - 1 = k - 1 - m by omega, show k - m - 2 = k - 1 - m - 1 by omega]
                using tri_pred (show 1 ≤ k - m by omega)
            have hexp : 2 * k + (k - 1 - m) * (k - 1 - m - 1) / 2 =
                (k + 1 - m) * (k - m) / 2 + (2 * m + 1) := by omega
            have hpow : q ^ (2 * k) * q ^ ((k - 1 - m) * (k - 1 - m - 1) / 2) =
                q ^ ((k + 1 - m) * (k - m) / 2) * q ^ (2 * m + 1) := by
              rw [← pow_add, hexp, pow_add]
            have hshift :
                q ^ (2 * m + 1) * t *
                    ∑ j ∈ range (k - 1 - m + 1), b q (k - 1) m j * q ^ ((m + 1) * j) * t ^ j =
                  ∑ j ∈ range (k + 2 - m),
                    (if j = 0 then 0 else q ^ m * b q (k - 1) m (j - 1)) * q ^ ((m + 1) * j) * t ^ j := by
              have hr : k + 2 - m = (k + 1 - m) + 1 := by omega
              have hsplit_rhs :
                  ∑ j ∈ range (k + 2 - m),
                      (if j = 0 then 0 else q ^ m * b q (k - 1) m (j - 1)) * q ^ ((m + 1) * j) * t ^ j =
                    ∑ j ∈ range (k + 1 - m),
                      (if j + 1 = 0 then 0 else q ^ m * b q (k - 1) m j) * q ^ ((m + 1) * (j + 1)) *
                        t ^ (j + 1) := by
                rw [hr, Finset.sum_range_succ']
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                    Nat.add_sub_cancel, zero_mul, add_zero]
              rw [hsplit_rhs]
              have hr2 : k + 1 - m = (k - 1 - m + 1) + 1 := by omega
              have hsplit_rhs2 :
                  ∑ j ∈ range (k + 1 - m),
                      (if j + 1 = 0 then 0 else q ^ m * b q (k - 1) m j) * q ^ ((m + 1) * (j + 1)) *
                        t ^ (j + 1) =
                    ∑ j ∈ range (k - 1 - m + 1),
                      (if j + 1 = 0 then 0 else q ^ m * b q (k - 1) m j) * q ^ ((m + 1) * (j + 1)) *
                        t ^ (j + 1) := by
                rw [hr2, Finset.sum_range_succ, b_eq_zero_of_gt hm2 (by omega)]
                simp only [mul_zero]
                split_ifs <;> simp
              rw [hsplit_rhs2, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [if_neg (Nat.succ_ne_zero j)]
              calc q ^ (2 * m + 1) * t * (b q (k - 1) m j * q ^ ((m + 1) * j) * t ^ j)
                  = b q (k - 1) m j * (q ^ (2 * m + 1) * q ^ ((m + 1) * j)) * (t * t ^ j) := by ring
                _ = b q (k - 1) m j * q ^ (m + (m + 1) * (j + 1)) * t ^ (j + 1) := by
                    rw [← pow_add, show 2 * m + 1 + (m + 1) * j = m + (m + 1) * (j + 1) by ring,
                        ← pow_succ']
                _ = q ^ m * b q (k - 1) m j * q ^ ((m + 1) * (j + 1)) * t ^ (j + 1) := by
                    rw [pow_add]; ring
            have hX :
                (-1 : ℝ) ^ (k + 1 - m) * (q ^ ((k + 1 - m) * (k - m) / 2) * q ^ (2 * m + 1)) *
                    (t * ∑ j ∈ range (k - 1 - m + 1), b q (k - 1) m j * q ^ ((m + 1) * j) * t ^ j) =
                  pref * (q ^ (2 * m + 1) * t *
                    ∑ j ∈ range (k - 1 - m + 1), b q (k - 1) m j * q ^ ((m + 1) * j) * t ^ j) := by
              dsimp [pref]; ring
            calc q ^ (2 * k) * t *
                  ((-1 : ℝ) ^ (k - 1 - m) * q ^ ((k - 1 - m) * (k - 1 - m - 1) / 2) *
                    ∑ j ∈ range (k - 1 - m + 1), b q (k - 1) m j * q ^ ((m + 1) * j) * t ^ j)
                = (-1 : ℝ) ^ (k + 1 - m) *
                    (q ^ (2 * k) * q ^ ((k - 1 - m) * (k - 1 - m - 1) / 2)) *
                    (t * ∑ j ∈ range (k - 1 - m + 1), b q (k - 1) m j * q ^ ((m + 1) * j) * t ^ j) := by
                  rw [hsign]; ring
              _ = pref * (q ^ (2 * m + 1) * t *
                    ∑ j ∈ range (k - 1 - m + 1), b q (k - 1) m j * q ^ ((m + 1) * j) * t ^ j) := by
                  rw [hpow, hX]
              _ = pref * ∑ j ∈ range (k + 2 - m),
                    (if j = 0 then 0 else q ^ m * b q (k - 1) m (j - 1)) * q ^ ((m + 1) * j) * t ^ j := by
                  rw [hshift]
          · have hA_eq0 : A t q (k - 1) m = 0 := by unfold A; rw [if_neg hmk1]
            rw [hA_eq0, mul_zero]
            have hsum0 :
                ∑ j ∈ range (k + 2 - m),
                  (if j = 0 then 0 else q ^ m * b q (k - 1) m (j - 1)) * q ^ ((m + 1) * j) * t ^ j = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              split_ifs with hj0
              · simp
              · rw [b_eq_zero_of_gt hm2 (by omega), mul_zero, zero_mul, zero_mul]
            rw [hsum0, mul_zero]
        have hterm1 :
            q ^ (k + 1 - m) * A t q k (m - 1) =
              pref * ∑ j ∈ range (k + 2 - m),
                q ^ (k + 1 - m - j) * b q k (m - 1) j * q ^ ((m + 1) * j) * t ^ j := by
          rw [hA_km1, mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ k + 1 - m := by
            have := Finset.mem_range.mp hj
            omega
          have hmj : (m + 1) * j = m * j + j := by ring
          have hexp : k + 1 - m + m * j = (k + 1 - m - j) + (m + 1) * j := by omega
          calc q ^ (k + 1 - m) * (b q k (m - 1) j * q ^ (m * j) * t ^ j)
              = b q k (m - 1) j * (q ^ (k + 1 - m) * q ^ (m * j)) * t ^ j := by ring
            _ = b q k (m - 1) j * q ^ ((k + 1 - m - j) + (m + 1) * j) * t ^ j := by
                rw [← pow_add, hexp]
            _ = q ^ (k + 1 - m - j) * b q k (m - 1) j * q ^ ((m + 1) * j) * t ^ j := by
                rw [pow_add]; ring
        have hterm2 :
            q ^ (k - m) * (1 + q ^ (2 * m + 1) * t) * A t q k m =
              - pref * ∑ j ∈ range (k + 2 - m),
                (b q k m j + (if j = 0 then 0 else q ^ m * b q k m (j - 1))) *
                  q ^ ((m + 1) * j) * t ^ j := by
          have hsign : (-1 : ℝ) ^ (k - m) = - (-1 : ℝ) ^ (k + 1 - m) := by
            rw [show k + 1 - m = (k - m) + 1 by omega, pow_succ]; ring
          have htri : (k + 1 - m) * (k - m) / 2 = (k - m) * (k - m - 1) / 2 + (k - m) := by
            rw [show k + 1 - m = (k - m) + 1 by omega]; exact tri_succ (k - m)
          have hpow : q ^ (k - m) * q ^ ((k - m) * (k - m - 1) / 2) =
              q ^ ((k + 1 - m) * (k - m) / 2) := by
            rw [← pow_add, add_comm, htri]
          have h1 :
              ∑ j ∈ range (k + 1 - m), b q k m j * q ^ ((m + 1) * j) * t ^ j =
                ∑ j ∈ range (k + 2 - m), b q k m j * q ^ ((m + 1) * j) * t ^ j := by
            rw [show k + 2 - m = (k + 1 - m) + 1 by omega, Finset.sum_range_succ,
                b_eq_zero_of_gt hm2 (by omega)]
            simp
          have h2 :
              q ^ (2 * m + 1) * t *
                  ∑ j ∈ range (k + 1 - m), b q k m j * q ^ ((m + 1) * j) * t ^ j =
                ∑ j ∈ range (k + 2 - m),
                  (if j = 0 then 0 else q ^ m * b q k m (j - 1)) * q ^ ((m + 1) * j) * t ^ j := by
            rw [show k + 2 - m = (k + 1 - m) + 1 by omega, Finset.sum_range_succ']
            simp only [if_true, zero_mul, add_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [if_neg (Nat.succ_ne_zero j), Nat.succ_sub_one]
            calc q ^ (2 * m + 1) * t * (b q k m j * q ^ ((m + 1) * j) * t ^ j)
                = b q k m j * (q ^ (2 * m + 1) * q ^ ((m + 1) * j)) * (t * t ^ j) := by ring
              _ = b q k m j * q ^ (m + (m + 1) * (j + 1)) * t ^ (j + 1) := by
                  rw [← pow_add, show 2 * m + 1 + (m + 1) * j = m + (m + 1) * (j + 1) by ring,
                      ← pow_succ']
              _ = q ^ m * b q k m j * q ^ ((m + 1) * (j + 1)) * t ^ (j + 1) := by
                  rw [pow_add]; ring
          have hX2 :
              q ^ (k - m) * (1 + q ^ (2 * m + 1) * t) * A t q k m =
                - pref * (∑ j ∈ range (k + 1 - m), b q k m j * q ^ ((m + 1) * j) * t ^ j +
                  q ^ (2 * m + 1) * t *
                    ∑ j ∈ range (k + 1 - m), b q k m j * q ^ ((m + 1) * j) * t ^ j) := by
            calc q ^ (k - m) * (1 + q ^ (2 * m + 1) * t) * A t q k m
                = (- (-1 : ℝ) ^ (k + 1 - m)) * (q ^ (k - m) * q ^ ((k - m) * (k - m - 1) / 2)) *
                    ((1 + q ^ (2 * m + 1) * t) *
                      ∑ j ∈ range (k + 1 - m), b q k m j * q ^ ((m + 1) * j) * t ^ j) := by
                  rw [hA_km, hsign]; ring
              _ = - pref * (∑ j ∈ range (k + 1 - m), b q k m j * q ^ ((m + 1) * j) * t ^ j +
                    q ^ (2 * m + 1) * t *
                      ∑ j ∈ range (k + 1 - m), b q k m j * q ^ ((m + 1) * j) * t ^ j) := by
                  rw [hpow]; dsimp [pref]; ring
          rw [hX2, h2, h1, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hA_succ, hterm1, hterm2, hA_prev]
        calc pref * ∑ j ∈ range (k + 2 - m), b q (k + 1) m j * q ^ ((m + 1) * j) * t ^ j
            = pref * ∑ j ∈ range (k + 2 - m),
                (q ^ (k + 1 - m - j) * b q k (m - 1) j +
                  (b q k m j + (if j = 0 then 0 else q ^ m * b q k m (j - 1))) -
                  (if j = 0 then 0 else q ^ m * b q (k - 1) m (j - 1))) *
                    q ^ ((m + 1) * j) * t ^ j := by
              congr 1
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_le : j ≤ k + 1 - m := by
                have := Finset.mem_range.mp hj
                omega
              rw [b_rec hq hm2 hmk hj_le]
              split_ifs <;> ring
          _ = pref * ∑ j ∈ range (k + 2 - m),
                  q ^ (k + 1 - m - j) * b q k (m - 1) j * q ^ ((m + 1) * j) * t ^ j -
                - pref * ∑ j ∈ range (k + 2 - m),
                  (b q k m j + (if j = 0 then 0 else q ^ m * b q k m (j - 1))) *
                    q ^ ((m + 1) * j) * t ^ j -
                pref * ∑ j ∈ range (k + 2 - m),
                  (if j = 0 then 0 else q ^ m * b q (k - 1) m (j - 1)) * q ^ ((m + 1) * j) * t ^ j := by
              simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                  mul_add, mul_sub, neg_mul]
              ring

/-! ### Step 3: Polynomial bases $P_m$ and $T_k$ and change-of-basis identities -/

noncomputable def P (t q : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => P t q n * (C (1 + q ^ (2 * n + 1) * t) + C (q ^ n) * X)

noncomputable def T (t q : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2 - C (2 * q * t)
  | k + 3 => X * T t q (k + 2) - C (q * t) * T t q (k + 1)

lemma lin_natDegree {a b : ℝ} (hb : b ≠ 0) : (C a + C b * X).natDegree = 1 := by
  have h1 : (C b * X).natDegree = 1 := Polynomial.natDegree_C_mul_X b hb
  have h0 : (C a).natDegree < (C b * X).natDegree := by
    rw [Polynomial.natDegree_C, h1]
    exact Nat.zero_lt_one
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h0, h1]

lemma lin_leadingCoeff {a b : ℝ} (hb : b ≠ 0) : (C a + C b * X).leadingCoeff = b := by
  rw [Polynomial.leadingCoeff, lin_natDegree hb]
  simp

lemma P_natDegree_and_leadingCoeff {q : ℝ} (hq : 0 < q) (t : ℝ) (n : ℕ) :
    (P t q n).natDegree = n ∧ (P t q n).leadingCoeff = q ^ (n * (n - 1) / 2) ∧ P t q n ≠ 0 := by
  induction n with
  | zero =>
    simp [P]
  | succ n ih =>
    rcases ih with ⟨hdeg, hlead, hne⟩
    have hqn : q ^ n ≠ 0 := pow_ne_zero n hq.ne'
    have hlin_deg : (C (1 + q ^ (2 * n + 1) * t) + C (q ^ n) * X).natDegree = 1 :=
      lin_natDegree hqn
    have hlin_lead : (C (1 + q ^ (2 * n + 1) * t) + C (q ^ n) * X).leadingCoeff = q ^ n :=
      lin_leadingCoeff hqn
    have hlin_ne : C (1 + q ^ (2 * n + 1) * t) + C (q ^ n) * X ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hlin_deg
      omega
    refine ⟨?_, ?_, mul_ne_zero hne hlin_ne⟩
    · rw [P, Polynomial.natDegree_mul hne hlin_ne, hdeg, hlin_deg]
    · rw [P, Polynomial.leadingCoeff_mul, hlead, hlin_lead, Nat.add_sub_cancel, tri_succ n, pow_add]

lemma P_natDegree {q : ℝ} (hq : 0 < q) (t : ℝ) (n : ℕ) : (P t q n).natDegree = n :=
  (P_natDegree_and_leadingCoeff hq t n).1

lemma P_ne_zero {q : ℝ} (hq : 0 < q) (t : ℝ) (n : ℕ) : P t q n ≠ 0 :=
  (P_natDegree_and_leadingCoeff hq t n).2.2

lemma P_linear_indep {q : ℝ} (hq : 0 < q) (t : ℝ) (n : ℕ) (α : ℕ → ℝ)
    (h : ∑ m ∈ range (n + 1), C (α m) * P t q m = 0) : ∀ m ≤ n, α m = 0 := by
  induction n generalizing α with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    simp [P] at h
    exact h
  | succ n ih =>
    rw [Finset.sum_range_succ] at h
    set S_low := ∑ m ∈ range (n + 1), C (α m) * P t q m
    have hdeg_low : S_low.natDegree ≤ n := by
      refine Polynomial.natDegree_sum_le_of_forall_le (range (n + 1)) _ fun m hm => ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      by_cases hα : α m = 0
      · simp [hα]
      · calc (C (α m) * P t q m).natDegree
            ≤ (C (α m)).natDegree + (P t q m).natDegree := Polynomial.natDegree_mul_le
          _ = 0 + m := by rw [Polynomial.natDegree_C, P_natDegree hq t m]
          _ ≤ n := by omega
    have hα_top : α (n + 1) = 0 := by
      by_contra hne
      have hdeg_top : (C (α (n + 1)) * P t q (n + 1)).natDegree = n + 1 := by
        rw [Polynomial.natDegree_C_mul hne, P_natDegree hq t (n + 1)]
      have hlt : S_low.natDegree < (C (α (n + 1)) * P t q (n + 1)).natDegree := by omega
      have hdeg_sum := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
      rw [h, Polynomial.natDegree_zero, hdeg_top] at hdeg_sum
      omega
    have h_low_zero : S_low = 0 := by
      rw [hα_top, map_zero, zero_mul, add_zero] at h
      exact h
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact hα_top
    · exact ih α h_low_zero m (Nat.lt_succ_iff.mp hlt)

lemma P_eval_add_div (t q : ℝ) {z : ℝ} (hz : z ≠ 0) (n : ℕ) :
    (P t q n).eval (z + q * t / z) =
      (∏ i ∈ range n, (1 + q ^ i * z)) * (∏ i ∈ range n, (1 + q ^ (i + 1) * t / z)) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P, Polynomial.eval_mul, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    have hlin : (C (1 + q ^ (2 * n + 1) * t) + C (q ^ n) * X).eval (z + q * t / z) =
        (1 + q ^ n * z) * (1 + q ^ (n + 1) * t / z) := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [show 2 * n + 1 = n + (n + 1) by omega, pow_add, pow_succ' q n]
      field_simp [hz]
      ring
    rw [hlin]
    ring

lemma T_eval_add_div (t q : ℝ) {z : ℝ} (hz : z ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    (T t q k).eval (z + q * t / z) = z ^ k + (q * t) ^ k / z ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | k
    · omega
    · simp [T]
    · simp only [T, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hz]
      ring
    · rw [T, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C]
      rw [ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega)]
      field_simp [hz]
      ring

lemma two_mul_tri (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring]
    cases m with
    | zero => simp
    | succ d =>
      rw [show 2 * (d + 1) * (2 * (d + 1) - 1) = 2 * ((d + 1) * (2 * (d + 1) - 1)) by ring,
          Nat.mul_div_right _ (by norm_num)]
  · rw [Nat.add_sub_cancel, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
        Nat.mul_div_right _ (by norm_num)]

lemma tri_add_tri_add (j : ℕ) : j * (j - 1) / 2 + j * (j - 1) / 2 + j = j ^ 2 := by
  have h := two_mul_tri j
  cases j with
  | zero => simp
  | succ d =>
    have h1 : (d + 1) * d = d * d + d := by ring
    have h2 : (d + 1) ^ 2 = d * d + 2 * d + 1 := by ring
    rw [Nat.add_sub_cancel] at h ⊢
    rw [h1] at h
    omega

lemma tri_add_tri_cross (k j : ℕ) :
    (k + j) * (k + j - 1) / 2 + j * (j - 1) / 2 + j = k * (k - 1) / 2 + j ^ 2 + k * j := by
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  rw [mul_add, mul_add, mul_add, mul_add, two_mul_tri, two_mul_tri, two_mul_tri]
  cases k with
  | zero =>
    simp only [zero_add]
    cases j with
    | zero => simp
    | succ j => simp; ring
  | succ k' =>
    cases j with
    | zero => simp
    | succ j' =>
      simp only [Nat.add_sub_cancel, show k' + 1 + (j' + 1) - 1 = k' + j' + 1 by omega]
      ring

lemma P_eval_eq_D_T_eval {q : ℝ} (hq : 0 < q) (t : ℝ) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    (P t q n).eval (z + q * t / z) =
      (∑ k ∈ range (n + 1), C (q ^ (k * (k - 1) / 2) * D n k t q) * T t q k).eval (z + q * t / z) := by
  rw [P_eval_add_div t q hz n]
  have hprod2 : ∏ i ∈ range n, (1 + q ^ (i + 1) * t / z) =
      ∏ i ∈ range n, (1 + q ^ i * (q * t / z)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_succ']
    ring
  rw [hprod2, prod_one_add_pow_mul n q z, prod_one_add_pow_mul n q (q * t / z)]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set S := range (n + 1) ×ˢ range (n + 1)
  set F : ℕ × ℕ → ℝ := fun p =>
    q ^ (p.1 * (p.1 - 1) / 2) * qbinomAt n p.1 q * z ^ p.1 *
      (q ^ (p.2 * (p.2 - 1) / 2) * qbinomAt n p.2 q * (q * t / z) ^ p.2)
  have hsplit1 :
      ∑ p ∈ S, F p = ∑ p ∈ S.filter (fun p => p.1 = p.2), F p +
        ∑ p ∈ S.filter (fun p => p.1 ≠ p.2), F p :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 = p.2) F).symm
  have hsplit2 :
      ∑ p ∈ S.filter (fun p => p.1 ≠ p.2), F p =
        ∑ p ∈ S.filter (fun p => p.2 < p.1), F p +
          ∑ p ∈ S.filter (fun p => p.1 < p.2), F p := by
    have h := (Finset.sum_filter_add_sum_filter_not (S.filter (fun p => p.1 ≠ p.2))
      (fun p => p.2 < p.1) F).symm
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have h1 : S.filter (fun p => p.1 ≠ p.2 ∧ p.2 < p.1) = S.filter (fun p => p.2 < p.1) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> intro hp <;> refine ⟨hp.1, ?_⟩
      · exact hp.2.2
      · exact ⟨ne_of_gt hp.2, hp.2⟩
    have h2 : S.filter (fun p => p.1 ≠ p.2 ∧ ¬ p.2 < p.1) = S.filter (fun p => p.1 < p.2) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> intro hp <;> refine ⟨hp.1, ?_⟩
      · omega
      · exact ⟨ne_of_lt hp.2, not_lt.mpr (le_of_lt hp.2)⟩
    rw [h1, h2] at h
    exact h
  have hdiag : ∑ p ∈ S.filter (fun p => p.1 = p.2), F p = D n 0 t q := by
    rw [D, Nat.sub_zero]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range] at hp
      exact Finset.mem_range.mpr hp.1.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      ext
      · exact heq
      · rw [← hp₁.2, ← hp₂.2, heq]
    · intro j hj
      refine ⟨(j, j), ?_, rfl⟩
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨Finset.mem_range.mp hj, Finset.mem_range.mp hj⟩, trivial⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rcases p with ⟨a, j⟩
      rcases hp with ⟨_, hp2⟩
      dsimp at hp2 ⊢
      rw [hp2]
      dsimp [F]
      rw [zero_mul, add_zero, zero_add]
      have hzpow : z ^ j * (q * t / z) ^ j = q ^ j * t ^ j := by
        rw [div_pow, mul_pow]
        field_simp [pow_ne_zero j hz]
      calc q ^ (j * (j - 1) / 2) * qbinomAt n j q * z ^ j *
            (q ^ (j * (j - 1) / 2) * qbinomAt n j q * (q * t / z) ^ j)
          = q ^ (j * (j - 1) / 2) * q ^ (j * (j - 1) / 2) * (z ^ j * (q * t / z) ^ j) *
              qbinomAt n j q * qbinomAt n j q := by ring
        _ = q ^ (j * (j - 1) / 2 + j * (j - 1) / 2 + j) * qbinomAt n j q * qbinomAt n j q * t ^ j := by
            rw [hzpow, pow_add, pow_add]; ring
        _ = q ^ (j ^ 2) * qbinomAt n j q * qbinomAt n j q * t ^ j := by
            rw [tri_add_tri_add]
  have hupper :
      ∑ p ∈ S.filter (fun p => p.2 < p.1), F p =
        ∑ k ∈ Icc 1 n, q ^ (k * (k - 1) / 2) * D n k t q * z ^ k := by
    have hsig :
        ∑ k ∈ Icc 1 n, q ^ (k * (k - 1) / 2) * D n k t q * z ^ k =
          ∑ x ∈ (Icc 1 n).sigma (fun k => range (n - k + 1)),
            q ^ (x.1 * (x.1 - 1) / 2) *
              (q ^ (x.2 ^ 2 + x.1 * x.2) * qbinomAt n x.2 q * qbinomAt n (x.1 + x.2) q * t ^ x.2) *
                z ^ x.1 := by
      have h1 :
          ∑ k ∈ Icc 1 n, q ^ (k * (k - 1) / 2) * D n k t q * z ^ k =
            ∑ k ∈ Icc 1 n, ∑ j ∈ range (n - k + 1),
              q ^ (k * (k - 1) / 2) *
                (q ^ (j ^ 2 + k * j) * qbinomAt n j q * qbinomAt n (k + j) q * t ^ j) * z ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [D, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [h1, Finset.sum_sigma']
    rw [hsig]
    refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      injection heq with h1 h2
      ext <;> omega
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx
      have hx1 : 1 ≤ x.1 := hx.1.1
      have hx1' : x.1 ≤ n := hx.1.2
      have hx2 : x.2 ≤ n - x.1 := Nat.lt_succ_iff.mp hx.2
      refine ⟨(x.1 + x.2, x.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
        omega
      · simp only [Nat.add_sub_cancel]
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rcases p with ⟨a, j⟩
      dsimp [F] at hp ⊢
      set k := a - j
      have ha : a = k + j := by omega
      rw [ha]
      have hzpow : z ^ (k + j) * (q * t / z) ^ j = q ^ j * t ^ j * z ^ k := by
        rw [pow_add, div_pow, mul_pow]
        field_simp [pow_ne_zero j hz]
      calc q ^ ((k + j) * (k + j - 1) / 2) * qbinomAt n (k + j) q * z ^ (k + j) *
            (q ^ (j * (j - 1) / 2) * qbinomAt n j q * (q * t / z) ^ j)
          = (q ^ ((k + j) * (k + j - 1) / 2) * q ^ (j * (j - 1) / 2) * (z ^ (k + j) * (q * t / z) ^ j)) *
              qbinomAt n j q * qbinomAt n (k + j) q := by ring
        _ = q ^ ((k + j) * (k + j - 1) / 2 + j * (j - 1) / 2 + j) *
              qbinomAt n j q * qbinomAt n (k + j) q * t ^ j * z ^ k := by
            rw [hzpow, pow_add, pow_add]; ring
        _ = q ^ (k * (k - 1) / 2) *
              (q ^ (j ^ 2 + k * j) * qbinomAt n j q * qbinomAt n (k + j) q * t ^ j) * z ^ k := by
            rw [tri_add_tri_cross, pow_add, pow_add]; ring
  have hlower :
      ∑ p ∈ S.filter (fun p => p.1 < p.2), F p =
        ∑ k ∈ Icc 1 n, q ^ (k * (k - 1) / 2) * D n k t q * ((q * t) ^ k / z ^ k) := by
    have hsig :
        ∑ k ∈ Icc 1 n, q ^ (k * (k - 1) / 2) * D n k t q * ((q * t) ^ k / z ^ k) =
          ∑ x ∈ (Icc 1 n).sigma (fun k => range (n - k + 1)),
            q ^ (x.1 * (x.1 - 1) / 2) *
              (q ^ (x.2 ^ 2 + x.1 * x.2) * qbinomAt n x.2 q * qbinomAt n (x.1 + x.2) q * t ^ x.2) *
                ((q * t) ^ x.1 / z ^ x.1) := by
      have h1 :
          ∑ k ∈ Icc 1 n, q ^ (k * (k - 1) / 2) * D n k t q * ((q * t) ^ k / z ^ k) =
            ∑ k ∈ Icc 1 n, ∑ j ∈ range (n - k + 1),
              q ^ (k * (k - 1) / 2) *
                (q ^ (j ^ 2 + k * j) * qbinomAt n j q * qbinomAt n (k + j) q * t ^ j) *
                  ((q * t) ^ k / z ^ k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [D, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [h1, Finset.sum_sigma']
    rw [hsig]
    refine Finset.sum_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      injection heq with h1 h2
      ext <;> omega
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx
      have hx1 : 1 ≤ x.1 := hx.1.1
      have hx1' : x.1 ≤ n := hx.1.2
      have hx2 : x.2 ≤ n - x.1 := Nat.lt_succ_iff.mp hx.2
      refine ⟨(x.2, x.1 + x.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
        omega
      · simp only [Nat.add_sub_cancel]
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rcases p with ⟨a, j⟩
      dsimp [F] at hp ⊢
      set k := j - a
      have hj : j = k + a := by omega
      rw [hj]
      have hzpow : z ^ a * (q * t / z) ^ (k + a) = q ^ a * t ^ a * ((q * t) ^ k / z ^ k) := by
        rw [pow_add, div_pow, div_pow, mul_pow]
        field_simp [pow_ne_zero a hz, pow_ne_zero k hz]
        rw [mul_pow]
        ring
      calc q ^ (a * (a - 1) / 2) * qbinomAt n a q * z ^ a *
            (q ^ ((k + a) * (k + a - 1) / 2) * qbinomAt n (k + a) q * (q * t / z) ^ (k + a))
          = (q ^ ((k + a) * (k + a - 1) / 2) * q ^ (a * (a - 1) / 2) * (z ^ a * (q * t / z) ^ (k + a))) *
              qbinomAt n a q * qbinomAt n (k + a) q := by ring
        _ = q ^ ((k + a) * (k + a - 1) / 2 + a * (a - 1) / 2 + a) *
              qbinomAt n a q * qbinomAt n (k + a) q * t ^ a * ((q * t) ^ k / z ^ k) := by
            rw [hzpow, pow_add, pow_add]; ring
        _ = q ^ (k * (k - 1) / 2) *
              (q ^ (a ^ 2 + k * a) * qbinomAt n a q * qbinomAt n (k + a) q * t ^ a) *
                ((q * t) ^ k / z ^ k) := by
            rw [tri_add_tri_cross, pow_add, pow_add]; ring
  have hRHS :
      (∑ k ∈ range (n + 1), C (q ^ (k * (k - 1) / 2) * D n k t q) * T t q k).eval (z + q * t / z) =
        D n 0 t q + ∑ k ∈ Icc 1 n, q ^ (k * (k - 1) / 2) * D n k t q * (z ^ k + (q * t) ^ k / z ^ k) := by
    rw [Polynomial.eval_finsetSum, Finset.sum_range_succ']
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, one_mul, Polynomial.eval_mul,
        Polynomial.eval_C, T]
    simp only [Polynomial.eval_one, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ _ k₂ _ heq
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨k - 1, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · omega
    · intro k _
      rw [T_eval_add_div t q hz (k + 1) (Nat.succ_pos k)]
  rw [hsplit1, hsplit2, hdiag, hupper, hlower, hRHS, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma P_eq_sum_D_T {q : ℝ} (hq : 0 < q) (t : ℝ) (n : ℕ) :
    P t q n = ∑ k ∈ range (n + 1), C (q ^ (k * (k - 1) / 2) * D n k t q) * T t q k := by
  set f : Polynomial ℝ :=
    P t q n - ∑ k ∈ range (n + 1), C (q ^ (k * (k - 1) / 2) * D n k t q) * T t q k
  by_contra hne
  have hf_ne : f ≠ 0 := sub_ne_zero.mpr hne
  set B : ℝ := f.roots.toFinset.sum (fun r => |r|) + 1
  set z : ℝ := max (|q * t| + 1) (B + 2)
  have hz_pos : 0 < z := by
    have : 1 ≤ |q * t| + 1 := le_add_of_nonneg_left (abs_nonneg _)
    have : 1 ≤ z := le_trans this (le_max_left _ _)
    linarith
  have hz_ne : z ≠ 0 := hz_pos.ne'
  have hroot : f.IsRoot (z + q * t / z) := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, P_eval_eq_D_T_eval hq t n hz_ne, sub_self]
  have hmem : z + q * t / z ∈ f.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr hroot)
  have hle_sum : z + q * t / z ≤ f.roots.toFinset.sum (fun r => |r|) := by
    calc z + q * t / z ≤ |z + q * t / z| := le_abs_self _
      _ ≤ f.roots.toFinset.sum (fun r => |r|) :=
        Finset.single_le_sum (fun r _ => abs_nonneg r) hmem
  have hqt_div : -1 ≤ q * t / z := by
    have h1 : |q * t| ≤ z := le_trans (by linarith) (le_max_left _ _)
    have h2 : -z ≤ q * t := neg_le_of_abs_le h1
    rw [le_div_iff₀ hz_pos]
    linarith
  have hgt_B : B < z + q * t / z := by
    have hB : B + 2 ≤ z := le_max_right _ _
    linarith
  linarith

lemma c_two_one (t q : ℝ) : c 2 1 t q = 1 + q ^ 2 * t := by
  unfold c
  rw [dif_pos (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [qbinomAt_zero, qbinomAt_self]

lemma T_eq_sum_A_P {q : ℝ} (hq : 0 < q) (t : ℝ) (k : ℕ) :
    C (q ^ (k * (k - 1) / 2)) * T t q k = ∑ m ∈ range (k + 1), C (A t q k m) * P t q m := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | K'
    · simp [T, P, A_self]
    · simp only [T, Finset.sum_range_succ, A_self, A_zero (by omega : 1 ≤ 1)]
      simp [P, pow_zero]
      ring
    · simp only [show 2 * (2 - 1) / 2 = 1 by decide, pow_one, T]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hA0 : A t q 2 0 = q * (1 + q ^ 2 * t ^ 2) := by
        simpa [show 2 * (2 - 1) / 2 = 1 by decide] using A_zero (t := t) (q := q) (k := 2) (by omega)
      have hA1 : A t q 2 1 = -(1 + q) * (1 + q ^ 2 * t) := by
        unfold A
        rw [if_pos (by omega), show 2 - 1 = 1 by rfl, Nat.sub_self, pow_one, pow_zero,
            show qbinomAt 2 1 q = 1 + q by
              have hp := qbinomAt_pascal 1 0 q
              simp [qbinomAt_zero, qbinomAt_self] at hp
              linarith,
            c_two_one]
        ring
      have hA2 : A t q 2 2 = 1 := A_self t q 2
      rw [hA0, hA1, hA2]
      simp only [P, map_add, map_mul, map_pow, map_one, map_neg, map_ofNat]
      ring
    · set K := K' + 2
      have hK2 : 2 ≤ K := by omega
      have hK_succ : K' + 3 = K + 1 := rfl
      rw [hK_succ]
      have hT_rec : T t q (K + 1) = X * T t q K - C (q * t) * T t q (K - 1) := by
        change T t q (K' + 3) = X * T t q (K' + 2) - C (q * t) * T t q (K' + 1)
        rfl
      have htri_K : (K + 1) * (K + 1 - 1) / 2 = K * (K - 1) / 2 + K := by
        rw [Nat.add_sub_cancel]; exact tri_succ K
      have htri_Kp : K * (K - 1) / 2 = (K - 1) * (K - 1 - 1) / 2 + (K - 1) := by
        simpa [show K - 1 - 1 = K - 2 by omega] using tri_pred (by omega)
      have hihK := ih K (by omega)
      have hihKm := ih (K - 1) (by omega)
      have hK1 : (K - 1) + 1 = K := by omega
      have hihKm' :
          C (q ^ ((K - 1) * (K - 1 - 1) / 2)) * T t q (K - 1) =
            ∑ m ∈ range K, C (A t q (K - 1) m) * P t q m := by
        simpa [hK1] using hihKm
      have h1 :
          C (q ^ ((K + 1) * (K + 1 - 1) / 2)) * (X * T t q K) =
            C (q ^ K) * X * ∑ m ∈ range (K + 1), C (A t q K m) * P t q m := by
        rw [htri_K, pow_add, map_mul, ← hihK]
        ring
      have h2 :
          C (q ^ ((K + 1) * (K + 1 - 1) / 2)) * (C (q * t) * T t q (K - 1)) =
            C (q ^ (2 * K) * t) * ∑ m ∈ range K, C (A t q (K - 1) m) * P t q m := by
        have hexp2 : (K + 1) * (K + 1 - 1) / 2 + 1 = 2 * K + (K - 1) * (K - 1 - 1) / 2 := by omega
        calc C (q ^ ((K + 1) * (K + 1 - 1) / 2)) * (C (q * t) * T t q (K - 1))
            = C (q ^ ((K + 1) * (K + 1 - 1) / 2 + 1) * t) * T t q (K - 1) := by
              rw [← mul_assoc, ← map_mul, pow_succ']; ring_nf
          _ = C (q ^ (2 * K + (K - 1) * (K - 1 - 1) / 2) * t) * T t q (K - 1) := by rw [hexp2]
          _ = C (q ^ (2 * K) * t) * (C (q ^ ((K - 1) * (K - 1 - 1) / 2)) * T t q (K - 1)) := by
              rw [← mul_assoc, ← map_mul, pow_add]; ring_nf
          _ = C (q ^ (2 * K) * t) * ∑ m ∈ range K, C (A t q (K - 1) m) * P t q m := by
              rw [hihKm']
      have hX_P : ∀ m ≤ K,
          C (q ^ K) * X * P t q m =
            C (q ^ (K - m)) * P t q (m + 1) - C (q ^ (K - m) * (1 + q ^ (2 * m + 1) * t)) * P t q m := by
        intro m hm
        have hP : P t q (m + 1) = P t q m * (C (1 + q ^ (2 * m + 1) * t) + C (q ^ m) * X) := rfl
        have hqK : q ^ K = q ^ (K - m) * q ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hm]
        rw [hP, hqK]
        simp only [map_mul, map_add, map_one]
        ring
      have hsum_X :
          C (q ^ K) * X * ∑ m ∈ range (K + 1), C (A t q K m) * P t q m =
            ∑ m ∈ range (K + 1), C (q ^ (K - m) * A t q K m) * P t q (m + 1) -
              ∑ m ∈ range (K + 1), C (q ^ (K - m) * (1 + q ^ (2 * m + 1) * t) * A t q K m) * P t q m := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        calc C (q ^ K) * X * (C (A t q K m) * P t q m)
            = C (A t q K m) * (C (q ^ K) * X * P t q m) := by ring
          _ = C (A t q K m) * (C (q ^ (K - m)) * P t q (m + 1) -
                C (q ^ (K - m) * (1 + q ^ (2 * m + 1) * t)) * P t q m) := by rw [hX_P m hmK]
          _ = C (q ^ (K - m) * A t q K m) * P t q (m + 1) -
                C (q ^ (K - m) * (1 + q ^ (2 * m + 1) * t) * A t q K m) * P t q m := by
              simp only [mul_sub, map_mul, map_add, map_one]
              ring
      have hshift1 :
          ∑ m ∈ range (K + 1), C (q ^ (K - m) * A t q K m) * P t q (m + 1) =
            ∑ m ∈ range (K + 2),
              C (if m = 0 then 0 else q ^ (K + 1 - m) * A t q K (m - 1)) * P t q m := by
        symm
        rw [Finset.sum_range_succ']
        simp only [map_zero, zero_mul, add_zero, Nat.succ_ne_zero, ↓reduceIte,
            Nat.succ_sub_one, Nat.add_sub_add_right]
      have hext1 :
          ∑ m ∈ range (K + 1), C (q ^ (K - m) * (1 + q ^ (2 * m + 1) * t) * A t q K m) * P t q m =
            ∑ m ∈ range (K + 2), C (q ^ (K - m) * (1 + q ^ (2 * m + 1) * t) * A t q K m) * P t q m := by
        symm
        rw [Finset.sum_range_succ]
        have hA0 : A t q K (K + 1) = 0 := by unfold A; rw [if_neg (by omega)]
        simp [hA0]
      have hext2 :
          C (q ^ (2 * K) * t) * ∑ m ∈ range K, C (A t q (K - 1) m) * P t q m =
            ∑ m ∈ range (K + 2), C (q ^ (2 * K) * t * A t q (K - 1) m) * P t q m := by
        symm
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hA1 : A t q (K - 1) K = 0 := by unfold A; rw [if_neg (by omega)]
        have hA2 : A t q (K - 1) (K + 1) = 0 := by unfold A; rw [if_neg (by omega)]
        simp only [hA1, hA2, mul_zero, map_zero, zero_mul, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul]; ring
      rw [hT_rec, mul_sub, h1, h2, hsum_X, hshift1, hext1, hext2]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmK : m ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [A_rec hq hK2 hmK, map_sub, map_sub]
      ring

/-! ### Step 4: Inversion and final identity -/

lemma sum_D_mul_A {q : ℝ} (hq : 0 < q) (t : ℝ) {n m : ℕ} (hm : m ≤ n) :
    ∑ k ∈ Icc m n, D n k t q * A t q k m = if m = n then 1 else 0 := by
  have h1 := P_eq_sum_D_T hq t n
  have h2 :
      ∑ k ∈ range (n + 1), C (q ^ (k * (k - 1) / 2) * D n k t q) * T t q k =
        ∑ m ∈ range (n + 1), C (∑ k ∈ Icc m n, D n k t q * A t q k m) * P t q m := by
    have hstep :
        ∑ k ∈ range (n + 1), C (q ^ (k * (k - 1) / 2) * D n k t q) * T t q k =
          ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), C (D n k t q * A t q k m) * P t q m := by
      refine Finset.sum_congr rfl fun k _ => ?_
      calc C (q ^ (k * (k - 1) / 2) * D n k t q) * T t q k
          = C (D n k t q) * (C (q ^ (k * (k - 1) / 2)) * T t q k) := by
            rw [map_mul]; ring
        _ = C (D n k t q) * ∑ m ∈ range (k + 1), C (A t q k m) * P t q m := by
            rw [T_eq_sum_A_P hq t k]
        _ = ∑ m ∈ range (k + 1), C (D n k t q * A t q k m) * P t q m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_mul]; ring
    rw [hstep]
    have hswap :
        ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), C (D n k t q * A t q k m) * P t q m =
          ∑ m ∈ range (n + 1), ∑ k ∈ Icc m n, C (D n k t q * A t q k m) * P t q m := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx ⊢
        omega
      · intro x₁ _ x₂ _ heq
        rcases x₁ with ⟨a₁, b₁⟩
        rcases x₂ with ⟨a₂, b₂⟩
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨rfl, h2⟩
        rw [heq_iff_eq] at h2
        subst h2
        rfl
      · intro y hy
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy
        refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · intro x _
        rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul, map_sum]
  have hP_sum : P t q n = ∑ m ∈ range (n + 1), C (if m = n then 1 else 0) * P t q m := by
    rw [Finset.sum_range_succ]
    have h0 : ∑ m ∈ range n, C (if m = n then (1 : ℝ) else 0) * P t q m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmn : m ≠ n := ne_of_lt (Finset.mem_range.mp hm)
      simp [hmn]
    rw [h0, zero_add, if_pos rfl, map_one, one_mul]
  have hzero :
      ∑ m ∈ range (n + 1), C ((∑ k ∈ Icc m n, D n k t q * A t q k m) - (if m = n then 1 else 0)) *
          P t q m = 0 := by
    have hdiff :
        ∑ m ∈ range (n + 1), C (∑ k ∈ Icc m n, D n k t q * A t q k m) * P t q m -
          ∑ m ∈ range (n + 1), C (if m = n then 1 else 0) * P t q m = 0 := by
      rw [← h2, ← h1, ← hP_sum, sub_self]
    rw [← Finset.sum_sub_distrib] at hdiff
    convert hdiff using 2 with m _
    rw [map_sub, sub_mul]
  have hres := P_linear_indep hq t n _ hzero m hm
  exact sub_eq_zero.mp hres

lemma R_eq_sum_A {q : ℝ} (hq : 0 < q) (k : ℕ) (x t : ℝ) :
    R k x t q = ∑ m ∈ range (k + 1), A t q k m * x ^ m := by
  unfold R
  rw [← Finset.sum_range_reflect _ (k + 1)]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hsub : k + 1 - 1 - m = k - m := by omega
  have hsub2 : k - (k - m) = m := by omega
  rw [hsub, hsub2]
  unfold A
  rw [if_pos hm_le, qbinomAt_symm hm_le hq]

end Mo255215

theorem OMA.solution : type_of% @OMA.S_mo_255215.main := by
  intro n x t q hq
  have hR : ∀ k, OMA.S_mo_255215.R k x t q =
      ∑ m ∈ Finset.range (k + 1), Mo255215.A t q k m * x ^ m :=
    fun k => Mo255215.R_eq_sum_A hq k x t
  simp_rw [hR, Finset.mul_sum]
  have hswap :
      ∑ k ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (k + 1), OMA.S_mo_255215.D n k t q * (Mo255215.A t q k m * x ^ m) =
        ∑ m ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.Icc m n, OMA.S_mo_255215.D n k t q * Mo255215.A t q k m) * x ^ m := by
    have hbij :
        ∑ p ∈ (Finset.range (n + 1)).sigma (fun k => Finset.range (k + 1)),
            OMA.S_mo_255215.D n p.1 t q * (Mo255215.A t q p.1 p.2 * x ^ p.2) =
          ∑ p ∈ (Finset.range (n + 1)).sigma (fun m => Finset.Icc m n),
            OMA.S_mo_255215.D n p.2 t q * Mo255215.A t q p.2 p.1 * x ^ p.1 := by
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨a₁, b₁⟩
        rcases p₂ with ⟨a₂, b₂⟩
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨rfl, h2⟩
        rw [heq_iff_eq] at h2
        subst h2
        rfl
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
        refine ⟨⟨p.2, p.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · intro p _
        ring
    have hrhs_in :
        ∑ m ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.Icc m n, OMA.S_mo_255215.D n k t q * Mo255215.A t q k m) * x ^ m =
          ∑ m ∈ Finset.range (n + 1),
            ∑ k ∈ Finset.Icc m n, OMA.S_mo_255215.D n k t q * Mo255215.A t q k m * x ^ m :=
      Finset.sum_congr rfl fun m _ => Finset.sum_mul _ _ _
    rw [hrhs_in, Finset.sum_sigma', Finset.sum_sigma', hbij]
  rw [hswap]
  have hcoeff :
      ∑ m ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.Icc m n, OMA.S_mo_255215.D n k t q * Mo255215.A t q k m) * x ^ m =
        ∑ m ∈ Finset.range (n + 1), (if m = n then (1 : ℝ) else 0) * x ^ m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Mo255215.sum_D_mul_A hq t hm_le]
  rw [hcoeff, Finset.sum_range_succ]
  have h0 : ∑ m ∈ Finset.range n, (if m = n then (1 : ℝ) else 0) * x ^ m = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmn : m ≠ n := ne_of_lt (Finset.mem_range.mp hm)
    simp [hmn]
  rw [h0, zero_add, if_pos rfl, one_mul]





