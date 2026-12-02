import OMAReductions.R_oeis_a236241_R1
import Mathlib

namespace A236241H

def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => if p < d * d then true else (p % d != 0 && noDiv p (d + 1) f)

lemma noDiv_spec (p f : ℕ) : ∀ d, noDiv p d f = true → p < (d + f) * (d + f) →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  induction f with
  | zero => intro d _ h m h1 h2; simp at h; nlinarith
  | succ f ih =>
    intro d h hlt m h1 h2 hdvd
    simp only [noDiv] at h
    split_ifs at h with hc
    · nlinarith
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hlt) m h1 h2 hdvd

def pb (p : ℕ) : Bool := 2 ≤ p && noDiv p 2 p


lemma noDiv_complete (p f : ℕ) : ∀ d, (∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) → noDiv p d f = true := by
  induction f with
  | zero => intro d _; simp [noDiv]
  | succ f ih =>
    intro d h
    simp only [noDiv]
    split_ifs with hc
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨fun h0 => h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0), ih _ ?_⟩
      intro m hm; exact h m (by omega)

lemma pb_iff (p : ℕ) : pb p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [pb, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h.1, fun m hm hle => noDiv_spec p p 2 h.2 (by nlinarith) m hm ?_⟩
    exact Nat.le_sqrt.1 hle
  · intro hp
    simp only [pb, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hp.two_le, noDiv_complete _ _ _ ?_⟩
    intro m hm hmm hdvd
    rcases (Nat.dvd_prime hp).1 hdvd with h | h
    · omega
    · subst h; nlinarith [hp.two_le]

def pl : ℕ → List ℕ
  | 0 => []
  | v + 1 => if pb v then v :: pl v else pl v

lemma pl_len (v : ℕ) : (pl v).length = Nat.count Nat.Prime v := by
  induction v with
  | zero => simp [pl]
  | succ v ih =>
    rw [Nat.count_succ]
    by_cases h : pb v = true
    · simp [pl, h, ih, (pb_iff v).1 h]
    · have : ¬ v.Prime := fun hp => h ((pb_iff v).2 hp)
      simp [pl, h, ih, this]

noncomputable def D (n : ℕ) : List ℕ := (List.range n).reverse.map (Nat.nth Nat.Prime)

lemma D_succ (n : ℕ) : D (n + 1) = Nat.nth Nat.Prime n :: D n := by
  simp [D, List.range_succ]

lemma D_len (n : ℕ) : (D n).length = n := by simp [D]

lemma pl_drop (v : ℕ) : ∀ n, n ≤ (pl v).length → (pl v).drop ((pl v).length - n) = D n := by
  induction v with
  | zero => intro n h; simp [pl] at h; subst h; simp [pl, D]
  | succ v ih =>
    intro n hn
    by_cases h : pb v = true
    · simp only [pl, h, if_true, List.length_cons] at hn ⊢
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · rw [Nat.sub_self, List.drop_zero, D_succ, ← ih _ le_rfl, Nat.sub_self, List.drop_zero,
          pl_len, Nat.nth_count ((pb_iff v).1 h)]
      · rw [show (pl v).length + 1 - n = ((pl v).length - n) + 1 by omega, List.drop_succ_cons]
        exact ih n (by omega)
    · simp only [pl, h] at hn ⊢
      exact ih n hn

def Q (i : ℕ) : ℕ := ((pl 50).drop ((pl 50).length - (i + 1))).headD 0

lemma Q_eq (i : ℕ) (hi : i < 15) : Nat.nth Nat.Prime i = Q i := by
  have h15 : (pl 50).length = 15 := by decide +kernel
  unfold Q
  rw [pl_drop 50 (i + 1) (by omega), D_succ]
  rfl

def goodB (n k : ℕ) : Bool :=
  Nat.totient (n - k) % 8 == 0 &&
    (Nat.totient k + Nat.totient (n - k) / 8 ≤ 13 && 1 ≤ Nat.totient k + Nat.totient (n - k) / 8 &&
      pb (Nat.choose (2 * (Nat.totient k + Nat.totient (n - k) / 8))
        (Nat.totient k + Nat.totient (n - k) / 8) + Q (Nat.totient k + Nat.totient (n - k) / 8 - 1)))

open OMA.S_oeis_a236241 in
lemma goodB_spec (n k : ℕ) (h : goodB n k = true) : Good n k := by
  simp only [goodB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h8, ⟨h13, h1⟩, hp⟩ := h
  refine ⟨Nat.dvd_of_mod_eq_zero h8, ?_⟩
  unfold prime
  rw [Q_eq _ (by omega)]
  exact (pb_iff _).1 hp

def ex (n : ℕ) : ℕ → Bool
  | 0 => false
  | c + 1 => (0 < c && c < n && goodB n c) || ex n c

lemma ex_spec (n c : ℕ) (h : ex n c = true) : ∃ k, 0 < k ∧ k < n ∧ OMA.S_oeis_a236241.Good n k := by
  induction c with
  | zero => simp [ex] at h
  | succ c ih =>
    simp only [ex, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨c, h1, h2, goodB_spec _ _ h3⟩
    · exact ih h

def allOk (a : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => ex a a && allOk (a + 1) c

lemma allOk_spec (c : ℕ) : ∀ a, allOk a c = true → ∀ n, a ≤ n → n < a + c → ex n n = true := by
  induction c with
  | zero => intro a _ n h1 h2; omega
  | succ c ih =>
    intro a h n h1 h2
    simp only [allOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact ih (a + 1) h.2 n h1 (by omega)

theorem c0 : allOk 20 10 = true := by decide +kernel
theorem c1 : allOk 30 10 = true := by decide +kernel
theorem c2 : allOk 40 10 = true := by decide +kernel
theorem c3 : allOk 50 10 = true := by decide +kernel
theorem c4 : allOk 60 10 = true := by decide +kernel
theorem c5 : allOk 70 10 = true := by decide +kernel
theorem c6 : allOk 80 10 = true := by decide +kernel
theorem c7 : allOk 90 10 = true := by decide +kernel
theorem c8 : allOk 100 10 = true := by decide +kernel
theorem c9 : allOk 110 10 = true := by decide +kernel
theorem c10 : allOk 120 10 = true := by decide +kernel
theorem c11 : allOk 130 10 = true := by decide +kernel
theorem c12 : allOk 140 10 = true := by decide +kernel
theorem c13 : allOk 150 10 = true := by decide +kernel
theorem c14 : allOk 160 1 = true := by decide +kernel

end A236241H

open A236241H in
theorem OMA.solution : OMA.R_oeis_a236241_R1.H1 := by
  intro n h1 h2
  have hok : ex n n = true := by
    by_cases h0 : n < 30
    · exact allOk_spec _ _ c0 n (by omega) (by omega)
    by_cases h1 : n < 40
    · exact allOk_spec _ _ c1 n (by omega) (by omega)
    by_cases h2 : n < 50
    · exact allOk_spec _ _ c2 n (by omega) (by omega)
    by_cases h3 : n < 60
    · exact allOk_spec _ _ c3 n (by omega) (by omega)
    by_cases h4 : n < 70
    · exact allOk_spec _ _ c4 n (by omega) (by omega)
    by_cases h5 : n < 80
    · exact allOk_spec _ _ c5 n (by omega) (by omega)
    by_cases h6 : n < 90
    · exact allOk_spec _ _ c6 n (by omega) (by omega)
    by_cases h7 : n < 100
    · exact allOk_spec _ _ c7 n (by omega) (by omega)
    by_cases h8 : n < 110
    · exact allOk_spec _ _ c8 n (by omega) (by omega)
    by_cases h9 : n < 120
    · exact allOk_spec _ _ c9 n (by omega) (by omega)
    by_cases h10 : n < 130
    · exact allOk_spec _ _ c10 n (by omega) (by omega)
    by_cases h11 : n < 140
    · exact allOk_spec _ _ c11 n (by omega) (by omega)
    by_cases h12 : n < 150
    · exact allOk_spec _ _ c12 n (by omega) (by omega)
    by_cases h13 : n < 160
    · exact allOk_spec _ _ c13 n (by omega) (by omega)
    by_cases h14 : n < 161
    · exact allOk_spec _ _ c14 n (by omega) (by omega)
    omega
  obtain ⟨k, hk0, hkn, hg⟩ := ex_spec _ _ hok
  unfold OMA.S_oeis_a236241.a
  refine Finset.card_pos.2 ⟨k, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Ioo]
  exact ⟨⟨hk0, hkn⟩, hg⟩
