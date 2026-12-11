import OMAStatements.S_mo_452473
import Mathlib

namespace OMA.MO452473

open OMA.S_mo_452473

private lemma part1 (α : Type) [Fintype α] (L : ℕ) (hL : 1 ≤ L)
    (allowed : Set (Fin L → α)) (X : Set (ℤ → α))
    (hSFT : IsSFT1D L allowed X) (hX : X.Nonempty) :
    ∃ y ∈ X, ∃ p : ℕ, 1 ≤ p ∧ p ≤ Fintype.card α ^ (L - 1) ∧
      ∀ n : ℤ, y (n + p) = y n := by
  rcases hX with ⟨x, hx⟩
  rw [IsSFT1D] at hSFT
  subst hSFT
  have hx' : ∀ n : ℤ, (fun i : Fin L => x (n + i.val)) ∈ allowed := hx
  let M : ℕ := Fintype.card α ^ (L - 1)
  let f : Fin (M + 1) → (Fin (L - 1) → α) := fun k i => x (k.val + i.val)
  have hcard : Fintype.card (Fin (L - 1) → α) < Fintype.card (Fin (M + 1)) := by
    simp [M]
  obtain ⟨a0, b0, hab, hfab0⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  obtain ⟨a, b, hlt, hfab⟩ : ∃ a b : Fin (M + 1), a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact ⟨a0, b0, h, hfab0⟩
    · exact ⟨b0, a0, h, hfab0.symm⟩
  let p : ℕ := b.val - a.val
  have hp1 : 1 ≤ p := by omega
  have hpM : p ≤ M := by
    have ha : a.val < M + 1 := a.isLt
    have hb : b.val < M + 1 := b.isLt
    omega
  have hp_pos : (0 : ℤ) < p := by omega
  let y : ℤ → α := fun n => x (a.val + (n % (p : ℤ)))
  have hper : ∀ n : ℤ, y (n + p) = y n := by
    intro n
    dsimp [y]
    rw [Int.add_emod_right]
  have hblock : ∀ t : ℕ, t < p + (L - 1) → x (a.val + (t : ℤ)) = x (a.val + ((t % p : ℕ) : ℤ)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      by_cases htp : t < p
      · rw [Nat.mod_eq_of_lt htp]
      · have htp' : p ≤ t := Nat.not_lt.mp htp
        let t' : ℕ := t - p
        have ht'_lt_t : t' < t := by omega
        have ht'_lt_L : t' < L - 1 := by omega
        have hfeq := congr_fun hfab ⟨t', ht'_lt_L⟩
        dsimp [f] at hfeq
        have h1 : (b.val : ℤ) + (t' : ℤ) = (a.val : ℤ) + (t : ℤ) := by omega
        have hmod : t % p = t' % p := by
          have : t = t' + p := by omega
          rw [this, Nat.add_mod_right]
        rw [← h1, ← hfeq, ih t' ht'_lt_t (by omega), hmod]
  refine ⟨y, ?_, p, hp1, hpM, hper⟩
  intro n
  let r : ℕ := (n % (p : ℤ)).toNat
  have hr_lt : r < p := by
    have hnonneg : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (ne_of_gt hp_pos)
    have hlt_p : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n hp_pos
    omega
  have hr_eq : (r : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n (ne_of_gt hp_pos))
  have hmem := hx' (a.val + (r : ℤ))
  convert hmem using 1
  ext i
  dsimp [y]
  have hmod1 : (n + (i.val : ℤ)) % (p : ℤ) = ((r + i.val : ℕ) % p : ℕ) := by
    have e : n + (i.val : ℤ) = ((r : ℤ) + i.val) + p * (n / p) := by
      linarith [Int.emod_def n p]
    rw [e, Int.add_mul_emod_self_left]
    norm_cast
  rw [hmod1]
  have hri : r + i.val < p + (L - 1) := by
    have hi : i.val < L := i.isLt
    omega
  rw [← hblock (r + i.val) hri]
  congr 1
  omega

private lemma tm_even (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  cases n with
  | zero => rfl
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, thueMorse]
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    simp [hmod, hdiv]

private lemma tm_odd (n : ℕ) : thueMorse (2 * n + 1) = !thueMorse n := by
  rw [thueMorse]
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hmod, hdiv]

private lemma tm_subst (n : ℕ) :
    thueMorse (2 * n) = thueMorseSubst (thueMorse n) 0 ∧
      thueMorse (2 * n + 1) = thueMorseSubst (thueMorse n) 1 := by
  simp [tm_even, tm_odd, thueMorseSubst]

private lemma tm_pow2_add (d : ℕ) :
    ∀ r : ℕ, r < 2 ^ d → thueMorse (2 ^ d + r) = !thueMorse r := by
  induction d with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    rw [show 2 ^ 0 + 0 = 2 * 0 + 1 by norm_num, tm_odd]
  | succ d ih =>
    intro r hr
    rcases Nat.even_or_odd' r with ⟨q, hq | hq⟩
    · subst hq
      have hq' : q < 2 ^ d := by
        rw [pow_succ'] at hr
        omega
      have heq : 2 ^ (d + 1) + 2 * q = 2 * (2 ^ d + q) := by
        rw [pow_succ']
        omega
      rw [heq, tm_even, tm_even, ih q hq']
    · subst hq
      have hq' : q < 2 ^ d := by
        rw [pow_succ'] at hr
        omega
      have heq : 2 ^ (d + 1) + (2 * q + 1) = 2 * (2 ^ d + q) + 1 := by
        rw [pow_succ']
        omega
      rw [heq, tm_odd, tm_odd, ih q hq', Bool.not_not]

private lemma tm_four_0 (m : ℕ) : thueMorse (4 * m) = thueMorse m := by
  have : 4 * m = 2 * (2 * m) := by omega
  rw [this, tm_even, tm_even]

private lemma tm_four_1 (m : ℕ) : thueMorse (4 * m + 1) = !thueMorse m := by
  have : 4 * m + 1 = 2 * (2 * m) + 1 := by omega
  rw [this, tm_odd, tm_even]

private lemma tm_four_2 (m : ℕ) : thueMorse (4 * m + 2) = !thueMorse m := by
  have : 4 * m + 2 = 2 * (2 * m + 1) := by omega
  rw [this, tm_even, tm_odd]

private lemma tm_four_3 (m : ℕ) : thueMorse (4 * m + 3) = thueMorse m := by
  have : 4 * m + 3 = 2 * (2 * m + 1) + 1 := by omega
  rw [this, tm_odd, tm_odd, Bool.not_not]

private lemma tm_pow4_rev (k : ℕ) :
    ∀ r : ℕ, r < 4 ^ k → thueMorse (4 ^ k - 1 - r) = thueMorse r := by
  induction k with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    rfl
  | succ k ih =>
    intro r hr
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
    have h4k_pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    have hq : r / 4 < 4 ^ k := by omega
    have hrem : r % 4 < 4 := Nat.mod_lt r (by omega)
    have hr_eq : r = 4 * (r / 4) + r % 4 := by omega
    have hrev_eq : 4 ^ (k + 1) - 1 - r = 4 * (4 ^ k - 1 - r / 4) + (3 - r % 4) := by omega
    rw [hrev_eq]
    have hih := ih (r / 4) hq
    generalize r / 4 = q at hr_eq hih
    generalize r % 4 = rem at hr_eq hrem
    subst hr_eq
    interval_cases rem
    · simp [tm_four_0, tm_four_3, hih]
    · simp [tm_four_1, tm_four_2, hih]
    · simp [tm_four_2, tm_four_1, hih]
    · simp [tm_four_3, tm_four_0, hih]

private def tmCenter : ℤ → Bool :=
  fun n => if 0 ≤ n then thueMorse n.toNat else thueMorse (-1 - n).toNat

private lemma tmCenter_mem : tmCenter ∈ thueMorseSubshift := by
  intro m len
  let k' : ℕ := m.natAbs + len
  let H : ℕ := 2 * 4 ^ k'
  let M : ℕ := 4 ^ (k' + 1)
  have hlt_pow : k' < 4 ^ k' := Nat.lt_pow_self (by omega : 1 < 4)
  have hH_gt : m.natAbs + len < H := by omega
  have hM_eq : M = 2 * H := by
    dsimp [M, H]
    rw [pow_succ']
    omega
  have hm_bound : 0 < (2 * M + H : ℤ) + m := by omega
  refine ⟨((2 * M + H : ℤ) + m).toNat, ?_⟩
  intro i
  have hi : i.val < len := i.isLt
  let n : ℤ := m + i.val
  have hn_bound : -(H : ℤ) < n ∧ n < (H : ℤ) := by omega
  let u : ℕ := ((H : ℤ) + n).toNat
  have hu_eq : (u : ℤ) = (H : ℤ) + n := Int.toNat_of_nonneg (by omega)
  have hu_lt_M : u < M := by omega
  have hidx_eq : ((2 * M + H : ℤ) + m).toNat + i.val = 2 * M + u := by omega
  rw [hidx_eq]
  have h4pow' : ∀ j : ℕ, 4 ^ j = 2 ^ (2 * j) := by
    intro j
    rw [pow_mul]
    norm_num
  have h2M_pow : 2 * M = 2 ^ (2 * k' + 3) := by
    dsimp [M]
    rw [h4pow', show 2 * k' + 3 = (2 * (k' + 1)) + 1 by omega, pow_succ]
    ring
  have hH_pow : H = 2 ^ (2 * k' + 1) := by
    dsimp [H]
    rw [h4pow', pow_succ]
    ring
  have hu_lt_2M : u < 2 ^ (2 * k' + 3) := by omega
  rw [h2M_pow]
  rw [tm_pow2_add (2 * k' + 3) u hu_lt_2M]
  change tmCenter n = _
  dsimp [tmCenter]
  split_ifs with hn0
  · let r : ℕ := n.toNat
    have hr_lt : r < H := by omega
    have hu_Hr : u = H + r := by omega
    rw [hu_Hr, hH_pow]
    rw [tm_pow2_add (2 * k' + 1) r (by rw [← hH_pow]; exact hr_lt), Bool.not_not]
  · let r : ℕ := (-1 - n).toNat
    have hr_lt : r < H := by omega
    have hu_rev : u = M - 1 - (H + r) := by omega
    have hHr_lt_M : H + r < M := by omega
    rw [hu_rev]
    dsimp only [M]
    rw [tm_pow4_rev (k' + 1) (H + r) hHr_lt_M]
    rw [hH_pow]
    rw [tm_pow2_add (2 * k' + 1) r (by rw [← hH_pow]; exact hr_lt), Bool.not_not]

private lemma tm_subshift_nonempty : thueMorseSubshift.Nonempty :=
  ⟨tmCenter, tmCenter_mem⟩

private lemma tm_subshift_shift (x : ℤ → Bool) (hx : x ∈ thueMorseSubshift) (s : ℤ) :
    (fun n => x (n + s)) ∈ thueMorseSubshift := by
  intro m len
  obtain ⟨k, hk⟩ := hx (m + s) len
  refine ⟨k, fun i => ?_⟩
  have heq : m + (i.val : ℤ) + s = m + s + (i.val : ℤ) := by omega
  show x (m + (i.val : ℤ) + s) = _
  rw [heq]
  exact hk i

private lemma tm_pow2_mul_add (d : ℕ) :
    ∀ (q r : ℕ), r < 2 ^ d → thueMorse (q * 2 ^ d + r) = xor (thueMorse q) (thueMorse r) := by
  induction d with
  | zero =>
    intro q r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp [thueMorse]
  | succ d ih =>
    intro q r hr
    rcases Nat.even_or_odd' r with ⟨r', hr' | hr'⟩
    · subst hr'
      have hr'' : r' < 2 ^ d := by
        rw [pow_succ'] at hr
        omega
      have heq : q * 2 ^ (d + 1) + 2 * r' = 2 * (q * 2 ^ d + r') := by
        rw [pow_succ']
        ring
      rw [heq, tm_even, tm_even, ih q r' hr'']
    · subst hr'
      have hr'' : r' < 2 ^ d := by
        rw [pow_succ'] at hr
        omega
      have heq : q * 2 ^ (d + 1) + (2 * r' + 1) = 2 * (q * 2 ^ d + r') + 1 := by
        rw [pow_succ']
        ring
      rw [heq, tm_odd, tm_odd, ih q r' hr'']
      cases thueMorse q <;> cases thueMorse r' <;> rfl

private lemma tm_exists_false_three (q : ℕ) :
    thueMorse q = false ∨ thueMorse (q + 1) = false ∨ thueMorse (q + 2) = false := by
  rcases Nat.even_or_odd' q with ⟨s, hs | hs⟩
  · subst hs
    rw [tm_even, tm_odd]
    cases thueMorse s <;> simp
  · subst hs
    have h1 : 2 * s + 1 + 1 = 2 * (s + 1) := by omega
    have h2 : 2 * s + 1 + 2 = 2 * (s + 1) + 1 := by omega
    rw [h1, h2, tm_even (s + 1), tm_odd (s + 1)]
    cases thueMorse (s + 1) <;> simp

private lemma tm_uniform_recurrent (k₀ len : ℕ) :
    ∃ B : ℕ, ∀ x ∈ thueMorseSubshift, ∀ m : ℤ,
      ∃ j : ℕ, j < B ∧ ∀ i : Fin len, x (m + j + i.val) = thueMorse (k₀ + i.val) := by
  let d : ℕ := k₀ + len
  have hd_le : k₀ + len ≤ 2 ^ d := by
    have : d < 2 ^ d := Nat.lt_two_pow_self
    omega
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
  refine ⟨4 * 2 ^ d, fun x hx m => ?_⟩
  obtain ⟨k, hk⟩ := hx m (4 * 2 ^ d)
  obtain ⟨q, hq_lo, hq_hi⟩ : ∃ q : ℕ, k ≤ q * 2 ^ d ∧ q * 2 ^ d < k + 2 ^ d := by
    refine ⟨(k + 2 ^ d - 1) / 2 ^ d, ?_, ?_⟩
    · have hmod : (k + 2 ^ d - 1) % 2 ^ d < 2 ^ d := Nat.mod_lt _ hpow_pos
      have hdiv := Nat.div_add_mod (k + 2 ^ d - 1) (2 ^ d)
      rw [mul_comm] at hdiv
      omega
    · have hdiv := Nat.div_mul_le_self (k + 2 ^ d - 1) (2 ^ d)
      omega
  have key : ∀ c : ℕ, c ≤ 2 → thueMorse (q + c) = false →
      ∃ j : ℕ, j < 4 * 2 ^ d ∧ ∀ i : Fin len, x (m + j + i.val) = thueMorse (k₀ + i.val) := by
    intro c hc hqc
    have hmul : (q + c) * 2 ^ d = q * 2 ^ d + c * 2 ^ d := by ring
    have hc2 : c * 2 ^ d ≤ 2 * 2 ^ d := Nat.mul_le_mul_right _ hc
    refine ⟨(q + c) * 2 ^ d + k₀ - k, by omega, fun i => ?_⟩
    have hi : i.val < len := i.isLt
    have hlt : (q + c) * 2 ^ d + k₀ - k + i.val < 4 * 2 ^ d := by omega
    have hxm := hk ⟨(q + c) * 2 ^ d + k₀ - k + i.val, hlt⟩
    have heq1 : m + ((((q + c) * 2 ^ d + k₀ - k : ℕ)) : ℤ) + ((i.val : ℕ) : ℤ) =
        m + (((q + c) * 2 ^ d + k₀ - k + i.val : ℕ) : ℤ) := by
      push_cast
      ring
    have heq2 : k + ((q + c) * 2 ^ d + k₀ - k + i.val) = (q + c) * 2 ^ d + (k₀ + i.val) := by
      omega
    rw [heq1, hxm]
    simp only [] 
    rw [heq2, tm_pow2_mul_add d (q + c) (k₀ + i.val) (by omega), hqc]
    simp
  rcases tm_exists_false_three q with hq0 | hq1 | hq2
  · exact key 0 (by omega) hq0
  · exact key 1 (by omega) hq1
  · exact key 2 (by omega) hq2

private lemma tm_no_three_eq (k : ℕ) :
    ¬ (thueMorse k = thueMorse (k + 1) ∧ thueMorse (k + 1) = thueMorse (k + 2)) := by
  rintro ⟨h01, h12⟩
  rcases Nat.even_or_odd' k with ⟨s, hs | hs⟩
  · subst hs
    rw [tm_even, tm_odd] at h01
    cases h : thueMorse s <;> simp_all
  · subst hs
    have he1 : 2 * s + 1 + 1 = 2 * (s + 1) := by omega
    have he2 : 2 * s + 1 + 2 = 2 * (s + 1) + 1 := by omega
    rw [he1, he2, tm_even, tm_odd] at h12
    cases h : thueMorse (s + 1) <;> simp_all

private lemma tm_overlap_free :
    ∀ (p : ℕ), 0 < p → ∀ (k : ℕ), ∃ i : ℕ, i ≤ p ∧ thueMorse (k + i) ≠ thueMorse (k + p + i) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp k
    by_contra hno
    push_neg at hno
    by_cases hp1 : p = 1
    · subst hp1
      have h0 := hno 0 (by omega)
      have h1 := hno 1 (by omega)
      simp at h0 h1
      exact tm_no_three_eq k ⟨h0, by rw [← h1]⟩
    · rcases Nat.even_or_odd' p with ⟨p', hp' | hp'⟩
      · subst hp'
        have hp'_pos : 0 < p' := by omega
        have hp'_lt : p' < 2 * p' := by omega
        rcases Nat.even_or_odd' k with ⟨k', hk' | hk'⟩
        · subst hk'
          obtain ⟨j, hj_le, hj_ne⟩ := ih p' hp'_lt hp'_pos k'
          have h2j := hno (2 * j) (by omega)
          have e1 : 2 * k' + 2 * j = 2 * (k' + j) := by omega
          have e2 : 2 * k' + 2 * p' + 2 * j = 2 * (k' + p' + j) := by omega
          rw [e1, e2, tm_even, tm_even] at h2j
          exact hj_ne h2j
        · subst hk'
          obtain ⟨j, hj_le, hj_ne⟩ := ih p' hp'_lt hp'_pos k'
          cases j with
          | zero =>
            have h0 := hno 0 (by omega)
            have e1 : 2 * k' + 1 + 0 = 2 * k' + 1 := by omega
            have e2 : 2 * k' + 1 + 2 * p' + 0 = 2 * (k' + p') + 1 := by omega
            rw [e1, e2, tm_odd, tm_odd] at h0
            have : thueMorse k' = thueMorse (k' + p') := by simpa using h0
            simp only [add_zero] at hj_ne
            exact hj_ne this
          | succ j' =>
            have h2j := hno (2 * j' + 1) (by omega)
            have e1 : 2 * k' + 1 + (2 * j' + 1) = 2 * (k' + (j' + 1)) := by omega
            have e2 : 2 * k' + 1 + 2 * p' + (2 * j' + 1) = 2 * (k' + p' + (j' + 1)) := by omega
            rw [e1, e2, tm_even, tm_even] at h2j
            exact hj_ne h2j
      · subst hp'
        have hp'_pos : 1 ≤ p' := by omega
        have h0 := hno 0 (by omega)
        have h1 := hno 1 (by omega)
        have h2 := hno 2 (by omega)
        have h3 := hno 3 (by omega)
        rcases Nat.even_or_odd' k with ⟨k', hk' | hk'⟩
        · subst hk'
          have e0a : 2 * k' + 0 = 2 * k' := by omega
          have e0b : 2 * k' + (2 * p' + 1) + 0 = 2 * (k' + p') + 1 := by omega
          have e1b : 2 * k' + (2 * p' + 1) + 1 = 2 * (k' + p' + 1) := by omega
          have e2a : 2 * k' + 2 = 2 * (k' + 1) := by omega
          have e2b : 2 * k' + (2 * p' + 1) + 2 = 2 * (k' + p' + 1) + 1 := by omega
          have e3a : 2 * k' + 3 = 2 * (k' + 1) + 1 := by omega
          have e3b : 2 * k' + (2 * p' + 1) + 3 = 2 * (k' + p' + 2) := by omega
          rw [e0a, e0b, tm_even, tm_odd] at h0
          rw [e1b, tm_odd, tm_even] at h1
          rw [e2a, e2b, tm_even, tm_odd] at h2
          rw [e3a, e3b, tm_odd, tm_even] at h3
          have hA : thueMorse (k' + p') = thueMorse (k' + p' + 1) := by
            cases a : thueMorse (k' + p') <;> cases b : thueMorse (k' + p' + 1) <;> simp_all
          have hB : thueMorse (k' + p' + 1) = thueMorse (k' + p' + 2) := by
            cases a : thueMorse (k' + p' + 1) <;> cases b : thueMorse (k' + p' + 2) <;> simp_all
          exact tm_no_three_eq (k' + p') ⟨hA, hB⟩
        · subst hk'
          have e0a : 2 * k' + 1 + 0 = 2 * k' + 1 := by omega
          have e0b : 2 * k' + 1 + (2 * p' + 1) + 0 = 2 * (k' + p' + 1) := by omega
          have e1a : 2 * k' + 1 + 1 = 2 * (k' + 1) := by omega
          have e1b : 2 * k' + 1 + (2 * p' + 1) + 1 = 2 * (k' + p' + 1) + 1 := by omega
          have e2a : 2 * k' + 1 + 2 = 2 * (k' + 1) + 1 := by omega
          have e2b : 2 * k' + 1 + (2 * p' + 1) + 2 = 2 * (k' + p' + 2) := by omega
          have e3a : 2 * k' + 1 + 3 = 2 * (k' + 2) := by omega
          have e3b : 2 * k' + 1 + (2 * p' + 1) + 3 = 2 * (k' + p' + 2) + 1 := by omega
          rw [e0a, e0b, tm_odd, tm_even] at h0
          rw [e1a, e1b, tm_even, tm_odd] at h1
          rw [e2a, e2b, tm_odd, tm_even] at h2
          rw [e3a, e3b, tm_even, tm_odd] at h3
          have hA : thueMorse k' = thueMorse (k' + 1) := by
            cases a : thueMorse k' <;> cases b : thueMorse (k' + 1) <;> simp_all
          have hB : thueMorse (k' + 1) = thueMorse (k' + 2) := by
            cases a : thueMorse (k' + 1) <;> cases b : thueMorse (k' + 2) <;> simp_all
          exact tm_no_three_eq k' ⟨hA, hB⟩

private lemma tm_subshift_overlap_free (x : ℤ → Bool) (hx : x ∈ thueMorseSubshift) :
    IsOverlapFree x ∧ ¬ IsPeriodic1D x := by
  have hof : IsOverlapFree x := by
    intro m p hp
    obtain ⟨k, hk⟩ := hx m (2 * p + 1)
    obtain ⟨i, hi_le, hi_ne⟩ := tm_overlap_free p hp k
    refine ⟨i, hi_le, ?_⟩
    have h1 := hk ⟨i, by omega⟩
    have h2 := hk ⟨p + i, by omega⟩
    simp only [] at h1 h2
    have e2 : m + (p : ℤ) + (i : ℤ) = m + ((p + i : ℕ) : ℤ) := by push_cast; ring
    rw [e2, h1, h2]
    have e3 : k + (p + i) = k + p + i := by omega
    rw [e3]
    exact hi_ne
  refine ⟨hof, ?_⟩
  rintro ⟨p, hp, hper⟩
  obtain ⟨i, _, hi_ne⟩ := hof 0 p hp
  have hper' := hper (0 + i)
  have heq : (0 : ℤ) + ↑p + ↑i = (0 : ℤ) + ↑i + ↑p := by ring
  rw [heq] at hi_ne
  exact hi_ne hper'.symm

private lemma tm_subshift_not_sft (L : ℕ) (hL : 1 ≤ L) (allowed : Set (Fin L → Bool)) :
    ¬ IsSFT1D L allowed thueMorseSubshift := by
  intro hSFT
  obtain ⟨y, hy, p, hp, _, hper⟩ := part1 Bool L hL allowed thueMorseSubshift hSFT tm_subshift_nonempty
  exact (tm_subshift_overlap_free y hy).2 ⟨p, hp, hper⟩

private lemma tm_subshift_not_int_period (u : ℤ → Bool) (hu : u ∈ thueMorseSubshift)
    (p : ℤ) (hp : p ≠ 0) : ∃ m : ℤ, u (m + p) ≠ u m := by
  by_contra h
  push_neg at h
  have hper : IsPeriodic1D u := by
    refine ⟨p.natAbs, Int.natAbs_pos.mpr hp, fun n => ?_⟩
    rcases le_or_gt 0 p with hp0 | hp0
    · have hp_eq : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hp0
      rw [hp_eq]
      exact h n
    · have h1 := h (n + (p.natAbs : ℤ))
      have h2 : n + (p.natAbs : ℤ) + p = n := by omega
      rw [h2] at h1
      exact h1.symm
  exact (tm_subshift_overlap_free u hu).2 hper

private lemma part3 :
    thueMorseSubshift2D.Nonempty ∧
      ∀ x ∈ thueMorseSubshift2D, ∀ (p q : ℤ), (p ≠ 0 ∨ q ≠ 0) →
        ∃ m n : ℤ, x (m + p, n + q) ≠ x (m, n) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu⟩ := tm_subshift_nonempty
    exact ⟨fun mn => (u mn.1, u mn.2), u, hu, u, hu, fun _ _ => rfl⟩
  · rintro x ⟨u, hu, v, hv, hx⟩ p q (hp | hq)
    · obtain ⟨m, hm⟩ := tm_subshift_not_int_period u hu p hp
      refine ⟨m, 0, ?_⟩
      rw [hx (m + p) (0 + q), hx m 0]
      intro heq
      exact hm (congrArg Prod.fst heq)
    · obtain ⟨n, hn⟩ := tm_subshift_not_int_period v hv q hq
      refine ⟨0, n, ?_⟩
      rw [hx (0 + p) (n + q), hx 0 n]
      intro heq
      exact hn (congrArg Prod.snd heq)

end OMA.MO452473

theorem OMA.solution : type_of% @OMA.S_mo_452473.main :=
  ⟨OMA.MO452473.part1,
   ⟨OMA.MO452473.tm_subst,
    OMA.MO452473.tm_subshift_nonempty,
    OMA.MO452473.tm_subshift_shift,
    OMA.MO452473.tm_uniform_recurrent,
    OMA.MO452473.tm_subshift_overlap_free,
    OMA.MO452473.tm_subshift_not_sft⟩,
   OMA.MO452473.part3⟩
