import OMAStatements.S_mo_295162
import Mathlib

/-!
Proof plan (see progress.txt). Leaves of the coprime graph: the identity is adjacent to every
other element, so `1` is a leaf only when `|G| = 2`, and `x ≠ 1` is a leaf iff the order of `x`
is not coprime to the order of any `y ≠ 1`.
-/

namespace OMA.P295162

open OMA.S_mo_295162

variable {G : Type} [Group G] [Finite G]

/-- Leaf criterion. -/
theorem leaf_iff (x : G) :
    ((coprimeGraph G).neighborSet x).ncard = 1 ↔
      (x = 1 ∧ Nat.card G = 2) ∨
        (x ≠ 1 ∧ ∀ y : G, y ≠ 1 → ¬ Nat.Coprime (orderOf x) (orderOf y)) := by
  have hN : (coprimeGraph G).neighborSet x =
      {y | x ≠ y ∧ Nat.Coprime (orderOf x) (orderOf y)} := rfl
  by_cases hx : x = 1
  · subst hx
    have : (coprimeGraph G).neighborSet 1 = ({1} : Set G)ᶜ := by
      rw [hN]; ext y; simp [eq_comm]
    rw [this, Set.ncard_compl, Set.ncard_singleton]
    have := Nat.card_pos (α := G)
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor <;> intro h <;> omega
  · have hmem : (1 : G) ∈ (coprimeGraph G).neighborSet x := by
      rw [hN]; exact ⟨hx, by simp⟩
    simp only [hx, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rw [Set.ncard_eq_one]
    constructor
    · rintro ⟨a, ha⟩ y hy hc
      have h1 : (1 : G) ∈ ({a} : Set G) := ha ▸ hmem
      have hy' : y ∈ (coprimeGraph G).neighborSet x := by
        rw [hN]
        refine ⟨fun hxy => ?_, hc⟩
        subst hxy
        exact hx (orderOf_eq_one_iff.mp (by simpa using hc))
      rw [ha] at hy'
      exact hy (hy'.trans (Set.mem_singleton_iff.mp h1).symm)
    · intro h
      refine ⟨1, Set.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun y hy => ?_⟩⟩
      by_contra hy1
      rw [hN] at hy
      exact h y hy1 hy.2

theorem numLeaves_eq : numLeaves G = {x : G | (x = 1 ∧ Nat.card G = 2) ∨
    (x ≠ 1 ∧ ∀ y : G, y ≠ 1 → ¬ Nat.Coprime (orderOf x) (orderOf y))}.ncard := by
  unfold numLeaves
  congr 1
  ext x
  exact leaf_iff x

/-- A group of order 1 has no leaf. -/
theorem leaves_card_one (h : Nat.card G = 1) : numLeaves G = 0 := by
  rw [numLeaves_eq]
  have hsub : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
  convert Set.ncard_empty G
  ext x
  simp [Subsingleton.elim x 1]

/-- A group of order 2 has two leaves. -/
theorem leaves_card_two (h : Nat.card G = 2) : numLeaves G = 2 := by
  rw [numLeaves_eq]
  convert Set.ncard_univ G using 1
  · congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hx : x = 1
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨hx, fun y hy hc => ?_⟩
      have hxy : x = y := by
        by_contra hne
        classical
        have := Fintype.ofFinite G
        have h3 : ({1, x, y} : Finset G).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm hx, Ne.symm hy]),
            Finset.card_pair hne]
        have := Finset.card_le_univ ({1, x, y} : Finset G)
        rw [Nat.card_eq_fintype_card] at h
        omega
      subst hxy
      exact hx (orderOf_eq_one_iff.mp (by simpa using hc))
  · exact h.symm

/-- A `p`-group of order at least 3 has `|G| - 1` leaves (every non-identity element). -/
theorem leaves_pgroup {p k : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ k)
    (h3 : 3 ≤ Nat.card G) : numLeaves G = Nat.card G - 1 := by
  rw [numLeaves_eq]
  have hdvd : ∀ x : G, x ≠ 1 → p ∣ orderOf x := by
    intro x hx
    have h1 : orderOf x ∣ p ^ k := hG ▸ orderOf_dvd_natCard x
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp h1
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, pow_zero, orderOf_eq_one_iff] at hi
      exact absurd hi hx
    · rw [hi]; exact dvd_pow_self p h0.ne'
  have hset : {x : G | (x = 1 ∧ Nat.card G = 2) ∨
      (x ≠ 1 ∧ ∀ y : G, y ≠ 1 → ¬ Nat.Coprime (orderOf x) (orderOf y))} = ({1} : Set G)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨-, h2⟩ | ⟨hx, -⟩)
      · omega
      · exact hx
    · intro hx
      exact Or.inr ⟨hx, fun y hy => Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hdvd x hx)
        (hdvd y hy)⟩
  rw [hset, Set.ncard_compl, Set.ncard_singleton]

/-- If two distinct primes divide `|G|`, the number of leaves is even: by Cauchy the leaves
are the elements whose order is divisible by both primes, and `x ↦ x⁻¹` is a fixed-point-free
involution on them (a fixed point has order at most 2). -/
theorem leaves_even {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpG : p ∣ Nat.card G) (hrG : r ∣ Nat.card G) : Even (numLeaves G) := by
  classical
  have := Fintype.ofFinite G
  rw [numLeaves_eq]
  set Q := {x : G | (x = 1 ∧ Nat.card G = 2) ∨
    (x ≠ 1 ∧ ∀ y : G, y ≠ 1 → ¬ Nat.Coprime (orderOf x) (orderOf y))} with hQ
  have two : ∀ {s : ℕ}, s.Prime → s ∣ 2 → s = 2 := fun hs h =>
    (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h
  have hdiv : ∀ x ∈ Q, x ≠ 1 ∧ p ∣ orderOf x ∧ r ∣ orderOf x := by
    intro x hx
    rcases hx with ⟨-, h2⟩ | ⟨hx1, hx⟩
    · rw [h2] at hpG hrG
      exact absurd ((two hp hpG).trans (two hr hrG).symm) hpr
    · refine ⟨hx1, ?_, ?_⟩
      · haveI : Fact p.Prime := ⟨hp⟩
        obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hpG
        have hy1 : y ≠ 1 := by
          intro h; rw [h, orderOf_one] at hy; exact hp.one_lt.ne hy
        by_contra hc
        exact hx y hy1 (by rw [hy]; exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hc)))
      · haveI : Fact r.Prime := ⟨hr⟩
        obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' r hrG
        have hy1 : y ≠ 1 := by
          intro h; rw [h, orderOf_one] at hy; exact hr.one_lt.ne hy
        by_contra hc
        exact hx y hy1 (by rw [hy]; exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hr).mpr hc)))
  have hinv : ∀ x ∈ Q, x⁻¹ ∈ Q := by
    intro x hx
    obtain ⟨hx1, -⟩ := hdiv x hx
    rcases hx with ⟨h1, -⟩ | ⟨-, hx⟩
    · exact absurd h1 hx1
    · exact Or.inr ⟨inv_ne_one.mpr hx1, by simpa [orderOf_inv] using hx⟩
  have hne : ∀ x ∈ Q, x⁻¹ ≠ x := by
    intro x hx h
    obtain ⟨-, hpx, hrx⟩ := hdiv x hx
    have hx2 : x ^ 2 = 1 := by rw [pow_two]; nth_rewrite 1 [← h]; exact inv_mul_cancel x
    have ho : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
    exact hpr ((two hp (hpx.trans ho)).trans (two hr (hrx.trans ho)).symm)
  let σ : Equiv.Perm Q :=
    { toFun := fun x => ⟨x.1⁻¹, hinv x.1 x.2⟩
      invFun := fun x => ⟨x.1⁻¹, hinv x.1 x.2⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hσ : σ ^ 2 ^ 1 = 1 := by
    ext x; simp [σ, pow_two]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Equiv.Perm.card_compl_support_modEq hσ
  have hsupp : σ.supportᶜ = ∅ := by
    ext x
    simp only [Finset.mem_compl, Equiv.Perm.mem_support, ne_eq, not_not,
      Finset.notMem_empty, iff_false]
    intro h
    exact hne x.1 x.2 (congrArg Subtype.val h)
  rw [hsupp, Finset.card_empty] at hmod
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.even_iff]
  exact hmod.symm

/-- Leaf criterion when two distinct primes divide `|G|`: `x` is a leaf iff `x ≠ 1` and every
prime divisor of `|G|` divides the order of `x`. -/
theorem leafChar {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpG : p ∣ Nat.card G) (hrG : r ∣ Nat.card G) (x : G) :
    ((x = 1 ∧ Nat.card G = 2) ∨
      (x ≠ 1 ∧ ∀ y : G, y ≠ 1 → ¬ Nat.Coprime (orderOf x) (orderOf y))) ↔
      (x ≠ 1 ∧ ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s ∣ orderOf x) := by
  have two : ∀ {s : ℕ}, s.Prime → s ∣ 2 → s = 2 := fun hs h =>
    (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h
  constructor
  · rintro (⟨-, h2⟩ | ⟨hx1, hx⟩)
    · rw [h2] at hpG hrG
      exact absurd ((two hp hpG).trans (two hr hrG).symm) hpr
    · refine ⟨hx1, fun s hs hsG => ?_⟩
      have : Fact s.Prime := ⟨hs⟩
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' s hsG
      have hy1 : y ≠ 1 := by
        intro h; rw [h, orderOf_one] at hy; exact hs.one_lt.ne hy
      by_contra hc
      exact hx y hy1 (by rw [hy]; exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hs).mpr hc)))
  · rintro ⟨hx1, hx⟩
    refine Or.inr ⟨hx1, fun y hy hc => ?_⟩
    have hoy : orderOf y ≠ 1 := fun h => hy (orderOf_eq_one_iff.mp h)
    obtain ⟨s, hs, hsy⟩ := Nat.exists_prime_and_dvd hoy
    have hsx := hx s hs (hsy.trans (orderOf_dvd_natCard y))
    exact Nat.not_coprime_of_dvd_of_dvd hs.one_lt hsx hsy hc

/-- The `totient (orderOf x)` generators of `zpowers x` of a leaf `x` are leaves. -/
theorem leaves_totient (x : G) (hx : x ∈ {x : G | (x = 1 ∧ Nat.card G = 2) ∨
    (x ≠ 1 ∧ ∀ y : G, y ≠ 1 → ¬ Nat.Coprime (orderOf x) (orderOf y))}) :
    Nat.totient (orderOf x) ≤ numLeaves G := by
  classical
  rw [numLeaves_eq, Nat.totient_eq_card_coprime]
  set S := (Finset.range (orderOf x)).filter (Nat.Coprime (orderOf x)) with hS
  have hinj : Set.InjOn (fun k => x ^ k) (S : Set ℕ) := by
    intro a ha b hb hab
    simp only [hS, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    exact pow_injOn_Iio_orderOf ha.1 hb.1 hab
  rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro z hz
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hS, Finset.mem_filter,
    Finset.mem_range] at hz
  obtain ⟨k, ⟨-, hk⟩, rfl⟩ := hz
  have ho : orderOf (x ^ k) = orderOf x := Nat.Coprime.orderOf_pow hk
  have h1 : ∀ w : G, w = 1 ↔ orderOf w = 1 := fun w => orderOf_eq_one_iff.symm
  simp only [Set.mem_ofPred_eq, ne_eq, h1, ho] at hx ⊢
  exact hx

/-- Lemma A1 (prime set). Two distinct primes divide `|G|` and there are 4 leaves; then
the primes dividing `|G|` are exactly 2, 3 or exactly 2, 5. Route: there is a leaf `x` (4 > 0);
by `leafChar` every prime `s` of `|G|` divides `m = orderOf x`; all generators `x ^ k`
(`k` coprime to `m`) of `zpowers x` are leaves, so `totient m ≤ 4`; `totient s ∣ totient m`
(`Nat.totient_dvd_of_dvd`) and multiplicativity give that the product of `s - 1` over the
primes of `|G|` is at most 4, leaving the sets {2, 3} and {2, 5}. -/
theorem four_primes {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpG : p ∣ Nat.card G) (hrG : r ∣ Nat.card G) (h4 : numLeaves G = 4) :
    (2 ∣ Nat.card G ∧ 3 ∣ Nat.card G ∧ ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 3) ∨
    (2 ∣ Nat.card G ∧ 5 ∣ Nat.card G ∧ ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 5) := by
  have hne : (numLeaves G) ≠ 0 := by rw [h4]; norm_num
  rw [numLeaves_eq] at hne
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hne
  have hφ : Nat.totient (orderOf x) ≤ 4 := h4 ▸ leaves_totient x hx
  obtain ⟨-, hdx⟩ := (leafChar hp hr hpr hpG hrG x).mp hx
  have hm0 : 0 < orderOf x := orderOf_pos x
  have hφ0 : 0 < Nat.totient (orderOf x) := Nat.totient_pos.mpr hm0
  -- every prime divisor is at most 5
  have hle : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s ≤ 5 := by
    intro s hs hsG
    have := Nat.le_of_dvd hφ0 (Nat.totient_dvd_of_dvd (hdx s hs hsG))
    rw [Nat.totient_prime hs] at this
    omega
  -- two distinct primes give (a - 1) (b - 1) ≤ 4
  have hpair : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → a ∣ Nat.card G → b ∣ Nat.card G →
      (a - 1) * (b - 1) ≤ 4 := by
    intro a b ha hb hab haG hbG
    have hcop : Nat.Coprime a b := (Nat.coprime_primes ha hb).mpr hab
    have hd : a * b ∣ orderOf x := hcop.mul_dvd_of_dvd_of_dvd (hdx a ha haG) (hdx b hb hbG)
    have := Nat.le_of_dvd hφ0 (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_mul hcop, Nat.totient_prime ha, Nat.totient_prime hb] at this
    omega
  have hcases : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 3 ∨ s = 5 := by
    intro s hs hsG
    have := hle s hs hsG
    interval_cases s <;> simp_all <;> norm_num at hs
  have hp5 := hcases p hp hpG
  have hr5 := hcases r hr hrG
  have h35 : ¬ (3 ∣ Nat.card G ∧ 5 ∣ Nat.card G) := by
    rintro ⟨h3, h5⟩
    have := hpair 3 5 (by norm_num) (by norm_num) (by norm_num) h3 h5
    norm_num at this
  have h2 : 2 ∣ Nat.card G := by
    rcases hp5 with rfl | rfl | rfl <;> rcases hr5 with rfl | rfl | rfl <;> simp_all
  by_cases h3 : 3 ∣ Nat.card G
  · left
    refine ⟨h2, h3, fun s hs hsG => ?_⟩
    rcases hcases s hs hsG with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst h; exact absurd ⟨h3, hsG⟩ h35
  · right
    have h5 : 5 ∣ Nat.card G := by
      rcases hp5 with rfl | rfl | rfl <;> rcases hr5 with rfl | rfl | rfl <;> simp_all
    refine ⟨h2, h5, fun s hs hsG => ?_⟩
    rcases hcases s hs hsG with h | h | h
    · exact Or.inl h
    · subst h; exact absurd hsG h3
    · exact Or.inr h

/-- With exactly the primes `p`, `r`: the leaves are the elements of order divisible by `p * r`. -/
theorem leaves_pq {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpG : p ∣ Nat.card G) (hrG : r ∣ Nat.card G)
    (hs : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = p ∨ s = r) :
    numLeaves G = {x : G | p * r ∣ orderOf x}.ncard := by
  rw [numLeaves_eq]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [leafChar hp hr hpr hpG hrG x]
  constructor
  · rintro ⟨-, h⟩
    exact ((Nat.coprime_primes hp hr).mpr hpr).mul_dvd_of_dvd_of_dvd (h p hp hpG) (h r hr hrG)
  · intro h
    refine ⟨fun h1 => ?_, fun s hs' hsG => ?_⟩
    · rw [h1, orderOf_one] at h
      have h2 : p ∣ 1 := (dvd_mul_right p r).trans h
      have := Nat.le_of_dvd one_pos h2
      have := hp.one_lt
      omega
    · rcases hs s hs' hsG with rfl | rfl
      · exact (dvd_mul_right _ _).trans h
      · exact (dvd_mul_left _ _).trans h

/-- Distinct small powers of `x` with order divisible by `d` are counted. -/
theorem pow_leaves (d : ℕ) (x : G) (T : Finset ℕ)
    (hT : ∀ k ∈ T, k < orderOf x ∧ d ∣ orderOf (x ^ k)) :
    T.card ≤ {z : G | d ∣ orderOf z}.ncard := by
  classical
  have hinj : Set.InjOn (fun k => x ^ k) (T : Set ℕ) := fun a ha b hb hab =>
    pow_injOn_Iio_orderOf (hT a ha).1 (hT b hb).1 hab
  rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro z hz
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
  obtain ⟨k, hk, rfl⟩ := hz
  exact (hT k hk).2

/-- If the powers in `T` already exhaust the count, every such element is one of them. -/
theorem pow_leaves_eq (d : ℕ) (x : G) (T : Finset ℕ)
    (hT : ∀ k ∈ T, k < orderOf x ∧ d ∣ orderOf (x ^ k))
    (hc : {z : G | d ∣ orderOf z}.ncard ≤ T.card) :
    ∀ z : G, d ∣ orderOf z → ∃ k ∈ T, x ^ k = z := by
  classical
  have hinj : Set.InjOn (fun k => x ^ k) (T : Set ℕ) := fun a ha b hb hab =>
    pow_injOn_Iio_orderOf (hT a ha).1 (hT b hb).1 hab
  have hsub : (fun k => x ^ k) '' (T : Set ℕ) ⊆ {z : G | d ∣ orderOf z} := by
    rintro _ ⟨k, hk, rfl⟩
    exact (hT k hk).2
  have hcard : ((fun k => x ^ k) '' (T : Set ℕ)).ncard = T.card := by
    rw [Set.ncard_image_of_injOn hinj, Set.ncard_coe_finset]
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard]; exact hc) (Set.toFinite _)
  intro z hz
  have hz' : z ∈ (fun k => x ^ k) '' (T : Set ℕ) := by rw [heq]; exact hz
  obtain ⟨k, hk, rfl⟩ := hz'
  exact ⟨k, hk, rfl⟩

theorem totient_le (d : ℕ) (x : G) (hx : d ∣ orderOf x) :
    Nat.totient (orderOf x) ≤ {z : G | d ∣ orderOf z}.ncard := by
  rw [Nat.totient_eq_card_coprime]
  apply pow_leaves
  intro k hk
  rw [Finset.mem_filter, Finset.mem_range] at hk
  exact ⟨hk.1, by rw [Nat.Coprime.orderOf_pow hk.2]; exact hx⟩

/-- Commuting elements of orders 2 and 3. -/
theorem prod23 (v s : G) (h : Commute v s) (hv : orderOf v = 2) (hs : orderOf s = 3) :
    6 ∣ orderOf (v * s) ∧ (v * s) ^ 3 = v ∧ (v * s) ^ 4 = s := by
  have v2 : v ^ 2 = 1 := by rw [← hv]; exact pow_orderOf_eq_one v
  have s3 : s ^ 3 = 1 := by rw [← hs]; exact pow_orderOf_eq_one s
  have v3 : v ^ 3 = v := by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, v2, one_mul]
  have v4 : v ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, v2, one_pow]
  have s4 : s ^ 4 = s := by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, s3, one_mul]
  refine ⟨?_, by rw [h.mul_pow, v3, s3, mul_one], by rw [h.mul_pow, v4, s4, one_mul]⟩
  rw [h.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hv, hs]; decide), hv, hs]

/-- Case {2, 3} is impossible. Route: all leaves have order exactly 6 (totient bound, and order
12 gives five leaves); they are `x, x⁻¹, y, y⁻¹`; conjugation by `y` maps `x` to `x` or `x⁻¹`,
which makes `x` and `y` commute; then either `x ^ 3 ≠ y ^ 3` and `x ^ 3 * y ^ 3 * x ^ 2` is a
fifth leaf, or `x ^ 3 = y ^ 3` and `x ^ 3 * (x ^ 2 * y ^ 2)` is a fifth leaf. -/
theorem four_case6 (h2 : 2 ∣ Nat.card G) (h3 : 3 ∣ Nat.card G)
    (hs : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 3) : numLeaves G ≠ 4 := by
  classical
  intro h4
  have hL : {x : G | 6 ∣ orderOf x}.ncard = 4 :=
    (leaves_pq Nat.prime_two Nat.prime_three (by norm_num) h2 h3 hs).symm.trans h4
  have hord : ∀ z : G, 6 ∣ orderOf z → orderOf z = 6 := by
    intro z hz
    by_contra hne
    obtain ⟨k, hk⟩ := hz
    have hk1 : k ≠ 1 := by rintro rfl; exact hne (by simpa using hk)
    by_cases hk2 : k = 2
    · subst hk2
      have hzo : orderOf z = 12 := hk
      have := pow_leaves 6 z {1, 2, 5, 7, 11}
        (by intro k hk; rw [orderOf_pow, hzo]; revert k; decide)
      rw [hL] at this
      exact absurd this (by decide)
    · have hd : 3 ∣ k ∨ 4 ∣ k := by
        by_cases h3k : 3 ∣ k
        · exact Or.inl h3k
        right
        have hprime : ∀ s : ℕ, s.Prime → s ∣ k → s = 2 := by
          intro s hsp hsk
          rcases hs s hsp ((hsk.trans (Dvd.intro_left 6 hk.symm)).trans
            (orderOf_dvd_natCard z)) with h | h
          · exact h
          · subst h; exact absurd hsk h3k
        obtain ⟨s, hsp, hsk⟩ := Nat.exists_prime_and_dvd hk1
        have hs2 := hprime s hsp hsk
        subst hs2
        obtain ⟨j, hj⟩ := hsk
        have hj1 : j ≠ 1 := by rintro rfl; exact hk2 (by omega)
        obtain ⟨s, hsp, hsj⟩ := Nat.exists_prime_and_dvd hj1
        have hs2 := hprime s hsp (hsj.trans (Dvd.intro_left 2 hj.symm))
        subst hs2
        omega
      have hφ := totient_le 6 z ⟨k, hk⟩
      rw [hL] at hφ
      have hpos := Nat.totient_pos.mpr (orderOf_pos z)
      rcases hd with hd | hd
      · have h18 : 18 ∣ orderOf z := by rw [hk]; omega
        have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h18)
        have : Nat.totient 18 = 6 := by decide
        omega
      · have h24 : 24 ∣ orderOf z := by rw [hk]; omega
        have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h24)
        have : Nat.totient 24 = 8 := by decide
        omega
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := {x : G | 6 ∣ orderOf x})
    (by rw [hL]; norm_num)
  have hxo : orderOf x = 6 := hord x hx
  have hpair : ({x, x⁻¹} : Set G).ncard ≤ 2 :=
    (Set.ncard_insert_le x {x⁻¹}).trans (by rw [Set.ncard_singleton])
  obtain ⟨y, hyL, hyn⟩ : ∃ y ∈ {z : G | 6 ∣ orderOf z}, y ∉ ({x, x⁻¹} : Set G) :=
    Set.exists_mem_notMem_of_ncard_lt_ncard (by rw [hL]; omega) (Set.toFinite _)
  have hyo : orderOf y = 6 := hord y hyL
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hyn
  obtain ⟨hyx, hyxi⟩ := hyn
  have hinvne : ∀ z : G, orderOf z = 6 → z ≠ z⁻¹ := by
    intro z hz h
    have h1 : z ^ 2 = 1 := by rw [pow_two]; nth_rewrite 1 [h]; exact inv_mul_cancel z
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hz] at h2
    omega
  have hxx := hinvne x hxo
  have hyy := hinvne y hyo
  have hxyi : x ≠ y⁻¹ := fun h => hyxi (by rw [h, inv_inv])
  have hS4 : ({x, x⁻¹, y, y⁻¹} : Set G).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h | h)
        exacts [hxx h, hyx h.symm, hxyi h]),
      Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h)
        exacts [hyxi h.symm, hyx (inv_injective h).symm]),
      Set.ncard_pair hyy]
  have hSsub : ({x, x⁻¹, y, y⁻¹} : Set G) ⊆ {z : G | 6 ∣ orderOf z} := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    simp only [Set.mem_ofPred_eq]
    rcases hz with h | h | h | h <;> rw [h] <;> simp [orderOf_inv, hxo, hyo]
  have hSeq := Set.eq_of_subset_of_ncard_le hSsub (by rw [hS4, hL]) (Set.toFinite _)
  have hF : ∀ z : G, 6 ∣ orderOf z → z = x ∨ z = x⁻¹ ∨ z = y ∨ z = y⁻¹ := by
    intro z hz
    have hz' : z ∈ ({x, x⁻¹, y, y⁻¹} : Set G) := by rw [hSeq]; exact hz
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz'
  have x6 : x ^ 6 = 1 := by rw [← hxo]; exact pow_orderOf_eq_one x
  have y6 : y ^ 6 = 1 := by rw [← hyo]; exact pow_orderOf_eq_one y
  have hi3 : ∀ a : G, a ^ 6 = 1 → a⁻¹ ^ 3 = a ^ 3 := by
    intro a h
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact h)
  have hi4 : ∀ a : G, a ^ 6 = 1 → a⁻¹ ^ 4 = a ^ 2 := by
    intro a h
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact h)
  have cf : ∀ a b : G, orderOf a = 6 → a ≠ b → a ≠ b⁻¹ →
      (∀ z : G, 6 ∣ orderOf z → z = a ∨ z = a⁻¹ ∨ z = b ∨ z = b⁻¹) →
      Commute (b ^ 2) a ∧ Commute b (a ^ 3) := by
    intro a b ha hab hab' hFab
    have ho : 6 ∣ orderOf (b * a * b⁻¹) := by
      have := MulEquiv.orderOf_eq (MulAut.conj b) a
      rw [MulAut.conj_apply] at this
      rw [this, ha]
    have a6 : a ^ 6 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
    rcases hFab _ ho with h | h | h | h
    · have hc : Commute b a := mul_inv_eq_iff_eq_mul.mp h
      exact ⟨hc.pow_left 2, hc.pow_right 3⟩
    · have h1 : SemiconjBy b a a⁻¹ := mul_inv_eq_iff_eq_mul.mp h
      have h2 : SemiconjBy b a⁻¹ a := by
        show b * a⁻¹ = a * b
        calc b * a⁻¹ = a * (a⁻¹ * b) * a⁻¹ := by group
          _ = a * (b * a) * a⁻¹ := by rw [← h1.eq]
          _ = a * b := by group
      refine ⟨by rw [pow_two]; exact h2.mul_left h1, ?_⟩
      have h3 := h1.pow_right 3
      rw [hi3 a a6] at h3
      exact h3
    · exact absurd (mul_left_cancel (mul_inv_eq_iff_eq_mul.mp h)) hab
    · have : b * a = 1 := by rw [mul_inv_eq_iff_eq_mul.mp h, inv_mul_cancel]
      exact absurd (eq_inv_of_mul_eq_one_right this) hab'
  have A := cf x y hxo (Ne.symm hyx) hxyi hF
  have B := cf y x hyo hyx hyxi (fun z hz => by have := hF z hz; tauto)
  have Cxy : Commute x y := by
    have h : Commute (x ^ 3 * (x ^ 2)⁻¹) y := A.2.symm.mul_left B.1.inv_left
    have e : x ^ 3 * (x ^ 2)⁻¹ = x := by group
    rwa [e] at h
  have ox2 : orderOf (x ^ 2) = 3 := by rw [orderOf_pow, hxo]; decide
  have ox3 : orderOf (x ^ 3) = 2 := by rw [orderOf_pow, hxo]; decide
  have oy2 : orderOf (y ^ 2) = 3 := by rw [orderOf_pow, hyo]; decide
  have oy3 : orderOf (y ^ 3) = 2 := by rw [orderOf_pow, hyo]; decide
  have x21 : x ^ 2 ≠ 1 := fun h => by rw [h, orderOf_one] at ox2; omega
  have x31 : x ^ 3 ≠ 1 := fun h => by rw [h, orderOf_one] at ox3; omega
  have y21 : y ^ 2 ≠ 1 := fun h => by rw [h, orderOf_one] at oy2; omega
  have y31 : y ^ 3 ≠ 1 := fun h => by rw [h, orderOf_one] at oy3; omega
  have y33 : y ^ 3 * y ^ 3 = 1 := by rw [← pow_add]; exact y6
  have hz3 : ∀ z : G, 6 ∣ orderOf z → z ^ 3 = x ^ 3 ∨ z ^ 3 = y ^ 3 := by
    intro z hz
    rcases hF z hz with h | h | h | h
    · exact Or.inl (by rw [h])
    · exact Or.inl (by rw [h, hi3 x x6])
    · exact Or.inr (by rw [h])
    · exact Or.inr (by rw [h, hi3 y y6])
  have hz4 : ∀ z : G, 6 ∣ orderOf z →
      z ^ 4 = x ^ 2 ∨ z ^ 4 = x ^ 4 ∨ z ^ 4 = y ^ 2 ∨ z ^ 4 = y ^ 4 := by
    intro z hz
    rcases hF z hz with h | h | h | h
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inl (by rw [h, hi4 x x6])
    · exact Or.inr (Or.inr (Or.inr (by rw [h])))
    · exact Or.inr (Or.inr (Or.inl (by rw [h, hi4 y y6])))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases E : x ^ 3 = y ^ 3
  · -- same involution
    have hyeq : y ^ 2 = x ^ 2 → False := by
      intro h
      apply hyx
      calc y = y ^ 3 * (y ^ 2)⁻¹ := by group
        _ = x ^ 3 * (x ^ 2)⁻¹ := by rw [← E, h]
        _ = x := by group
    have hc22 : Commute (x ^ 2) (y ^ 2) := Cxy.pow_pow 2 2
    by_cases hs1 : x ^ 2 * y ^ 2 = 1
    · have h : y ^ 2 = (x ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hs1
      have e : y = x ^ 3 * x ^ 2 := by
        calc y = y ^ 3 * (y ^ 2)⁻¹ := by group
          _ = x ^ 3 * x ^ 2 := by rw [← E, h, inv_inv]
      apply hyxi
      rw [e]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, ← pow_succ]
      exact x6
    · have hs3 : (x ^ 2 * y ^ 2) ^ 3 = 1 := by
        rw [hc22.mul_pow, ← pow_mul, ← pow_mul]
        exact (congrArg₂ (· * ·) x6 y6).trans (one_mul 1)
      have os : orderOf (x ^ 2 * y ^ 2) = 3 := orderOf_eq_prime hs3 hs1
      have hc : Commute (x ^ 3) (x ^ 2 * y ^ 2) :=
        (Commute.pow_pow (Commute.refl x) 3 2).mul_right (Cxy.pow_pow 3 2)
      obtain ⟨hw6, -, hw4⟩ := prod23 _ _ hc ox3 os
      have x4 : x ^ 4 = x ^ 2 * x ^ 2 := by rw [← pow_add]
      have y4 : y ^ 4 = y ^ 2 * y ^ 2 := by rw [← pow_add]
      rcases hz4 _ hw6 with h | h | h | h <;> rw [hw4] at h
      · exact y21 (by simpa using h)
      · rw [x4] at h; exact hyeq (mul_left_cancel h)
      · exact x21 (by simpa using h)
      · rw [y4] at h; exact hyeq (mul_right_cancel h).symm
  · have hc33 : Commute (x ^ 3) (y ^ 3) := Cxy.pow_pow 3 3
    have hv2 : (x ^ 3 * y ^ 3) ^ 2 = 1 := by
      rw [hc33.mul_pow, ← pow_mul, ← pow_mul]
      exact (congrArg₂ (· * ·) x6 y6).trans (one_mul 1)
    have hv1 : x ^ 3 * y ^ 3 ≠ 1 := by
      intro h
      apply E
      calc x ^ 3 = x ^ 3 * (y ^ 3 * y ^ 3) := by rw [y33, mul_one]
        _ = y ^ 3 := by rw [← mul_assoc, h, one_mul]
    have ov : orderOf (x ^ 3 * y ^ 3) = 2 := orderOf_eq_prime hv2 hv1
    have hc : Commute (x ^ 3 * y ^ 3) (x ^ 2) :=
      (Commute.pow_pow (Commute.refl x) 3 2).mul_left (Cxy.pow_pow 2 3).symm
    obtain ⟨hw6, hw3, -⟩ := prod23 _ _ hc ov ox2
    rcases hz3 _ hw6 with h | h <;> rw [hw3] at h
    · exact y31 (by simpa using h)
    · exact x31 (by simpa using h)

/-- Case {2, 5}. Route: all leaves have order exactly 10 (totient bound), so they are the four
generators of `C = zpowers x`; conjugates of `x` are leaves, hence powers of `x`, so
`U = zpowers (x ^ 2)` is normal and `x ^ 5` is central; an element `y` of the centralizer of `U`
commutes with `x ^ 2` and `x ^ 5`, and one of `y`, `y * x ^ 2`, `y * x ^ 5` is a leaf or `y = 1`,
so `y ∈ C`. Hence the centralizer of `U` is `C`, of order 10. -/
theorem four_case10 (h2 : 2 ∣ Nat.card G) (h5 : 5 ∣ Nat.card G)
    (hs : ∀ s : ℕ, s.Prime → s ∣ Nat.card G → s = 2 ∨ s = 5) (h4 : numLeaves G = 4) :
    ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
      Nat.card (Subgroup.centralizer (U : Set G)) = 10 := by
  classical
  have p5 : Nat.Prime 5 := by norm_num
  have hL : {x : G | 10 ∣ orderOf x}.ncard = 4 :=
    (leaves_pq Nat.prime_two p5 (by norm_num) h2 h5 hs).symm.trans h4
  have hord : ∀ z : G, 10 ∣ orderOf z → orderOf z = 10 := by
    intro z hz
    by_contra hne
    obtain ⟨k, hk⟩ := hz
    have hk1 : k ≠ 1 := by rintro rfl; exact hne (by simpa using hk)
    obtain ⟨s, hsp, hsk⟩ := Nat.exists_prime_and_dvd hk1
    have hsG : s ∣ Nat.card G :=
      (hsk.trans (Dvd.intro_left 10 hk.symm)).trans (orderOf_dvd_natCard z)
    have hφ := totient_le 10 z ⟨k, hk⟩
    rw [hL] at hφ
    have hpos := Nat.totient_pos.mpr (orderOf_pos z)
    rcases hs s hsp hsG with h | h <;> subst h
    · have h20 : 20 ∣ orderOf z := by rw [hk]; omega
      have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h20)
      have : Nat.totient 20 = 8 := by decide
      omega
    · have h50 : 50 ∣ orderOf z := by rw [hk]; omega
      have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h50)
      have : Nat.totient 50 = 20 := by decide
      omega
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := {x : G | 10 ∣ orderOf x})
    (by rw [hL]; norm_num)
  have hxo : orderOf x = 10 := hord x hx
  have x10 : x ^ 10 = 1 := by rw [← hxo]; exact pow_orderOf_eq_one x
  have hpw := pow_leaves_eq 10 x {1, 3, 7, 9}
    (by intro k hk; rw [orderOf_pow, hxo]; revert k; decide) (by rw [hL]; decide)
  have hin : ∀ z : G, 10 ∣ orderOf z → z ∈ Subgroup.zpowers x := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := hpw z hz
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers x) k
  have hconj : ∀ g : G, ∃ k ∈ ({1, 3, 7, 9} : Finset ℕ), x ^ k = g * x * g⁻¹ := by
    intro g
    apply hpw
    have := MulEquiv.orderOf_eq (MulAut.conj g) x
    rw [MulAut.conj_apply] at this
    rw [this, hxo]
  have ht : ∀ g : G, g * x ^ 5 * g⁻¹ = x ^ 5 := by
    intro g
    obtain ⟨k, hk, hkx⟩ := hconj g
    rw [← conj_pow, ← hkx, ← pow_mul, ← pow_mod_orderOf, hxo]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rfl
  have hUn : (Subgroup.zpowers (x ^ 2)).Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    obtain ⟨k, -, hkx⟩ := hconj g
    rw [← conj_zpow, ← conj_pow, ← hkx, ← pow_mul, mul_comm, pow_mul]
    exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k) j
  have ox2 : orderOf (x ^ 2) = 5 := by rw [orderOf_pow, hxo]; decide
  have ox5 : orderOf (x ^ 5) = 2 := by rw [orderOf_pow, hxo]; decide
  have hC : Subgroup.centralizer ((Subgroup.zpowers (x ^ 2) : Subgroup G) : Set G) =
      Subgroup.zpowers x := by
    ext y
    constructor
    · intro hy
      rw [Subgroup.mem_centralizer_iff] at hy
      have c2 : Commute y (x ^ 2) := (hy (x ^ 2) (Subgroup.mem_zpowers _)).symm
      have c5 : Commute y (x ^ 5) := mul_inv_eq_iff_eq_mul.mp (ht y)
      have key : ∀ w : G, w ∈ Subgroup.zpowers x → y * w ∈ Subgroup.zpowers x →
          y ∈ Subgroup.zpowers x := by
        intro w hw hyw
        have := Subgroup.mul_mem _ hyw (Subgroup.inv_mem _ hw)
        rwa [mul_inv_cancel_right] at this
      have hx2 : x ^ 2 ∈ Subgroup.zpowers x := Subgroup.pow_mem _ (Subgroup.mem_zpowers x) 2
      have hx5 : x ^ 5 ∈ Subgroup.zpowers x := Subgroup.pow_mem _ (Subgroup.mem_zpowers x) 5
      by_cases a : 2 ∣ orderOf y
      · by_cases b : 5 ∣ orderOf y
        · exact hin y (by omega)
        · have hco : (orderOf y).Coprime (orderOf (x ^ 2)) := by
            rw [ox2]; exact ((Nat.Prime.coprime_iff_not_dvd p5).mpr b).symm
          have ho := c2.orderOf_mul_eq_mul_orderOf_of_coprime hco
          rw [ox2] at ho
          exact key _ hx2 (hin _ (by rw [ho]; omega))
      · by_cases h1 : orderOf y = 1
        · rw [orderOf_eq_one_iff.mp h1]; exact Subgroup.one_mem _
        · obtain ⟨s, hsp, hsy⟩ := Nat.exists_prime_and_dvd h1
          have b : 5 ∣ orderOf y := by
            rcases hs s hsp (hsy.trans (orderOf_dvd_natCard y)) with h | h <;> subst h
            · exact absurd hsy a
            · exact hsy
          have hco : (orderOf y).Coprime (orderOf (x ^ 5)) := by
            rw [ox5]; exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr a).symm
          have ho := c5.orderOf_mul_eq_mul_orderOf_of_coprime hco
          rw [ox5] at ho
          exact key _ hx5 (hin _ (by rw [ho]; omega))
    · intro hy
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      exact ((((Commute.refl x).pow_left 2).zpow_left j).zpow_right i).eq
  refine ⟨Subgroup.zpowers (x ^ 2), hUn, by rw [Nat.card_zpowers, ox2], ?_⟩
  rw [hC, Nat.card_zpowers, hxo]

/-- Lemma A (hard direction), assembled from A1, A2, A3. Two distinct primes divide `|G|` and there are exactly
four leaves; then `G` has a normal subgroup of order 5 with centralizer of order 10.
Route: leaves are exactly the elements whose order is divisible by rad |G| (Cauchy); they are a
disjoint union of the generator sets of cyclic subgroups, each of size phi(m) with rad | m;
phi(m) in {2, 4} forces orders 6 (two cyclic subgroups C1, C2) or 10 (one cyclic subgroup C).
Case 6 is impossible: let K be the kernel of the conjugation action on {C1, C2} (index at
most 2); C1, C2 are normal in K, so the involutions t1, t2 are central in K and the order-3
subgroups S1, S2 (which lie in K) are normal in K. Then t1 s2 has order 6, so t1 = t2 or
S1 = S2 ... ; if t1 = t2 and S1 ≠ S2 then S1 S2 is C3 x C3 commuting with t1, giving 8
elements of order 6; if S1 = S2 and t1 ≠ t2 then t1 t2 gives a third C6. Case 10: U = the
subgroup of order 5 of C is normal (C is normal since conjugates of leaves are leaves), and
C(U) has a unique involution, exactly 4 elements of order 5, no elements of order 4 or 25
(each would give a leaf of order 20 or 50), and exactly 4 elements of order 10, so |C(U)| = 10. -/
theorem four_two_primes {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpG : p ∣ Nat.card G) (hrG : r ∣ Nat.card G) (h4 : numLeaves G = 4) :
    ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
      Nat.card (Subgroup.centralizer (U : Set G)) = 10 := by
  rcases four_primes hp hr hpr hpG hrG h4 with ⟨h2, h3, hs⟩ | ⟨h2, h5, hs⟩
  · exact absurd h4 (four_case6 h2 h3 hs)
  · exact four_case10 h2 h5 hs h4

/-- Step of the converse: only the primes 2 and 5 divide `|G|` (the conjugation action of an
element of prime order `s` on `U` has order dividing `s` and `|Aut U| = 4`). -/
theorem converse_primes (U : Subgroup G) (hU : U.Normal) (h5 : Nat.card U = 5)
    (h10 : Nat.card (Subgroup.centralizer (U : Set G)) = 10) (s : ℕ) (hs : s.Prime)
    (hsG : s ∣ Nat.card G) : s = 2 ∨ s = 5 := by
  have : Fact s.Prime := ⟨hs⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' s hsG
  have hcyc : IsCyclic U := isCyclic_of_prime_card (p := 5) (hp := ⟨by norm_num⟩) h5
  let φ := MulAut.conjNormal (H := U) g
  have hφs : orderOf φ ∣ s := hg ▸ orderOf_map_dvd _ g
  have hφ4 : orderOf φ ∣ 4 := by
    have := orderOf_dvd_natCard φ
    rwa [IsCyclic.card_mulAut, h5, Nat.totient_prime (by norm_num)] at this
  have h10' : s ∣ 10 → s = 2 ∨ s = 5 := by
    intro h
    have hle : s ≤ 10 := Nat.le_of_dvd (by norm_num) h
    interval_cases s <;> simp_all <;> norm_num at hs
  by_cases hs2 : s = 2
  · exact Or.inl hs2
  apply h10'
  have hcop : Nat.Coprime s 4 := by
    have : Nat.Coprime s 2 := (Nat.coprime_primes hs Nat.prime_two).mpr hs2
    simpa using this.pow_right 2
  have hφ1 : orderOf φ = 1 := Nat.eq_one_of_dvd_coprimes hcop hφs hφ4
  rw [orderOf_eq_one_iff] at hφ1
  have hgC : g ∈ Subgroup.centralizer (U : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have := congrArg (fun f : MulAut U => (f ⟨h, hh⟩ : G)) hφ1
    simp only [φ, MulAut.conjNormal_apply, MulAut.one_apply] at this
    calc h * g = g * h * g⁻¹ * g := by rw [this]
      _ = g * h := by group
  have := orderOf_dvd_natCard (⟨g, hgC⟩ : Subgroup.centralizer (U : Set G))
  rwa [Subgroup.orderOf_mk, hg, h10] at this

/-- Lemma B1. Under the hypotheses of the converse, an element whose order is divisible
by 5 centralizes `U`. Route: `G / C(U)` embeds into `MulAut U` (`MulAut.conjNormal`, kernel =
centralizer), whose order is 4 (`IsCyclic.card_mulAut`), so `|G|` divides 40 and `U` is the
unique subgroup of order 5 (a normal Sylow 5-subgroup); `u = x ^ (orderOf x / 5)` has order 5,
so `zpowers u = U`, and `x` commutes with `u`, hence with every element of `U`. -/
theorem converse_mem (U : Subgroup G) (hU : U.Normal) (h5 : Nat.card U = 5)
    (h10 : Nat.card (Subgroup.centralizer (U : Set G)) = 10) (x : G) (hx : 5 ∣ orderOf x) :
    x ∈ Subgroup.centralizer (U : Set G) := by
  have : U.Normal := hU
  set C := Subgroup.centralizer (U : Set G) with hC
  let f := MulAut.conjNormal (H := U) (G := G)
  have hker : f.ker = C := by
    ext g
    rw [MonoidHom.mem_ker, hC, Subgroup.mem_centralizer_iff]
    constructor
    · intro h1 h hh
      have := congrArg (fun φ : MulAut U => (φ ⟨h, hh⟩ : G)) h1
      simp only [f, MulAut.conjNormal_apply, MulAut.one_apply] at this
      calc h * g = g * h * g⁻¹ * g := by rw [this]
        _ = g * h := by group
    · intro hg
      ext ⟨h, hh⟩
      simp only [f, MulAut.conjNormal_apply, MulAut.one_apply]
      rw [← hg h hh]; group
  have hcyc : IsCyclic U := isCyclic_of_prime_card (p := 5) (hp := ⟨by norm_num⟩) h5
  have hidx : C.index ∣ 4 := by
    rw [← hker, Subgroup.index_ker]
    have := Subgroup.card_subgroup_dvd_card f.range
    rwa [IsCyclic.card_mulAut, h5, Nat.totient_prime (by norm_num)] at this
  have hcard : Nat.card G = 10 * C.index := by rw [← h10, Subgroup.card_mul_index]
  have h25 : ¬ 25 ∣ Nat.card G := by
    have hle : C.index ≤ 4 := Nat.le_of_dvd (by norm_num) hidx
    rw [hcard]
    interval_cases h : C.index <;> omega
  set u := x ^ (orderOf x / 5) with hu
  have huo : orderOf u = 5 := orderOf_pow_orderOf_div (orderOf_pos x).ne' hx
  set V := Subgroup.zpowers u with hV
  have hVc : Nat.card V = 5 := by rw [hV, Nat.card_zpowers, huo]
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hpU : IsPGroup 5 U := IsPGroup.of_card (n := 1) (by rw [h5]; norm_num)
  have hpV : IsPGroup 5 V := IsPGroup.of_card (n := 1) (by rw [hVc]; norm_num)
  have hsup := hpU.to_sup_of_normal_left hpV
  obtain ⟨n, hn⟩ := hsup.exists_card_eq
  have hdvd : 5 ^ n ∣ Nat.card G := hn ▸ Subgroup.card_subgroup_dvd_card (U ⊔ V)
  have hge : 5 ≤ 5 ^ n := hn ▸ h5 ▸ Subgroup.card_le_of_le le_sup_left
  have hn1 : n = 1 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp_all
    · exact absurd ((pow_dvd_pow 5 h).trans hdvd) (by simpa using h25)
  have hUs : U = U ⊔ V := Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [hn, hn1, h5]; norm_num)
  have hVU : V = U := Subgroup.eq_of_le_of_card_ge (hUs ▸ le_sup_right) (by rw [hVc, h5])
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  rw [← hVU, hV, SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hh
  obtain ⟨k, rfl⟩ := hh
  exact (((Commute.refl x).pow_right (orderOf x / 5)).zpow_right k).symm.eq

/-- Converse: a normal `U` of order 5 whose centralizer has order 10 gives exactly four leaves,
the four generators of the cyclic group `C(U)` of order 10. -/
theorem converse (U : Subgroup G) (hU : U.Normal) (h5 : Nat.card U = 5)
    (h10 : Nat.card (Subgroup.centralizer (U : Set G)) = 10) : numLeaves G = 4 := by
  classical
  set C := Subgroup.centralizer (U : Set G) with hC
  have hCG : 10 ∣ Nat.card G := h10 ▸ Subgroup.card_subgroup_dvd_card C
  have h2G : 2 ∣ Nat.card G := (by norm_num : (2 : ℕ) ∣ 10).trans hCG
  have h5G : 5 ∣ Nat.card G := (by norm_num : (5 : ℕ) ∣ 10).trans hCG
  have hset : {x : G | (x = 1 ∧ Nat.card G = 2) ∨
      (x ≠ 1 ∧ ∀ y : G, y ≠ 1 → ¬ Nat.Coprime (orderOf x) (orderOf y))} =
      Subtype.val '' {c : C | orderOf c = 10} := by
    ext x
    rw [Set.mem_ofPred_eq, leafChar Nat.prime_two (by norm_num) (by norm_num) h2G h5G x]
    constructor
    · rintro ⟨hx1, hx⟩
      have h2x := hx 2 Nat.prime_two h2G
      have h5x := hx 5 (by norm_num) h5G
      have hxC := converse_mem U hU h5 h10 x h5x
      refine ⟨⟨x, hxC⟩, ?_, rfl⟩
      have hd : orderOf (⟨x, hxC⟩ : C) ∣ 10 := h10 ▸ orderOf_dvd_natCard _
      rw [Set.mem_ofPred_eq, Subgroup.orderOf_mk] at *
      have h10x : 10 ∣ orderOf x :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2x h5x
      exact Nat.dvd_antisymm hd h10x
    · rintro ⟨c, hc, rfl⟩
      rw [Set.mem_ofPred_eq] at hc
      have hco : orderOf (c : G) = 10 := by rw [Subgroup.orderOf_coe]; exact hc
      refine ⟨fun h => by rw [h, orderOf_one] at hco; norm_num at hco, fun s hs hsG => ?_⟩
      rw [hco]
      rcases converse_primes U hU h5 h10 s hs hsG with rfl | rfl <;> norm_num
  -- `C` is cyclic of order 10
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := U) 5 (by rw [h5])
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 (by rw [h10]; norm_num)
  have hcomm : ∀ a b : U, a * b = b * a := by
    have hcyc : IsCyclic U := isCyclic_of_prime_card (p := 5) h5
    exact fun a b => (IsCyclic.commGroup.mul_comm a b)
  have huC : (u : G) ∈ C := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have := hcomm ⟨h, hh⟩ u
    exact congrArg Subtype.val this
  have htu : Commute t ⟨u, huC⟩ := by
    have := (Subgroup.mem_centralizer_iff.mp t.2) u u.2
    exact Subtype.ext this.symm
  have hord : orderOf (t * ⟨u, huC⟩) = 10 := by
    rw [htu.orderOf_mul_eq_mul_orderOf_of_coprime, ht, Subgroup.orderOf_mk,
      Subgroup.orderOf_coe, hu]
    rw [ht, Subgroup.orderOf_mk, Subgroup.orderOf_coe, hu]; norm_num
  have hcycC : IsCyclic C := isCyclic_of_orderOf_eq_card _ (hord.trans h10.symm)
  have := Fintype.ofFinite C
  have hcount := IsCyclic.card_orderOf_eq_totient (α := C) (d := 10)
    (by rw [← Nat.card_eq_fintype_card, h10])
  rw [numLeaves_eq, hset, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, hcount]
  decide

/-- Case split on the order of a finite group. -/
theorem card_cases :
    Nat.card G = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k) ∨
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ p ∣ Nat.card G ∧ r ∣ Nat.card G := by
  have hpos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  by_cases h1 : Nat.card G = 1
  · exact Or.inl h1
  right
  obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd h1
  by_cases hall : ∀ d : ℕ, d.Prime → d ∣ Nat.card G → d = p
  · exact Or.inl ⟨p, _, hp, Nat.eq_prime_pow_of_unique_prime_dvd hpos (fun {d} => hall d)⟩
  · push Not at hall
    obtain ⟨r, hr, hrG, hrp⟩ := hall
    exact Or.inr ⟨p, r, hp, hr, hrp.symm, hpG, hrG⟩

end OMA.P295162

open OMA.P295162 in
theorem OMA.solution : type_of% @OMA.S_mo_295162.main := by
  intro G _ _
  rcases card_cases (G := G) with h1 | ⟨p, k, hp, hk⟩ | ⟨p, r, hp, hr, hpr, hpG, hrG⟩
  · rw [leaves_card_one h1, h1]
    refine ⟨by simp, ⟨by simp, ?_⟩⟩
    rintro (h | ⟨U, -, hU, -⟩)
    · simp at h
    · have := Subgroup.card_subgroup_dvd_card U
      rw [hU, h1] at this
      norm_num at this
  · by_cases h2 : Nat.card G ≤ 2
    · have hc : Nat.card G = 1 ∨ Nat.card G = 2 := by
        have := (Nat.card_pos (α := G)); omega
      rcases hc with hc | hc
      · rw [leaves_card_one hc, hc]
        refine ⟨by simp, ⟨by simp, ?_⟩⟩
        rintro (h | ⟨U, -, hU, -⟩)
        · simp at h
        · have := Subgroup.card_subgroup_dvd_card U
          rw [hU, hc] at this
          norm_num at this
      · rw [leaves_card_two hc, hc]
        refine ⟨by simp, ⟨by simp, ?_⟩⟩
        rintro (h | ⟨U, -, hU, -⟩)
        · simp at h
        · have := Subgroup.card_subgroup_dvd_card U
          rw [hU, hc] at this
          norm_num at this
    · have h3 : 3 ≤ Nat.card G := by omega
      rw [leaves_pgroup hp hk h3]
      refine ⟨by omega, ⟨fun h => Or.inl (by omega), ?_⟩⟩
      rintro (h | ⟨U, hUn, hU, hC⟩)
      · omega
      · exact absurd hk (by
          intro hk'
          have hd := Subgroup.card_subgroup_dvd_card (Subgroup.centralizer (U : Set G))
          rw [hC, hk'] at hd
          have h2 : 2 ∣ p ^ k := (by norm_num : (2 : ℕ) ∣ 10).trans hd
          have h5 : 5 ∣ p ^ k := (by norm_num : (5 : ℕ) ∣ 10).trans hd
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
            (Nat.prime_two.dvd_of_dvd_pow h2)
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
            ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5)
          omega)
  · have he := leaves_even hp hr hpr hpG hrG
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [h] at he; exact absurd he (by decide)
    · exfalso
      rw [h] at hpG hrG
      have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hpG))
      have hr2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
        (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hrG))
      exact hpr (hp2.trans hr2.symm)
    · exact Or.inr (four_two_primes hp hr hpr hpG hrG h)
    · rcases h with h | ⟨U, hUn, hU, hC⟩
      · exfalso
        rw [h] at hpG hrG
        have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpG
        have hr5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hrG
        exact hpr (hp5.trans hr5.symm)
      · exact converse U hUn hU hC
