import OMAStatements.S_mo_176798

namespace OMA.Negabinary

private def digits {R : Type*} [Ring R] (x : R) (s : Finset ℕ) : R :=
  ∑ i ∈ s, x ^ i

private def shift (s : Finset ℕ) : Finset ℕ :=
  s.map ⟨Nat.succ, Nat.succ_injective⟩

private def tail (s : Finset ℕ) : Finset ℕ :=
  (s.erase 0).image Nat.pred

private theorem shift_tail (s : Finset ℕ) : shift (tail s) = s.erase 0 := by
  ext i
  simp only [shift, tail, Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩
    rwa [Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1)]
  · intro hi
    exact ⟨i.pred, ⟨i, hi, rfl⟩,
      Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1)⟩

private theorem zero_not_mem_shift (s : Finset ℕ) : 0 ∉ shift s := by
  simp [shift, Finset.mem_map]

private theorem digits_shift (s : Finset ℕ) :
    digits (-2 : ℤ) (shift s) = digits (-2 : ℤ) s * (-2) := by
  simp only [digits, shift, Finset.sum_map, Function.Embedding.coeFn_mk,
    pow_succ, Finset.sum_mul]

private theorem digits_insert_shift (s : Finset ℕ) :
    digits (-2 : ℤ) (insert 0 (shift s)) = 1 + digits (-2 : ℤ) s * (-2) := by
  rw [digits, Finset.sum_insert (zero_not_mem_shift s), pow_zero]
  congr 1
  exact digits_shift s

private theorem digits_tail (s : Finset ℕ) :
    digits (-2 : ℤ) s = (if 0 ∈ s then 1 else 0) + digits (-2 : ℤ) (tail s) * (-2) := by
  by_cases h : 0 ∈ s
  · rw [if_pos h, ← digits_insert_shift, shift_tail, Finset.insert_erase h]
  · rw [if_neg h, zero_add, ← digits_shift, shift_tail, Finset.erase_eq_of_notMem h]

private theorem digits_injective_bound (n : ℕ) (s t : Finset ℕ)
    (hs : ∀ i ∈ s, i < n) (ht : ∀ i ∈ t, i < n)
    (h : digits (-2 : ℤ) s = digits (-2 : ℤ) t) : s = t := by
  induction n generalizing s t with
  | zero =>
    ext i
    exact iff_of_false (fun hi => Nat.not_lt_zero _ (hs i hi))
      (fun hi => Nat.not_lt_zero _ (ht i hi))
  | succ n ih =>
    have bound (u : Finset ℕ) (hu : ∀ i ∈ u, i < n + 1) :
        ∀ i ∈ tail u, i < n := by
      intro i hi
      have hm : i.succ ∈ shift (tail u) := Finset.mem_map.mpr ⟨i, hi, rfl⟩
      rw [shift_tail] at hm
      exact Nat.lt_of_succ_lt_succ (hu _ (Finset.mem_erase.mp hm).2)
    rw [digits_tail s, digits_tail t] at h
    have both : (0 ∈ s) = (0 ∈ t) := by
      by_cases h₁ : 0 ∈ s <;> by_cases h₂ : 0 ∈ t <;> simp [h₁, h₂] at h ⊢ <;> omega
    simp only [both] at h
    have he : tail s = tail t := ih _ _ (bound s hs) (bound t ht) (by omega)
    have herase : s.erase 0 = t.erase 0 := by rw [← shift_tail, ← shift_tail, he]
    by_cases h₁ : 0 ∈ s
    · have h₂ : 0 ∈ t := both ▸ h₁
      rw [← Finset.insert_erase h₁, ← Finset.insert_erase h₂, herase]
    · have h₂ : 0 ∉ t := fun ht₀ => h₁ (both.symm ▸ ht₀)
      rwa [Finset.erase_eq_of_notMem h₁, Finset.erase_eq_of_notMem h₂] at herase

private theorem digits_injective : Function.Injective (digits (-2 : ℤ)) := by
  intro s t h
  refine digits_injective_bound ((s ∪ t).sup id + 1) s t ?_ ?_ h
  · intro i hi
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left t hi))
  · intro i hi
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right s hi))

private theorem digits_surjective : Function.Surjective (digits (-2 : ℤ)) := by
  intro z
  generalize hn : z.natAbs = n
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases h₀ : z = 0
    · subst z
      exact ⟨∅, by simp [digits]⟩
    by_cases h₁ : z = -1
    · subst z
      exact ⟨{0, 1}, by norm_num [digits]⟩
    let q := -(z / 2)
    have hq : q.natAbs < n := by
      rw [← hn]
      have h := Int.emod_add_mul_ediv z 2
      have hpos := Int.emod_nonneg z (by decide : (2 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 2)
      have hsmall : |q| < |z| := by
        dsimp [q]
        rw [abs_neg]
        rw [abs_lt]
        constructor <;> by_cases hz : 0 ≤ z <;>
          first | rw [abs_of_nonneg hz] | rw [abs_of_nonpos (le_of_not_ge hz)]
        all_goals omega
      simp only [Int.abs_eq_natAbs] at hsmall
      exact_mod_cast hsmall
    obtain ⟨s, hs⟩ := ih q.natAbs hq q rfl
    by_cases hm : z % 2 = 0
    · refine ⟨shift s, ?_⟩
      rw [digits_shift, hs]
      dsimp [q]
      omega
    · refine ⟨insert 0 (shift s), ?_⟩
      rw [digits_insert_shift, hs]
      dsimp [q]
      omega

private theorem power_mul_sub {R : Type*} [Ring R] (x : R)
    (h : x * (x - 1) = (-2 : R) * (x - 1)) (n : ℕ) :
    x ^ n * (x - 1) = (((-2 : ℤ) ^ n : ℤ) : R) * (x - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h]
    have hc : (-2 : R) * (x - 1) = (x - 1) * (-2) := by
      simpa using (Int.cast_commute (-2) (x - 1)).eq
    rw [hc, ← mul_assoc, ih, mul_assoc, ← hc, ← mul_assoc, pow_succ, Int.cast_mul]
    norm_num

private theorem power_affine {R : Type*} [Ring R] (x : R)
    (h : x * (x - 1) = (-2 : R) * (x - 1)) (n : ℕ) :
    ∃ a : ℤ, x ^ n = 1 + (a : R) * (x - 1) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨1 + a * (-2), ?_⟩
    rw [pow_succ', ha, mul_add, mul_one, Int.cast_add, Int.cast_mul, Int.cast_one]
    rw [← mul_assoc, show x * (a : R) = (a : R) * x from (Int.cast_commute a x).symm.eq,
      mul_assoc, h]
    push_cast
    noncomm_ring

private theorem cast_mul_sub_ne_zero {R : Type*} [Ring R] (x : R)
    (hx : Function.Injective (digits x))
    (h : x * (x - 1) = (-2 : R) * (x - 1))
    (d : ℤ) (hd : (d : R) * (x - 1) = 0) : d = 0 := by
  by_contra hn
  choose a ha using power_affine x h
  let f (n : ℕ) : Fin d.natAbs :=
    ⟨(a n % d).toNat, by
      have hh := Int.emod_lt_abs (a n) hn
      rw [Int.abs_eq_natAbs] at hh
      omega⟩
  have hremainder (n : ℕ) : x ^ n = 1 + ((a n % d : ℤ) : R) * (x - 1) := by
    rw [ha n]
    conv_lhs => rw [← Int.emod_add_mul_ediv (a n) d]
    rw [Int.cast_add, add_mul, Int.cast_mul,
      show (d : R) * ((a n / d : ℤ) : R) = ((a n / d : ℤ) : R) * (d : R) from
        (Int.cast_commute d _).eq, mul_assoc, hd, mul_zero, add_zero]
  apply not_injective_infinite_finite f
  intro m n hmn
  have hv := congrArg Fin.val hmn
  change (a m % d).toNat = (a n % d).toNat at hv
  have hr : a m % d = a n % d := by
    have hm := Int.emod_nonneg (a m) hn
    have hn' := Int.emod_nonneg (a n) hn
    omega
  have hp : x ^ m = x ^ n := by rw [hremainder m, hremainder n, hr]
  have hs : ({m} : Finset ℕ) = {n} := hx (by simpa [digits] using hp)
  simpa using hs

private theorem digits_mul_sub {R : Type*} [Ring R] (x : R)
    (h : x * (x - 1) = (-2 : R) * (x - 1)) (s : Finset ℕ) :
    digits x s * (x - 1) = Int.cast (digits (-2 : ℤ) s) * (x - 1) := by
  simp only [digits, Int.cast_sum, Finset.sum_mul, power_mul_sub x h]

private theorem unique_generator {R : Type*} [Ring R] (x : R)
    (hx : OMA.S_mo_176798.IsSGenerator x) (h : 1 + 1 = x + x ^ 2) :
    ∃ e : ℤ ≃+* R, e (-2) = x := by
  change Function.Bijective (digits x) at hx
  have hm : x * (x - 1) = (-2 : R) * (x - 1) := calc
    x * (x - 1) = x ^ 2 - x := by noncomm_ring
    _ = (x + x ^ 2) - x - x := by abel
    _ = (-2 : R) * (x - 1) := by
      rw [← h, show (2 : R) = 1 + 1 by norm_num]
      noncomm_ring
  have hi : Function.Injective (fun d : ℤ => (d : R) * (x - 1)) := by
    intro a b hab
    change (a : R) * (x - 1) = (b : R) * (x - 1) at hab
    have hz : ((a - b : ℤ) : R) * (x - 1) = 0 := by
      rw [Int.cast_sub, sub_mul, hab, sub_self]
    exact sub_eq_zero.mp (cast_mul_sub_ne_zero x hx.1 hm _ hz)
  obtain ⟨s, hs⟩ := hx.2 (-2 : R)
  have he : digits (-2 : ℤ) s = -2 := by
    apply hi
    change Int.cast (digits (-2 : ℤ) s) * (x - 1) = ((-2 : ℤ) : R) * (x - 1)
    rw [← digits_mul_sub x hm, hs]
    norm_num
  have hs' : s = {1} := digits_injective (by simpa [digits] using he)
  have hx' : (-2 : R) = x := by simpa [hs', digits] using hs.symm
  have hcast : Function.Bijective (Int.castRingHom R) := by
    constructor
    · intro a b hab
      exact hi (congrArg (fun r : R => r * (x - 1)) hab)
    · intro y
      obtain ⟨t, rfl⟩ := hx.2 y
      refine ⟨digits (-2 : ℤ) t, ?_⟩
      change Int.cast (digits (-2 : ℤ) t) = digits x t
      simp only [digits, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, hx']
  exact ⟨RingEquiv.ofBijective (Int.castRingHom R) hcast, by change ((-2 : ℤ) : R) = x; simpa using hx'⟩

end OMA.Negabinary

open OMA.Negabinary in
theorem OMA.solution : type_of% @OMA.S_mo_176798.main := by
  refine ⟨⟨digits_injective, digits_surjective⟩, by norm_num, ?_⟩
  intro R inst x hx h
  exact unique_generator x hx h
