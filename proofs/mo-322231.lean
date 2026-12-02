import OMAStatements.S_mo_322231
import Mathlib

open OMA.S_mo_322231

private lemma finite_solutions (c : ℤ) (hc : 1 ≤ c) (n : ℕ) :
    {p : ℤ × ℤ | p.1 ^ 2 + c * p.2 ^ 2 = (n : ℤ)}.Finite := by
  let I := Set.Icc (-(n : ℤ)) (n : ℤ)
  refine ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _) : (I ×ˢ I).Finite).subset ?_
  rintro ⟨x, y⟩ h
  change x ^ 2 + c * y ^ 2 = (n : ℤ) at h
  have hy : y ^ 2 ≤ c * y ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hc (sq_nonneg y)
  change (-(n : ℤ) ≤ x ∧ x ≤ n) ∧ (-(n : ℤ) ≤ y ∧ y ≤ n)
  have hx' : x ^ 2 ≤ (n : ℤ) := by linarith [sq_nonneg y]
  have hy' : y ^ 2 ≤ (n : ℤ) := by linarith [sq_nonneg x]
  have bound (z : ℤ) (hz : z ^ 2 ≤ (n : ℤ)) : -(n : ℤ) ≤ z ∧ z ≤ n := by
    have hneg : -z ≤ z ^ 2 := by simpa using Int.le_self_sq (-z)
    exact ⟨neg_le.mp (hneg.trans hz), (Int.le_self_sq z).trans hz⟩
  exact ⟨bound x hx', bound y hy'⟩

private lemma square_mod_five (x : ℤ) :
    (x ^ 2 % 5 = 0 ∧ x % 5 = 0) ∨
    (x ^ 2 % 5 = 1 ∧ x % 5 ≠ 0) ∨ (x ^ 2 % 5 = 4 ∧ x % 5 ≠ 0) := by
  rw [pow_two, Int.mul_emod, ← pow_two]
  have h₀ := Int.emod_nonneg x (by decide : (5 : ℤ) ≠ 0)
  have h₅ := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 5)
  interval_cases h : x % 5 <;> norm_num [h]

private lemma weighted_mod_five {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ R25 n) :
    (n : ℤ) % 5 = p.1 ^ 2 % 5 := by
  change p.1 ^ 2 + 25 * p.2 ^ 2 = (n : ℤ) at hp
  have hmultiple : (25 * p.2 ^ 2 : ℤ) % 5 = 0 :=
    Int.dvd_iff_emod_eq_zero.mp ⟨5 * p.2 ^ 2, by ring⟩
  rw [← hp, Int.add_emod, hmultiple, add_zero, Int.emod_emod]

private lemma first_dvd_five {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ R25 n) (hn : 5 ∣ n) :
    (5 : ℤ) ∣ p.1 := by
  have hn' : (n : ℤ) % 5 = 0 := Int.dvd_iff_emod_eq_zero.mp (by exact_mod_cast hn)
  have h := weighted_mod_five hp
  rw [Int.dvd_iff_emod_eq_zero]
  have hs := square_mod_five p.1
  omega

private lemma one_coordinate_dvd_five {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ R2 n)
    (hn : n % 5 = 1 ∨ n % 5 = 4) :
    ((5 : ℤ) ∣ p.1 ∧ ¬ (5 : ℤ) ∣ p.2) ∨ ((5 : ℤ) ∣ p.2 ∧ ¬ (5 : ℤ) ∣ p.1) := by
  change p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) at hp
  have h : (n : ℤ) % 5 = (p.1 ^ 2 % 5 + p.2 ^ 2 % 5) % 5 := by
    rw [← hp, Int.add_emod]
  have hn' : (n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4 := by omega
  have hx := square_mod_five p.1
  have hy := square_mod_five p.2
  simp only [Int.dvd_iff_emod_eq_zero]
  omega

private def scaleSecond (p : ℤ × ℤ) : ℤ × ℤ := (p.1, 5 * p.2)

private lemma scaleSecond_injective : Function.Injective scaleSecond := by
  intro p q h
  apply Prod.ext
  · show (scaleSecond p).1 = (scaleSecond q).1
    exact congrArg Prod.fst h
  · have h' : (5 : ℤ) * p.2 = 5 * q.2 := congrArg Prod.snd h
    omega

private lemma mem_scaleSecond_image (n : ℕ) (p : ℤ × ℤ) :
    p ∈ scaleSecond '' R25 n ↔ p ∈ R2 n ∧ (5 : ℤ) ∣ p.2 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    change q.1 ^ 2 + 25 * q.2 ^ 2 = (n : ℤ) at hq
    refine ⟨?_, ⟨q.2, rfl⟩⟩
    change q.1 ^ 2 + (5 * q.2) ^ 2 = (n : ℤ)
    nlinarith only [hq]
  · rintro ⟨hp, y, hy⟩
    change p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) at hp
    refine ⟨(p.1, y), ?_, Prod.ext rfl hy.symm⟩
    change p.1 ^ 2 + 25 * y ^ 2 = (n : ℤ)
    rw [hy] at hp
    nlinarith only [hp]

private lemma mem_swap_image {s : Set (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ Prod.swap '' s ↔ p.swap ∈ s := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨p.swap, hp, Prod.swap_swap p⟩

private lemma double_count (n : ℕ) (hf : (R25 n).Finite)
    (hn : n % 5 = 1 ∨ n % 5 = 4) :
    2 * (R25 n).ncard = (R2 n).ncard := by
  let s := scaleSecond '' R25 n
  have hs : ∀ p : ℤ × ℤ, p ∈ s ↔ p ∈ R2 n ∧ (5 : ℤ) ∣ p.2 :=
    mem_scaleSecond_image n
  have hswap (p : ℤ × ℤ) : p.swap ∈ R2 n ↔ p ∈ R2 n := by
    change p.2 ^ 2 + p.1 ^ 2 = (n : ℤ) ↔ p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)
    rw [add_comm]
  have ht (p : ℤ × ℤ) : p ∈ Prod.swap '' s ↔ p ∈ R2 n ∧ (5 : ℤ) ∣ p.1 := by
    rw [mem_swap_image, hs, hswap]
    rfl
  -- In these residue classes, swapping the coordinates exchanges the two disjoint parts.
  have hdis : Disjoint s (Prod.swap '' s) := by
    refine Set.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨hp, hy⟩ := (hs p).mp hp
    have hx := ((ht p).mp hq).2
    rcases one_coordinate_dvd_five hp hn with h | h
    · exact h.2 hy
    · exact h.2 hx
  have hunion : s ∪ (Prod.swap '' s) = R2 n := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact ((hs p).mp hp).1
      · exact ((ht p).mp hp).1
    · intro hp
      rcases one_coordinate_dvd_five hp hn with h | h
      · exact Or.inr ((ht p).mpr ⟨hp, h.1⟩)
      · exact Or.inl ((hs p).mpr ⟨hp, h.1⟩)
  have hfin : s.Finite := hf.image scaleSecond
  rw [← hunion, Set.ncard_union_eq hdis hfin (hfin.image Prod.swap),
    Set.ncard_image_of_injective s Prod.swap_injective,
    show s.ncard = (R25 n).ncard from Set.ncard_image_of_injective _ scaleSecond_injective,
    two_mul]

private def scaleFirst (p : ℤ × ℤ) : ℤ × ℤ := (5 * p.1, p.2)

private lemma scaleFirst_injective : Function.Injective scaleFirst := by
  intro p q h
  apply Prod.ext
  · have h' : (5 : ℤ) * p.1 = 5 * q.1 := congrArg Prod.fst h
    omega
  · show (scaleFirst p).2 = (scaleFirst q).2
    exact congrArg Prod.snd h

private lemma scaleFirst_image (m : ℕ) : scaleFirst '' R2 m = R25 (25 * m) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change q.1 ^ 2 + q.2 ^ 2 = (m : ℤ) at hq
    change (5 * q.1) ^ 2 + 25 * q.2 ^ 2 = ((25 * m : ℕ) : ℤ)
    push_cast
    nlinarith only [hq]
  · intro hp
    obtain ⟨x, hx⟩ := first_dvd_five hp (dvd_mul_of_dvd_left (by decide : 5 ∣ (25 : ℕ)) m)
    change p.1 ^ 2 + 25 * p.2 ^ 2 = ((25 * m : ℕ) : ℤ) at hp
    refine ⟨(x, p.2), ?_, Prod.ext hx.symm rfl⟩
    change x ^ 2 + p.2 ^ 2 = (m : ℤ)
    rw [hx] at hp
    push_cast at hp
    nlinarith only [hp]

theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  have h25 : (R25 n).Finite := finite_solutions 25 (by decide) n
  have h2 : (R2 n).Finite := by
    simpa only [R2, one_mul] using finite_solutions 1 le_rfl n
  refine ⟨h25, h2, double_count n h25, ?_, ?_, ?_⟩
  · intro hn
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    have h := weighted_mod_five hp
    have hn' : (n : ℤ) % 5 = 2 ∨ (n : ℤ) % 5 = 3 := by omega
    have hs := square_mod_five p.1
    omega
  · intro hn hnot
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => hnot ?_
    obtain ⟨x, hx⟩ := first_dvd_five hp hn
    change p.1 ^ 2 + 25 * p.2 ^ 2 = (n : ℤ) at hp
    have hd : (25 : ℤ) ∣ (n : ℤ) := by
      refine ⟨x ^ 2 + p.2 ^ 2, ?_⟩
      rw [hx] at hp
      nlinarith only [hp]
    exact_mod_cast hd
  · rintro ⟨m, rfl⟩
    rw [← scaleFirst_image, Set.ncard_image_of_injective _ scaleFirst_injective]
    simp
