import OMAStatements.S_mo_184712
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Proof that the normal equations for the displayed subset-regression design have
the explicit solution `candidate S`, and that the reduced denominator bit-length
of the averaged coordinate grows superpolynomially.
-/

namespace OMA.S_mo_184712_Proof

open OMA.S_mo_184712

section Part1

lemma rhs_eq_one {m : ℕ} (i : Fin m) : rhs i = 1 := by
  unfold rhs
  rw [Fintype.sum_option]
  simp [design, response]

lemma diagEntry_sq_sum (n : ℕ) :
    diagEntry n false * diagEntry n false + diagEntry n true * diagEntry n true =
      1 / (2 : ℚ) ^ n := by
  unfold diagEntry
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn : n = 2 * (n / 2) := by omega
    have hdiv : (n + 1) / 2 = n / 2 := by omega
    simp [h, hdiv]
    conv_rhs => rw [hn, pow_mul']
    ring
  · have hn : n = 2 * (n / 2) + 1 := by omega
    have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
    rw [hdiv]
    simp only [h, ↓reduceIte, or_true]
    conv_rhs => rw [hn, pow_succ, pow_mul']
    ring

lemma gram_eq {m : ℕ} (i j : Fin m) :
    gram i j = 1 + if i = j then 1 / (2 : ℚ) ^ i.val else 0 := by
  unfold gram
  rw [Fintype.sum_option]
  simp only [design, one_mul]
  rw [Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Fintype.sum_bool]
    have hsum : (∑ p : Fin m, ((if p = i then diagEntry i.val true else 0) *
          (if p = i then diagEntry i.val true else 0) +
        (if p = i then diagEntry i.val false else 0) *
          (if p = i then diagEntry i.val false else 0))) =
        diagEntry i.val false * diagEntry i.val false +
          diagEntry i.val true * diagEntry i.val true := by
      rw [Finset.sum_add_distrib]
      have s1 : (∑ p : Fin m, (if p = i then diagEntry i.val true else 0) *
          (if p = i then diagEntry i.val true else 0)) =
          diagEntry i.val true * diagEntry i.val true := by
        have h : (fun p : Fin m => (if p = i then diagEntry i.val true else 0) *
            (if p = i then diagEntry i.val true else 0)) =
            (fun p : Fin m => if p = i then diagEntry i.val true * diagEntry i.val true else 0) := by
          ext p; split_ifs <;> simp
        rw [h, Finset.sum_ite_eq']
        simp
      have s2 : (∑ p : Fin m, (if p = i then diagEntry i.val false else 0) *
          (if p = i then diagEntry i.val false else 0)) =
          diagEntry i.val false * diagEntry i.val false := by
        have h : (fun p : Fin m => (if p = i then diagEntry i.val false else 0) *
            (if p = i then diagEntry i.val false else 0)) =
            (fun p : Fin m => if p = i then diagEntry i.val false * diagEntry i.val false else 0) := by
          ext p; split_ifs <;> simp
        rw [h, Finset.sum_ite_eq']
        simp
      rw [s1, s2, add_comm]
    rw [hsum, diagEntry_sq_sum]
  · simp only [hij, ↓reduceIte, add_zero]
    trans (1 : ℚ) + 0
    · congr 1
      apply Finset.sum_eq_zero
      intro p _
      apply Finset.sum_eq_zero
      intro k _
      split_ifs with h1 h2
      · exact False.elim (hij (h1.symm.trans h2))
      · simp
      · simp
      · simp
    · ring

lemma one_add_mass_pos {m : ℕ} (S : Finset (Fin m)) : (0 : ℚ) < 1 + mass S := by
  have hm : 0 ≤ mass S := Finset.sum_nonneg (fun j _ => by positivity)
  linarith

lemma sum_gram_mul {m : ℕ} (S : Finset (Fin m)) (b : Fin m → ℚ) {i : Fin m} (hi : i ∈ S) :
    ∑ j ∈ S, gram i j * b j = (∑ j ∈ S, b j) + (1 / (2 : ℚ) ^ i.val) * b i := by
  have h : ∀ j ∈ S, gram i j * b j = b j + if j = i then (1 / (2 : ℚ) ^ i.val) * b j else 0 := by
    intro j _
    rw [gram_eq i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, add_zero, one_mul]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [hi]

lemma part1 :
    ∀ (m : ℕ) (S : Finset (Fin m)) (b : Fin m → ℚ), NormalEq S b ↔ b = candidate S := by
  intro m S b
  constructor
  · rintro ⟨hzero, heq⟩
    let T : ℚ := ∑ j ∈ S, b j
    have hb : ∀ i ∈ S, b i = (2 : ℚ) ^ i.val * (1 - T) := by
      intro i hi
      have h1 := heq i hi
      rw [sum_gram_mul S b hi, rhs_eq_one] at h1
      have hpow : (2 : ℚ) ^ i.val ≠ 0 := by positivity
      have h2 : (1 / (2 : ℚ) ^ i.val) * b i = 1 - T := by linarith
      calc b i = (2 : ℚ) ^ i.val * ((1 / (2 : ℚ) ^ i.val) * b i) := by
            field_simp [hpow]
        _ = (2 : ℚ) ^ i.val * (1 - T) := by rw [h2]
    have hT : T = mass S * (1 - T) := by
      calc T = ∑ i ∈ S, b i := rfl
        _ = ∑ i ∈ S, (2 : ℚ) ^ i.val * (1 - T) := Finset.sum_congr rfl hb
        _ = (∑ i ∈ S, (2 : ℚ) ^ i.val) * (1 - T) := (Finset.sum_mul S _ _).symm
        _ = mass S * (1 - T) := rfl
    have h1T : 1 - T = 1 / (1 + mass S) := by
      have hpos := (one_add_mass_pos S).ne'
      have hmul : (1 - T) * (1 + mass S) = 1 := by linarith
      field_simp [hpos]
      linarith
    funext i
    by_cases hi : i ∈ S
    · rw [hb i hi, h1T, candidate, if_pos hi]
      ring
    · rw [hzero i hi, candidate, if_neg hi]
  · rintro rfl
    refine ⟨fun i hi => by simp [candidate, hi], fun i hi => ?_⟩
    rw [sum_gram_mul S _ hi, rhs_eq_one]
    have hsum : ∑ j ∈ S, candidate S j = mass S / (1 + mass S) := by
      have h1 : ∀ j ∈ S, candidate S j = (2 : ℚ) ^ j.val / (1 + mass S) :=
        fun j hj => if_pos hj
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
      rfl
    rw [hsum, candidate, if_pos hi]
    have hpos : (1 + mass S) ≠ 0 := (one_add_mass_pos S).ne'
    have hpow : (2 : ℚ) ^ i.val ≠ 0 := by positivity
    field_simp [hpos, hpow]
    ring

end Part1

section BinaryEncoding

def massNat {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ j ∈ S, 2 ^ j.val

lemma mass_eq_cast {n : ℕ} (S : Finset (Fin n)) : mass S = (massNat S : ℚ) := by
  simp [mass, massNat]

lemma massNat_lt_two_pow : ∀ {n : ℕ} (S : Finset (Fin n)), massNat S < 2 ^ n
  | 0, S => by
    have h : S = ∅ := Subsingleton.elim S ∅
    subst h
    simp [massNat]
  | n + 1, S => by
    unfold massNat
    have hle : ∑ j ∈ S, 2 ^ j.val ≤ ∑ j : Fin (n + 1), 2 ^ j.val :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hfull : ∑ j : Fin (n + 1), 2 ^ j.val = 2 ^ (n + 1) - 1 := by
      clear hle S
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        rw [pow_succ]
        omega
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    omega

lemma massNat_succ_split {n : ℕ} (S : Finset (Fin (n + 1))) :
    massNat S =
      (if Fin.last n ∈ S then 2 ^ n else 0) +
        massNat (Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S)) := by
  unfold massNat
  have h1 : ∑ j ∈ S, 2 ^ j.val = ∑ j : Fin (n + 1), if j ∈ S then 2 ^ j.val else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc]
  have h2 : ∑ i : Fin n, (if i.castSucc ∈ S then 2 ^ i.val else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S), 2 ^ i.val := by
    rw [← Finset.sum_filter]
  rw [h2, add_comm]

lemma massNat_injective : ∀ {n : ℕ}, Function.Injective (@massNat n)
  | 0, _, _, _ => Subsingleton.elim _ _
  | n + 1, S₁, S₂, h => by
    have hs1 := massNat_succ_split S₁
    have hs2 := massNat_succ_split S₂
    set T₁ := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S₁)
    set T₂ := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S₂)
    change massNat S₁ = (if Fin.last n ∈ S₁ then 2 ^ n else 0) + massNat T₁ at hs1
    change massNat S₂ = (if Fin.last n ∈ S₂ then 2 ^ n else 0) + massNat T₂ at hs2
    have ht1 := massNat_lt_two_pow T₁
    have ht2 := massNat_lt_two_pow T₂
    have hlast : Fin.last n ∈ S₁ ↔ Fin.last n ∈ S₂ := by
      by_cases h1 : Fin.last n ∈ S₁ <;> by_cases h2 : Fin.last n ∈ S₂ <;>
        simp only [h1, h2, ↓reduceIte, zero_add] at hs1 hs2 <;> simp [h1, h2] <;> omega
    have hTeq : massNat T₁ = massNat T₂ := by
      by_cases h1 : Fin.last n ∈ S₁
      · have h2 := hlast.mp h1
        simp [h1, h2] at hs1 hs2
        omega
      · have h2 : Fin.last n ∉ S₂ := fun hc => h1 (hlast.mpr hc)
        simp [h1, h2] at hs1 hs2
        omega
    have hT : T₁ = T₂ := massNat_injective hTeq
    ext x
    refine Fin.lastCases ?_ ?_ x
    · exact hlast
    · intro i
      have hi := Finset.ext_iff.mp hT i
      simpa [T₁, T₂] using hi

lemma massNat_map_castSucc {n : ℕ} (T : Finset (Fin n)) :
    massNat (T.map Fin.castSuccEmb) = massNat T := by
  simp [massNat, Finset.sum_map]

lemma exists_subset_massNat :
    ∀ {n x : ℕ}, x < 2 ^ n → ∃ T : Finset (Fin n), massNat T = x
  | 0, x, hx => by
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    exact ⟨∅, rfl⟩
  | n + 1, x, hx => by
    by_cases hlt : x < 2 ^ n
    · obtain ⟨T, hT⟩ := exists_subset_massNat hlt
      exact ⟨T.map Fin.castSuccEmb, by rw [massNat_map_castSucc, hT]⟩
    · have hge : 2 ^ n ≤ x := Nat.le_of_not_lt hlt
      have hx' : x - 2 ^ n < 2 ^ n := by
        rw [pow_succ] at hx
        omega
      obtain ⟨T, hT⟩ := exists_subset_massNat hx'
      refine ⟨insert (Fin.last n) (T.map Fin.castSuccEmb), ?_⟩
      have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
        intro i _ hi
        exact Fin.castSucc_ne_last i hi
      unfold massNat
      rw [Finset.sum_insert hnot]
      simp only [Fin.val_last]
      change 2 ^ n + massNat (T.map Fin.castSuccEmb) = x
      rw [massNat_map_castSucc, hT]
      omega

lemma exists_subset_prime {m p : ℕ} (hp1 : 2 ^ m < p) (hp2 : p ≤ 2 ^ (m + 1)) :
    ∃ S : Finset (Fin (m + 1)), Fin.last m ∈ S ∧ 1 + massNat S = p := by
  have hx : p - 1 - 2 ^ m < 2 ^ m := by
    rw [pow_succ] at hp2
    omega
  obtain ⟨T, hT⟩ := exists_subset_massNat hx
  refine ⟨insert (Fin.last m) (T.map Fin.castSuccEmb), Finset.mem_insert_self _ _, ?_⟩
  have hnot : Fin.last m ∉ T.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
    intro i _ hi
    exact Fin.castSucc_ne_last i hi
  have hmass : massNat (insert (Fin.last m) (T.map Fin.castSuccEmb)) = 2 ^ m + massNat T := by
    unfold massNat
    rw [Finset.sum_insert hnot]
    simp only [Fin.val_last]
    change 2 ^ m + massNat (T.map Fin.castSuccEmb) = 2 ^ m + massNat T
    rw [massNat_map_castSucc]
  rw [hmass, hT]
  omega

lemma prime_dvd_den_of_subset {m k p : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m + 1)
    (hp : Nat.Prime p) (hp1 : 2 ^ m < p) (_hp2 : p ≤ 2 ^ (m + 1))
    (S₀ : Finset (Fin (m + 1))) (hS₀_mem : S₀ ∈ allOfSize (m + 1) k)
    (hS₀_last : Fin.last m ∈ S₀) (hS₀_eq : 1 + massNat S₀ = p) :
    p ∣ (coordinateAverage k (Fin.last m)).den := by
  let q := coordinateAverage k (Fin.last m)
  let B := (allOfSize (m + 1) k).card
  have hB_pos : 0 < B := by
    dsimp only [B, allOfSize]
    rw [Finset.card_powersetCard, Finset.card_fin]
    exact Nat.choose_pos hkm
  let Rest := (allOfSize (m + 1) k).erase S₀
  let D : ℕ := ∏ S ∈ Rest, (1 + massNat S)
  have hD_pos : 0 < D := Finset.prod_pos (fun S _ => by positivity)
  have hp_ndvd_D : ¬ p ∣ D := by
    intro hdvd
    rw [hp.prime.dvd_finsetProd_iff] at hdvd
    obtain ⟨S, hS_mem, hS_dvd⟩ := hdvd
    have hne : S ≠ S₀ := Finset.ne_of_mem_erase hS_mem
    by_cases hlast : Fin.last m ∈ S
    · have hmass_ne : massNat S ≠ massNat S₀ := fun h => hne (massNat_injective h)
      have hne_p : 1 + massNat S ≠ p := by omega
      have hlt : 1 + massNat S ≤ 2 ^ (m + 1) := by have := massNat_lt_two_pow S; omega
      have h2p : 2 ^ (m + 1) < 2 * p := by rw [pow_succ]; omega
      obtain ⟨c, hc⟩ := hS_dvd
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with rfl | hcpos
        · simp at hc
        · exact hcpos
      have hc2 : c < 2 := by
        by_contra hge
        have hge2 : 2 ≤ c := Nat.le_of_not_lt hge
        have : 2 * p ≤ p * c := by nlinarith
        omega
      have hc_eq : c = 1 := by omega
      rw [hc_eq, mul_one] at hc
      exact hne_p hc
    · have hS_sub : massNat S < 2 ^ m := by
        have hs := massNat_succ_split S
        simp only [hlast, ↓reduceIte, zero_add] at hs
        rw [hs]
        exact massNat_lt_two_pow _
      have hle : p ≤ 1 + massNat S := Nat.le_of_dvd (by positivity) hS_dvd
      omega
  let r : ℕ := ∑ S ∈ Rest, if Fin.last m ∈ S then 2 ^ m * (D / (1 + massNat S)) else 0
  have hRest_sum : (D : ℚ) * (∑ S ∈ Rest, candidate S (Fin.last m)) = (r : ℚ) := by
    rw [Finset.mul_sum]
    push_cast [r]
    apply Finset.sum_congr rfl
    intro S hS
    unfold candidate
    by_cases hlast : Fin.last m ∈ S
    · simp only [hlast, ↓reduceIte, Fin.val_last, mass_eq_cast]
      have hdvd : (1 + massNat S) ∣ D := Finset.dvd_prod_of_mem _ hS
      have hpos_S : ((1 + massNat S : ℕ) : ℚ) ≠ 0 := by positivity
      have hdiv : (D : ℚ) / (1 + (massNat S : ℚ)) = ((D / (1 + massNat S) : ℕ) : ℚ) := by
        rw [Nat.cast_div hdvd hpos_S]
        push_cast
        rfl
      rw [mul_div_assoc', mul_comm (D : ℚ), ← mul_div_assoc', hdiv]
    · simp [hlast]
  have hsum_split : ∑ S ∈ allOfSize (m + 1) k, candidate S (Fin.last m) =
      (2 : ℚ) ^ m / (p : ℚ) + (r : ℚ) / (D : ℚ) := by
    rw [← Finset.add_sum_erase _ _ hS₀_mem]
    have hS₀_val : candidate S₀ (Fin.last m) = (2 : ℚ) ^ m / (p : ℚ) := by
      unfold candidate
      rw [if_pos hS₀_last, Fin.val_last, mass_eq_cast, ← hS₀_eq]
      push_cast
      rfl
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hrest : ∑ S ∈ Rest, candidate S (Fin.last m) = (r : ℚ) / (D : ℚ) := by
      rw [← hRest_sum, mul_div_cancel_left₀ _ hD_ne]
    rw [hS₀_val, hrest]
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = ((2 : ℚ) ^ m / (p : ℚ) + (r : ℚ) / (D : ℚ)) / (B : ℚ) := by
    rw [Rat.num_div_den]
    change coordinateAverage k (Fin.last m) = _
    unfold coordinateAverage
    rw [hsum_split]
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hB_ne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcross_q : (q.num : ℚ) * (B : ℚ) * (p : ℚ) * (D : ℚ) =
      (2 : ℚ) ^ m * (q.den : ℚ) * (D : ℚ) + (r : ℚ) * (q.den : ℚ) * (p : ℚ) := by
    field_simp [hp_ne, hD_ne, hB_ne, hqden_ne] at hq_eq
    linarith
  have hcross_z : q.num * (B : ℤ) * (p : ℤ) * (D : ℤ) =
      (2 : ℤ) ^ m * (q.den : ℤ) * (D : ℤ) + (r : ℤ) * (q.den : ℤ) * (p : ℤ) := by
    exact_mod_cast hcross_q
  have hp_dvd_z : (p : ℤ) ∣ ((2 ^ m * q.den * D : ℕ) : ℤ) := by
    refine ⟨q.num * B * D - r * q.den, ?_⟩
    push_cast
    linarith
  have hp_dvd_nat : p ∣ 2 ^ m * q.den * D := Int.natCast_dvd_natCast.mp hp_dvd_z
  have hp_ndvd_pow : ¬ p ∣ 2 ^ m := by
    intro hd
    have hp2' := hp.dvd_of_dvd_pow hd
    have hle := Nat.le_of_dvd (by norm_num) hp2'
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  rcases hp.dvd_mul.mp hp_dvd_nat with hp_dvd_left | hp_dvd_D
  · rcases hp.dvd_mul.mp hp_dvd_left with hp_dvd_pow | hp_dvd_den
    · exact False.elim (hp_ndvd_pow hp_dvd_pow)
    · exact hp_dvd_den
  · exact False.elim (hp_ndvd_D hp_dvd_D)

end BinaryEncoding

section Part2

lemma theta_sub_eq_sum_primes {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
    Nat.floor_natCast, Nat.floor_natCast]
  have hunion : Finset.Icc 0 b = Finset.Icc 0 a ∪ Finset.Ioc a b := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 0 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
    omega
  rw [hunion, Finset.filter_union, Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  ring

lemma theta_telescope {a M : ℕ} (haM : a ≤ M) :
    ∑ j ∈ Finset.Icc a M,
      (Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ j : ℕ) : ℝ)) =
      Chebyshev.theta ((2 ^ (M + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ a : ℕ) : ℝ) := by
  induction M, haM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

lemma exists_mem_ge_of_le_sum {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (c : ℝ) (hsum : (s.card : ℝ) * c ≤ ∑ x ∈ s, f x) :
    ∃ x ∈ s, c ≤ f x := by
  by_contra h
  push Not at h
  have hlt : ∑ x ∈ s, f x < ∑ _x ∈ s, c := Finset.sum_lt_sum_of_nonempty hs h
  simp only [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

lemma exists_large_t (C d N₀ : ℕ) :
    ∃ t : ℕ, N₀ ≤ 2 * t ∧
      ((2 * t + 1) ^ 2 * (C * (2 * t + 2) ^ d + 1) : ℝ) * Real.log 2 ≤
        Chebyshev.theta ((2 ^ (2 * t + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ N₀ : ℕ) : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Filter.Tendsto (fun t : ℕ => ((2 * (t : ℝ) + 2) / (4 : ℝ) ^ t))
      Filter.atTop (nhds 0) := by
    have ha := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4)
    have hb := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 4)
    have hc : Filter.Tendsto (fun t : ℕ => 2 * ((t : ℝ) ^ 1 / (4 : ℝ) ^ t) +
        2 * ((t : ℝ) ^ 0 / (4 : ℝ) ^ t)) Filter.atTop (nhds (2 * 0 + 2 * 0)) :=
      (ha.const_mul 2).add (hb.const_mul 2)
    rw [mul_zero, add_zero] at hc
    refine hc.congr' (Filter.Eventually.of_forall fun t => ?_)
    simp only [pow_one, pow_zero]
    ring
  have h2 : Filter.Tendsto (fun t : ℕ => 4 * (2 * (t : ℝ) + 1) * (2 : ℝ) ^ t / (4 : ℝ) ^ t)
      Filter.atTop (nhds 0) := by
    have ha := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have hb := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
    have hc : Filter.Tendsto (fun t : ℕ => 8 * ((t : ℝ) ^ 1 / (2 : ℝ) ^ t) +
        4 * ((t : ℝ) ^ 0 / (2 : ℝ) ^ t)) Filter.atTop (nhds (8 * 0 + 4 * 0)) :=
      (ha.const_mul 8).add (hb.const_mul 4)
    simp only [mul_zero, add_zero] at hc
    refine hc.congr' (Filter.Eventually.of_forall fun t => ?_)
    have h4 : (4 : ℝ) ^ t = (2 : ℝ) ^ t * (2 : ℝ) ^ t := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    have h2pos : (2 : ℝ) ^ t ≠ 0 := by positivity
    dsimp only
    rw [h4]
    field_simp [h2pos]
    ring
  have h3 : Filter.Tendsto (fun t : ℕ => (2 * (2 : ℝ) ^ N₀) / (4 : ℝ) ^ t)
      Filter.atTop (nhds 0) := by
    have hb := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 4)
    have hc := hb.const_mul (2 * (2 : ℝ) ^ N₀)
    rw [mul_zero] at hc
    refine hc.congr' (Filter.Eventually.of_forall fun t => ?_)
    simp only [pow_zero]
    ring
  have h4 : Filter.Tendsto (fun t : ℕ =>
      ((2 * (t : ℝ) + 1) ^ 2 * ((C : ℝ) * (2 * (t : ℝ) + 2) ^ d + 1)) / (4 : ℝ) ^ t)
      Filter.atTop (nhds 0) := by
    have hbig : ∀ k : ℕ, Filter.Tendsto (fun t : ℕ => ((2 * (t : ℝ) + 2) ^ k) / (4 : ℝ) ^ t)
        Filter.atTop (nhds 0) := by
      intro k
      have hk := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 4)
      have hconst := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 4)
      have hlim : Filter.Tendsto (fun t : ℕ =>
          (4 : ℝ) ^ k * ((t : ℝ) ^ k / (4 : ℝ) ^ t) +
          (4 : ℝ) ^ k * ((t : ℝ) ^ 0 / (4 : ℝ) ^ t)) Filter.atTop (nhds 0) := by
        simpa using (hk.const_mul ((4 : ℝ) ^ k)).add (hconst.const_mul ((4 : ℝ) ^ k))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun t => by positivity) (fun t => ?_)
      have hle : (2 * (t : ℝ) + 2) ^ k ≤ (4 : ℝ) ^ k * ((t : ℝ) ^ k + 1) := by
        rcases eq_or_ne t 0 with rfl | ht
        · have h24 : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by gcongr; norm_num
          have hnonneg : (0 : ℝ) ≤ (4 : ℝ) ^ k * (0 : ℝ) ^ k := by positivity
          simp only [CharP.cast_eq_zero, mul_zero, zero_add]
          linarith
        · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
          have hbase : 2 * (t : ℝ) + 2 ≤ 4 * (t : ℝ) := by linarith
          calc (2 * (t : ℝ) + 2) ^ k ≤ (4 * (t : ℝ)) ^ k := by gcongr
            _ = (4 : ℝ) ^ k * (t : ℝ) ^ k := mul_pow _ _ _
            _ ≤ (4 : ℝ) ^ k * ((t : ℝ) ^ k + 1) := by linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ k by positivity]
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
      rw [div_le_iff₀ h4pos]
      calc (2 * (t : ℝ) + 2) ^ k ≤ (4 : ℝ) ^ k * ((t : ℝ) ^ k + 1) := hle
        _ = ((4 : ℝ) ^ k * ((t : ℝ) ^ k / (4 : ℝ) ^ t) +
            (4 : ℝ) ^ k * ((t : ℝ) ^ 0 / (4 : ℝ) ^ t)) * (4 : ℝ) ^ t := by
          field_simp [h4pos.ne']
    have hlim := ((hbig (d + 2)).const_mul (C : ℝ)).add (hbig 2)
    rw [mul_zero, add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun t => by positivity) (fun t => ?_)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
    have h12 : 2 * (t : ℝ) + 1 ≤ 2 * (t : ℝ) + 2 := by linarith
    have hpow : (2 * (t : ℝ) + 1) ^ 2 * ((C : ℝ) * (2 * (t : ℝ) + 2) ^ d + 1) ≤
        (2 * (t : ℝ) + 2) ^ 2 * ((C : ℝ) * (2 * (t : ℝ) + 2) ^ d + 1) := by gcongr
    have hnum : (2 * (t : ℝ) + 1) ^ 2 * ((C : ℝ) * (2 * (t : ℝ) + 2) ^ d + 1) ≤
        (C : ℝ) * (2 * (t : ℝ) + 2) ^ (d + 2) + (2 * (t : ℝ) + 2) ^ 2 := by
      calc (2 * (t : ℝ) + 1) ^ 2 * ((C : ℝ) * (2 * (t : ℝ) + 2) ^ d + 1)
        _ ≤ (2 * (t : ℝ) + 2) ^ 2 * ((C : ℝ) * (2 * (t : ℝ) + 2) ^ d + 1) := hpow
        _ = (C : ℝ) * (2 * (t : ℝ) + 2) ^ (d + 2) + (2 * (t : ℝ) + 2) ^ 2 := by
          rw [pow_add]; ring
    calc ((2 * (t : ℝ) + 1) ^ 2 * ((C : ℝ) * (2 * (t : ℝ) + 2) ^ d + 1)) / (4 : ℝ) ^ t
      _ ≤ ((C : ℝ) * (2 * (t : ℝ) + 2) ^ (d + 2) + (2 * (t : ℝ) + 2) ^ 2) / (4 : ℝ) ^ t :=
        div_le_div_of_nonneg_right hnum h4pos.le
      _ = (C : ℝ) * ((2 * (t : ℝ) + 2) ^ (d + 2) / (4 : ℝ) ^ t) +
          (2 * (t : ℝ) + 2) ^ 2 / (4 : ℝ) ^ t := by
        rw [add_div, mul_div_assoc]
  have hsum_lim : Filter.Tendsto (fun t : ℕ =>
      ((2 * (t : ℝ) + 2) + 4 * (2 * (t : ℝ) + 1) * (2 : ℝ) ^ t + 2 * (2 : ℝ) ^ N₀ +
        ((2 * (t : ℝ) + 1) ^ 2 * ((C : ℝ) * (2 * (t : ℝ) + 2) ^ d + 1))) / (4 : ℝ) ^ t)
      Filter.atTop (nhds 0) := by
    have htot := (((h1.add h2).add h3).add h4)
    simp only [add_zero] at htot
    apply htot.congr'
    refine Filter.Eventually.of_forall fun t => ?_
    ring
  have hev1 : ∀ᶠ t : ℕ in Filter.atTop,
      ((2 * (t : ℝ) + 2) + 4 * (2 * (t : ℝ) + 1) * (2 : ℝ) ^ t + 2 * (2 : ℝ) ^ N₀ +
        ((2 * (t : ℝ) + 1) ^ 2 * ((C : ℝ) * (2 * (t : ℝ) + 2) ^ d + 1))) / (4 : ℝ) ^ t < 2 :=
    hsum_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))
  have hev2 : ∀ᶠ t : ℕ in Filter.atTop, N₀ ≤ 2 * t :=
    Filter.eventually_atTop.mpr ⟨N₀, fun t ht => by omega⟩
  obtain ⟨t, hlt, hN⟩ := (hev1.and hev2).exists
  refine ⟨t, hN, ?_⟩
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
  rw [div_lt_iff₀ h4pos] at hlt
  have hθ_ge := Chebyshev.theta_ge (2 ^ (2 * t + 1))
  have hθ_le := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ N₀ : ℕ) : ℝ)) (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog4] at hθ_le
  have hlog_succ : Real.log (((2 ^ (2 * t + 1) : ℕ) : ℝ) + 1) ≤ (2 * (t : ℝ) + 2) * Real.log 2 := by
    have hle1 : ((2 ^ (2 * t + 1) : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * t + 2) := by
      push_cast
      have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t + 1) := by exact_mod_cast Nat.one_le_two_pow
      have hmul2 : (2 : ℝ) ^ (2 * t + 2) = (2 : ℝ) ^ (2 * t + 1) * 2 := by rw [pow_succ]
      linarith
    have h1 := Real.log_le_log (by positivity) hle1
    rw [Real.log_pow] at h1
    push_cast at h1 ⊢
    exact h1
  have hsqrt : Real.sqrt ((2 ^ (2 * t + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    push_cast
    rw [← pow_mul, show (t + 1) * 2 = 2 * t + 2 by ring]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hlog_pow : Real.log ((2 ^ (2 * t + 1) : ℕ) : ℝ) = (2 * (t : ℝ) + 1) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  have hprod_bound : 2 * Real.sqrt ((2 ^ (2 * t + 1) : ℕ) : ℝ) *
      Real.log ((2 ^ (2 * t + 1) : ℕ) : ℝ) ≤
      4 * (2 * (t : ℝ) + 1) * (2 : ℝ) ^ t * Real.log 2 := by
    rw [hlog_pow]
    have h2t1 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ]; ring
    have hmul : 2 * Real.sqrt ((2 ^ (2 * t + 1) : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ t := by linarith
    have hnonneg : 0 ≤ (2 * (t : ℝ) + 1) * Real.log 2 := by positivity
    calc 2 * Real.sqrt ((2 ^ (2 * t + 1) : ℕ) : ℝ) * ((2 * (t : ℝ) + 1) * Real.log 2)
      _ ≤ (4 * (2 : ℝ) ^ t) * ((2 * (t : ℝ) + 1) * Real.log 2) :=
        mul_le_mul_of_nonneg_right hmul hnonneg
      _ = 4 * (2 * (t : ℝ) + 1) * (2 : ℝ) ^ t * Real.log 2 := by ring
  have hpow_eq : (2 : ℝ) ^ (2 * t + 1) = 2 * (4 : ℝ) ^ t := by
    have h4 : (4 : ℝ) ^ t = (2 : ℝ) ^ (2 * t) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4, pow_succ']
  push_cast at hθ_ge hθ_le hlog_succ hprod_bound ⊢
  nlinarith

lemma nat_prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : (s : Set ι).Pairwise (fun a b => Nat.Coprime (f a) (f b)))
    (hdvd : ∀ a ∈ s, f a ∣ n) : (∏ a ∈ s, f a) ∣ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ b ∈ s, f b) ∣ n :=
      ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun b hb => hdvd b (Finset.mem_insert_of_mem hb))
    have hcop_prod : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
          (fun heq => ha (heq ▸ hb))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd h1 h2

lemma part2 :
    ∀ C d N : ℕ, ∃ m ≥ N, ∃ k, 1 ≤ k ∧ k ≤ m + 1 ∧
      C * (m + 2) ^ d < Nat.log2 ((coordinateAverage k (Fin.last m)).den) + 1 := by
  intro C d N
  let N₀ := max N 2
  obtain ⟨t, htN, ht_ineq⟩ := exists_large_t C d N₀
  let M := 2 * t
  let L := C * (M + 2) ^ d + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hIcc_ne : (Finset.Icc N₀ M).Nonempty := ⟨N₀, Finset.mem_Icc.mpr ⟨le_rfl, htN⟩⟩
  have hcard_le : (Finset.Icc N₀ M).card ≤ M + 1 := by
    rw [Nat.card_Icc]
    omega
  have htele := theta_telescope htN
  have hsum_ge : ((Finset.Icc N₀ M).card : ℝ) * (((M + 1) * L : ℕ) : ℝ) * Real.log 2 ≤
      ∑ m ∈ Finset.Icc N₀ M,
        (Chebyshev.theta ((2 ^ (m + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ m : ℕ) : ℝ)) := by
    rw [htele]
    have hcard_r : ((Finset.Icc N₀ M).card : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast hcard_le
    have hL_nonneg : 0 ≤ (L : ℝ) * Real.log 2 := by positivity
    calc ((Finset.Icc N₀ M).card : ℝ) * (((M + 1) * L : ℕ) : ℝ) * Real.log 2
      _ ≤ ((M + 1 : ℝ) * ((M + 1 : ℝ) * (L : ℝ))) * Real.log 2 := by
        push_cast
        gcongr
      _ = ((M + 1) ^ 2 * L : ℝ) * Real.log 2 := by ring
      _ ≤ Chebyshev.theta ((2 ^ (M + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ N₀ : ℕ) : ℝ) := by
        simpa [M, L] using ht_ineq
  obtain ⟨m, hm_mem, hm_ge⟩ := exists_mem_ge_of_le_sum (Finset.Icc N₀ M) hIcc_ne
    (fun m => Chebyshev.theta ((2 ^ (m + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ m : ℕ) : ℝ))
    ((((M + 1) * L : ℕ) : ℝ) * Real.log 2) (by simpa [mul_assoc] using hsum_ge)
  have hmN₀ : N₀ ≤ m := (Finset.mem_Icc.mp hm_mem).1
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm_mem).2
  have hmN : N ≤ m := le_trans (le_max_left N 2) hmN₀
  have hm2 : 2 ≤ m := le_trans (le_max_right N 2) hmN₀
  have hm1 : 1 ≤ m := by omega
  let P_m := (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
  have htheta_m : Chebyshev.theta ((2 ^ (m + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ m : ℕ) : ℝ) =
      ∑ p ∈ P_m, Real.log p :=
    theta_sub_eq_sum_primes (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [htheta_m] at hm_ge
  let S_p : ℕ → Finset (Fin (m + 1)) := fun p =>
    if hp : 2 ^ m < p ∧ p ≤ 2 ^ (m + 1) then
      Classical.choose (exists_subset_prime hp.1 hp.2)
    else ∅
  have hS_p_spec : ∀ p ∈ P_m, Fin.last m ∈ S_p p ∧ 1 + massNat (S_p p) = p := by
    intro p hp
    have hp_ioc := (Finset.mem_filter.mp hp).1
    have hp_bounds : 2 ^ m < p ∧ p ≤ 2 ^ (m + 1) := Finset.mem_Ioc.mp hp_ioc
    simp only [S_p, hp_bounds, and_self, ↓reduceDIte]
    exact Classical.choose_spec (exists_subset_prime hp_bounds.1 hp_bounds.2)
  let k_p : ℕ → ℕ := fun p => (S_p p).card
  have hk_p_maps : ∀ p ∈ P_m, k_p p ∈ Finset.Icc 1 (m + 1) := by
    intro p hp
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · exact Finset.card_pos.mpr ⟨Fin.last m, (hS_p_spec p hp).1⟩
    · simpa using Finset.card_le_univ (S_p p)
  have hfib : ∑ p ∈ P_m, Real.log p =
      ∑ k ∈ Finset.Icc 1 (m + 1), ∑ p ∈ P_m with k_p p = k, Real.log p := by
    rw [Finset.sum_fiberwise_of_maps_to hk_p_maps]
  rw [hfib] at hm_ge
  have hIcc_k_ne : (Finset.Icc 1 (m + 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hsum_k_ge : ((Finset.Icc 1 (m + 1)).card : ℝ) * ((L : ℝ) * Real.log 2) ≤
      ∑ k ∈ Finset.Icc 1 (m + 1), ∑ p ∈ P_m with k_p p = k, Real.log p := by
    have hcard_k : (Finset.Icc 1 (m + 1)).card ≤ M + 1 := by
      rw [Nat.card_Icc]
      omega
    have hcard_kr : ((Finset.Icc 1 (m + 1)).card : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast hcard_k
    have hL_nonneg : 0 ≤ (L : ℝ) * Real.log 2 := by positivity
    calc ((Finset.Icc 1 (m + 1)).card : ℝ) * ((L : ℝ) * Real.log 2)
      _ ≤ (M + 1 : ℝ) * ((L : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_right hcard_kr hL_nonneg
      _ = (((M + 1) * L : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      _ ≤ _ := hm_ge
  obtain ⟨k, hk_mem, hk_ge⟩ := exists_mem_ge_of_le_sum (Finset.Icc 1 (m + 1)) hIcc_k_ne
    (fun k => ∑ p ∈ P_m with k_p p = k, Real.log p) ((L : ℝ) * Real.log 2) hsum_k_ge
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk_mem).2
  let P_mk := P_m.filter (fun p => k_p p = k)
  have hlog_prod : Real.log (((2 ^ L : ℕ) : ℝ)) ≤ Real.log ((∏ p ∈ P_mk, p : ℕ) : ℝ) := by
    have hprod_ne : ∀ p ∈ P_mk, (p : ℝ) ≠ 0 := fun p hp => by
      have hprime : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      exact Nat.cast_ne_zero.mpr hprime.ne_zero
    rw [Nat.cast_prod, Real.log_prod hprod_ne]
    push_cast
    rw [Real.log_pow]
    exact hk_ge
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ P_mk, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp =>
      Nat.Prime.pos (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
  have hpow_le_prod : 2 ^ L ≤ ∏ p ∈ P_mk, p := by
    have hle_r := (Real.log_le_log_iff (by positivity) hprod_pos).mp hlog_prod
    exact_mod_cast hle_r
  have hprod_dvd : (∏ p ∈ P_mk, p) ∣ (coordinateAverage k (Fin.last m)).den := by
    have hcop : (P_mk : Set ℕ).Pairwise (fun a b => Nat.Coprime a b) := by
      intro p hp q hq hpq
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      exact (Nat.coprime_primes hp' hq').mpr hpq
    have hdvd_each : ∀ p ∈ P_mk, p ∣ (coordinateAverage k (Fin.last m)).den := by
      intro p hp
      have hp_m := (Finset.mem_filter.mp hp).1
      have hp_k : k_p p = k := (Finset.mem_filter.mp hp).2
      have hp_ioc := (Finset.mem_filter.mp hp_m).1
      have hp_prime := (Finset.mem_filter.mp hp_m).2
      have hp_bounds : 2 ^ m < p ∧ p ≤ 2 ^ (m + 1) := Finset.mem_Ioc.mp hp_ioc
      have hspec := hS_p_spec p hp_m
      have hS_mem : S_p p ∈ allOfSize (m + 1) k := by
        unfold allOfSize
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, hp_k⟩
      exact prime_dvd_den_of_subset hm1 hkm hp_prime hp_bounds.1 hp_bounds.2 (S_p p) hS_mem
        hspec.1 hspec.2
    exact nat_prod_dvd_of_pairwise_coprime P_mk id _ hcop hdvd_each
  have hden_pos : 0 < (coordinateAverage k (Fin.last m)).den :=
    (coordinateAverage k (Fin.last m)).den_pos
  have hpow_le_den : 2 ^ L ≤ (coordinateAverage k (Fin.last m)).den :=
    le_trans hpow_le_prod (Nat.le_of_dvd hden_pos hprod_dvd)
  have hlog2_den : L ≤ Nat.log2 ((coordinateAverage k (Fin.last m)).den) :=
    Nat.le_log2 hden_pos.ne' |>.mpr hpow_le_den
  refine ⟨m, hmN, k, hk1, hkm, ?_⟩
  have hC : C * (m + 2) ^ d ≤ C * (M + 2) ^ d := by
    gcongr
  have hL_gt : C * (m + 2) ^ d < L := by
    dsimp only [L]
    omega
  omega

end Part2

end OMA.S_mo_184712_Proof

theorem OMA.solution : type_of% @OMA.S_mo_184712.main :=
  ⟨OMA.S_mo_184712_Proof.part1, OMA.S_mo_184712_Proof.part2⟩
