import OMAStatements.S_mo_88830
import Mathlib

namespace P88830
open OMA.S_mo_88830 PowerSeries

lemma zeta_iff (N : ℕ → ℕ) (Z : PowerSeries ℚ) :
    IsZeta N Z ↔ coeff 0 Z = 1 ∧ ∀ n, coeff (n + 1) Z * (n + 1) =
      ∑ j ∈ Finset.range (n + 1), (N j : ℚ) * coeff (n - j) Z := by
  unfold IsZeta
  rw [← coeff_zero_eq_constantCoeff_apply]
  apply and_congr_right
  intro _
  rw [PowerSeries.ext_iff]
  apply forall_congr'
  intro n
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]

def zseq (N : ℕ → ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (∑ j : Fin (n + 1), (N j : ℚ) * zseq N (n - j)) / (n + 1)
decreasing_by omega

lemma part3 (N : ℕ → ℕ) : ∃! Z : PowerSeries ℚ, IsZeta N Z := by
  refine ⟨PowerSeries.mk (zseq N), ?_, ?_⟩
  · show IsZeta N (PowerSeries.mk (zseq N))
    rw [zeta_iff]
    refine ⟨by simp [zseq], fun n => ?_⟩
    simp only [coeff_mk]
    rw [zseq, Fin.sum_univ_eq_sum_range (fun j => (N j : ℚ) * zseq N (n - j))]
    field_simp
  · intro Z hZ
    rw [zeta_iff] at hZ
    ext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simp [hZ.1, zseq]
      | succ n =>
        simp only [coeff_mk]
        have h := hZ.2 n
        have e : ∑ j ∈ Finset.range (n + 1), (N j : ℚ) * coeff (n - j) Z =
            ∑ j ∈ Finset.range (n + 1), (N j : ℚ) * zseq N (n - j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [ih (n - j) (by omega)]
          simp
        rw [e] at h
        rw [zseq, Fin.sum_univ_eq_sum_range (fun j => (N j : ℚ) * zseq N (n - j)), ← h]
        field_simp

lemma geomA (Q : ℚ) : (1 - C Q * X) * PowerSeries.mk (fun n => Q ^ (n + 1)) = C Q := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_mk, coeff_C]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_mk]; simp; ring

lemma geomB : (1 - X) * PowerSeries.mk (fun _ => (1 : ℚ)) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_one]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_mk]; simp

lemma part4 (p r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (Z : PowerSeries ℚ)
    (hZ : IsZeta (fun n => p * (((p ^ r) ^ (n + 1) + 1) / 2)) Z) :
    ((1 - PowerSeries.X) *
      (1 - PowerSeries.C ((p ^ r : ℕ) : ℚ) * PowerSeries.X)) ^ p * Z ^ 2 = 1 := by
  set Q : ℚ := ((p ^ r : ℕ) : ℚ) with hQ
  set N : ℕ → ℕ := fun n => p * (((p ^ r) ^ (n + 1) + 1) / 2) with hN
  set Nser : PowerSeries ℚ := PowerSeries.mk (fun j => (N j : ℚ)) with hNser
  set P : PowerSeries ℚ := (1 - X) * (1 - C Q * X) with hP
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hN2 : ∀ n, (2 : ℚ) * (N n : ℚ) = p * (Q ^ (n + 1) + 1) := by
    intro n
    have hev : Even ((p ^ r) ^ (n + 1) + 1) := (((hodd.pow).pow).add_one)
    have h2 : 2 * (((p ^ r) ^ (n + 1) + 1) / 2) = (p ^ r) ^ (n + 1) + 1 :=
      Nat.mul_div_cancel' (even_iff_two_dvd.1 hev)
    have h3 : ((2 * (((p ^ r) ^ (n + 1) + 1) / 2) : ℕ) : ℚ) = (((p ^ r) ^ (n + 1) + 1 : ℕ) : ℚ) := by
      rw [h2]
    push_cast at h3
    simp only [hN, hQ]
    push_cast
    rw [← h3]
    ring
  have h2N : C (2 : ℚ) * Nser = C (p : ℚ) * (PowerSeries.mk (fun n => Q ^ (n + 1)) +
      PowerSeries.mk (fun _ => (1 : ℚ))) := by
    ext n
    rw [coeff_C_mul, coeff_C_mul, map_add, coeff_mk, coeff_mk, coeff_mk, hN2 n]
  have hdP : d⁄dX ℚ P = -(1 - C Q * X) - C Q * (1 - X) := by
    rw [hP, Derivation.leibniz, map_sub, map_sub, Derivation.map_one_eq_zero, derivative_X,
      Derivation.leibniz, derivative_X, derivative_C]
    simp only [smul_eq_mul]
    ring
  have key : C (p : ℚ) * d⁄dX ℚ P + P * (C (2 : ℚ) * Nser) = 0 := by
    rw [h2N, hdP, hP]
    linear_combination (C (p : ℚ) * (1 - X)) * geomA Q + (C (p : ℚ) * (1 - C Q * X)) * geomB
  have hdZ : d⁄dX ℚ Z = Nser * Z := hZ.2
  have hp1 : 1 ≤ p := hp.one_lt.le
  apply derivative.ext
  · rw [Derivation.map_one_eq_zero, Derivation.leibniz, derivative_pow, derivative_pow, hdZ]
    simp only [smul_eq_mul]
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have hPp : P ^ p = P ^ (p - 1) * P := by
      rw [hk, Nat.add_sub_cancel, pow_succ]
    rw [hPp]
    have hcast : ((p : ℕ) : PowerSeries ℚ) = C (p : ℚ) := by simp
    have hcast2 : ((2 : ℕ) : PowerSeries ℚ) = C (2 : ℚ) := by rw [Nat.cast_ofNat, map_ofNat]
    rw [hcast, hcast2]
    linear_combination (P ^ (p - 1) * Z ^ 2) * key
  · rw [map_one, map_mul, map_pow, map_pow]
    have h1 : constantCoeff P = 1 := by simp [hP]
    have h2 : constantCoeff Z = 1 := hZ.1
    rw [h1, h2]; simp

section AS
open Classical
variable {p r : ℕ} {F : Type} [Field F] [Fintype F] [CharP F p]

lemma ker_card (hp : p.Prime) :
    (Finset.univ.filter (fun y : F => y ^ p - y = 0)).card = p := by
  classical
  have := Fact.mk hp
  apply le_antisymm
  · have hne : (Polynomial.X ^ p - Polynomial.X : Polynomial F) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero F hp.one_lt
    calc (Finset.univ.filter (fun y : F => y ^ p - y = 0)).card
        ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial F).roots.toFinset.card := by
          apply Finset.card_le_card
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          simp [Multiset.mem_toFinset, Polynomial.mem_roots hne, hy]
      _ ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial F).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial F).natDegree := Polynomial.card_roots' _
      _ = p := FiniteField.X_pow_card_sub_X_natDegree_eq F hp.one_lt
  · have hinj : Function.Injective (ZMod.castHom (dvd_refl p) F) := (ZMod.castHom (dvd_refl p) F).injective
    calc p = (Finset.univ : Finset (ZMod p)).card := by simp
      _ = (Finset.univ.image (ZMod.castHom (dvd_refl p) F)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := by
          apply Finset.card_le_card
          intro y hy
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← map_pow, ZMod.pow_card, sub_self]

lemma fiber_card (hp : p.Prime) (c : F) :
    (Finset.univ.filter (fun y : F => y ^ p - y = c)).card =
      if ∃ y0 : F, y0 ^ p - y0 = c then p else 0 := by
  classical
  have := Fact.mk hp
  split_ifs with h
  · obtain ⟨y0, hy0⟩ := h
    refine (Finset.card_bij' (fun y _ => y - y0) (fun z _ => z + y0) ?_ ?_ ?_ ?_).trans
      (ker_card (F := F) hp)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [sub_pow_char]
      linear_combination hy - hy0
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [add_pow_char]
      linear_combination hz + hy0
    · intro y _; ring
    · intro z _; ring
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    exact h ⟨y, hy⟩

lemma tr_AS (hp : p.Prime) (hq : Fintype.card F = p ^ r) (y : F) :
    absoluteTrace p r (y ^ p - y) = 0 := by
  have := Fact.mk hp
  unfold absoluteTrace
  have e : ∀ i, (y ^ p - y) ^ (p ^ i) = y ^ (p ^ (i + 1)) - y ^ (p ^ i) := by
    intro i
    rw [sub_pow_char_pow, ← pow_mul, pow_succ' p i]
  simp only [e]
  rw [Finset.sum_range_sub (fun i => y ^ (p ^ i)), ← hq, FiniteField.pow_card, pow_zero, pow_one,
    sub_self]

lemma r_pos (_hp : p.Prime) (hq : Fintype.card F = p ^ r) : 1 ≤ r := by
  by_contra h
  have : r = 0 := by omega
  rw [this, pow_zero] at hq
  have := Fintype.one_lt_card (α := F)
  omega

lemma ker_tr_card (hp : p.Prime) (hq : Fintype.card F = p ^ r) :
    (Finset.univ.filter (fun a : F => absoluteTrace p r a = 0)).card ≤ p ^ (r - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by have := r_pos hp hq; omega⟩
  set T : Polynomial F := ∑ i ∈ Finset.range (s + 1), Polynomial.X ^ (p ^ i) with hT
  have hev : ∀ a : F, T.eval a = absoluteTrace p (s + 1) a := by
    intro a
    simp [hT, absoluteTrace, Polynomial.eval_finsetSum]
  have hdeg : T.natDegree = p ^ s := by
    rw [hT, Finset.sum_range_succ]
    have h1 : (∑ i ∈ Finset.range s, (Polynomial.X : Polynomial F) ^ (p ^ i)).natDegree ≤ p ^ s - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      rw [Polynomial.natDegree_X_pow]
      have := Nat.pow_lt_pow_right hp.one_lt (Finset.mem_range.1 hi)
      omega
    have h2 : 0 < p ^ s := pow_pos hp.pos s
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow]
    omega
  have hne : T ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    have := pow_pos hp.pos s
    omega
  calc (Finset.univ.filter (fun a : F => absoluteTrace p (s + 1) a = 0)).card
      ≤ T.roots.toFinset.card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, hev]
        exact ha
    _ ≤ T.roots.card := Multiset.toFinset_card_le _
    _ ≤ T.natDegree := Polynomial.card_roots' _
    _ = p ^ (s + 1 - 1) := by rw [hdeg]; rfl

lemma image_card (hp : p.Prime) :
    p * (Finset.univ.image (fun y : F => y ^ p - y)).card = Fintype.card F := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset F))
    (t := Finset.univ.image (fun y : F => y ^ p - y)) (f := fun y : F => y ^ p - y)
    (fun y _ => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
  have e : ∀ c ∈ Finset.univ.image (fun y : F => y ^ p - y),
      (Finset.univ.filter (fun y : F => y ^ p - y = c)).card = p := by
    intro c hc
    obtain ⟨y0, _, hy0⟩ := Finset.mem_image.1 hc
    rw [fiber_card hp c, if_pos ⟨y0, hy0⟩]
  rw [Finset.sum_congr rfl e, Finset.sum_const, smul_eq_mul, Finset.card_univ] at h
  rw [h, mul_comm]

lemma solvable_iff (hp : p.Prime) (hq : Fintype.card F = p ^ r) (c : F) :
    (∃ y0 : F, y0 ^ p - y0 = c) ↔ absoluteTrace p r c = 0 := by
  constructor
  · rintro ⟨y0, rfl⟩; exact tr_AS hp hq y0
  · intro hc
    have hsub : Finset.univ.image (fun y : F => y ^ p - y) ⊆
        Finset.univ.filter (fun a : F => absoluteTrace p r a = 0) := by
      intro a ha
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact tr_AS hp hq y
    have h1 := image_card (F := F) hp
    have h2 := ker_tr_card (F := F) hp hq
    have hr := r_pos hp hq
    have h3 : (Finset.univ.image (fun y : F => y ^ p - y)).card = p ^ (r - 1) := by
      rw [hq] at h1
      have : p ^ r = p * p ^ (r - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this] at h1
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact h2)
    have : c ∈ Finset.univ.filter (fun a : F => absoluteTrace p r a = 0) := by
      simp [hc]
    rw [← heq] at this
    obtain ⟨y, _, hy⟩ := Finset.mem_image.1 this
    exact ⟨y, hy⟩

lemma part1 (hp : p.Prime) (hq : Fintype.card F = p ^ r) (f : Polynomial F) (S : Set F) :
    pointCount p f S = p * Nat.card {x : F // x ∈ S ∧ absoluteTrace p r (f.eval x) = 0} := by
  unfold pointCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S
  · simp only [hx, true_and]
    rw [← Finset.card_filter, fiber_card hp]
    by_cases hs : ∃ y0 : F, y0 ^ p - y0 = Polynomial.eval x f
    · rw [if_pos hs, if_pos ((solvable_iff hp hq _).1 hs), mul_one]
    · rw [if_neg hs, if_neg (fun h => hs ((solvable_iff hp hq _).2 h)), mul_zero]
  · simp [hx]

lemma squares_card (hF : ringChar F ≠ 2) :
    (Finset.univ.image (fun x : F => x ^ 2)).card * 2 = Fintype.card F + 1 := by
  set I := Finset.univ.image (fun x : F => x ^ 2) with hI
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset F)) (t := I)
    (f := fun x : F => x ^ 2)
    (fun y _ => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
  have e : ∀ t ∈ I, (Finset.univ.filter (fun x : F => x ^ 2 = t)).card = if t = 0 then 1 else 2 := by
    intro t ht
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 ht
    split_ifs with h0
    · have h0' : b = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h0
      subst h0'
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext x
      simp
    · have hb : b ≠ 0 := by rintro rfl; simp at h0
      have hbb : b ≠ -b := by
        intro h
        have : (2 : F) * b = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h2 | h2
        · exact Ring.two_ne_zero hF h2
        · exact hb h2
      rw [Finset.card_eq_two]
      refine ⟨b, -b, hbb, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg
  rw [Finset.sum_congr rfl e, Finset.card_univ] at h
  have h0 : (0 : F) ∈ I := Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp⟩
  rw [← Finset.add_sum_erase I _ h0, if_pos rfl] at h
  have e2 : ∀ t ∈ I.erase 0, (if t = 0 then 1 else 2) = 2 := by
    intro t ht
    rw [if_neg (Finset.ne_of_mem_erase ht)]
  rw [Finset.sum_congr rfl e2, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0] at h
  have : 1 ≤ I.card := Finset.card_pos.2 ⟨0, h0⟩
  omega

end AS

end P88830

open OMA.S_mo_88830 P88830 in
theorem OMA.solution : type_of% @OMA.S_mo_88830.main := by
  refine ⟨fun p r F _ _ _ hp hq f S => part1 hp hq f S, ?_, part3, part4⟩
  intro p r F _ _ _ hp hp2 hq
  classical
  rw [part1 hp hq]
  congr 1
  have hF : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact hp2
  have hs := squares_card hF
  have htr : absoluteTrace p r (0 : F) = 0 := by
    unfold absoluteTrace
    apply Finset.sum_eq_zero
    intro i _
    exact zero_pow (pow_ne_zero _ hp.ne_zero)
  have e : Nat.card {x : F // x ∈ Set.range (fun x : F => x ^ 2) ∧
      absoluteTrace p r (Polynomial.eval x (0 : Polynomial F)) = 0} =
      (Finset.univ.image (fun x : F => x ^ 2)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [htr]
  rw [e]
  rw [hq] at hs
  omega
