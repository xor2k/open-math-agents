import OMAStatements.S_mo_339939

namespace OMA.Mo339939Helper

open Polynomial
open scoped BigOperators
open OMA.S_mo_339939

private lemma length_le_of_bruhatLE {S W : Type*} [Group W] {M : CoxeterMatrix S}
    (C : CoxeterSystem M W) {u v : W} (h : BruhatLE C u v) : C.length u ≤ C.length v := by
  obtain ⟨l, hl, hlv⟩ := C.exists_isReduced v
  obtain ⟨k, hk_sub, hk_red, hku⟩ := h l hl hlv.symm
  rw [← hku, hk_red.eq, hlv, hl.eq]
  exact hk_sub.length_le

private lemma length_lt_of_bruhatLE_ne {S W : Type*} [Group W] {M : CoxeterMatrix S}
    (C : CoxeterSystem M W) {u v : W} (h : BruhatLE C u v) (hne : u ≠ v) :
    C.length u < C.length v := by
  obtain ⟨l, hl, hlv⟩ := C.exists_isReduced v
  obtain ⟨k, hk_sub, hk_red, hku⟩ := h l hl hlv.symm
  rw [← hku, hk_red.eq, hlv, hl.eq]
  refine lt_of_le_of_ne hk_sub.length_le ?_
  intro hlen
  have hkeq : k = l := hk_sub.eq_of_length hlen
  exact hne (by rw [← hku, hkeq, ← hlv])

private lemma eq_of_bruhatLE_of_length_le {S W : Type*} [Group W] {M : CoxeterMatrix S}
    (C : CoxeterSystem M W) {u v : W} (h : BruhatLE C u v)
    (hle : C.length v ≤ C.length u) : u = v := by
  by_contra hne
  exact absurd (length_lt_of_bruhatLE_ne C h hne) (not_lt.mpr hle)

private lemma mem_upper_elim {S W : Type*} [Group W] {M : CoxeterMatrix S}
    (C : CoxeterSystem M W) {I : Set S} {u z w : W} (hz : z ∈ upper C I u w) :
    Parabolic C I z ∧ BruhatLE C u z ∧ u ≠ z ∧ BruhatLE C z w := by
  classical
  unfold upper at hz
  rw [Finset.mem_filter] at hz
  exact hz.2

private lemma chainSum_eq_coeff {S W : Type*} [Group W] {M : CoxeterMatrix S}
    (C : CoxeterSystem M W) {I : Set S} {R : W → W → ZPoly} {w : W} {P : W → ZPoly}
    (hP : IsKLColumn C I R w P) :
    ∀ (n : ℕ) (u : W) (i : ℕ),
      Parabolic C I u → BruhatLE C u w → C.length w - C.length u ≤ n →
      chainSum C I R w n u i = (P u).coeff i := by
  intro n
  induction n with
  | zero =>
    intro u i _ hle hn
    have huw : u = w := eq_of_bruhatLE_of_length_le C hle (by omega)
    subst huw
    simp [chainSum, hP.diagonal, Polynomial.coeff_one]
  | succ n ih =>
    intro u i hu hle hn
    by_cases huw : u = w
    · subst huw
      simp [chainSum, hP.diagonal, Polynomial.coeff_one]
    · by_cases hi : 2 * i < C.length w - C.length u
      · rw [chainSum]
        simp only [huw, ↓reduceIte, hi]
        have htop : ¬ 2 * (C.length w - C.length u - i) < C.length w - C.length u := by omega
        have htop_coeff : (P u).coeff (C.length w - C.length u - i) = 0 :=
          hP.degreeBound u hu hle huw _ htop
        have hinv := hP.inversion u hu hle huw i
        have hle_i : i ≤ C.length w - C.length u := by omega
        rw [if_pos hle_i, htop_coeff] at hinv
        have hPu : (P u).coeff i = -(∑ z ∈ upper C I u w, R u z * P z).coeff i := by omega
        rw [hPu, Polynomial.finsetSum_coeff]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro z hz
        rw [Polynomial.coeff_mul]
        refine Finset.sum_congr rfl ?_
        intro ab _
        obtain ⟨hz_par, huz, huz_ne, hzw⟩ := mem_upper_elim C hz
        have hlt : C.length u < C.length z := length_lt_of_bruhatLE_ne C huz huz_ne
        have hle_zw : C.length z ≤ C.length w := length_le_of_bruhatLE C hzw
        have hdiff : C.length w - C.length z ≤ n := by omega
        rw [ih z ab.2 hz_par hzw hdiff]
      · rw [chainSum]
        simp only [huw, ↓reduceIte, hi]
        exact (hP.degreeBound u hu hle huw i hi).symm

private lemma charge_eq_zero_iff (a : ℤ) : charge a = 0 ↔ a = 0 := by
  unfold charge
  split_ifs <;> simp_all

private lemma charge_eq_one_iff (a : ℤ) : charge a = 1 ↔ a = 1 := by
  unfold charge
  split_ifs <;> simp_all

private lemma exists_X_pow_iff_sum_charge_eq_one (p : ZPoly) (N : ℕ)
    (hdeg : ∀ i, N ≤ i → p.coeff i = 0) :
    (∃ r : ℕ, p = X ^ r) ↔ (∑ i ∈ Finset.range N, charge (p.coeff i)) = 1 := by
  constructor
  · rintro ⟨r, rfl⟩
    have hrN : r < N := by
      by_contra h
      have h0 : (X ^ r : ZPoly).coeff r = 0 := hdeg r (not_lt.mp h)
      simp at h0
    rw [Finset.sum_eq_single r]
    · simp [charge]
    · intro i _ hir
      simp [Polynomial.coeff_X_pow, hir, charge]
    · intro hr
      exact absurd (Finset.mem_range.mpr hrN) hr
  · intro hsum
    have hex : ∃ r ∈ Finset.range N, charge (p.coeff r) ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : (∑ i ∈ Finset.range N, charge (p.coeff i)) = 0 :=
        Finset.sum_eq_zero h
      omega
    obtain ⟨r, hr_mem, hr_ne⟩ := hex
    have hsum_erase :
        charge (p.coeff r) + ∑ i ∈ (Finset.range N).erase r, charge (p.coeff i) =
          ∑ i ∈ Finset.range N, charge (p.coeff i) :=
      Finset.add_sum_erase (Finset.range N) (fun i => charge (p.coeff i)) hr_mem
    have hr_eq1 : charge (p.coeff r) = 1 := by omega
    have hpr : p.coeff r = 1 := (charge_eq_one_iff _).mp hr_eq1
    have hrest_zero : ∀ i ∈ (Finset.range N).erase r, charge (p.coeff i) = 0 := by
      rw [← Finset.sum_eq_zero_iff]
      omega
    refine ⟨r, ?_⟩
    ext i
    rw [Polynomial.coeff_X_pow]
    by_cases hir : i = r
    · subst hir
      simp [hpr]
    · simp only [hir, ↓reduceIte]
      by_cases hiN : i < N
      · exact (charge_eq_zero_iff _).mp
          (hrest_zero i (Finset.mem_erase.mpr ⟨hir, Finset.mem_range.mpr hiN⟩))
      · exact hdeg i (not_lt.mp hiN)

end OMA.Mo339939Helper

theorem OMA.solution : type_of% @OMA.S_mo_339939.main := by
  intro S W _ M C I R u w P hu hw hP
  open OMA.S_mo_339939 OMA.Mo339939Helper in
  by_cases huw : u = w
  · subst huw
    simp only [monicPowerTest, true_or, iff_true]
    exact ⟨0, by simp [hP.diagonal]⟩
  · by_cases hle : BruhatLE C u w
    · simp only [monicPowerTest, huw, false_or, hle, true_and]
      have hdeg : ∀ i, (C.length w - C.length u + 1) / 2 ≤ i → (P u).coeff i = 0 := by
        intro i hi
        exact hP.degreeBound u hu hle huw i (by omega)
      rw [exists_X_pow_iff_sum_charge_eq_one (P u) ((C.length w - C.length u + 1) / 2) hdeg]
      have hcoeff (i : ℕ) : chainSum C I R.val w (C.length w - C.length u) u i = (P u).coeff i :=
        chainSum_eq_coeff C hP (C.length w - C.length u) u i hu hle le_rfl
      simp_rw [hcoeff]
    · have hPu : P u = 0 := hP.offOrder u hu hle
      simp only [monicPowerTest, huw, hle, false_and, or_self, iff_false]
      rintro ⟨r, hr⟩
      rw [hPu] at hr
      have h0 := congr_arg (fun p : OMA.S_mo_339939.ZPoly => p.coeff r) hr
      simp at h0
