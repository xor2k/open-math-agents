import OMAStatements.S_arxiv_2302_13480
import Mathlib

open OMA.S_arxiv_2302_13480
open SkewPolynomial

private lemma coeff_C_mul {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]
    (a : R) (p : SkewPolynomial R) (j : ℕ) :
    SkewPolynomial.coeff (SkewPolynomial.C a * p) j = a * SkewPolynomial.coeff p j := by
  induction p using SkewPolynomial.induction with
  | h0 => simp
  | ha n b q _ _ hq =>
    rw [mul_add, C_mul_monomial, coeff_add, coeff_add, hq, coeff_monomial, coeff_monomial]
    split_ifs <;> simp [mul_add]

private lemma degreeLE_sup {R : Type*} [Semiring R] (p : SkewPolynomial R) :
    ∀ j : ℕ, (SkewPolynomial.support p).sup id < j → SkewPolynomial.coeff p j = (0 : R) := by
  intro j hj
  rw [← SkewPolynomial.notMem_support_iff]
  intro hmem
  have hle : j ≤ (SkewPolynomial.support p).sup id := Finset.le_sup (f := id) hmem
  omega

private lemma eq_zero_of_degreeLE_zero {K : Type*} [Field K]
    (p : Twisted K) (h0 : SkewPolynomial.coeff p 0 = 0) (hle : DegreeLE p 0) : p = 0 := by
  rw [SkewPolynomial.ext_iff]
  intro j
  rcases j with _ | j
  · exact h0
  · exact hle (j + 1) (Nat.succ_pos j)

private lemma degreeLE_of_succ {K : Type*} [Field K]
    (p : Twisted K) (e : ℕ) (he : SkewPolynomial.coeff p (e + 1) = 0) (hle : DegreeLE p (e + 1)) :
    DegreeLE p e := by
  intro j hj
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with h | h
  · rw [← h, he]
  · exact hle j h

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13480.main := by
  intro K _ _ J hJ
  have hne : ∃ Q ∈ J, Q ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ
    rw [eq_bot_iff]
    intro Q hQ
    exact h Q hQ
  rcases hne with ⟨Q₀, hQ₀J, hQ₀ne⟩
  have hS : ∃ e : ℕ, ∃ Q ∈ J, Q ≠ 0 ∧ DegreeLE Q e :=
    ⟨(SkewPolynomial.support Q₀).sup (fun x : ℕ => x), Q₀, hQ₀J, hQ₀ne, degreeLE_sup Q₀⟩
  classical
  let d := Nat.find hS
  have hd_spec : ∃ Q ∈ J, Q ≠ 0 ∧ DegreeLE Q d := Nat.find_spec hS
  have hd_min : ∀ e < d, ∀ Q ∈ J, DegreeLE Q e → Q = 0 := by
    intro e he Q hQJ hQle
    by_contra hQne
    exact Nat.find_min hS he ⟨Q, hQJ, hQne, hQle⟩
  rcases hd_spec with ⟨Q₁, hQ₁J, hQ₁ne, hQ₁le⟩
  have hQ₁d : SkewPolynomial.coeff Q₁ d ≠ 0 := by
    intro h0
    rcases d with _ | e
    · exact hQ₁ne (eq_zero_of_degreeLE_zero Q₁ h0 hQ₁le)
    · exact hQ₁ne (hd_min e (Nat.lt_succ_self e) Q₁ hQ₁J (degreeLE_of_succ Q₁ e h0 hQ₁le))
  have hT : ∃ m : ℕ, ∃ P ∈ J, DegreeLE P d ∧ SkewPolynomial.coeff P d ≠ 0 ∧
      (SkewPolynomial.coeff P d).natDegree = m :=
    ⟨(SkewPolynomial.coeff Q₁ d).natDegree, Q₁, hQ₁J, hQ₁le, hQ₁d, rfl⟩
  let m := Nat.find hT
  rcases Nat.find_spec hT with ⟨P, hPJ, hPle, hPd, hPdeg⟩
  have hPgen : ∀ Q ∈ J, DegreeLE Q d → ∃ a : Polynomial K, Q = SkewPolynomial.C a * P := by
    intro Q hQJ hQle
    let q := SkewPolynomial.coeff Q d
    let p := SkewPolynomial.coeff P d
    let a := q / p
    let r := q % p
    have hdiv : a * p + r = q := by
      have h := EuclideanDomain.div_add_mod q p
      rwa [mul_comm] at h
    let R := Q - SkewPolynomial.C a * P
    have hRJ : R ∈ J := J.sub_mem hQJ (J.mul_mem_left (SkewPolynomial.C a) hPJ)
    have hRle : DegreeLE R d := by
      intro j hj
      simp only [R, coeff_sub, coeff_C_mul]
      rw [hQle j hj, hPle j hj, mul_zero, sub_zero]
    have hRd : SkewPolynomial.coeff R d = r := by
      simp only [R, coeff_sub, coeff_C_mul]
      change q - a * p = r
      rw [← hdiv, add_sub_cancel_left]
    have hr0 : r = 0 := by
      by_contra hrne
      have hlt : r.degree < p.degree := Polynomial.degree_mod_lt q hPd
      have hnat : r.natDegree < p.natDegree :=
        Polynomial.natDegree_lt_natDegree hrne hlt
      rw [hPdeg] at hnat
      exact Nat.find_min hT hnat ⟨R, hRJ, hRle, by rw [hRd]; exact hrne, by rw [hRd]⟩
    have hR0 : R = 0 := by
      rw [hr0] at hRd
      rcases d with _ | e
      · exact eq_zero_of_degreeLE_zero R hRd hRle
      · exact hd_min e (Nat.lt_succ_self e) R hRJ (degreeLE_of_succ R e hRd hRle)
    exact ⟨a, sub_eq_zero.mp hR0⟩
  refine ⟨d, P, ⟨hPJ, hPd, hPle, hd_min, hPgen⟩, ?_⟩
  intro e Q ⟨hQJ, hQe, hQle, hQmin, hQgen⟩
  have hed : e = d := by
    rcases lt_trichotomy e d with h | h | h
    · exfalso
      exact hQe (by rw [hd_min e h Q hQJ hQle, coeff_zero])
    · exact h
    · exfalso
      exact hPd (by rw [hQmin d h P hPJ hPle, coeff_zero])
  subst hed
  refine ⟨rfl, ?_⟩
  rcases hPgen Q hQJ hQle with ⟨a, hQaP⟩
  rcases hQgen P hPJ hPle with ⟨b, hPbQ⟩
  have h1 : SkewPolynomial.coeff Q d = a * SkewPolynomial.coeff P d := by
    rw [hQaP, coeff_C_mul]
  have h2 : SkewPolynomial.coeff P d = b * SkewPolynomial.coeff Q d := by
    rw [hPbQ, coeff_C_mul]
  have h3 : 1 * SkewPolynomial.coeff P d = (b * a) * SkewPolynomial.coeff P d := by
    rw [one_mul, mul_assoc, ← h1, ← h2]
  have hba : b * a = 1 := (mul_right_cancel₀ hPd h3).symm
  have hab : a * b = 1 := by rwa [mul_comm] at hba
  have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hb0 : b ≠ 0 := right_ne_zero_of_mul_eq_one hab
  have hdeg : a.natDegree + b.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, hab, Polynomial.natDegree_one]
  have ha_deg : a.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have ha_eq : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha_deg
  have hc0 : a.coeff 0 ≠ 0 := by
    intro h0
    apply ha0
    rw [ha_eq, h0, Polynomial.C_0]
  refine ⟨Units.mk0 (a.coeff 0) hc0, ?_⟩
  rw [Units.val_mk0, ← ha_eq, ← hQaP]
