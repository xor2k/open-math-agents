import OMAStatements.S_mo_403943
import Mathlib

namespace OMA.P_mo_403943

open Polynomial OMA.S_mo_403943

variable {k : Type*} [Field k]

lemma mult_apply (f h : k[X]) : mult f h = f * h := rfl

lemma mul_apply' (A B : Module.End k k[X]) (h : k[X]) : (A * B) h = A (B h) := rfl

lemma signOp_apply (h : k[X]) : signOp k h = aeval (-X : k[X]) h := rfl

/-- Hasse derivatives of index below `p ^ n` are linear over `X ^ (p ^ n)`. -/
lemma hasse_Xq (p n : ℕ) [CharP k p] (hp : p.Prime) (j : ℕ) (hj : j < p ^ n) (h : k[X]) :
    hasseDeriv j (X ^ (p ^ n) * h) = X ^ (p ^ n) * hasseDeriv j h := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (0, j)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hab : a + b = j := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hne
      simp only [zero_add] at hab
      rw [hab]
    have ha : a ≠ p ^ n := by omega
    have hdvd : p ∣ (p ^ n).choose a := hp.dvd_choose_pow ha0 ha
    have hz : (((p ^ n).choose a : ℕ) : k) = 0 := (CharP.cast_eq_zero_iff k p _).2 hdvd
    simp only [X_pow_eq_monomial, hasseDeriv_monomial, hz, zero_mul, map_zero]
  · intro hne
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add j)) hne

lemma adjoin_comm {A : Type*} [Ring A] [Algebra k A] (s : Set A) (Z : A)
    (h : ∀ T ∈ s, Commute T Z) : ∀ S ∈ Algebra.adjoin k s, Commute S Z := by
  intro S hS
  induction hS using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => exact Algebra.commute_algebraMap_left c Z
  | add x y _ _ hx hy => exact hx.add_left hy
  | mul x y _ _ hx hy => exact hx.mul_left hy

/-- every element of the algebra commutes with multiplication by `X ^ (p ^ (r + 1))`. -/
lemma comm_Y (p r : ℕ) [CharP k p] (hp : p.Prime) :
    ∀ S ∈ operators k p r, Commute S (mult (X ^ (p ^ (r + 1)) : k[X])) := by
  apply adjoin_comm
  rintro T ⟨-, hT⟩
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, g, hj, rfl⟩ := hx
    have hj' : j < p ^ (r + 1) := by
      have : 2 * p ^ r ≤ p * p ^ r := Nat.mul_le_mul_right _ hp.two_le
      rw [pow_succ']
      omega
    refine LinearMap.ext fun h => ?_
    simp only [mul_apply', mult_apply]
    rw [hasse_Xq p (r + 1) hp j hj' h]
    ring
  | zero => exact Commute.zero_left _
  | add x y _ _ hx hy => exact hx.add_left hy
  | smul c x _ hx => exact hx.smul_left c

lemma comm_sign (p r : ℕ) : ∀ S ∈ operators k p r, Commute S (signOp k) := by
  apply adjoin_comm
  rintro T ⟨hT, -⟩
  exact hT.symm

lemma mult_mem (p r : ℕ) (hp : p.Prime) (g : k[X]) (hg : Commute (signOp k) (mult g)) :
    mult g ∈ operators k p r := by
  apply Algebra.subset_adjoin
  refine ⟨hg, Submodule.subset_span ⟨0, g, ?_, ?_⟩⟩
  · exact Nat.mul_pos (by norm_num) (pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
  · rw [hasseDeriv_zero]
    rfl

lemma sign_even (m : ℕ) (c : k) : Commute (signOp k) (mult (monomial (2 * m) c)) := by
  refine LinearMap.ext fun h => ?_
  simp only [mul_apply', mult_apply, signOp_apply, map_mul, aeval_monomial]
  rw [Even.neg_pow ⟨m, by ring⟩, ← C_mul_X_pow_eq_monomial]
  rfl

lemma signOp_X_pow (n : ℕ) : signOp k (X ^ n) = ((-1 : k) ^ n) • (X ^ n : k[X]) := by
  rw [signOp_apply, map_pow, aeval_X, neg_pow, smul_eq_C_mul, map_pow, map_neg, map_one]

/-- the Euler type operator `x^j ∂^(j)`. -/
noncomputable def E (k : Type*) [Field k] (j : ℕ) : Module.End k k[X] :=
  mult (X ^ j) * hasseDeriv j

lemma E_X_pow (j n : ℕ) : E k j (X ^ n) = ((n.choose j : ℕ) : k) • (X ^ n : k[X]) := by
  simp only [E, mul_apply', mult_apply]
  rw [X_pow_eq_monomial n, hasseDeriv_monomial, X_pow_eq_monomial j, monomial_mul_monomial,
    smul_monomial]
  rcases le_or_gt j n with h | h
  · rw [show j + (n - j) = n by omega]
    simp
  · rw [Nat.choose_eq_zero_of_lt h]
    simp

lemma E_sign (j : ℕ) : Commute (signOp k) (E k j) := by
  refine Polynomial.lhom_ext' fun n => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, mul_apply']
  rw [← X_pow_eq_monomial, E_X_pow, map_smul, signOp_X_pow, map_smul, E_X_pow, smul_comm]

lemma E_mem (p r j : ℕ) (hj : j < 2 * p ^ r) : E k j ∈ operators k p r :=
  Algebra.subset_adjoin ⟨E_sign j, Submodule.subset_span ⟨j, X ^ j, hj, rfl⟩⟩

lemma lucas (p : ℕ) (hp : p.Prime) : ∀ (r a : ℕ), (∀ s ≤ r, p ∣ a.choose (p ^ s)) →
    p ^ (r + 1) ∣ a := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro r
  induction r with
  | zero =>
    intro a h
    simpa using h 0 le_rfl
  | succ r ih =>
    intro a h
    have h0 : p ∣ a := by simpa using h 0 (Nat.zero_le _)
    obtain ⟨b, rfl⟩ := h0
    have hb : p ^ (r + 1) ∣ b := by
      apply ih
      intro s hs
      have h1 := h (s + 1) (by omega)
      have h2 : (p * b).choose (p ^ (s + 1)) ≡
          ((p * b) % p).choose (p ^ (s + 1) % p) * ((p * b) / p).choose (p ^ (s + 1) / p) [MOD p] :=
        Choose.choose_modEq_choose_mod_mul_choose_div_nat
      rw [Nat.mul_mod_right, pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel_left _ hp.pos,
        Nat.mul_div_cancel _ hp.pos, Nat.choose_zero_right, one_mul] at h2
      exact (Nat.modEq_zero_iff_dvd.1 (h2.symm.trans (Nat.modEq_zero_iff_dvd.2
        (by rw [pow_succ] at h1; exact h1))))
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left p hb

lemma signOp_coeff (f : k[X]) (n : ℕ) : (signOp k f).coeff n = (-1) ^ n * f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, coeff_add, coeff_add, hf, hg, mul_add]
  | monomial m c =>
    rw [← smul_X_eq_monomial, map_smul, signOp_X_pow, smul_smul, smul_X_eq_monomial,
      coeff_monomial, smul_X_eq_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp

lemma mult_monomial_mul (q m : ℕ) (c : k) :
    mult (monomial (q * m) c) = c • (mult (X ^ q : k[X])) ^ m := by
  have h : (monomial (q * m) c : k[X]) = c • (X ^ q) ^ m := by
    rw [← pow_mul, smul_X_eq_monomial]
  rw [h]
  unfold mult
  rw [map_smul, map_pow]

end OMA.P_mo_403943

open Polynomial OMA.S_mo_403943 OMA.P_mo_403943 in
theorem OMA.solution : type_of% @OMA.S_mo_403943.main := by
  intro k _ p r _ hp T
  have hq2 : (2 : ℕ) ∣ Nat.lcm 2 (p ^ (r + 1)) := Nat.dvd_lcm_left _ _
  have hqq : p ^ (r + 1) ∣ Nat.lcm 2 (p ^ (r + 1)) := Nat.dvd_lcm_right _ _
  constructor
  · rintro ⟨hT, hc⟩
    have hY := comm_Y p r hp T hT
    have hS := comm_sign p r T hT
    -- T commutes with multiplication by X
    have hX : ∀ h : k[X], T (X * h) = X * T h := by
      by_cases h2 : p = 2
      · subst h2
        have hm : mult (X : k[X]) ∈ operators k 2 r := by
          apply mult_mem 2 r hp
          refine LinearMap.ext fun h => ?_
          simp only [mul_apply', mult_apply, signOp_apply, map_mul, aeval_X]
          rw [CharTwo.neg_eq]
        intro h
        have := congrArg (fun A : Module.End k k[X] => A h) (hc _ hm).eq
        simpa only [mul_apply', mult_apply] using this.symm
      · have hodd : Odd (p ^ (r + 1)) := (hp.odd_of_ne_two h2).pow
        obtain ⟨m, hm⟩ := hodd
        have hmem : mult (monomial (2 * m) (1 : k)) ∈ operators k p r :=
          mult_mem p r hp _ (sign_even m 1)
        intro h
        have e1 := congrArg (fun A : Module.End k k[X] => A (X * h)) (hc _ hmem).eq
        have e2 := congrArg (fun A : Module.End k k[X] => A h) hY.eq
        simp only [mul_apply', mult_apply, ← X_pow_eq_monomial] at e1 e2
        have hne : (X ^ (2 * m) : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
        apply mul_left_cancel₀ hne
        rw [e1, ← mul_assoc, ← pow_succ, ← hm, e2, hm, pow_succ]
        ring
    have hpow : ∀ n : ℕ, T (X ^ n) = X ^ n * T 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', hX, ih, mul_assoc]
    have hTf : T = mult (T 1) := by
      refine Polynomial.lhom_ext' fun n => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, mult_apply]
      rw [← X_pow_eq_monomial, hpow, mul_comm]
    refine ⟨T 1, hTf, ?_⟩
    intro a ha
    have hfa : (T 1).coeff a ≠ 0 := mem_support_iff.1 ha
    have hqa : p ^ (r + 1) ∣ a := by
      apply lucas p hp
      intro s hs
      set j := p ^ s with hjdef
      have hjpos : 0 < j := pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
      have hj : j < 2 * p ^ r := by
        have h1 : p ^ s ≤ p ^ r := Nat.pow_le_pow_right hp.pos hs
        have h2 : 0 < p ^ r := pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
        omega
      have e := congrArg (fun A : Module.End k k[X] => A 1) (hc _ (E_mem p r j hj)).eq
      rw [hTf] at e
      simp only [mul_apply', mult_apply, E, mul_one, hasseDeriv_apply_one j hjpos, mul_zero] at e
      rcases lt_or_ge a j with haj | haj
      · rw [Nat.choose_eq_zero_of_lt haj]; exact dvd_zero _
      · have e3 := congrArg (fun P : k[X] => P.coeff ((a - j) + j)) e
        simp only [coeff_X_pow_mul, hasseDeriv_coeff, coeff_zero] at e3
        rw [Nat.sub_add_cancel haj] at e3
        rcases mul_eq_zero.1 e3 with h0 | h0
        · exact (CharP.cast_eq_zero_iff k p _).1 h0
        · exact absurd h0 hfa
    have h2a : 2 ∣ a := by
      by_cases h2 : p = 2
      · subst h2
        exact dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero r)) hqa
      · have e := congrArg (fun A : Module.End k k[X] => A 1) hS.eq
        simp only [mul_apply', signOp_apply, map_one] at e
        have e3 := congrArg (fun P : k[X] => P.coeff a) e
        simp only [← signOp_apply, signOp_coeff] at e3
        by_contra hodd
        have hodd' : Odd a := Nat.odd_iff.2 (by omega)
        rw [hodd'.neg_one_pow] at e3
        have h4 : (2 : k) * (T 1).coeff a = 0 := by linear_combination e3
        rcases mul_eq_zero.1 h4 with h0 | h0
        · have h5 : ((2 : ℕ) : k) = 0 := by exact_mod_cast h0
          have h6 : p ∣ 2 := (CharP.cast_eq_zero_iff k p _).1 h5
          exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h6)
        · exact hfa h0
    exact Nat.lcm_dvd h2a hqa
  · rintro ⟨f, rfl, hf⟩
    have hsum : mult f = ∑ a ∈ f.support, mult (monomial a (f.coeff a)) := by
      conv_lhs => rw [f.as_sum_support]
      unfold mult
      rw [map_sum]
    constructor
    · rw [hsum]
      apply Subalgebra.sum_mem
      intro a ha
      obtain ⟨m, rfl⟩ := dvd_trans hq2 (hf a ha)
      exact mult_mem p r hp _ (sign_even m _)
    · intro S hS
      rw [hsum]
      apply Commute.sum_right
      intro a ha
      obtain ⟨m, rfl⟩ := dvd_trans hqq (hf a ha)
      rw [mult_monomial_mul]
      exact ((comm_Y p r hp S hS).pow_right m).smul_right _
