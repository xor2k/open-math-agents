import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R2
import Mathlib

/-! Unitary divisor sums are multiplicative over coprime factors, and the sum for a prime
power `q ^ e` is `q ^ e + 1`; hence `q ^ e + 1` divides `2 n` when `q ^ e ∥ n`. -/

namespace OMA.Aux1052

/-- Sum of the unitary divisors of `n`. -/
def S (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d

theorem S_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    S (a * b) = S a * S b := by
  unfold S
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨⟨hxa, -⟩, hx⟩, ⟨⟨hyb, -⟩, hy⟩⟩ := h
    have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hxa ha
    have hypos : 0 < y := Nat.pos_of_dvd_of_pos hyb hb
    refine ⟨⟨Nat.mul_dvd_mul hxa hyb, by positivity⟩, ?_⟩
    rw [← Nat.div_mul_div_comm hxa hyb]
    have h1 : x.Coprime (b / y) :=
      Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hyb) (Nat.Coprime.coprime_dvd_left hxa hab)
    have h2 : y.Coprime (a / x) :=
      Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hxa)
        (Nat.Coprime.coprime_dvd_left hyb hab.symm)
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_left hx h2) (Nat.Coprime.mul_left h1 hy)
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' he
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at h h'
    simp only at he
    have key : ∀ x y x' y' : ℕ, x ∣ a → y ∣ b → x' ∣ a → y' ∣ b → x * y = x' * y' → x = x' := by
      intro x y x' y' hx hy hx' hy' e
      have c1 : y.Coprime a := Nat.Coprime.coprime_dvd_left hy hab.symm
      have c2 : y'.Coprime a := Nat.Coprime.coprime_dvd_left hy' hab.symm
      have e1 : Nat.gcd (x * y) a = x := by
        rw [Nat.Coprime.gcd_mul_right_cancel x c1]; exact Nat.gcd_eq_left hx
      have e2 : Nat.gcd (x' * y') a = x' := by
        rw [Nat.Coprime.gcd_mul_right_cancel x' c2]; exact Nat.gcd_eq_left hx'
      rw [← e1, ← e2, e]
    have key' : ∀ x y x' y' : ℕ, x ∣ a → y ∣ b → x' ∣ a → y' ∣ b → x * y = x' * y' → y = y' := by
      intro x y x' y' hx hy hx' hy' e
      have c1 : x.Coprime b := Nat.Coprime.coprime_dvd_left hx hab
      have c2 : x'.Coprime b := Nat.Coprime.coprime_dvd_left hx' hab
      have e1 : Nat.gcd (y * x) b = y := by
        rw [Nat.Coprime.gcd_mul_right_cancel y c1]; exact Nat.gcd_eq_left hy
      have e2 : Nat.gcd (y' * x') b = y' := by
        rw [Nat.Coprime.gcd_mul_right_cancel y' c2]; exact Nat.gcd_eq_left hy'
      rw [← e1, ← e2, mul_comm y x, mul_comm y' x', e]
    have := key x y x' y' h.1.1.1 h.2.1.1 h'.1.1.1 h'.2.1.1 he
    have := key' x y x' y' h.1.1.1 h.2.1.1 h'.1.1.1 h'.2.1.1 he
    simp_all
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdab, hab0⟩, hcop⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdab (by positivity)
    have hgd : Nat.gcd d (a * b) = d := Nat.gcd_eq_left hdab
    rw [Nat.Coprime.gcd_mul d hab] at hgd
    set x := Nat.gcd d a with hx
    set y := Nat.gcd d b with hy
    have hxa : x ∣ a := Nat.gcd_dvd_right d a
    have hyb : y ∣ b := Nat.gcd_dvd_right d b
    have hxd : x ∣ d := Nat.gcd_dvd_left d a
    have hyd : y ∣ d := Nat.gcd_dvd_left d b
    have hq : (a * b) / d = (a / x) * (b / y) := by
      rw [Nat.div_mul_div_comm hxa hyb, hgd]
    refine ⟨(x, y), ?_, hgd⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    rw [hq] at hcop
    exact ⟨⟨⟨hxa, ha.ne'⟩, Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl)
        (Nat.Coprime.coprime_dvd_left hxd hcop)⟩,
      ⟨⟨hyb, hb.ne'⟩, Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl)
        (Nat.Coprime.coprime_dvd_left hyd hcop)⟩⟩
  · intros; rfl

theorem S_prime_pow {q e : ℕ} (hq : q.Prime) (he : 0 < e) : S (q ^ e) = 1 + q ^ e := by
  unfold S
  have hne : (1 : ℕ) ≠ q ^ e := by
    have := Nat.one_lt_pow he.ne' hq.one_lt
    omega
  have : (q ^ e).divisors.filter (fun d => d.Coprime (q ^ e / d)) = {1, q ^ e} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hq).1 hd
      by_contra hcon
      push_neg at hcon
      have hi0 : i ≠ 0 := fun h => hcon.1 (by simp [h])
      have hie : i ≠ e := fun h => hcon.2 (by simp [h])
      have h1 : q ^ e / q ^ i = q ^ (e - i) := Nat.pow_div hi hq.pos
      rw [h1] at hc
      have : q ∣ Nat.gcd (q ^ i) (q ^ (e - i)) :=
        Nat.dvd_gcd (dvd_pow_self q hi0) (dvd_pow_self q (by omega))
      rw [hc] at this
      exact hq.one_lt.ne' (Nat.dvd_one.1 this)
    · rintro (rfl | rfl)
      · simp [hq.ne_zero]
      · refine ⟨⟨dvd_rfl, (pow_pos hq.pos e).ne'⟩, ?_⟩
        rw [Nat.div_self (pow_pos hq.pos e)]; exact Nat.coprime_one_right _
  rw [this, Finset.sum_pair hne]

end OMA.Aux1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R2.H2 := by
  intro n q p hn hq hqn hp hp2 hpd
  have hn0 : 0 < n := hn.2
  have hSn : OMA.Aux1052.S n = 2 * n := by
    have h1 := hn.1
    unfold Erdos1052.properUnitaryDivisors at h1
    have hs : n.divisors.filter (fun d => d.Coprime (n / d)) =
        insert n (Finset.filter (fun d => d ∣ n ∧ d.Coprime (n / d)) (Finset.Ico 1 n)) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hd, -⟩, hc⟩
        have := Nat.pos_of_dvd_of_pos hd hn0
        have := Nat.le_of_dvd hn0 hd
        rcases this.lt_or_eq with h | h
        · right; exact ⟨⟨by omega, h⟩, hd, hc⟩
        · left; exact h
      · rintro (rfl | ⟨-, hd, hc⟩)
        · refine ⟨⟨dvd_rfl, hn0.ne'⟩, ?_⟩
          rw [Nat.div_self hn0]; exact Nat.coprime_one_right _
        · exact ⟨⟨hd, hn0.ne'⟩, hc⟩
    unfold OMA.Aux1052.S
    rw [hs, Finset.sum_insert]
    · rw [h1]; ring
    · simp
  have he : 0 < n.factorization q := hq.factorization_pos_of_dvd hn0.ne' hqn
  have hmul := Nat.ordProj_mul_ordCompl_eq_self n q
  have hcop : (q ^ (n.factorization q)).Coprime (n / q ^ (n.factorization q)) :=
    (Nat.coprime_ordCompl hq hn0.ne').pow_left _
  have hm0 : 0 < n / q ^ (n.factorization q) := Nat.ordCompl_pos q hn0.ne'
  have hpos : 0 < q ^ (n.factorization q) := by have := hq.pos; positivity
  have hS := OMA.Aux1052.S_mul hpos hm0 hcop
  rw [hmul, OMA.Aux1052.S_prime_pow hq he] at hS
  have hdvd : q ^ (n.factorization q) + 1 ∣ 2 * n := by
    rw [← hSn, hS, add_comm]; exact Dvd.intro _ rfl
  have : p ∣ 2 * n := dvd_trans hpd hdvd
  rcases (Nat.Prime.dvd_mul hp).1 this with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h) hp2
  · exact h
