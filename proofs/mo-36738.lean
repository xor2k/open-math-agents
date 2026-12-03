import OMAStatements.S_mo_36738
import Mathlib

open OMA.S_mo_36738

lemma mul_div_self_left_pos (p q : ℕ) (hp : 0 < p) : p * q / p = q := by
  simp [hp]

lemma eq_of_mul_eq_mul_left_pos {p x y : ℕ} (hp : 0 < p) (h : p * x = p * y) : x = y :=
  (mul_div_self_left_pos p x hp).symm.trans ((congrArg (· / p) h).trans (mul_div_self_left_pos p y hp))

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hn1 : n ≠ 1 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  rcases Nat.minFac_dvd n with ⟨q, hq⟩
  have hdiv : n / n.minFac = q :=
    (congrArg (· / n.minFac) hq).trans (mul_div_self_left_pos n.minFac q hp.pos)
  rw [hdiv]
  constructor
  · rintro (hn_prime | ⟨a, b, ha, hb, hab⟩)
    · have hpn : n.minFac = n := (Nat.prime_dvd_prime_iff_eq hp hn_prime).mp ⟨q, hq⟩
      have hmul : n.minFac * q = n.minFac * 1 :=
        hq.symm.trans (hpn.symm.trans (Nat.mul_one n.minFac).symm)
      exact Or.inl (eq_of_mul_eq_mul_left_pos hp.pos hmul)
    · have hdvd_ab : n.minFac ∣ a * b := ⟨q, hab.symm.trans hq⟩
      rcases hp.dvd_mul.mp hdvd_ab with hpa | hpb
      · have hpa_eq : n.minFac = a := (Nat.prime_dvd_prime_iff_eq hp ha).mp hpa
        have hmul : n.minFac * q = n.minFac * b :=
          hq.symm.trans (hab.trans (congrArg (· * b) hpa_eq.symm))
        have hqb : q = b := eq_of_mul_eq_mul_left_pos hp.pos hmul
        rw [hqb]
        exact Or.inr hb
      · have hpb_eq : n.minFac = b := (Nat.prime_dvd_prime_iff_eq hp hb).mp hpb
        have hmul : n.minFac * q = n.minFac * a :=
          hq.symm.trans (hab.trans ((Nat.mul_comm a b).trans (congrArg (· * a) hpb_eq.symm)))
        have hqa : q = a := eq_of_mul_eq_mul_left_pos hp.pos hmul
        rw [hqa]
        exact Or.inr ha
  · rintro (hq1 | hq_prime)
    · have hn_eq : n = n.minFac :=
        hq.trans ((congrArg (n.minFac * ·) hq1).trans (Nat.mul_one n.minFac))
      rw [← hn_eq] at hp
      exact Or.inl hp
    · exact Or.inr ⟨n.minFac, q, hp, hq_prime, hq⟩
