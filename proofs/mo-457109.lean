import OMAStatements.S_mo_457109
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel

namespace OMA.S_mo_457109.Solution

private lemma arith_zero_one (d : Nat → Nat) (hd : IsArithDeriv d) :
    d 0 = 0 ∧ d 1 = 0 := by
  constructor
  · simpa using hd 0 0
  · have h := hd 1 1
    simp only [Nat.mul_one, Nat.one_mul] at h
    omega

private def derivOf (f : Nat → Nat) (n : Nat) : Nat :=
  (n.primeFactorsList.map (fun p => (n / p) * f p)).sum

private lemma sum_map_mul_right (l : List Nat) (g : Nat → Nat) (c : Nat) :
    (l.map (fun p => g p * c)).sum = (l.map g).sum * c := by
  induction l with
  | nil => simp
  | cons p ps ih => simp [ih, Nat.add_mul]

private lemma sum_map_mul_left (l : List Nat) (g : Nat → Nat) (c : Nat) :
    (l.map (fun p => c * g p)).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons p ps ih => simp [ih, Nat.mul_add]

private lemma derivOf_leibniz (f : Nat → Nat) : IsArithDeriv (derivOf f) := by
  intro a b
  by_cases ha : a = 0
  · subst ha
    simp [derivOf]
  by_cases hb : b = 0
  · subst hb
    simp [derivOf]
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  have ha_map :
      (a.primeFactorsList.map (fun p => (a * b / p) * f p)) =
        a.primeFactorsList.map (fun p => ((a / p) * f p) * b) := by
    refine List.map_congr_left ?_
    intro p hp
    have hdvd : p ∣ a := Nat.dvd_of_mem_primeFactorsList hp
    rw [← Nat.div_mul_right_comm hdvd b, Nat.mul_right_comm]
  have hb_map :
      (b.primeFactorsList.map (fun p => (a * b / p) * f p)) =
        b.primeFactorsList.map (fun p => a * ((b / p) * f p)) := by
    refine List.map_congr_left ?_
    intro p hp
    have hdvd : p ∣ b := Nat.dvd_of_mem_primeFactorsList hp
    rw [Nat.mul_div_assoc a hdvd, Nat.mul_assoc]
  unfold derivOf
  rw [(hperm.map _).sum_eq, List.map_append, List.sum_append, ha_map, hb_map,
    sum_map_mul_right, sum_map_mul_left, Nat.add_comm]

private lemma derivOf_prime (f : Nat → Nat) {p : Nat} (hp : p.Prime) :
    derivOf f p = f p := by
  simp [derivOf, Nat.primeFactorsList_prime hp, Nat.div_self hp.pos]

private lemma arith_eq_of_prime_eq {d₁ d₂ : Nat → Nat}
    (h₁ : IsArithDeriv d₁) (h₂ : IsArithDeriv d₂)
    (hprime : ∀ p : Nat, p.Prime → d₁ p = d₂ p) (n : Nat) :
    d₁ n = d₂ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [(arith_zero_one d₁ h₁).1, (arith_zero_one d₂ h₂).1]
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [(arith_zero_one d₁ h₁).2, (arith_zero_one d₂ h₂).2]
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hdiv : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    calc
      d₁ n = d₁ (p * (n / p)) := by rw [hmul]
      _ = p * d₁ (n / p) + d₁ p * (n / p) := h₁ p (n / p)
      _ = p * d₂ (n / p) + d₂ p * (n / p) := by
        rw [ih (n / p) hdiv, hprime p hp]
      _ = d₂ (p * (n / p)) := (h₂ p (n / p)).symm
      _ = d₂ n := by rw [hmul]

private lemma ring_zero_one {R : Type _} [Ring R] (D : R → R)
    (h₁ : D 1 = D 1 + D 1) (h₀ : D 0 = 0) : D 1 = 0 ∧ D 0 = 0 := by
  refine ⟨add_left_cancel (a := D 1) ?_, h₀⟩
  simpa only [add_zero] using h₁.symm

private def e11 : Mat2Z := ⟨1, 0, 0, 0⟩

private def e12 : Mat2Z := ⟨0, 1, 0, 0⟩

private def e21 : Mat2Z := ⟨0, 0, 1, 0⟩

private def innerE11 (x : Mat2Z) : Mat2Z := e11 * x - x * e11

private lemma inner_witness :
    IsRingDeriv innerE11 ∧
    (∀ x y : Mat2Z, innerE11 (x + y) = innerE11 x + innerE11 y) ∧
    ¬ IsLeftDeriv innerE11 ∧ ¬ IsRightDeriv innerE11 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    simp only [innerE11, mul_sub, sub_mul, mul_assoc]
    abel
  · intro a b
    simp only [innerE11, mul_add, add_mul]
    abel
  · intro h
    have h₁ := congrArg Mat2Z.a11 (h e12 e21)
    change (0 : Int) = -1 at h₁
    omega
  · intro h
    have h₁ := congrArg Mat2Z.a11 (h e12 e21)
    change (0 : Int) = 1 at h₁
    omega

end OMA.S_mo_457109.Solution

open OMA.S_mo_457109 OMA.S_mo_457109.Solution in
theorem OMA.solution : type_of% @OMA.S_mo_457109.main := by
  refine ⟨arith_zero_one, ?_, ?_, ?_, ?_, ⟨innerE11, inner_witness⟩, ?_⟩
  · intro f
    refine ⟨derivOf f, ⟨derivOf_leibniz f, fun _ hp => derivOf_prime f hp⟩, ?_⟩
    rintro d ⟨hd, hdp⟩
    funext n
    exact arith_eq_of_prime_eq hd (derivOf_leibniz f)
      (fun p hp => (hdp p hp).trans (derivOf_prime f hp).symm) n
  · intro d hd hadd n
    obtain ⟨h₀, h₁⟩ := arith_zero_one d hd
    induction n with
    | zero => exact h₀
    | succ k ih => rw [hadd k 1, ih, h₁]
  · intro R _ D
    refine ⟨?_, ?_, ?_⟩
    all_goals
      intro hD
      exact ring_zero_one D (by simpa using hD 1 1) (by simpa using hD 0 0)
  · intro R _ D
    constructor
    · constructor
      · intro h a b
        rw [h a b, mul_comm (D a) b]
      · intro h a b
        rw [h a b, mul_comm b (D a)]
    · constructor
      · intro h a b
        rw [h a b, add_comm (a * D b), mul_comm a (D b)]
      · intro h a b
        rw [h a b, mul_comm (D b) a, add_comm (D a * b)]
  · intro N D hD
    have h₁ : D N.one = N.zero := by
      have h := hD N.one N.one
      rw [N.mul_one, N.one_mul, N.mul_one] at h
      calc
        D N.one = N.add N.zero (D N.one) := (N.zero_add _).symm
        _ = N.add (N.add (N.neg (D N.one)) (D N.one)) (D N.one) := by
          rw [N.neg_add_cancel]
        _ = N.add (N.neg (D N.one)) (N.add (D N.one) (D N.one)) := N.add_assoc _ _ _
        _ = N.add (N.neg (D N.one)) (D N.one) := by rw [← h]
        _ = N.zero := N.neg_add_cancel _
    have h₀ : D N.zero = N.zero := by
      have h := hD N.zero N.zero
      rw [N.mul_zero, N.zero_mul, N.mul_zero, N.add_zero] at h
      exact h
    refine ⟨h₁, h₀, ?_⟩
    intro hadd n
    induction n with
    | zero => exact h₀
    | succ k ih =>
      change D (N.add (nearNatCast N k) N.one) = N.zero
      rw [hadd, ih, h₁, N.add_zero]
