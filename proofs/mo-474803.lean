import OMAStatements.S_mo_474803
import Mathlib

open OMA.S_mo_474803

namespace WeightRecovery

lemma valuation {p : ℕ} (hp : 2 ≤ p) (m fuel : ℕ) (h : m ≤ fuel) :
    padicLogAux p fuel (p ^ m) = m := by
  induction m generalizing fuel with
  | zero =>
    cases fuel with
    | zero => rfl
    | succ n =>
      rw [pow_zero, padicLogAux, Nat.mod_eq_of_lt (show 1 < p from hp)]
      simp
  | succ m ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have hpos : 0 < p := by omega
      rw [pow_succ', padicLogAux, if_pos ⟨hp, by positivity, Nat.mul_mod_right _ _⟩,
        Nat.mul_div_cancel_left _ hpos, ih n (by omega)]
      omega

variable {p k : ℕ} {c : ℤ} {f : ℕ → ℤ}

lemma square (hp : 2 ≤ p) (hf : f 1 = 1)
    (he : ∀ n, heckeOp p k c f n = f p * f n) :
    f p * f p - f (p * p) = c * ↑(p ^ (k - 1) : ℕ) := by
  have e := he p
  rw [heckeOp, if_pos (dvd_refl p), Nat.div_self (by omega), hf, mul_one] at e
  exact sub_eq_of_eq_add (by rw [add_comm, e])

lemma good (hp : 2 ≤ p) (hk : 1 ≤ k) (hc : c = 1 ∨ c = -1)
    (hf : f 1 = 1) (he : ∀ n, heckeOp p k c f n = f p * f n) :
    f p * f p - f (p * p) ≠ 0 ∧ recoverWeight p (f p) (f (p * p)) = k := by
  have ha : (f p * f p - f (p * p)).natAbs = p ^ (k - 1) := by
    rw [square hp hf he]
    rcases hc with rfl | rfl <;> simp
  constructor
  · intro h
    rw [h, Int.natAbs_zero] at ha
    exact (ne_of_gt (by positivity : 0 < p ^ (k - 1))) ha.symm
  · rw [recoverWeight, ha, padicLog, valuation hp _ _ (Nat.lt_pow_self hp).le]
    omega

end WeightRecovery

open WeightRecovery

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_474803.main := by
  refine ⟨?_, ⟨fun _ _ _ _ => good, ?_⟩, ?_⟩
  · intro p k c f hp hf he
    have hs := square hp hf he
    have hr (m : ℕ) : f (p ^ (m + 2)) =
        f p * f (p ^ (m + 1)) - c * ↑(p ^ (k - 1) : ℕ) * f (p ^ m) := by
      have e := he (p ^ (m + 1))
      have hd : p ∣ p ^ (m + 1) := ⟨p ^ m, pow_succ' p m⟩
      have hq : p ^ (m + 1) / p = p ^ m := by
        rw [pow_succ', Nat.mul_div_cancel_left _ (by omega)]
      rw [heckeOp, if_pos hd, hq] at e
      rw [pow_succ' p (m + 1)]
      exact eq_sub_of_add_eq e
    refine ⟨hs, hr, ?_, ?_⟩
    · intro m
      induction m with
      | zero => simpa [pow_two, hf] using hs
      | succ m ih =>
        rw [pow_succ (c * _) (m + 1), ← ih, hr (m + 1)]
        linear_combination f (p ^ (m + 2)) * hr m
    · intro hc
      subst c
      refine ⟨by simpa using hs, ?_⟩
      intro m
      induction m with
      | zero => simp [hf]
      | succ m ih =>
        rw [pow_succ' p, pow_succ' (f p), ← ih]
        simpa [heckeOp] using he (p ^ m)
  · intro p k l c d f g hp hk hl hc hd hf hg he hj h1 h2
    have hw := (good hp hk hc hf he).2
    rw [h1, h2, (good hp hl hd hg hj).2] at hw
    subst l
    have h := square hp hf he
    rw [h1, h2, square hp hg hj] at h
    exact ⟨rfl, mul_right_cancel₀ (by positivity) h.symm⟩
  · decide +kernel
