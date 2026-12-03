import OMAStatements.S_oeis_a372283
import Mathlib

open OMA.S_oeis_a372283

namespace A372283Proof

lemma oddPart_stable (f g n : ℕ) (hn : 0 < n)
    (hf : n ≤ f) (hg : n ≤ g) : oddPart f n = oddPart g n := by
  induction f generalizing g n with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      by_cases he : n % 2 = 0
      · simp only [oddPart, if_pos he]
        exact ih g (n / 2) (by omega) (by omega) (by omega)
      · simp only [oddPart, if_neg he]

lemma oddPart_spec (f n : ℕ) (hn : 0 < n) (hf : n ≤ f) :
    oddPart f n % 2 = 1 ∧ ∃ j : ℕ, C^[j] n = oddPart f n := by
  induction f generalizing n with
  | zero => omega
  | succ f ih =>
    by_cases he : n % 2 = 0
    · have hc : C n = n / 2 := by simp only [C, if_pos he]
      obtain ⟨ho, j, hj⟩ := ih (n / 2) (by omega) (by omega)
      simp only [oddPart, if_pos he]
      refine ⟨ho, j.succ, ?_⟩
      rw [Function.iterate_succ_apply, hc]
      exact hj
    · simp only [oddPart, if_neg he]
      exact ⟨by omega, 0, rfl⟩

def stripTwos (n : ℕ) : ℕ := oddPart n n

lemma stripTwos_of_odd (n : ℕ) (he : n % 2 ≠ 0) : stripTwos n = n := by
  cases n with
  | zero => rfl
  | succ n => simp only [stripTwos, oddPart, if_neg he]

lemma stripTwos_step_even (n : ℕ) (hn : 0 < n) (he : n % 2 = 0) :
    stripTwos (C n) = stripTwos n := by
  cases n with
  | zero => omega
  | succ n =>
    have hc : C n.succ = n.succ / 2 := by simp only [C, if_pos he]
    rw [hc]
    change oddPart (n.succ / 2) (n.succ / 2) = oddPart n.succ n.succ
    calc
      _ = oddPart n (n.succ / 2) :=
        oddPart_stable (n.succ / 2) n (n.succ / 2) (by omega) (by omega) (by omega)
      _ = _ := by simp only [oddPart, if_pos he]

lemma c_pos {n : ℕ} (hn : 0 < n) : 0 < C n := by
  unfold C
  split <;> omega

lemma stripTwos_reaches_one (j n : ℕ) (hn : 0 < n) (hj : C^[j] n = 1) :
    ∃ t : ℕ, R^[t] (stripTwos n) = 1 := by
  induction j generalizing n with
  | zero =>
    change n = 1 at hj
    subst n
    exact ⟨0, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply] at hj
    obtain ⟨t, ht⟩ := ih (C n) (c_pos hn) hj
    by_cases he : n % 2 = 0
    · exact ⟨t, by simpa only [stripTwos_step_even n hn he] using ht⟩
    · have hstep : stripTwos (C n) = R (stripTwos n) := by
        rw [stripTwos_of_odd n he]
        simp only [C, if_neg he, stripTwos, R]
      refine ⟨t.succ, ?_⟩
      rw [Function.iterate_succ_apply, ← hstep]
      exact ht

lemma r_step (n : ℕ) (hn : n % 2 = 1) :
    R n % 2 = 1 ∧ ∃ j : ℕ, C^[j] n = R n := by
  have he : n % 2 ≠ 0 := by omega
  have hc : C n = 3 * n + 1 := by simp only [C, if_neg he]
  obtain ⟨ho, j, hj⟩ :=
    oddPart_spec (3 * n + 1) (3 * n + 1) (by omega) (Nat.le_refl _)
  refine ⟨ho, j.succ, ?_⟩
  rw [Function.iterate_succ_apply, hc]
  exact hj

lemma r_iterate (t n : ℕ) (hn : n % 2 = 1) :
    ∃ j : ℕ, C^[j] n = R^[t] n := by
  induction t generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨ho, j, hj⟩ := r_step n hn
    obtain ⟨k, hk⟩ := ih (R n) ho
    refine ⟨k + j, ?_⟩
    rw [Function.iterate_add_apply, hj, Function.iterate_succ_apply]
    exact hk

end A372283Proof

open A372283Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372283.main := by
  constructor
  · intro h k hk
    have hb : 0 < 2 * k - 1 := by omega
    have ho : (2 * k - 1) % 2 ≠ 0 := by omega
    obtain ⟨j, hj⟩ := h (2 * k - 1) hb
    obtain ⟨t, ht⟩ := stripTwos_reaches_one j (2 * k - 1) hb hj
    rw [stripTwos_of_odd _ ho] at ht
    refine ⟨t + 1, by omega, ?_⟩
    have hindex : t + 1 - 1 = t := by omega
    simpa only [A, hindex] using ht
  · intro h m hm
    obtain ⟨ho, j, hj⟩ := oddPart_spec m m hm (Nat.le_refl m)
    let p := oddPart m m
    change p % 2 = 1 at ho
    change C^[j] m = p at hj
    let k := p / 2 + 1
    have hk : 0 < k := by
      change 0 < p / 2 + 1
      omega
    have hb : 2 * k - 1 = p := by
      change 2 * (p / 2 + 1) - 1 = p
      omega
    obtain ⟨n, _, ha⟩ := h k hk
    change R^[n - 1] (2 * k - 1) = 1 at ha
    rw [hb] at ha
    obtain ⟨t, ht⟩ := r_iterate (n - 1) p ho
    refine ⟨t + j, ?_⟩
    rw [Function.iterate_add_apply, hj, ht, ha]
