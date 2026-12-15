import OMAStatements.S_mo_314567
import Mathlib.Tactic

namespace OMA.S_mo_314567.Proof

private lemma sum_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : intSum f n = intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [intSum, intSum, ih (fun i hi => h i (by omega)), h n (by omega)]

private lemma sum_zero (n : Nat) : intSum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [intSum, ih, add_zero]

private lemma telescope (g : Nat → Int) (n : Nat) :
    intSum (fun i => g i - g (i + 1)) n = g 0 - g n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, ih]; omega

private lemma sum_step (f : Nat → Int) (g : Int → Int) (n : Nat)
    (hz : ∀ x < 0, g x = 0)
    (hf : ∀ x : Nat, f x = g x - g ((x : Int) - 2)) :
    intSum (fun i => f (n - 2 * i)) (n / 2 + 1) = g n := by
  let u := fun i : Nat => g ((n : Int) - 2 * i)
  calc
    _ = intSum (fun i => u i - u (i + 1)) (n / 2 + 1) := by
      apply sum_congr
      intro i hi
      dsimp only [u]
      rw [hf, show ((n - 2 * i : Nat) : Int) - 2 = (n : Int) - 2 * ↑(i + 1) by omega,
        show ((n - 2 * i : Nat) : Int) = (n : Int) - 2 * i by omega]
    _ = u 0 - u (n / 2 + 1) := telescope u _
    _ = g n := by
      dsimp only [u]
      rw [hz ((n : Int) - 2 * ↑(n / 2 + 1)) (by omega)]
      simp

private def geom (q : Int) (n : Nat) := intSum (fun i => q ^ i) n

private lemma geom_succ (q : Int) (n : Nat) :
    geom q (n + 1) = geom q n + q ^ n := rfl

private def bound (c : Nat) (x y : Int) : Nat :=
  if (x + y + c) % 2 = 0 then
    (min (min x y) ((x + y - c) / 2) + 1).toNat
  else 0

private def F (q : Int) (c : Nat) (x y : Int) := geom q (bound c x y)

private lemma F_zero (q : Int) (c : Nat) (x y : Int)
    (h : x < 0 ∨ y < 0 ∨ x + y < c ∨ (x + y + c) % 2 ≠ 0) :
    F q c x y = 0 := by
  have e : bound c x y = 0 := by unfold bound; split <;> omega
  unfold F
  rw [e]
  rfl

private lemma invalid (q : Int) (a b c : Nat)
    (h : c > a + b ∨ a > b + c ∨ b > a + c ∨ (a + b + c) % 2 ≠ 0) :
    heckeStratumMul q a b c = 0 := by
  unfold heckeStratumMul
  rw [if_pos h]
  split_ifs <;> omega

private lemma interior (q : Int) (a b c t : Nat)
    (he : a + b = c + 2 * (t + 1)) (ha : t < a) (hb : t < b) :
    heckeStratumMul q a b c =
      (F q c a b - F q c (↑a - 2) b) -
      (F q c a (↑b - 2) - F q c (↑a - 2) (↑b - 2)) := by
  have e00 : bound c a b = t + 1 + 1 := by unfold bound; split <;> omega
  have e10 : bound c (↑a - 2) b = if a = t + 1 then t else t + 1 := by
    unfold bound
    split_ifs <;> omega
  have e01 : bound c a (↑b - 2) = if b = t + 1 then t else t + 1 := by
    unfold bound
    split_ifs <;> omega
  have e11 : bound c (↑a - 2) (↑b - 2) = t := by unfold bound; split <;> omega
  unfold F heckeStratumMul
  rw [e00, e10, e01, e11, if_neg (show a ≠ 0 by omega), if_neg (show b ≠ 0 by omega),
    if_neg (show ¬ (c > a + b ∨ a > b + c ∨ b > a + c ∨ (a + b + c) % 2 ≠ 0) by omega)]
  dsimp only
  rw [show (a + b - c) / 2 = t + 1 by omega, if_neg (Nat.succ_ne_zero t),
    Nat.add_sub_cancel]
  split_ifs <;> first | omega | (simp only [geom_succ, pow_succ]; ring)

private lemma stratum_diff (q : Int) (a b c : Nat) :
    heckeStratumMul q a b c =
      (F q c a b - F q c (↑a - 2) b) -
      (F q c a (↑b - 2) - F q c (↑a - 2) (↑b - 2)) := by
  by_cases h : c > a + b ∨ (a + b + c) % 2 ≠ 0
  · rw [invalid q a b c (by omega), F_zero q c a b (by omega),
      F_zero q c (↑a - 2) b (by omega), F_zero q c a (↑b - 2) (by omega),
      F_zero q c (↑a - 2) (↑b - 2) (by omega)]
    omega
  by_cases ha : a > b + c
  · have e : bound c a b = bound c (↑a - 2) b := by
      unfold bound
      split_ifs <;> omega
    have e' : bound c a (↑b - 2) = bound c (↑a - 2) (↑b - 2) := by
      unfold bound
      split_ifs <;> omega
    rw [invalid q a b c (by omega)]
    simp [F, e, e']
  by_cases hb : b > a + c
  · have e : bound c a b = bound c a (↑b - 2) := by
      unfold bound
      split_ifs <;> omega
    have e' : bound c (↑a - 2) b = bound c (↑a - 2) (↑b - 2) := by
      unfold bound
      split_ifs <;> omega
    rw [invalid q a b c (by omega)]
    simp [F, e, e']
  by_cases hc : c = a + b
  · have e : bound c a b = 1 := by unfold bound; split <;> omega
    have v : heckeStratumMul q a b c = 1 := by
      unfold heckeStratumMul
      dsimp only
      split_ifs <;> omega
    rw [v, F_zero q c (↑a - 2) b (by omega), F_zero q c a (↑b - 2) (by omega),
      F_zero q c (↑a - 2) (↑b - 2) (by omega)]
    simp [F, e, geom, intSum]
  exact interior q a b c ((a + b - c) / 2 - 1) (by omega) (by omega) (by omega)

private lemma cutoff (q : Int) (m n : Nat) (h : m ≤ n) :
    intSum (fun k => if k < m then q ^ k else 0) n = geom q m := by
  induction n, h using Nat.le_induction with
  | base =>
    unfold geom
    exact sum_congr (fun i hi => if_pos hi)
  | succ n hn ih =>
    rw [intSum, ih, if_neg (by omega), add_zero]

private lemma part1 (q : Int) (a b c : Nat) :
    icBallConv q a b c =
      intSum (fun k => q ^ k * icTraceCoeff (a + b - 2 * k) c) (min a b + 1) := by
  trans F q c a b
  · unfold icBallConv
    apply sum_step (fun x => intSum (fun j => heckeStratumMul q x (b - 2 * j) c) (b / 2 + 1))
      (fun x => F q c x b) a (fun x hx => F_zero q c x b (.inl hx))
    intro x
    apply sum_step (fun y => heckeStratumMul q x y c) (fun y => F q c x y - F q c (↑x - 2) y) b
    · intro y hy
      rw [F_zero q c x y (by omega), F_zero q c (↑x - 2) y (by omega), sub_zero]
    · exact fun y => stratum_diff q x y c
  · unfold F
    rw [← cutoff q (bound c a b) (min a b + 1) (by unfold bound; split <;> omega)]
    apply sum_congr
    intro k hk
    have e : k < bound c a b ↔
        c ≤ a + b - 2 * k ∧ (a + b - 2 * k + c) % 2 = 0 := by
      unfold bound
      split <;> omega
    simp only [icTraceCoeff, e, mul_ite, mul_one, mul_zero]

private lemma count (N : Nat) (L U : Int) :
    intSum (fun j => if L ≤ (j : Int) ∧ (j : Int) ≤ U then 1 else 0) N =
      max 0 (min (N : Int) (U + 1) - max 0 L) := by
  induction N with
  | zero => rw [intSum]; omega
  | succ N ih =>
    rw [intSum, ih]
    split <;> omega

private lemma part2 (a b : Nat) (n : Int) :
    satakeCharMul a b n =
      intSum (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1) := by
  unfold satakeCharMul
  by_cases h : (n + a + b) % 2 = 0
  · let L : Int := (n + a - b) / 2
    let U : Int := (n + a + b) / 2
    let V : Int := min ((↑a + ↑b - n) / 2) U
    have left :
        intSum (fun j => satakeChar b (n - (2 * (j : Int) - a))) (a + 1) =
        intSum (fun j => if L ≤ (j : Int) ∧ (j : Int) ≤ U then 1 else 0) (a + 1) := by
      apply sum_congr
      intro j _
      unfold satakeChar L U
      split_ifs <;> omega
    have right :
        intSum (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1) =
        intSum (fun k => if (0 : Int) ≤ k ∧ (k : Int) ≤ V then 1 else 0) (min a b + 1) := by
      apply sum_congr
      intro k hk
      have hk' : 2 * k ≤ a + b := by omega
      unfold satakeChar V U
      split_ifs <;> omega
    rw [left, right, count, count]
    unfold L V U
    omega
  · trans (0 : Int)
    · rw [← sum_zero (a + 1)]
      apply sum_congr
      intro j _
      unfold satakeChar
      exact if_neg (by omega)
    · symm
      rw [← sum_zero (min a b + 1)]
      apply sum_congr
      intro k hk
      have hk' : 2 * k ≤ a + b := by omega
      unfold satakeChar
      exact if_neg (by omega)

private lemma top_coeff (m : Nat → Int) (N : Nat) :
    intSum (fun c => m c * satakeChar c N) (N + 1) = m N := by
  have hz : intSum (fun c => m c * satakeChar c N) N = 0 := by
    rw [← sum_zero N]
    apply sum_congr
    intro c hc
    unfold satakeChar
    rw [if_neg (by omega), mul_zero]
  rw [intSum, hz]
  unfold satakeChar
  rw [if_pos (by omega), mul_one, zero_add]

private lemma part3 (N : Nat) (m₁ m₂ : Nat → Int)
    (h : ∀ n : Int,
      intSum (fun c => m₁ c * satakeChar c n) (N + 1) =
      intSum (fun c => m₂ c * satakeChar c n) (N + 1)) :
    ∀ c : Nat, c ≤ N → m₁ c = m₂ c := by
  induction N with
  | zero =>
    intro c hc
    rw [show c = 0 by omega, ← top_coeff m₁ 0, ← top_coeff m₂ 0]
    exact h 0
  | succ N ih =>
    have ht := h (↑(N + 1 : Nat))
    rw [top_coeff, top_coeff] at ht
    intro c hc
    by_cases he : c = N + 1
    · rw [he, ht]
    apply ih _ c (by omega)
    intro n
    have hn := h n
    simp only [intSum, ht] at hn
    exact add_right_cancel hn

end OMA.S_mo_314567.Proof

theorem OMA.solution : type_of% @OMA.S_mo_314567.main :=
  ⟨OMA.S_mo_314567.Proof.part1,
   OMA.S_mo_314567.Proof.part2,
   OMA.S_mo_314567.Proof.part3⟩
