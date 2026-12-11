import OMAStatements.S_mo_63324
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

namespace OMA.S_mo_63324.Proof

private theorem tri_succ (a : Nat) : tri (a + 1) = tri a + (a + 1) := by
  unfold tri
  have h : (a + 1) * (a + 1 + 1) = a * (a + 1) + 2 * (a + 1) := by ring
  rw [h]
  omega

private theorem le_tri (a : Nat) : a ≤ tri a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [tri_succ]; omega

private theorem tri_add_mul (a b : Nat) : tri a + tri b + a * b = tri (a + b) := by
  induction b with
  | zero => simp [tri]
  | succ b ih =>
    rw [← Nat.add_assoc a b 1, tri_succ (a + b), tri_succ b, Nat.mul_succ]
    omega

private theorem sum_congr {f g : Nat → Nat} {m : Nat}
    (h : ∀ k, k < m → f k = g k) : natSum f m = natSum g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

private theorem sum_zero {f : Nat → Nat} {m : Nat} (h : ∀ k, k < m → f k = 0) :
    natSum f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [natSum, ih (fun k hk => h k (by omega)), h m (by omega), Nat.add_zero]

private theorem sum_le_len (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    natSum f a ≤ natSum f b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => simp only [natSum]; omega

private theorem sum_initial (m : Nat) : natSum (fun j => j + 1) m = tri m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [natSum, ih, tri_succ]

private theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  rw [← sum_initial a, ← sum_initial b]
  exact sum_le_len _ h

private theorem sum_tri_bounds (f : Nat → Nat) (m : Nat) :
    natSum f m ≤ natSum (fun k => tri (f k)) m ∧
      natSum (fun k => tri (f k)) m ≤ tri (natSum f m) := by
  induction m with
  | zero => simp [natSum, tri]
  | succ m ih =>
    simp only [natSum]
    have hlo := le_tri (f m)
    have hhi := tri_add_mul (natSum f m) (f m)
    constructor <;> omega

private theorem telescope (g : Nat → Nat) (m : Nat)
    (h : ∀ k, g (k + 1) ≤ g k) :
    natSum (fun k => g k - g (k + 1)) m + g m = g 0 := by
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
    simp only [natSum]
    have hstep := h m
    omega

private theorem get_zero (T : List Nat) {j : Nat} (h : T.length ≤ j) :
    hsGet T j = 0 :=
  List.getD_eq_default T 0 h

private theorem sum_get (T : List Nat) : ∀ m,
    natSum (hsGet T) (m + 1) = hsGet T 0 + natSum (fun j => hsGet T (j + 1)) m := by
  intro m
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
    change natSum (hsGet T) (m + 1) + hsGet T (m + 1) =
      hsGet T 0 + (natSum (fun j => hsGet T (j + 1)) m + hsGet T (m + 1))
    rw [ih, Nat.add_assoc]

private theorem colength_sum (T : List Nat) :
    hsColength T = natSum (hsGet T) T.length := by
  induction T with
  | nil => rfl
  | cons x xs ih =>
    rw [hsColength, List.length_cons, sum_get, ih]
    rfl

private theorem order_le_length {T : List Nat} {d : Nat} (h : ValidHS T d) :
    d ≤ T.length := by
  have hd := h.1
  by_contra hn
  have hz := get_zero T (j := d - 1) (by omega)
  have he := h.2.1 (d - 1) (by omega)
  omega

private theorem colength_lower {T : List Nat} {d : Nat} (h : ValidHS T d) :
    tri d ≤ hsColength T := by
  rw [colength_sum, ← sum_initial]
  have he : natSum (hsGet T) d = natSum (fun j => j + 1) d := sum_congr h.2.1
  rw [← he]
  exact sum_le_len _ (order_le_length h)

private theorem jump_sum {T : List Nat} {d : Nat} (h : ValidHS T d) :
    natSum (fun k => hsJump T (d + k)) (T.length + 1 - d) = d := by
  have hd := h.1
  have hlen := order_le_length h
  let g : Nat → Nat := fun k => hsGet T (d - 1 + k)
  have hs : ∀ k, g (k + 1) ≤ g k := by
    intro k
    change hsGet T (d - 1 + (k + 1)) ≤ hsGet T (d - 1 + k)
    cases k with
    | zero =>
      rw [show d - 1 + (0 + 1) = d by omega, Nat.add_zero,
        h.2.1 (d - 1) (by omega)]
      have hb := h.2.2.1
      omega
    | succ k =>
      rw [← Nat.add_assoc]
      exact h.2.2.2.1 _ (by omega)
  have hstart : g 0 = d := by
    change hsGet T (d - 1 + 0) = d
    rw [Nat.add_zero, h.2.1 (d - 1) (by omega)]
    omega
  have hend : g (T.length + 1 - d) = 0 := get_zero T (by omega)
  have ht := telescope g (T.length + 1 - d) hs
  rw [hstart, hend, Nat.add_zero] at ht
  conv_rhs => rw [← ht]
  apply sum_congr
  intro k _
  change hsGet T (d + k - 1) - hsGet T (d + k) =
    hsGet T (d - 1 + k) - hsGet T (d - 1 + (k + 1))
  rw [show d + k - 1 = d - 1 + k by omega,
    show d - 1 + (k + 1) = d + k by omega]

private theorem defect_bounds {T : List Nat} {d : Nat} (h : ValidHS T d) :
    d ≤ hsDefect T d ∧ hsDefect T d ≤ tri d := by
  have hb := sum_tri_bounds (fun k => hsJump T (d + k)) (T.length + 1 - d)
  rw [jump_sum h] at hb
  exact hb

private theorem part1 (T : List Nat) (d : Nat) (h : ValidHS T d) :
    d ≤ hsDefect T d ∧ hsDefect T d ≤ hsColength T ∧
    hsDim T d ≤ hsColength T - 1 ∧ (hsDim T d = hsColength T - 1 ↔ d = 1) := by
  obtain ⟨hlo, hhi⟩ := defect_bounds h
  have hc := colength_lower h
  have hd := h.1
  unfold hsDim
  refine ⟨hlo, by omega, by omega, ?_⟩
  constructor
  · intro he
    omega
  · rintro rfl
    have ht : tri 1 = 1 := rfl
    omega

private theorem part2 (T : List Nat) (d : Nat) (h : ValidHS T d)
    (hc : hsColength T ≤ 2) : d = 1 := by
  have hd := h.1
  by_contra hn
  have ht := tri_mono (a := 2) (b := d) (by omega)
  have htri := colength_lower h
  have h2 : tri 2 = 3 := rfl
  omega

private theorem part3 :
    ValidHS [1, 2] 2 ∧ hsColength [1, 2] = 3 ∧ hsDim [1, 2] 2 = 0 ∧
    hsCodim [1, 2] 2 = 2 ∧
    ∀ (T : List Nat) (d : Nat), ValidHS T d → 2 ≤ d → hsColength T = 3 →
      T = [1, 2] ∧ d = 2 ∧ hsDim T d = 0 ∧ hsCodim T d = 2 := by
  have hv : ValidHS [1, 2] 2 := by
    refine ⟨by decide, ?_, by decide, ?_, ?_⟩
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl <;> rfl
    · intro j hj
      have hz : hsGet [1, 2] (j + 1) = 0 := get_zero [1, 2] (by simp; omega)
      rw [hz]
      exact Nat.zero_le _
    · intro x hx
      simp at hx
      omega
  refine ⟨hv, rfl, rfl, rfl, ?_⟩
  intro T d h hd hc
  have htri := colength_lower h
  have hd' : d = 2 := by
    by_contra hn
    have ht := tri_mono (a := 3) (b := d) (by omega)
    have h3 : tri 3 = 6 := rfl
    omega
  subst d
  have hlen := order_le_length h
  rcases T with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · simp at hlen
  · simp at hlen
  · have ha : a = 1 := h.2.1 0 (by decide)
    have hb : b = 2 := h.2.1 1 (by decide)
    subst a
    subst b
    cases xs with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons x xs =>
      have hx := h.2.2.2.2 x (by simp)
      simp only [hsColength] at hc
      omega

private theorem get_briancon (n j : Nat) :
    hsGet (brianconSeq n) j =
      if j = 0 then 1 else if j = 1 then 2 else if j < n - 1 then 1 else 0 := by
  rcases j with _ | _ | j
  · rfl
  · rfl
  · change hsGet (List.replicate (n - 3) 1) j = if j + 2 < n - 1 then 1 else 0
    by_cases hj : j + 2 < n - 1
    · rw [if_pos hj]
      exact List.getD_replicate 1 (by omega)
    · rw [if_neg hj]
      apply get_zero
      simp only [List.length_replicate]
      omega

private theorem colength_replicate (m : Nat) : hsColength (List.replicate m 1) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, hsColength, ih, Nat.add_comm]

private theorem part4 (n : Nat) (hn : 4 ≤ n) :
    ValidHS (brianconSeq n) 2 ∧ hsColength (brianconSeq n) = n ∧
    hsDim (brianconSeq n) 2 = n - 2 ∧ hsCodim (brianconSeq n) 2 = 1 ∧
    ∀ (T : List Nat) (d : Nat), ValidHS T d → 2 ≤ d → hsColength T = n →
      hsDim T d ≤ n - 2 ∧ 1 ≤ hsCodim T d := by
  have hv : ValidHS (brianconSeq n) 2 := by
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl <;> rfl
    · rw [get_briancon]
      split_ifs <;> omega
    · intro j hj
      rw [get_briancon n (j + 1), get_briancon n j]
      simp only [if_neg (show j + 1 ≠ 0 by omega), if_neg (show j + 1 ≠ 1 by omega),
        if_neg (show j ≠ 0 by omega), if_neg (show j ≠ 1 by omega)]
      by_cases hj' : j + 1 < n - 1
      · have hk : j < n - 1 := by omega
        simp [hj', hk]
      · rw [if_neg hj']
        exact Nat.zero_le _
    · intro x hx
      simp [brianconSeq, List.mem_replicate] at hx
      omega
  have hc : hsColength (brianconSeq n) = n := by
    simp only [brianconSeq, hsColength, colength_replicate]
    omega
  have he : hsDefect (brianconSeq n) 2 = 2 := by
    unfold hsDefect
    conv_rhs => rw [← jump_sum hv]
    apply sum_congr
    intro k _
    have hj : hsJump (brianconSeq n) (2 + k) ≤ 1 := by
      unfold hsJump
      rw [get_briancon n (2 + k - 1), get_briancon n (2 + k)]
      split_ifs <;> omega
    have hj' : hsJump (brianconSeq n) (2 + k) = 0 ∨
        hsJump (brianconSeq n) (2 + k) = 1 := by omega
    rcases hj' with hz | ho
    · rw [hz]; rfl
    · rw [ho]; rfl
  refine ⟨hv, hc, by simp [hsDim, hc, he], ?_, ?_⟩
  · unfold hsCodim hsDim
    omega
  · intro T d h hd hcol
    have hlo := (defect_bounds h).1
    unfold hsCodim hsDim
    constructor <;> omega

private theorem part5 (n : Nat) (hn : 4 ≤ n) :
    (∀ a a' b b' : Nat, a' ≤ a → b' ≤ b → InStaircase n (a, b) →
      InStaircase n (a', b')) ∧
    (∀ a b : Nat, ¬ InStaircase n (a, b) ↔
      2 ≤ b ∨ (1 ≤ a ∧ 1 ≤ b) ∨ n - 1 ≤ a) ∧
    (∀ j : Nat, staircaseDegCount n j = hsGet (brianconSeq n) j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a a' b b' ha hb h
    change (b = 0 ∧ a < n - 1) ∨ (a = 0 ∧ b = 1) at h
    change (b' = 0 ∧ a' < n - 1) ∨ (a' = 0 ∧ b' = 1)
    omega
  · intro a b
    change ¬ ((b = 0 ∧ a < n - 1) ∨ (a = 0 ∧ b = 1)) ↔
      2 ≤ b ∨ (1 ≤ a ∧ 1 ≤ b) ∨ n - 1 ≤ a
    omega
  · intro j
    rw [get_briancon]
    unfold staircaseDegCount
    have hn0 : 0 < n - 1 := by omega
    have hn1 : 1 < n - 1 := by omega
    rcases j with _ | _ | j
    · simp [natSum, hn0]
    · simp [natSum, hn1]
    · rw [natSum]
      have hp : natSum (fun a =>
          if ((j + 2) - a = 0 ∧ a < n - 1) ∨
              (a = 0 ∧ (j + 2) - a = 1) then 1 else 0) (j + 2) = 0 := by
        apply sum_zero
        intro a ha
        apply if_neg
        omega
      rw [hp]
      simp

end OMA.S_mo_63324.Proof

theorem OMA.solution : type_of% @OMA.S_mo_63324.main := by
  exact ⟨OMA.S_mo_63324.Proof.part1, OMA.S_mo_63324.Proof.part2,
    OMA.S_mo_63324.Proof.part3, OMA.S_mo_63324.Proof.part4, OMA.S_mo_63324.Proof.part5⟩
