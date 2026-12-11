import OMAStatements.S_mo_311181
import Mathlib

namespace OMA.H311181
open OMA.S_mo_311181

theorem sumList_congr {α : Type} (g h : α → Int) (l : List α) (H : ∀ x, g x = h x) :
    sumList g l = sumList h l := by
  have : g = h := funext H
  rw [this]

theorem sumList_sub {α : Type} (g h : α → Int) (l : List α) :
    sumList g l - sumList h l = sumList (fun x => g x - h x) l := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList]; rw [← ih]; ring

theorem sumRange_add_fun (m : Nat) (a b : Nat → Int) :
    sumRange m a + sumRange m b = sumRange m (fun r => a r + b r) := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange]; rw [← ih]; ring

theorem sumRange_zero_of (m : Nat) (h : Nat → Int) (H : ∀ r, r < m → h r = 0) :
    sumRange m h = 0 := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun r hr => H r (by omega)), H k (by omega)]; simp

theorem sumRange_sumList {α : Type} (m : Nat) (g : Nat → α → Int) (l : List α) :
    sumRange m (fun r => sumList (g r) l) = sumList (fun x => sumRange m (fun r => g r x)) l := by
  induction l with
  | nil => simp only [sumList]; exact sumRange_zero_of m _ (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [sumList]
    rw [← ih, sumRange_add_fun]

theorem sumRange_ite (m : Nat) (s N x : Int) :
    sumRange m (fun r => if s = N + (r:Int) then x else 0) =
      if N ≤ s ∧ s < N + m then x else 0 := by
  induction m with
  | zero => simp [sumRange] <;> omega
  | succ k ih =>
    simp only [sumRange]; rw [ih]; push_cast
    split_ifs <;> omega

theorem sumRange_split (a b : Nat) (h : Nat → Int) :
    sumRange (a + b) h = sumRange a h + sumRange b (fun r => h (a + r)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    show sumRange ((a + k) + 1) h = _
    simp only [sumRange, ih]; ring

theorem part1 (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int) :
    stepConv c0 f g (Q : Int) (n + 1) - stepConv c0 f g (Q : Int) n = blockSum f g Q n := by
  have key : ∀ p q : Int × Int, (if p.1 + q.1 < (n+1)*(Q:Int) then p.2*q.2 else 0)
      - (if p.1+q.1 < n*(Q:Int) then p.2*q.2 else 0)
      = sumRange Q (fun r => if p.1 + q.1 = n*(Q:Int) + r then p.2*q.2 else 0) := by
    intro p q
    rw [sumRange_ite]
    have : (n+1)*(Q:Int) = n*Q + Q := by ring
    rw [this]
    generalize n*(Q:Int) = N
    split_ifs <;> omega
  unfold stepConv blockSum convEval
  rw [add_sub_add_left_eq_sub, sumList_sub]
  rw [sumRange_sumList]
  apply sumList_congr
  intro p
  rw [sumList_sub, sumRange_sumList]
  apply sumList_congr
  intro q
  exact key p q

theorem carry (Q : Int) (hQ : 0 < Q) (a b n x : Int) :
    (if a + b < n*Q then x else 0) =
      (if Int.ediv a Q + Int.ediv b Q < n then x else 0) -
      (if Int.ediv a Q + Int.ediv b Q = n - 1 then
        (if Q ≤ Int.emod a Q + Int.emod b Q then x else 0) else 0) := by
  have h1 : Q * Int.ediv a Q + Int.emod a Q = a := Int.mul_ediv_add_emod a Q
  have h2 : Q * Int.ediv b Q + Int.emod b Q = b := Int.mul_ediv_add_emod b Q
  have h3 : 0 ≤ Int.emod a Q := Int.emod_nonneg a (ne_of_gt hQ)
  have h4 : 0 ≤ Int.emod b Q := Int.emod_nonneg b (ne_of_gt hQ)
  have h5 : Int.emod a Q < Q := Int.emod_lt_of_pos a hQ
  have h6 : Int.emod b Q < Q := Int.emod_lt_of_pos b hQ
  generalize Int.ediv a Q = qa at *
  generalize Int.ediv b Q = qb at *
  generalize Int.emod a Q = ra at *
  generalize Int.emod b Q = rb at *
  subst h1 h2
  rcases lt_trichotomy (qa+qb) (n-1) with h|h|h
  · have : Q*(qa+qb) ≤ Q*(n-2) := mul_le_mul_of_nonneg_left (by omega) hQ.le
    have hab : Q * qa + ra + (Q * qb + rb) < n*Q := by linarith
    rw [if_pos hab, if_pos (by omega), if_neg (by omega)]; ring
  · have : Q*(qa+qb) = Q*(n-1) := by rw [h]
    by_cases hr : ra + rb < Q
    · rw [if_pos (by linarith), if_pos (by omega), if_pos h, if_neg (by omega)]; ring
    · rw [if_neg (by linarith), if_pos (by omega), if_pos h, if_pos (by omega)]; ring
  · have : Q*n ≤ Q*(qa+qb) := mul_le_mul_of_nonneg_left (by omega) hQ.le
    rw [if_neg (by linarith), if_neg (by omega), if_neg (by omega)]; ring

theorem part3a (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int) (hQ : 0 < Q) :
    stepConv c0 f g (Q : Int) n =
      quotientStepConv c0 f g (Q : Int) n - carryDefect f g (Q : Int) (n - 1) := by
  unfold stepConv quotientStepConv carryDefect
  rw [add_sub_assoc, sumList_sub]
  congr 1
  apply sumList_congr
  intro p
  rw [sumList_sub]
  apply sumList_congr
  intro q
  exact carry (Q:Int) (by exact_mod_cast hQ) p.1 q.1 n (p.2*q.2)

theorem part3b (f g : Sparse) (Q : Nat) (n : Int) (hQ : 0 < Q) :
    blockSum f g Q n =
      quotientConv f g (Q : Int) n + carryDefect f g (Q : Int) (n - 1) -
        carryDefect f g (Q : Int) n := by
  rw [← part1 0 f g Q n, part3a 0 f g Q (n+1) hQ, part3a 0 f g Q n hQ]
  have : n + 1 - 1 = n := by ring
  rw [this]
  have hq : quotientStepConv 0 f g (Q:Int) (n+1) - quotientStepConv 0 f g (Q:Int) n
      = quotientConv f g (Q:Int) n := by
    unfold quotientStepConv quotientConv
    rw [add_sub_add_left_eq_sub, sumList_sub]
    apply sumList_congr
    intro p
    rw [sumList_sub]
    apply sumList_congr
    intro q
    split_ifs <;> omega
  rw [← hq]; ring

theorem part4a (f g : Sparse) (Q M : Nat) (w : Nat → Int) (n : Int)
    (hM : 2 * M ≤ Q) (hw : ∀ r : Nat, M ≤ r → r < Q - M → w r = 1) :
    blockSum f g Q n - weightedBlockSum f g Q w n = boundaryError f g Q M w n := by
  unfold blockSum weightedBlockSum boundaryError
  have hs : ∀ h : Nat → Int, sumRange Q h - sumRange Q (fun r => w r * h r)
      = sumRange Q (fun r => (1 - w r) * h r) := by
    intro h
    rw [sub_eq_add_neg]
    have : ∀ m : Nat, -sumRange m (fun r => w r * h r) = sumRange m (fun r => - (w r * h r)) := by
      intro m
      induction m with
      | zero => simp [sumRange]
      | succ k ih => simp only [sumRange]; rw [← ih]; ring
    rw [this, sumRange_add_fun]
    congr 1; funext r; ring
  rw [hs]
  have hQ : Q = M + (Q - 2*M) + M := by omega
  have hsplit : ∀ h : Nat → Int, sumRange Q h = sumRange (M + (Q - 2*M) + M) h := by
    intro h; rw [← hQ]
  rw [hsplit, sumRange_split, sumRange_split]
  rw [sumRange_zero_of (Q - 2*M) _ (fun r hr => by rw [hw (M + r) (by omega) (by omega)]; ring)]
  rw [add_zero]
  congr 1
  apply congrArg
  funext r
  have : M + (Q - 2*M) + r = Q - M + r := by omega
  rw [this]

theorem part2 (c0 : Int) (f g : Sparse) (Q l : Nat) (n0 : Int) :
    stepConv c0 f g (Q : Int) (n0 + (l : Int)) =
      stepConv c0 f g (Q : Int) n0 + sumRange l (fun t => blockSum f g Q (n0 + (t : Int))) := by
  induction l with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    rw [← add_assoc, ← ih, ← part1]
    push_cast
    rw [show n0 + ((k:Int)+1) = n0 + k + 1 by ring]
    ring

end OMA.H311181

open OMA.S_mo_311181 OMA.H311181 in
theorem OMA.solution : type_of% @OMA.S_mo_311181.main := by
  refine ⟨fun c0 f g Q n _ => part1 c0 f g Q n,
    fun c0 f g Q l n0 _ => part2 c0 f g Q l n0,
    fun c0 f g Q n hQ => ⟨part3a c0 f g Q n hQ, part3b f g Q n hQ⟩,
    fun f g Q M w n hM hw => ⟨part4a f g Q M w n hM hw, ?_⟩, ?_⟩
  · intro h1 h2
    have := part4a f g Q M w n hM hw
    have hb : boundaryError f g Q M w n = 0 := by
      unfold boundaryError
      rw [sumRange_zero_of M _ (fun r hr => by rw [h1 r hr]; ring),
        sumRange_zero_of M _ (fun r hr => by rw [h2 r hr]; ring)]
      simp
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
