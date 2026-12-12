import OMAStatements.S_mo_420705
import Mathlib.Tactic

namespace OMA.S_mo_420705_sol

open OMA.S_mo_420705

private lemma inner_zero_left (V : IntInnerSpace) (v : V.Vec) : V.inner V.zero v = 0 := by
  have h := V.inner_add_left V.zero V.zero v
  rw [V.zero_add] at h
  omega

private lemma inner_zero_right (V : IntInnerSpace) (u : V.Vec) : V.inner u V.zero = 0 := by
  rw [V.inner_symm]
  exact inner_zero_left V u

private lemma inner_add_right (V : IntInnerSpace) (u v w : V.Vec) :
    V.inner u (V.add v w) = V.inner u v + V.inner u w := by
  rw [V.inner_symm, V.inner_add_left, V.inner_symm v u, V.inner_symm w u]

private lemma d_zero (C : IntInnerComplex) (k : Nat) :
    C.d k (C.Omega k).zero = (C.Omega (k + 1)).zero := by
  have h := C.d_add k (C.Omega k).zero (C.Omega k).zero
  rw [(C.Omega k).zero_add] at h
  set z := C.d k (C.Omega k).zero
  have h1 := congrArg ((C.Omega (k + 1)).add ((C.Omega (k + 1)).neg z)) h
  rw [(C.Omega (k + 1)).add_left_neg, ← (C.Omega (k + 1)).add_assoc,
      (C.Omega (k + 1)).add_left_neg, (C.Omega (k + 1)).zero_add] at h1
  exact h1.symm

private lemma dAdj_zero (C : IntInnerComplex) (k : Nat) :
    C.dAdj k (C.Omega (k + 1)).zero = (C.Omega k).zero := by
  have h := C.dAdj_add k (C.Omega (k + 1)).zero (C.Omega (k + 1)).zero
  rw [(C.Omega (k + 1)).zero_add] at h
  set z := C.dAdj k (C.Omega (k + 1)).zero
  have h1 := congrArg ((C.Omega k).add ((C.Omega k).neg z)) h
  rw [(C.Omega k).add_left_neg, ← (C.Omega k).add_assoc,
      (C.Omega k).add_left_neg, (C.Omega k).zero_add] at h1
  exact h1.symm

private lemma dAdj_comp_dAdj (C : IntInnerComplex) (k : Nat) (b : (C.Omega (k + 2)).Vec) :
    C.dAdj k (C.dAdj (k + 1) b) = (C.Omega k).zero := by
  rw [← (C.Omega k).inner_eq_zero_iff]
  set x := C.dAdj k (C.dAdj (k + 1) b)
  rw [← C.adj k x (C.dAdj (k + 1) b), ← C.adj (k + 1) (C.d k x) b, C.d_comp_d]
  exact inner_zero_left (C.Omega (k + 2)) b

private lemma hodgeLap_selfAdj (C : IntInnerComplex) (n : Nat)
    (x y : (C.Omega n).Vec) :
    (C.Omega n).inner (hodgeLap C n x) y = (C.Omega n).inner x (hodgeLap C n y) := by
  cases n with
  | zero =>
    change (C.Omega 0).inner (C.dAdj 0 (C.d 0 x)) y = (C.Omega 0).inner x (C.dAdj 0 (C.d 0 y))
    rw [(C.Omega 0).inner_symm _ y, ← C.adj 0 y (C.d 0 x), (C.Omega 1).inner_symm, C.adj 0 x (C.d 0 y)]
  | succ k =>
    change (C.Omega (k + 1)).inner
        ((C.Omega (k + 1)).add (C.dAdj (k + 1) (C.d (k + 1) x)) (C.d k (C.dAdj k x))) y =
      (C.Omega (k + 1)).inner x
        ((C.Omega (k + 1)).add (C.dAdj (k + 1) (C.d (k + 1) y)) (C.d k (C.dAdj k y)))
    rw [(C.Omega (k + 1)).inner_add_left, inner_add_right]
    congr 1
    · rw [(C.Omega (k + 1)).inner_symm _ y, ← C.adj (k + 1) y (C.d (k + 1) x),
        (C.Omega (k + 2)).inner_symm, C.adj (k + 1) x (C.d (k + 1) y)]
    · rw [C.adj k (C.dAdj k x) y, (C.Omega (k + 1)).inner_symm x _, C.adj k (C.dAdj k y) x]
      exact (C.Omega k).inner_symm _ _

private lemma hodgeLap_zero_props (C : IntInnerComplex) (x : (C.Omega 0).Vec) :
    (C.Omega 0).inner x (hodgeLap C 0 x) = (C.Omega 1).inner (C.d 0 x) (C.d 0 x) ∧
    0 ≤ (C.Omega 0).inner x (hodgeLap C 0 x) ∧
    (hodgeLap C 0 x = (C.Omega 0).zero ↔ C.d 0 x = (C.Omega 1).zero) := by
  have heq : (C.Omega 0).inner x (hodgeLap C 0 x) = (C.Omega 1).inner (C.d 0 x) (C.d 0 x) := by
    change (C.Omega 0).inner x (C.dAdj 0 (C.d 0 x)) = (C.Omega 1).inner (C.d 0 x) (C.d 0 x)
    exact (C.adj 0 x (C.d 0 x)).symm
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact (C.Omega 1).inner_nonneg (C.d 0 x)
  · constructor
    · intro h
      have h0 : (C.Omega 1).inner (C.d 0 x) (C.d 0 x) = 0 := by
        rw [← heq, h, inner_zero_right]
      exact ((C.Omega 1).inner_eq_zero_iff (C.d 0 x)).mp h0
    · intro h
      change C.dAdj 0 (C.d 0 x) = (C.Omega 0).zero
      rw [h, dAdj_zero]

private lemma hodgeLap_succ_props (C : IntInnerComplex) (n : Nat) (x : (C.Omega (n + 1)).Vec) :
    (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
      (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
      (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) ∧
    0 ≤ (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) ∧
    (hodgeLap C (n + 1) x = (C.Omega (n + 1)).zero ↔
      C.d (n + 1) x = (C.Omega (n + 2)).zero ∧ C.dAdj n x = (C.Omega n).zero) := by
  have heq : (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
      (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
      (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) := by
    change (C.Omega (n + 1)).inner x
        ((C.Omega (n + 1)).add (C.dAdj (n + 1) (C.d (n + 1) x)) (C.d n (C.dAdj n x))) = _
    rw [inner_add_right, ← C.adj (n + 1) x (C.d (n + 1) x),
        (C.Omega (n + 1)).inner_symm x _, ← C.adj n (C.dAdj n x) x]
  have h1 := (C.Omega (n + 2)).inner_nonneg (C.d (n + 1) x)
  have h2 := (C.Omega n).inner_nonneg (C.dAdj n x)
  refine ⟨heq, ?_, ?_⟩
  · omega
  · constructor
    · intro h
      have hsum : (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
          (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) = 0 := by
        rw [← heq, h, inner_zero_right]
      have hz1 : (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) = 0 := by omega
      have hz2 : (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) = 0 := by omega
      exact ⟨((C.Omega (n + 2)).inner_eq_zero_iff _).mp hz1,
             ((C.Omega n).inner_eq_zero_iff _).mp hz2⟩
    · rintro ⟨hd, hda⟩
      change (C.Omega (n + 1)).add (C.dAdj (n + 1) (C.d (n + 1) x)) (C.d n (C.dAdj n x)) =
        (C.Omega (n + 1)).zero
      rw [hd, hda, dAdj_zero, d_zero, (C.Omega (n + 1)).zero_add]

private lemma hodgeLap_orth (C : IntInnerComplex) (n : Nat)
    (a : (C.Omega n).Vec) (b : (C.Omega (n + 2)).Vec) (h : (C.Omega (n + 1)).Vec)
    (hh : hodgeLap C (n + 1) h = (C.Omega (n + 1)).zero) :
    (C.Omega (n + 1)).inner (C.d n a) (C.dAdj (n + 1) b) = 0 ∧
    (C.Omega (n + 1)).inner (C.d n a) h = 0 ∧
    (C.Omega (n + 1)).inner (C.dAdj (n + 1) b) h = 0 := by
  have ⟨hd, hda⟩ := ((hodgeLap_succ_props C n h).2.2).mp hh
  refine ⟨?_, ?_, ?_⟩
  · rw [← C.adj (n + 1) (C.d n a) b, C.d_comp_d]
    exact inner_zero_left (C.Omega (n + 2)) b
  · rw [C.adj n a h, hda]
    exact inner_zero_right (C.Omega n) a
  · rw [(C.Omega (n + 1)).inner_symm _ h, ← C.adj (n + 1) h b, hd]
    exact inner_zero_left (C.Omega (n + 2)) b

private lemma d_hodgeLap (C : IntInnerComplex) (n : Nat) (x : (C.Omega n).Vec) :
    C.d n (hodgeLap C n x) = hodgeLap C (n + 1) (C.d n x) := by
  cases n with
  | zero =>
    change C.d 0 (C.dAdj 0 (C.d 0 x)) =
      (C.Omega 1).add (C.dAdj 1 (C.d 1 (C.d 0 x))) (C.d 0 (C.dAdj 0 (C.d 0 x)))
    rw [C.d_comp_d, dAdj_zero, (C.Omega 1).zero_add]
  | succ k =>
    change C.d (k + 1) ((C.Omega (k + 1)).add (C.dAdj (k + 1) (C.d (k + 1) x)) (C.d k (C.dAdj k x))) =
      (C.Omega (k + 2)).add (C.dAdj (k + 2) (C.d (k + 2) (C.d (k + 1) x)))
        (C.d (k + 1) (C.dAdj (k + 1) (C.d (k + 1) x)))
    rw [C.d_add, C.d_comp_d, (C.Omega (k + 2)).add_zero, C.d_comp_d, dAdj_zero,
        (C.Omega (k + 2)).zero_add]

private lemma dAdj_hodgeLap (C : IntInnerComplex) (n : Nat) (y : (C.Omega (n + 1)).Vec) :
    C.dAdj n (hodgeLap C (n + 1) y) = hodgeLap C n (C.dAdj n y) := by
  cases n with
  | zero =>
    change C.dAdj 0 ((C.Omega 1).add (C.dAdj 1 (C.d 1 y)) (C.d 0 (C.dAdj 0 y))) =
      C.dAdj 0 (C.d 0 (C.dAdj 0 y))
    rw [C.dAdj_add, dAdj_comp_dAdj, (C.Omega 0).zero_add]
  | succ k =>
    change C.dAdj (k + 1) ((C.Omega (k + 2)).add (C.dAdj (k + 2) (C.d (k + 2) y))
        (C.d (k + 1) (C.dAdj (k + 1) y))) =
      (C.Omega (k + 1)).add (C.dAdj (k + 1) (C.d (k + 1) (C.dAdj (k + 1) y)))
        (C.d k (C.dAdj k (C.dAdj (k + 1) y)))
    rw [C.dAdj_add, dAdj_comp_dAdj (k := k + 1), (C.Omega (k + 1)).zero_add,
        dAdj_comp_dAdj (k := k), d_zero, (C.Omega (k + 1)).add_zero]

private lemma triLap1_eq (α : Fin 3 → Int) (e : Fin 3) : triLap1 α e = 3 * α e := by
  fin_cases e <;>
    simp [triLap1, triLap1Up, triLap1Down, triD1Adj, triD1, triD0, triD0Adj] <;> ring

end OMA.S_mo_420705_sol

theorem OMA.solution : type_of% @OMA.S_mo_420705.main := by
  constructor
  · intro C n
    exact ⟨OMA.S_mo_420705_sol.hodgeLap_selfAdj C n,
           OMA.S_mo_420705_sol.hodgeLap_zero_props C,
           OMA.S_mo_420705_sol.hodgeLap_succ_props C n,
           OMA.S_mo_420705_sol.hodgeLap_orth C n,
           OMA.S_mo_420705_sol.d_hodgeLap C n,
           OMA.S_mo_420705_sol.dAdj_hodgeLap C n⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, OMA.S_mo_420705_sol.triLap1_eq, ?_, ?_⟩
    · intro f
      simp [OMA.S_mo_420705.triD1, OMA.S_mo_420705.triD0]
    · intro f α
      simp [OMA.S_mo_420705.vec3Inner, OMA.S_mo_420705.triD0, OMA.S_mo_420705.triD0Adj]
      ring
    · intro α c
      simp [OMA.S_mo_420705.vec3Inner, OMA.S_mo_420705.triD1, OMA.S_mo_420705.triD1Adj]
      ring
    · intro f
      simp [OMA.S_mo_420705.triLap0, OMA.S_mo_420705.triD0Adj, OMA.S_mo_420705.triD0]
      omega
    · intro α
      simp [OMA.S_mo_420705.triLap1Up, OMA.S_mo_420705.triLap1Down,
            OMA.S_mo_420705.triD1Adj, OMA.S_mo_420705.triD1,
            OMA.S_mo_420705.triD0, OMA.S_mo_420705.triD0Adj]
      omega
    · intro α
      constructor
      · intro h
        funext e
        have h1 := congrFun h e
        rw [OMA.S_mo_420705_sol.triLap1_eq] at h1
        omega
      · intro h
        subst h
        funext e
        rw [OMA.S_mo_420705_sol.triLap1_eq]
        simp
    · refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h
        have h0 := congrFun h 0
        simp at h0
      · funext e
        fin_cases e <;>
          simp [OMA.S_mo_420705.triLap1Down, OMA.S_mo_420705.triD0, OMA.S_mo_420705.triD0Adj]
