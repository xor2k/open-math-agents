import OMAStatements.S_mo_486863
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_486863.ProofHelpers

open scoped BigOperators

private lemma sum_eq {n : Nat} (g : Fin n → ℚ) :
    sumFinQ g = ∑ j, g j := by
  induction n with
  | zero => simp [sumFinQ]
  | succ n ih => rw [sumFinQ, Fin.sum_univ_castSucc, ih]

private lemma dot_eq {d : Nat} (u v : Vec d) :
    dotQ u v = ∑ j, u j * v j :=
  sum_eq _

private lemma dot_neg {d : Nat} (R : RootSys d) (a : Fin R.numRoots) (x : Vec d) :
    dotQ (R.roots (R.negIdx a)) x = -dotQ (R.roots a) x := by
  simp only [dot_eq, R.roots_neg, neg_mul, Finset.sum_neg_distrib]

private lemma dot_root_add {d : Nat} (R : RootSys d) {a b c : Fin R.numRoots}
    (h : ∀ j, R.roots a j + R.roots b j = R.roots c j) (x : Vec d) :
    dotQ (R.roots c) x = dotQ (R.roots a) x + dotQ (R.roots b) x := by
  simp only [dot_eq, ← h, add_mul, Finset.sum_add_distrib]

private lemma dot_add {d : Nat} (u x y : Vec d) :
    dotQ u (vecAdd x y) = dotQ u x + dotQ u y := by
  simp only [dot_eq, vecAdd, mul_add, Finset.sum_add_distrib]

private lemma dot_sub {d : Nat} (u x y : Vec d) :
    dotQ u (vecSub x y) = dotQ u x - dotQ u y := by
  simp only [dot_eq, vecSub, mul_sub, Finset.sum_sub_distrib]

private lemma root_additivity {d : Nat} (R : RootSys d) {f₀ : ℚ}
    {f : Fin R.numRoots → ℚ} (hc : IsConcave R f₀ f)
    (hodd : ∀ a, f (R.negIdx a) = -f a) {a b c : Fin R.numRoots}
    (h : ∀ j, R.roots a j + R.roots b j = R.roots c j) :
    f c = f a + f b := by
  have hneg : ∀ j, R.roots (R.negIdx a) j + R.roots (R.negIdx b) j =
      R.roots (R.negIdx c) j := by
    intro j
    simp only [R.roots_neg, ← neg_add, h j]
  have hle := hc.2.2 (R.negIdx a) (R.negIdx b) (R.negIdx c) hneg
  simp only [hodd] at hle
  linarith [hc.2.2 a b c h]

private lemma pairing_representation {d : Nat} (R : RootSys d) {f₀ : ℚ}
    {f : Fin R.numRoots → ℚ} (hc : IsConcave R f₀ f)
    (hodd : ∀ a, f (R.negIdx a) = -f a) :
    ∃ y : Vec d, ∀ a, f a = dotQ (R.roots a) y := by
  let y : Vec d := fun j => ∑ l, f (R.simple l) * R.coweight l j
  refine ⟨y, fun a => ?_⟩
  induction R.generated a with
  | of_simple k =>
    symm
    calc
      dotQ (R.roots (R.simple k)) y =
          ∑ l, f (R.simple l) * dotQ (R.roots (R.simple k)) (R.coweight l) := by
        simp only [dot_eq, y, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = f (R.simple k) := by
        simp only [R.simple_coweight_dual, mul_ite, mul_one, mul_zero]
        simp
  | of_neg _ ih =>
    rw [hodd, dot_neg, ih]
  | of_add _ _ h ih₁ ih₂ =>
    rw [root_additivity R hc hodd h, dot_root_add R h, ih₁, ih₂]

private lemma ratCeil_eq (q : ℚ) : ratCeil q = ⌈q⌉ :=
  (Rat.ceil_def' q).symm

private lemma jump_bound {d : Nat} (R : RootSys d) (x : Vec d)
    (f : Fin R.numRoots → ℚ) (a : Fin R.numRoots) :
    f a - dotQ (R.roots a) x ≤ (rootJump R x f a : ℚ) := by
  simpa only [rootJump, ratCeil_eq] using Int.le_ceil (f a - dotQ (R.roots a) x)

private lemma pair_bound {d : Nat} (R : RootSys d) (x : Vec d)
    (f : Fin R.numRoots → ℚ) (a : Fin R.numRoots) :
    f a + f (R.negIdx a) ≤ (rootJump R x f a : ℚ) + (rootJump R x f (R.negIdx a) : ℚ) := by
  have h := jump_bound R x f (R.negIdx a)
  rw [dot_neg] at h
  linarith [jump_bound R x f a]

private lemma jumps_zero_iff {d : Nat} (R : RootSys d) (x : Vec d)
    (f : Fin R.numRoots → ℚ) (a : Fin R.numRoots) (hn : 0 ≤ f a + f (R.negIdx a)) :
    rootJump R x f a + rootJump R x f (R.negIdx a) = 0 ↔
      f (R.negIdx a) = -f a ∧ ∃ m : Int, f a - dotQ (R.roots a) x = (m : ℚ) := by
  constructor
  · intro h
    have hz : (rootJump R x f a : ℚ) + (rootJump R x f (R.negIdx a) : ℚ) = 0 := by
      exact_mod_cast h
    have hodd : f (R.negIdx a) = -f a := by
      linarith [pair_bound R x f a]
    refine ⟨hodd, rootJump R x f a, ?_⟩
    have hb := jump_bound R x f (R.negIdx a)
    rw [dot_neg, hodd] at hb
    linarith [jump_bound R x f a]
  · rintro ⟨hodd, m, hm⟩
    have hm' : f (R.negIdx a) - dotQ (R.roots (R.negIdx a)) x = ((-m : Int) : ℚ) := by
      rw [dot_neg, hodd, Int.cast_neg]
      linarith
    simp only [rootJump, ratCeil_eq, hm, hm', Int.ceil_intCast, add_neg_cancel]

private lemma part1 : Part1 := by
  intro d R x f₀ f
  constructor
  · intro hc a
    have h : (0 : ℚ) ≤ (rootJump R x f a : ℚ) + (rootJump R x f (R.negIdx a) : ℚ) :=
      (hc.1.trans (hc.2.1 a)).trans (pair_bound R x f a)
    exact_mod_cast h
  · constructor
    · rintro ⟨_, h⟩ a
      obtain ⟨_, m, hm⟩ := (jumps_zero_iff R x (fun _ => 0) a (by simp)).mp (h a)
      refine ⟨-m, ?_⟩
      rw [Int.cast_neg]
      linarith
    · intro h
      refine ⟨rfl, fun a => (jumps_zero_iff R x (fun _ => 0) a (by simp)).mpr ?_⟩
      obtain ⟨m, hm⟩ := h a
      exact ⟨by simp, -m, by simp [hm]⟩

private lemma part2 : Part2 := by
  intro d R x f₀ f hc
  have hp := fun a => jumps_zero_iff R x f a (hc.1.trans (hc.2.1 a))
  have he : IsSpecialFiberReductive R x f₀ f ↔
      f₀ = 0 ∧ (∀ a, f (R.negIdx a) = -f a) ∧
        ∀ a, ∃ m : Int, f a - dotQ (R.roots a) x = (m : ℚ) := by
    constructor
    · rintro ⟨h₀, h⟩
      exact ⟨h₀, fun a => ((hp a).mp (h a)).1, fun a => ((hp a).mp (h a)).2⟩
    · rintro ⟨h₀, ho, hi⟩
      exact ⟨h₀, fun a => (hp a).mpr ⟨ho a, hi a⟩⟩
  refine ⟨he, ?_⟩
  constructor
  · intro hr
    obtain ⟨h₀, ho, hi⟩ := he.mp hr
    obtain ⟨y, hy⟩ := pairing_representation R hc ho
    refine ⟨h₀, y, hy, ?_, ?_⟩
    · intro a
      obtain ⟨m, hm⟩ := hi a
      refine ⟨-m, ?_⟩
      rw [dot_sub, ← hy a, Int.cast_neg]
      linarith
    · intro a
      simp only [rootJump, dot_sub, ← hy a]
      congr 1
      ring
  · rintro ⟨h₀, y, _, hh, hj⟩
    have hr := ((part1 R (vecSub x y) 0 (fun _ => 0)).2).mpr hh
    refine ⟨h₀, fun a => ?_⟩
    rw [hj a, hj (R.negIdx a)]
    exact hr.2 a

private lemma part3 : Part3 := by
  intro d R x y f₀ f hc
  constructor
  · intro hp
    constructor
    · intro hn
      have h := hc.2.1 ⟨0, hn⟩
      rw [hp] at h
      exact le_antisymm h hc.1
    · intro a b c h
      apply root_additivity R hc (fun i => ?_) h
      linarith [hp i]
  · refine ⟨⟨hc.1, ?_, ?_⟩, ?_⟩
    · intro a
      dsimp only
      rw [dot_neg]
      linarith [hc.2.1 a]
    · intro a b c h
      dsimp only
      rw [dot_root_add R h]
      linarith [hc.2.2 a b c h]
    · intro a
      simp only [rootJump, dot_add]
      congr 1
      ring

private lemma part4 : Part4 := by
  intro d R x f₀ f
  constructor
  · intro h hr
    linarith [hr.1]
  · rintro ⟨a, ha⟩ hr
    have hz : (rootJump R x f a : ℚ) + (rootJump R x f (R.negIdx a) : ℚ) = 0 := by
      exact_mod_cast hr.2 a
    linarith [pair_bound R x f a]

end OMA.S_mo_486863.ProofHelpers

theorem OMA.solution : type_of% @OMA.S_mo_486863.main :=
  ⟨OMA.S_mo_486863.ProofHelpers.part1,
   OMA.S_mo_486863.ProofHelpers.part2,
   OMA.S_mo_486863.ProofHelpers.part3,
   OMA.S_mo_486863.ProofHelpers.part4⟩
