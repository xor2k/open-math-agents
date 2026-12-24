import OMAStatements.S_mo_126277
import Mathlib.Data.Fin.Basic

namespace OMA.S_mo_126277.Helpers

variable {M : Monoid} (F : Field)

lemma addZero (x : F.K) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

lemma mulZero (x : F.K) : F.mul x F.zero = F.zero := by
  have h : F.mul x F.zero = F.add (F.mul x F.zero) (F.mul x F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  have e := congrArg (F.add (F.neg (F.mul x F.zero))) h
  rw [← F.add_assoc, F.neg_add, F.zero_add] at e
  exact e.symm

lemma shuffle (x y z w : F.K) :
    F.add (F.add x y) (F.add z w) = F.add (F.add x z) (F.add y w) := by
  rw [F.add_assoc, ← F.add_assoc y, F.add_comm y z, F.add_assoc z, F.add_assoc]

lemma term (c x y t : F.K) :
    F.mul (F.mul c (F.add x t)) y =
      F.add (F.mul c (F.mul x y)) (F.mul t (F.mul c y)) := by
  rw [F.mul_assoc, F.mul_comm (F.add x t), F.left_distrib, F.left_distrib,
    F.mul_comm y x, F.mul_comm y t, ← F.mul_assoc c t, F.mul_comm c t, F.mul_assoc t]

variable {F}

lemma transform (n : Nat) (c : Fin n → F.K) (χ : Fin n → Character M F)
    (b a : M.M) (t : F.K) :
    charSum M F n (fun i => F.mul (c i) (F.add ((χ i).toFun b) t)) χ a =
      F.add (charSum M F n c χ (M.mul b a)) (F.mul t (charSum M F n c χ a)) := by
  induction n with
  | zero => simp only [charSum, mulZero, F.zero_add]
  | succ n ih =>
    simp only [charSum, Character.map_mul, F.left_distrib t]
    erw [ih (fun i => c i.castSucc) (fun i => χ i.castSucc), term, shuffle]
    rfl

lemma vanishes (n : Nat) (c : Fin n → F.K) (χ : Fin n → Character M F)
    (hc : ∀ i, c i = F.zero) (a : M.M) : charSum M F n c χ a = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    erw [charSum, ih (fun i => c i.castSucc) (fun i => χ i.castSucc)
      (fun i => hc i.castSucc), F.zero_add, hc, F.mul_comm, mulZero]

lemma independent (M : Monoid) (F : Field) (n : Nat) (c : Fin n → F.K)
    (χ : Fin n → Character M F) (hd : PairwiseDistinct χ)
    (h : ∀ a, charSum M F n c χ a = F.zero) : ∀ i, c i = F.zero := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    have early : ∀ i : Fin n, c i.castSucc = F.zero := by
      intro i
      obtain ⟨b, hb⟩ := hd i.castSucc (Fin.last n) (by intro e; have he : i.val = n := congrArg Fin.val e; omega)
      let t := F.neg ((χ (Fin.last n)).toFun b)
      let d := fun j => F.mul (c j) (F.add ((χ j).toFun b) t)
      have last : d (Fin.last n) = F.zero := by
        unfold d t
        rw [F.add_comm, F.neg_add, mulZero]
      have reduced : ∀ a, charSum M F n (fun j => d j.castSucc)
          (fun j => χ j.castSucc) a = F.zero := by
        intro a
        have e : charSum M F (n + 1) d χ a = F.zero := by
          unfold d
          rw [transform, h, h, mulZero, F.zero_add]
        unfold Fin.last at last
        rw [charSum, last, F.mul_comm F.zero, mulZero, addZero] at e
        exact e
      have e := ih (fun j => d j.castSucc) (fun j => χ j.castSucc)
        (fun j k hj => hd _ _ (fun eq => hj (Fin.ext (congrArg (@Fin.val (n + 1)) eq)))) reduced i
      by_contra hn
      apply hb
      have eq := congrArg (F.mul (F.inv (c i.castSucc))) e
      unfold d t at eq
      rw [← F.mul_assoc, F.inv_mul _ hn, F.one_mul, mulZero] at eq
      have eq' := congrArg (fun x => F.add x ((χ (Fin.last n)).toFun b)) eq
      rw [F.add_assoc, F.neg_add, addZero, F.zero_add] at eq'
      exact eq'
    intro i
    refine Fin.lastCases ?_ early i
    have e := h M.one
    erw [charSum, vanishes n (fun j => c j.castSucc) (fun j => χ j.castSucc) early,
      F.zero_add, Character.map_one, F.mul_comm, F.one_mul] at e
    exact e

end OMA.S_mo_126277.Helpers

open OMA.S_mo_126277 OMA.S_mo_126277.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_126277.main := by
  refine ⟨?_, independent, ?_⟩
  · intro f hf hp
    have lower : ∀ N, N ≥ 1 → partialSumNat f N ≥ f 0 := by
      intro N
      induction N with
      | zero => omega
      | succ n ih =>
        intro _
        rw [partialSumNat]
        cases n with
        | zero => simp [partialSumNat]
        | succ k =>
          have := hf (k + 1)
          omega
    refine ⟨lower, ?_⟩
    intro L hL
    have h₁ := lower 1 (by decide)
    have h₂ := hL 1 (by decide)
    omega
  · intro M F m E
    by_contra hn
    apply E.leading_ne_zero
    apply independent M F (m + 1) E.coeff E.char E.distinct
    intro a
    by_contra ha
    exact hn ⟨a, ha⟩
