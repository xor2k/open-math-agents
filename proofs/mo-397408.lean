import OMAStatements.S_mo_397408
import Mathlib.Logic.Equiv.Basic

namespace OMA.S_mo_397408.Proof

private def swapPerm {m : Nat} (a b : Fin m) : SignedPerm m where
  toFun := Equiv.swap a b
  invFun := (Equiv.swap a b).symm
  left_inv := (Equiv.swap a b).symm_apply_apply
  right_inv := (Equiv.swap a b).apply_symm_apply
  sign _ := false

private lemma lift_iff (m : Nat) (t : Fin (m + 1)) (w : SignedPerm m) :
    (∃ g : AffineWeylElem m, g.linear = w ∧ g.act (alcoveVertex m t) = alcoveVertex m t) ↔
      PreservesPrefix t w := by
  constructor
  · rintro ⟨g, hw, hact⟩ i
    have hi := congrFun hact (w.toFun i)
    simp only [AffineWeylElem.act, hw, SignedPerm.act, w.left_inv, alcoveVertex] at hi
    split_ifs at hi <;> omega
  · intro h
    refine ⟨⟨fun i => if w.sign i then alcoveVertex m t i else 0, w⟩, rfl, ?_⟩
    funext i
    have hi := h (w.invFun i)
    rw [w.right_inv] at hi
    simp only [AffineWeylElem.act, SignedPerm.act, alcoveVertex, hi.symm]
    split <;> omega

private lemma special_iff (m : Nat) (t : Fin (m + 1)) :
    IsSpecialVertex m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m := by
  constructor
  · intro h
    by_cases h0 : t.val = 0
    · exact Or.inl h0
    by_cases hm : t.val = m
    · exact Or.inr hm
    have hp : 0 < t.val := by omega
    have hd := (h ⟨0, by omega⟩ ⟨t.val, by omega⟩ hp).1
    simp only [alcoveVertex, hp, Nat.lt_irrefl, ↓reduceIte] at hd
    obtain ⟨k, hk⟩ := hd
    omega
  · rintro (h0 | hm) i j _
    · simp only [alcoveVertex, h0, Nat.not_lt_zero, ↓reduceIte]
      exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · simp only [alcoveVertex, hm, i.isLt, j.isLt, ↓reduceIte]
      exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩

private lemma full_iff (m : Nat) (t : Fin (m + 1)) :
    HasFullWeylStabilizer m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m := by
  simp only [HasFullWeylStabilizer, lift_iff]
  constructor
  · intro h
    by_cases h0 : t.val = 0
    · exact Or.inl h0
    by_cases hm : t.val = m
    · exact Or.inr hm
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨t.val, by omega⟩
    have hp := h (swapPerm a b) a
    change (Equiv.swap a b a).val < t.val ↔ a.val < t.val at hp
    rw [Equiv.swap_apply_left] at hp
    exact False.elim (Nat.lt_irrefl t.val (hp.mpr (by change 0 < t.val; omega)))
  · intro he w i
    omega

private lemma hyper_iff (m : Nat) (t : Fin (m + 1)) :
    IsHyperspecialVertex m (alcoveVertex m t) ↔ t.val = 0 := by
  constructor
  · rintro ⟨_, h⟩
    by_cases hp : 0 < t.val
    · have hd := h ⟨0, by omega⟩
      simp only [alcoveVertex, hp, ↓reduceIte] at hd
      obtain ⟨k, hk⟩ := hd
      omega
    · omega
  · intro h0
    refine ⟨(special_iff m t).mpr (Or.inl h0), fun i => ?_⟩
    simp only [alcoveVertex, h0, Nat.not_lt_zero, ↓reduceIte]
    exact ⟨0, rfl⟩

private lemma sum_indicator (m k : Nat) :
    sumFin m (fun i : Fin m => if i.val < k then (2 : Int) else 0) =
      2 * (↑(min k m) : Int) := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, Fin.val_castSucc]
    rw [ih]
    split <;> omega

private lemma lattice_props (m : Nat) (t : Fin (m + 1)) :
    (stdLattice m t).IsParahoricChain ∧
    quotientDualDim m (stdLattice m t) = 2 * (t.val : Int) ∧
    ((stdLattice m t).IsSelfDual ↔ t.val = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · simp only [LatticeProfile.dual, stdLattice]
      split <;> omega
    · simp only [LatticeProfile.dual, stdLattice]
      omega
    · simp only [LatticeProfile.dual, stdLattice]
      split <;> omega
  · have hfn :
        (fun i : Fin m =>
          ((stdLattice m t).posVal i - (stdLattice m t).dual.posVal i) +
          ((stdLattice m t).negVal i - (stdLattice m t).dual.negVal i)) =
        (fun i : Fin m => if i.val < t.val then (2 : Int) else 0) := by
      funext i
      simp only [LatticeProfile.dual, stdLattice]
      split <;> omega
    unfold quotientDualDim
    rw [hfn, sum_indicator]
    simp only [LatticeProfile.dual, stdLattice]
    omega
  · constructor
    · intro h
      by_cases hp : 0 < t.val
      · have hv := congrFun (congrArg LatticeProfile.posVal h) ⟨0, by omega⟩
        simp only [LatticeProfile.dual, stdLattice, hp, ↓reduceIte] at hv
        omega
      · omega
    · intro h0
      simp only [LatticeProfile.IsSelfDual, LatticeProfile.dual, stdLattice, h0,
        Nat.not_lt_zero, ↓reduceIte, Int.neg_zero]

private lemma extended_iff (m : Nat) (t : Fin (m + 1)) (z : Int) :
    HasFullWeylStabilizerGU m (alcoveVertex m t, z) ↔ t.val = 0 ∨ t.val = m := by
  rw [← full_iff m t]
  constructor
  · intro h w
    obtain ⟨g, hw, hg⟩ := h w
    exact ⟨g, hw, congrArg Prod.fst hg⟩
  · intro h w
    obtain ⟨g, hw, hg⟩ := h w
    exact ⟨g, hw, Prod.ext hg rfl⟩

private lemma even_val (m : Nat) (vc vdet : Int)
    (h : ((2 * m + 1 : Nat) : Int) * vc = 2 * vdet) : 2 ∣ vc := by
  refine ⟨vdet - (m : Int) * vc, ?_⟩
  have hc : ((2 * m + 1 : Nat) : Int) = 2 * (m : Int) + 1 := by omega
  rw [hc, Int.add_mul, Int.one_mul, Int.mul_assoc] at h
  omega

end OMA.S_mo_397408.Proof

open OMA.S_mo_397408.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_397408.main := by
  refine ⟨fun m t => ⟨special_iff m t, full_iff m t⟩, hyper_iff, lift_iff, ?_,
    lattice_props, extended_iff, even_val⟩
  intro m t hp hlt
  rw [special_iff, full_iff]
  omega
