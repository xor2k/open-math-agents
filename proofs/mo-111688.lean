import OMAStatements.S_mo_111688
import Mathlib

open OMA.S_mo_111688

namespace CyclicAux

lemma atZero {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  apply add_left_cancel (a := f 0)
  rw [← h, add_zero, add_zero]

lemma grade {M : Type} {H : Int → M → Prop} {i j : Int} {x : M}
    (h : H i x) (e : i = j) : H j x := e ▸ h

lemma ofNatCast (k : Nat) : Int.ofNat k = (k : Int) := rfl

end CyclicAux

open CyclicAux

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_111688.main := by
  intro M inst HM b B h
  obtain ⟨⟨hz, ha, _⟩, ab, aB, db, dB, bb, BB, mix⟩ := h
  have bz := atZero ab
  have Bz := atZero aB
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n x hx k
    cases k with
    | zero => exact grade (db _ _ (hx 0)) (by omega)
    | succ k =>
      apply ha
      · exact grade (db _ _ (hx (k+1))) (by simp only [ofNatCast] <;> omega)
      · exact grade (dB _ _ (hx k)) (by simp only [ofNatCast] <;> omega)
  · intro x k
    match k with
    | 0 => exact bb _
    | 1 => simp only [diffNeg, ab, bb, zero_add, mix]
    | k+2 => simp only [diffNeg, ab, aB, bb, BB, zero_add, add_zero, mix]
  · rintro n x ⟨hx, K, hK⟩
    refine ⟨?_, K, ?_⟩
    · intro k
      apply ha
      · exact grade (db _ _ (hx k)) (by omega)
      · exact grade (dB _ _ (hx (k-1))) (by omega)
    · intro k hk
      rw [diffPer, hK k hk, hK (k-1) (by omega), bz, Bz, add_zero]
  · intro x k
    simp only [diffPer, ab, aB, bb, BB, zero_add, add_zero, mix]
  · rintro n y ⟨hy, J, hJ⟩
    refine ⟨?_, J, ?_⟩
    · intro j
      apply ha
      · exact grade (db _ _ (hy j)) (by simp only [ofNatCast] <;> omega)
      · exact grade (dB _ _ (hy (j+1))) (by simp only [ofNatCast] <;> omega)
    · intro j hj
      rw [diffCyc, hJ j hj, hJ (j+1) (by omega), bz, Bz, add_zero]
  · intro y j
    simp only [diffCyc, ab, aB, bb, BB, zero_add, add_zero, mix]
  · rintro n x ⟨hx, K, hK⟩
    exact ⟨fun k => grade (hx (k-1)) (by omega),
      K+1, fun k hk => hK (k-1) (by omega)⟩
  · rintro n x ⟨hx, K, hK⟩
    exact ⟨fun k => grade (hx (k+1)) (by omega),
      K-1, fun k hk => hK (k+1) (by omega)⟩
  · intro x k
    rfl
  · intro x k
    simp [shiftPer, unshiftPer]
  · intro n x hx
    refine ⟨?_, 0, fun k hk => if_neg (by omega)⟩
    intro k
    unfold inclNegToPer
    split
    · exact grade (hx k.toNat) (by simp only [ofNatCast] <;> omega)
    · exact hz _
  · intro x k
    by_cases hk : k < 0
    · simp only [inclNegToPer, diffPer, if_false, add_zero, show ¬ 0 ≤ k by omega,
        show ¬ 0 ≤ k - 1 by omega, bz, Bz]
    by_cases he : k = 0
    · subst k
      simp [inclNegToPer, diffPer, diffNeg, Bz]
    unfold diffPer inclNegToPer
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show k.toNat = (k-1).toNat + 1 by omega, diffNeg]
  · intro x y he k
    simpa [inclNegToPer] using he (Int.ofNat k)
  · rintro n x ⟨hx, K, hK⟩
    exact ⟨fun j => grade (hx (-1 - Int.ofNat j)) (by omega),
      (-K).toNat, fun j hj => hK (-1 - Int.ofNat j) (by simp only [ofNatCast] <;> omega)⟩
  · intro x j
    unfold projPerToCyc diffCyc diffPer
    rw [show -1 - Int.ofNat j - 1 = -1 - Int.ofNat (j+1) by simp only [ofNatCast] <;> omega]
  · rintro n y ⟨hy, J, hJ⟩
    refine ⟨fun k => if k < 0 then y (-1-k).toNat else 0, ⟨?_, -Int.ofNat J, ?_⟩, ?_⟩
    · intro k
      dsimp only
      split
      · exact grade (hy (-1-k).toNat) (by simp only [ofNatCast] <;> omega)
      · exact hz _
    · intro k hk
      dsimp only
      rw [if_pos (by simp only [ofNatCast] at hk; omega)]
      exact hJ _ (by simp only [ofNatCast] at hk; omega)
    · intro j
      dsimp only [projPerToCyc]
      rw [if_pos (by simp only [ofNatCast] <;> omega),
        show (-1 - (-1 - Int.ofNat j)).toNat = j by simp only [ofNatCast] <;> omega]
  · rintro n x ⟨hx, _⟩
    constructor
    · intro hp
      refine ⟨fun k => x (Int.ofNat k), fun k => hx _, ?_⟩
      intro k
      unfold inclNegToPer
      split
      · dsimp only
        rw [show Int.ofNat k.toNat = k by simp only [ofNatCast] <;> omega]
      · have e := hp (-1-k).toNat
        unfold projPerToCyc at e
        rw [show -1 - Int.ofNat (-1-k).toNat = k by simp only [ofNatCast] <;> omega] at e
        exact e.symm
    · rintro ⟨z, _, he⟩ j
      unfold projPerToCyc
      rw [← he, inclNegToPer, if_neg (by simp only [ofNatCast] <;> omega)]
  · intro n x hx k
    cases k with
    | zero => exact hz _
    | succ k => exact grade (hx k) (by simp only [ofNatCast] <;> omega)
  · intro x k
    match k with
    | 0 => exact bz.symm
    | 1 => simp [uShiftNeg, diffNeg, Bz]
    | k+2 => rfl
  · intro n x hx
    constructor
    · intro he
      refine ⟨fun k => x (k+1), fun k => grade (hx (k+1)) (by simp only [ofNatCast] <;> omega), ?_⟩
      intro k
      cases k
      · exact he.symm
      · rfl
    · rintro ⟨z, _, he⟩
      exact (he 0).symm
  · intro n m hm
    refine ⟨⟨?_, 1, ?_⟩, ?_⟩
    · intro j
      cases j with
      | zero => exact grade hm (by simp only [ofNatCast] <;> omega)
      | succ j => exact hz _
    · intro j hj
      cases j
      · omega
      · rfl
    · intro j
      cases j <;> simp [inclHochToCyc, diffCyc, bz, Bz]
  · rintro n y ⟨hy, J, hJ⟩
    refine ⟨⟨fun j => grade (hy (j+1)) (by simp only [ofNatCast] <;> omega),
      J, fun j hj => hJ (j+1) (by omega)⟩, fun j => rfl, ?_⟩
    constructor
    · intro he
      refine ⟨y 0, grade (hy 0) (by simp only [ofNatCast] <;> omega), ?_⟩
      intro j
      cases j with
      | zero => rfl
      | succ j => exact (he j).symm
    · rintro ⟨m, _, he⟩ j
      exact (he (j+1)).symm
  · rintro N instN HN bN BN f ⟨af, df, fb, fB⟩
    refine ⟨fun n x hx k => df _ _ (hx k), ?_, ?_, ?_, fun x j => rfl⟩
    · intro x k
      cases k <;> simp only [diffNeg, af, fb, fB]
    · rintro n x ⟨hx, K, hK⟩
      refine ⟨fun k => df _ _ (hx k), K, ?_⟩
      intro k hk
      simp only [hK k hk, atZero af]
    · intro x k
      simp only [diffPer, af, fb, fB]
  · rintro ι L ⟨ai, di, bi, Bi⟩
    constructor
    · rintro n x ⟨hx, K, hK⟩
      refine ⟨fun k => grade (di _ _ (hx (k+1))) (by omega), K-1, ?_⟩
      intro k hk
      rw [cartanPerHomotopy, hK (k+1) (by omega), atZero ai]
    · intro x k
      simp only [diffPer, cartanPerHomotopy, sub_add_cancel, add_sub_cancel_right, ai]
      rw [add_add_add_comm, bi, zero_add, Bi]
