import OMAStatements.S_mo_443519

namespace OMA.Mo443519Aux

open OMA.S_mo_443519

private theorem factor (D : TangentDiffData) :
    ∃ bar : NormalSpace D → D.TW,
      (∀ u, bar (Quot.mk (OrbitRel D) u) = D.dPhi u) ∧
      (∀ bar' : NormalSpace D → D.TW,
        (∀ u, bar' (Quot.mk (OrbitRel D) u) = D.dPhi u) → bar' = bar) ∧
      ((∀ u, D.dPhi u = D.zW → D.inOrbit u) →
        ∀ x y, bar x = bar y → x = y) ∧
      ((∀ w, ∃ u, D.dPhi u = w) → ∀ w, ∃ x, bar x = w) := by
  have respect : ∀ u v, OrbitRel D u v → D.dPhi u = D.dPhi v := by
    intro u v huv
    have hx : D.addX (D.addX u (D.negX v)) v = u := by
      rw [D.addX_assoc, D.addX_comm (D.negX v) v, D.addX_neg,
        D.addX_comm u D.zX, D.zero_addX]
    calc
      D.dPhi u = D.dPhi (D.addX (D.addX u (D.negX v)) v) := congrArg D.dPhi hx.symm
      _ = D.dPhi v := by rw [D.dPhi_add, D.dPhi_orbit_zero _ huv, D.zero_addW]
  let bar : NormalSpace D → D.TW := Quot.lift D.dPhi respect
  refine ⟨bar, fun _ => rfl, ?_, ?_, ?_⟩
  · intro bar' h
    funext x
    exact Quot.inductionOn x h
  · intro h x y
    refine Quot.inductionOn x (fun u => ?_)
    refine Quot.inductionOn y (fun v => ?_)
    intro huv
    change D.dPhi u = D.dPhi v at huv
    apply Quot.sound
    apply h
    rw [D.dPhi_add, D.dPhi_neg, huv, D.addW_neg]
  · intro h w
    obtain ⟨u, hu⟩ := h w
    exact ⟨Quot.mk (OrbitRel D) u, hu⟩

variable (F : FieldCharNe2)

private theorem addZero (a : F.K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem cancel (a b c : F.K) (h : F.add a b = F.add a c) : b = c := by
  have h' := congrArg (F.add (F.neg a)) h
  simp only [← F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, F.zero_add] at h'
  exact h'

private theorem negZero : F.neg F.zero = F.zero := by
  simpa only [F.zero_add] using F.add_neg F.zero

private theorem mulZero (a : F.K) : F.mul a F.zero = F.zero := by
  apply cancel F (F.mul a F.zero)
  rw [addZero, ← F.left_distrib, F.zero_add]

private theorem zeroMul (a : F.K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mulZero]

private theorem mulNeg (a b : F.K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply cancel F (F.mul a b)
  rw [← F.left_distrib, F.add_neg, mulZero, F.add_neg]

private theorem negNeg (a : F.K) : F.neg (F.neg a) = a := by
  apply cancel F (F.neg a)
  rw [F.add_neg, F.add_comm (F.neg a) a, F.add_neg]

private theorem mulNegNeg (a b : F.K) :
    F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [mulNeg, F.mul_comm (F.neg a) b, mulNeg, negNeg, F.mul_comm b a]

private theorem freeA1 (u : F.K) : dPhiA1 F F.one u = F.mul (F.add F.one F.one) u := by
  unfold dPhiA1
  rw [F.mul_comm (F.add F.one F.one) F.one, F.one_mul]

private theorem freeA2 (p : F.K × F.K) :
    dPhiA2 F (F.one, F.zero) p = (F.mul (F.add F.one F.one) p.1, p.2, F.zero) := by
  simp only [dPhiA2, F.mul_comm (F.add F.one F.one) F.one, F.one_mul,
    mulZero, zeroMul, F.zero_add]

private theorem freeCone (q : F.K × F.K × F.K) :
    dConeEq F (phiA2 F (F.one, F.zero)) q = q.2.2 := by
  simp only [dConeEq, phiA2, F.one_mul, mulZero, zeroMul, F.zero_add, negZero, addZero]

private theorem halfLeft (u : F.K) :
    F.mul F.half (F.mul (F.add F.one F.one) u) = u := by
  rw [← F.mul_assoc, F.mul_comm F.half (F.add F.one F.one), F.two_mul_half, F.one_mul]

private theorem halfRight (u : F.K) :
    F.mul (F.add F.one F.one) (F.mul F.half u) = u := by
  rw [← F.mul_assoc, F.two_mul_half, F.one_mul]

end OMA.Mo443519Aux

open OMA.S_mo_443519 OMA.Mo443519Aux in
theorem OMA.solution : type_of% @OMA.S_mo_443519.main := by
  refine ⟨factor, ?_, ?_, ?_⟩
  · intro dimX dimO dimKer rankD dimW dimTW hO hRank hW hTW
    refine ⟨by omega, hTW, ⟨by omega, by omega⟩, ?_⟩
    intro h
    exact ⟨by omega, by omega⟩
  · intro F
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      simp only [phiA2, mulNegNeg]
    · rintro ⟨u, v⟩
      change F.add (F.mul (F.mul u u) (F.mul v v))
        (F.neg (F.mul (F.mul u v) (F.mul u v))) = F.zero
      have h : F.mul (F.mul u u) (F.mul v v) = F.mul (F.mul u v) (F.mul u v) := by
        simp only [F.mul_assoc]
        conv_lhs => rw [← F.mul_assoc u v v, F.mul_comm u v, F.mul_assoc]
      rw [h, F.add_neg]
    · intro p
      simp only [dPhiA2, mulZero, zeroMul, F.zero_add]
    · intro q
      simp only [dConeEq, mulZero, zeroMul, F.zero_add, negZero]
    · intro p
      rw [freeCone, freeA2]
    · intro p q h
      rw [freeA2, freeA2] at h
      apply Prod.ext
      · simpa only [halfLeft] using congrArg (fun t : F.K × F.K × F.K => F.mul F.half t.1) h
      · exact congrArg (fun t : F.K × F.K × F.K => t.2.1) h
    · rintro ⟨a, b, c⟩ h
      rw [freeCone] at h
      change c = F.zero at h
      subst c
      exact ⟨(F.mul F.half a, b), by rw [freeA2, halfRight]⟩
  · intro F
    have hz (u : F.K) : dPhiA1 F F.zero u = F.zero := by
      simp only [dPhiA1, mulZero, zeroMul]
    refine ⟨fun u => mulNegNeg F u u, hz, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨u, hu⟩ := h F.one
      exact F.one_ne_zero (hu.symm.trans (hz u))
    · intro u v h
      rw [freeA1, freeA1] at h
      simpa only [halfLeft] using congrArg (F.mul F.half) h
    · intro w
      exact ⟨F.mul F.half w, by rw [freeA1, halfRight]⟩
