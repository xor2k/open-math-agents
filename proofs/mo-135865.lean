import OMAStatements.S_mo_135865

open OMA.S_mo_135865

namespace BlowupProof

variable {G R X Y : Type} {r : Nat} {hr : 0 < r}

lemma basis (C : CommRingData R) (h : 0 < r) (a : Fin r → R)
    (k : Nat) (hk : k < r) (i : Fin r) :
    xiPow C h a k i = if i.val = k then C.one else C.zero := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change mulXi C h a (xiPow C h a k) i = _
    simp only [mulXi, ih (by omega), if_neg (show r - 1 ≠ k by omega),
      C.mul_zero, C.add_zero]
    split <;> (repeat' split) <;> first | rfl | omega

lemma relation (C : CommRingData R) (h : 0 < r) (a : Fin r → R) :
    xiPow C h a r = a := by
  cases r with
  | zero => omega
  | succ n =>
    funext i
    change mulXi C h a (xiPow C h a n) i = _
    simp only [mulXi, basis C h a n (Nat.lt_succ_self n), Nat.add_sub_cancel,
      if_true, C.mul_one]
    split
    · rfl
    · rw [if_neg (by omega), C.zero_add]

lemma expand (C : CommRingData R) (h : 0 < r) (a f : Fin r → R) :
    pbFinSum C (fun k : Fin r => pbSmul C (f k) (xiPow C h a k.val)) = f := by
  funext i
  have aux (n : Nat) (hn : n ≤ r) :
      pbFinSum C (fun k : Fin n => pbSmul C (f ⟨k.val, by omega⟩)
        (xiPow C h a k.val)) i = if i.val < n then f i else C.zero := by
    induction n with
    | zero => simp [pbFinSum, pbZero]
    | succ n ih =>
      simp only [pbFinSum, pbAdd, ih (by omega), pbSmul, basis C h a n hn]
      by_cases e : i.val = n
      · have eq : (⟨n, hn⟩ : Fin r) = i := Fin.ext e.symm
        rw [if_neg (by omega), if_pos e, C.mul_one, C.zero_add, eq, if_pos (by omega)]
      · rw [if_neg e, C.mul_zero, C.add_zero]
        (repeat' split) <;> first | rfl | omega
  exact (aux r (Nat.le_refl r)).trans (if_pos i.isLt)

lemma mapSum (H : CohomRing G R) (g : G) {n : Nat} (F : Fin n → ProjBundleElem R r) :
    pbPull H g (pbFinSum H.ring F) = pbFinSum H.ring (fun i => pbPull H g (F i)) := by
  induction n with
  | zero => exact funext fun _ => H.pull_zero g
  | succ n ih =>
    rw [pbFinSum, pbFinSum, ← ih]
    exact funext fun _ => H.pull_add g _ _

lemma mapPow (H : CohomRing G R) (h : 0 < r) (a : Fin r → R)
    (ha : ∀ i, IsGInvariant H (a i)) (g : G) (k : Nat) (f : Fin r → R) :
    pbPull H g (mulXiPow H.ring h a k f) = mulXiPow H.ring h a k (pbPull H g f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mulXiPow, mulXiPow, ← ih]
    funext i
    simp only [pbPull, mulXi]
    split <;> simp only [H.pull_add, H.pull_ring_mul, ha i g]

lemma cancel (C : CommRingData R) (x y : R) (h : C.add x (C.neg y) = C.zero) : x = y := by
  calc
    x = C.add (C.add x (C.neg y)) y := by rw [C.add_assoc, C.add_left_neg, C.add_zero]
    _ = y := by rw [h, C.zero_add]

lemma doubleNeg (C : CommRingData R) (x : R) : C.neg (C.neg x) = x :=
  cancel C _ _ (C.add_left_neg _)

lemma negZero (C : CommRingData R) : C.neg C.zero = C.zero :=
  (C.add_zero _).symm.trans (C.add_left_neg _)

variable (D : BlowupCohomData G X Y R r hr)

def pos (k : Fin (r - 1)) : Fin r := ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩

lemma determine (u v : Y) (hp : D.piPush u = D.piPush v)
    (hj : ∀ k : Fin (r - 1), D.jPull u (pos k) = D.jPull v (pos k)) : u = v := by
  apply cancel D.HY.ring
  apply D.blowup_exact
  · rw [D.piPush_add, D.piPush_neg, hp, D.HX.ring.add_comm, D.HX.ring.add_left_neg]
  · intro k
    change D.jPull _ (pos k) = _
    rw [D.jPull_add, D.jPull_neg]
    simp only [pbAdd, pbNeg, hj k, D.HZ.ring.add_comm (D.jPull v (pos k)),
      D.HZ.ring.add_left_neg]

lemma pushTheta (x : X) (b : BlowupComp R r) :
    D.piPush (blowupTheta D x b) = x := by
  rw [blowupTheta, blowupPhi, D.piPush_add, D.piPush_piPull,
    D.piPush_jPush_lower, D.HX.ring.add_zero]

lemma coeffTheta (x : X) (b : BlowupComp R r) (k : Fin (r - 1)) :
    D.jPull (blowupTheta D x b) (pos k) = D.HZ.ring.neg (b k) := by
  rw [blowupTheta, blowupPhi, D.jPull_add, D.self_intersection]
  simp [pbAdd, pbNeg, pos, D.jPull_piPull_pos, mulXi, embedLower,
    k.isLt, D.HZ.ring.mul_zero, D.HZ.ring.add_zero, D.HZ.ring.zero_add]

lemma psi (y : Y) (k : Fin (r - 1)) :
    blowupPsi D y k = D.HZ.ring.neg (D.jPull y (pos k)) := by
  simp [blowupPsi, CommRingData.sub, D.jPull_add, D.jPull_neg, pbAdd, pbNeg,
    D.jPull_piPull_pos, negZero, D.HZ.ring.add_zero, pos]

lemma mapPhi (g : G) (b : BlowupComp R r) :
    D.HY.pull g (blowupPhi D b) = blowupPhi D (compPull D.HZ g b) := by
  rw [blowupPhi, blowupPhi, D.jPush_equiv]
  apply congrArg D.jPush
  funext i
  simp only [pbPull, embedLower, compPull]
  split <;> first | rfl | exact D.HZ.pull_zero g

lemma mapJ (g : G) (y : Y) (i : Fin r) :
    D.jPull (D.HY.pull g y) i = D.HZ.pull g (D.jPull y i) :=
  congrFun (D.jPull_equiv g y).symm i

lemma fixedDiff (ht : IsTrivialAction D.HZ) (g : G) (y : Y) :
    D.HY.ring.sub (D.HY.pull g y) y =
      D.piPull (D.HX.ring.sub (D.HX.pull g (D.piPush y)) (D.piPush y)) := by
  apply determine D
  · rw [CommRingData.sub, D.piPush_add, D.piPush_neg, ← D.piPush_equiv,
      D.piPush_piPull]
    rfl
  · intro k
    rw [CommRingData.sub, D.jPull_add, D.jPull_neg]
    simp only [pbAdd, pbNeg, mapJ, ht g, pos, D.jPull_piPull_pos]
    rw [D.HZ.ring.add_comm, D.HZ.ring.add_left_neg]

end BlowupProof

namespace BlowupProof

lemma splitSum (m n : Nat) (f : Fin (m + n) → Int) :
    finSum intCommRing f =
      finSum intCommRing (fun i : Fin m => f ⟨i.val, by omega⟩) +
      finSum intCommRing (fun i : Fin n => f ⟨m + i.val, by omega⟩) := by
  induction n with
  | zero => exact (Int.add_zero _).symm
  | succ n ih =>
    change finSum intCommRing (n := (m + n) + 1) f = _
    rw [finSum, ih]
    simp only [finSum, intCommRing, Int.add_assoc]
    rfl

lemma traceAdd {m n : Nat} (A : Fin m → Fin m → Int) (B : Fin n → Fin n → Int) :
    matTrace (directSumMat A B) = matTrace A + matTrace B := by
  unfold matTrace
  rw [splitSum m n]
  have h (i : Nat) : ¬ m + i < m := by omega
  simp [directSumMat, h]

lemma traceCopies (k n : Nat) (A : Fin n → Fin n → Int) :
    matTrace (copiesMat k n A) = (k : Int) * matTrace A := by
  cases Nat.eq_zero_or_pos n with
  | inl e =>
    subst n
    simp [matTrace, copiesMat, finSum, intCommRing]
  | inr hn =>
    let d (i : Nat) := A ⟨i % n, Nat.mod_lt _ hn⟩ ⟨i % n, Nat.mod_lt _ hn⟩
    have aux (j : Nat) : finSum intCommRing (fun i : Fin (j*n) => d i.val) =
        (j : Int) * matTrace A := by
      induction j with
      | zero => rw [Nat.zero_mul, Int.natCast_zero, Int.zero_mul]; rfl
      | succ j ih =>
        rw [Nat.succ_mul, Int.natCast_succ, Int.add_mul, Int.one_mul, ← ih, splitSum (j*n) n]
        simp [d, Nat.mod_eq_of_lt, matTrace]
    simpa [matTrace, copiesMat, hn, d] using aux k

lemma traceId (n : Nat) : matTrace (idMat n) = (n : Int) := by
  unfold matTrace idMat
  simp only [if_true]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum, ih, Int.natCast_succ]
    rfl

end BlowupProof

open BlowupProof

theorem OMA.solution : type_of% @OMA.S_mo_135865.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G R H r hr a ha
    have unit (g : G) : pbPull H g (pbOne H.ring r) = pbOne H.ring r := by
      funext i
      simp only [pbPull, pbOne]
      split <;> first | exact H.pull_zero g | exact H.pull_one_ring g
    have powers (g : G) (k : Nat) :
        pbPull H g (xiPow H.ring hr a k) = xiPow H.ring hr a k := by
      rw [xiPow, mapPow H hr a ha, unit]
    refine ⟨fun f => funext fun i => H.pull_one (f i),
      fun g h f => funext fun i => H.pull_mul g h (f i), ?_, ?_, unit,
      fun g f b => funext fun i => H.pull_add g (f i) (b i), ?_,
      fun g => powers g 1, powers, ?_, ?_, expand H.ring hr a, ?_,
      fun ht g f => funext fun i => ht g (f i)⟩
    · intro g f
      funext i
      simp only [pbPull, ← H.pull_mul, H.grp.mul_right_inv, H.pull_one]
    · intro g f
      funext i
      simp only [pbPull, ← H.pull_mul, H.grp.mul_left_inv, H.pull_one]
    · intro g f b
      rw [pbMul, pbMul, mapSum]
      apply congrArg (pbFinSum H.ring)
      funext j
      rw [← mapPow H hr a ha]
      exact funext fun i => H.pull_ring_mul g _ _
    · intro g x
      funext i
      simp only [pbPull, pPull]
      split <;> first | rfl | exact H.pull_zero g
    · rw [relation, expand]
    · intro f b e
      rwa [expand, expand] at e
  · intro G X Y R r hr D
    refine ⟨pushTheta D, ?_, ?_, mapPhi D, ?_, ?_, ?_⟩
    · intro x b
      funext k
      rw [psi, coeffTheta, doubleNeg]
    · intro y
      apply determine D
      · exact pushTheta D _ _
      · intro k
        rw [coeffTheta, psi, doubleNeg]
    · intro g x b
      rw [blowupTheta, D.HY.pull_add, D.piPull_equiv, mapPhi]
      rfl
    · intro g y
      funext k
      rw [compPull, psi, psi, mapJ, D.HZ.pull_neg]
    · intro ht
      refine ⟨?_, ?_, fixedDiff D ht⟩
      · intro g b
        rw [mapPhi]
        exact congrArg (blowupPhi D) (funext fun i => ht g (b i))
      · intro g y hy
        apply determine D
        · rw [← D.piPush_equiv, hy, D.HX.pull_zero]
        · intro k
          rw [mapJ, ht g]
  · refine ⟨?_, ⟨(1, 1), by unfold ProjEquiv; decide⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    intro g p q e
    cases g with
    | false => exact e
    | true =>
      unfold ProjEquiv at *
      simp [z2ActNormal, Int.mul_neg, e]
  · refine ⟨⟨fun _ => (1, 0), ?_⟩, ⟨fun _ => (1, 0), ?_⟩, ?_⟩
    · intro e
      have h : (0 : Int) = 1 := congrArg Prod.fst (congrFun e ⟨0, by decide⟩)
      exact absurd h (by decide)
    · intro e
      have h : (0 : Int) = 1 := congrArg Prod.fst (congrFun e ⟨0, by decide⟩)
      exact absurd h (by decide)
    · intro b
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · funext i
        apply Prod.ext <;> exact Int.add_comm _ _
      · intro i
        apply Prod.ext <;>
          simp [intProdRing, CommRingData.sub, compPull, twoPtCohomZ2, swapPull] <;> omega
      · intro i
        apply Prod.ext <;>
          simp [intProdRing, CommRingData.sub, compPull, twoPtCohomZ2, swapPull] <;> omega
  · constructor
    · intro m n k A B
      rw [traceAdd, traceCopies]
    · intro m n k A
      rw [traceAdd, traceCopies, traceId]
