import OMAStatements.S_mo_251484

open OMA.S_mo_251484

namespace CharacterProof

variable {G : FinGroup} {N : NormalSubgroup G} {R : CharRing}
  {TG : IrrTable G R} {TN : NormalIrrTable G N R} {k l : Nat}

private theorem invInv (G : FinGroup) (g : Fin G.n) : G.inv (G.inv g) = g := by
  calc
    _ = G.mul (G.inv (G.inv g)) (G.mul (G.inv g) g) := by rw [G.mul_left_inv, G.mul_one]
    _ = _ := by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]

private theorem findSpec (p : Fin k → Bool) (d : Fin k) (i : Nat) (hi : i ≤ k)
    (a : Fin k) (ha : a.val < i) (hp : p a = true) :
    p (findFinAux p d i hi) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [findFinAux]
    split
    · assumption
    · apply ih
      have h : a.val ≠ i := by
        intro he
        have e : a = ⟨i, hi⟩ := Fin.ext he
        rw [e] at hp
        contradiction
      omega

private theorem preIncl (N : NormalSubgroup G) (a : Fin N.m) :
    preimageN G N (N.incl a) = a := by
  apply N.incl_inj
  exact of_decide_eq_true (findSpec (fun x => decide (N.incl x = N.incl a))
    ⟨0, N.pos⟩ N.m (Nat.le_refl _) a a.isLt (by simp))

private def turn (G : FinGroup) (g x : Fin G.n) := G.mul (G.mul (G.inv g) x) g

private theorem unturn (G : FinGroup) (g x : Fin G.n) :
    turn G (G.inv g) (turn G g x) = x := by
  have h : G.mul g (G.inv g) = G.one := by
    simpa only [invInv] using G.mul_left_inv (G.inv g)
  unfold turn
  rw [invInv]
  simp only [G.mul_assoc, h, G.mul_one]
  rw [← G.mul_assoc, h, G.one_mul]

private theorem inclTurn (N : NormalSubgroup G) (g : Fin G.n) (a : Fin N.m) :
    N.incl (conjN G N g a) = turn G g (N.incl a) := by
  have h := N.normal (G.inv g) _ ((N.mem_iff _).mpr ⟨a, rfl⟩)
  rw [invInv] at h
  obtain ⟨b, hb⟩ := (N.mem_iff _).mp h
  change N.incl (preimageN G N (turn G g (N.incl a))) = _
  unfold turn
  rw [← hb, preIncl]

private theorem undo (N : NormalSubgroup G) (g : Fin G.n) (a : Fin N.m) :
    conjN G N (G.inv g) (conjN G N g a) = a := by
  apply N.incl_inj
  rw [inclTurn, inclTurn, unturn]

private theorem addZero (R : CharRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem cancelAdd {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have e := congrArg (R.add (R.neg a)) h
  rwa [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at e

private theorem mulZero (R : CharRing) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  apply cancelAdd (a := R.mul x R.zero)
  rw [← R.left_distrib, R.zero_add, addZero]

private theorem zeroMul (R : CharRing) (x : R.Carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm, mulZero]

private theorem castAdd (R : CharRing) (x y : Nat) :
    natCast R (x + y) = R.add (natCast R x) (natCast R y) := by
  induction y with
  | zero => exact (addZero R _).symm
  | succ y ih => rw [Nat.add_succ, natCast, ih, R.add_assoc, natCast]

private theorem castMul (R : CharRing) (x y : Nat) :
    natCast R (x * y) = R.mul (natCast R x) (natCast R y) := by
  induction x with
  | zero => rw [Nat.zero_mul, natCast, zeroMul]
  | succ x ih =>
    rw [Nat.succ_mul, castAdd, ih, natCast, R.mul_comm _ (natCast R y),
      R.mul_comm _ (natCast R y), R.left_distrib, R.mul_comm (natCast R y) R.one, R.one_mul]

private theorem castInj (R : CharRing) {x y : Nat} (h : natCast R x = natCast R y) :
    x = y := by
  have nz (n : Nat) (hn : 0 < n) (he : natCast R n = R.zero) : False := by
    have e : Nat.rec R.zero (fun _ z => R.add z R.one) n = natCast R n := by
      clear hn he
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (fun z => R.add z R.one) ih
    apply R.one_ne_zero
    apply R.nat_pos_cancel n _ _ hn
    rw [e, he, zeroMul, zeroMul]
  have lt (a b : Nat) (hab : a < b) (eq : natCast R a = natCast R b) : False := by
    rw [← Nat.add_sub_of_le (Nat.le_of_lt hab), castAdd] at eq
    exact nz (b-a) (by omega) (cancelAdd (eq.symm.trans (addZero R _).symm))
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun e => lt y x e h.symm))
    (Nat.le_of_not_gt (fun e => lt x y e h))

private theorem sumEq {f g : Fin k → R.Carrier} (h : ∀ i, f i = g i) :
    finSum R f = finSum R g := congrArg (finSum R) (funext h)

private theorem sumZero (R : CharRing) (k : Nat) :
    finSum R (fun _ : Fin k => R.zero) = R.zero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [finSum, ih, R.zero_add]

private theorem single (j : Fin k) (f : Fin k → R.Carrier)
    (h : ∀ i, i ≠ j → f i = R.zero) : finSum R f = f j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rw [finSum]
    have last : (Fin.last k).val = k := rfl
    by_cases hj : j = Fin.last k
    · subst j
      have e : (fun i : Fin k => f i.castSucc) = fun _ => R.zero := by
        funext i
        exact h _ (fun he => (Nat.ne_of_lt i.isLt) (Fin.ext_iff.mp he))
      rw [e, sumZero, R.zero_add]
    · let b : Fin k := ⟨j.val, by omega⟩
      have hb : b.castSucc = j := Fin.ext rfl
      rw [h _ (Ne.symm hj), addZero, ih b _ (fun i hi => h _ (fun e =>
        hi (Fin.ext (show i.val = b.val from congrArg (fun z : Fin (k+1) => z.val) (e.trans hb.symm))))), hb]

private theorem sumAdd (f g : Fin k → R.Carrier) :
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  have swap (a b c d : R.Carrier) :
      R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
    rw [R.add_assoc, ← R.add_assoc b, R.add_comm b c, R.add_assoc c, R.add_assoc a]
  induction k with
  | zero => exact (R.zero_add _).symm
  | succ k ih =>
    rw [finSum, finSum, finSum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact swap _ _ _ _

private theorem exchange (f : Fin k → Fin l → R.Carrier) :
    finSum R (fun i => finSum R (fun j => f i j)) =
      finSum R (fun j => finSum R (fun i => f i j)) := by
  induction k with
  | zero => exact (sumZero R l).symm
  | succ k ih =>
    rw [finSum, ih (fun i j => f i.castSucc j), ← sumAdd]
    rfl

private theorem pull (c : R.Carrier) (f : Fin k → R.Carrier) :
    finSum R (fun i => R.mul c (f i)) = R.mul c (finSum R f) := by
  induction k with
  | zero => exact (mulZero R c).symm
  | succ k ih => rw [finSum, finSum, ih, R.left_distrib]

private theorem constantSum (c : R.Carrier) (k : Nat) :
    finSum R (fun _ : Fin k => c) = R.mul (natCast R k) c := by
  induction k with
  | zero => exact (zeroMul R c).symm
  | succ k ih =>
    rw [finSum, ih, natCast, R.mul_comm _ c, R.mul_comm _ c, R.left_distrib,
      R.mul_comm c R.one, R.one_mul]

private theorem reindex (e : Fin k → Fin l) (inj : ∀ a b, e a = e b → a = b)
    (f : Fin l → R.Carrier) (supp : ∀ y, (∀ a, e a ≠ y) → f y = R.zero) :
    finSum R (fun x => f (e x)) = finSum R f := by
  let d (x : Fin k) (y : Fin l) := if e x = y then f y else R.zero
  have row (x : Fin k) : finSum R (d x) = f (e x) := by
    rw [single (e x) _ (fun y hy => if_neg (Ne.symm hy))]
    exact if_pos rfl
  rw [show (fun x => f (e x)) = (fun x => finSum R (d x)) from funext (fun x => (row x).symm)]
  rw [exchange]
  apply sumEq
  intro y
  by_cases h : ∃ a, e a = y
  · obtain ⟨a, ha⟩ := h
    rw [single a _ (fun b hb => if_neg (fun eq => hb (inj b a (eq.trans ha.symm))))]
    exact if_pos ha
  · have hn : ∀ a, e a ≠ y := fun a ha => h ⟨a, ha⟩
    rw [supp y hn]
    exact (sumEq (fun a => if_neg (hn a))).trans (sumZero R k)

private def pair (R : CharRing) (f h : Fin k → R.Carrier) :=
  finSum R (fun a => R.mul (f a) (R.conj (h a)))

private theorem pairSum (f : Fin l → Fin k → R.Carrier) (h : Fin k → R.Carrier) :
    pair R (fun a => finSum R (fun i => f i a)) h =
      finSum R (fun i => pair R (f i) h) := by
  unfold pair
  rw [exchange (fun i a => R.mul (f i a) (R.conj (h a)))]
  apply sumEq
  intro a
  rw [R.mul_comm, ← pull]
  exact sumEq (fun _ => R.mul_comm _ _)

private theorem pairMul (c : R.Carrier) (f h : Fin k → R.Carrier) :
    pair R (fun a => R.mul c (f a)) h = R.mul c (pair R f h) := by
  unfold pair
  rw [← pull]
  exact sumEq (fun _ => R.mul_assoc _ _ _)

private theorem pairOrtho (f : Fin l → Fin k → R.Carrier)
    (ortho : ∀ i j, pair R (f i) (f j) = if i = j then natCast R k else R.zero)
    (m : Fin l → Nat) (j : Fin l) :
    pair R (fun a => finSum R (fun i => R.mul (natCast R (m i)) (f i a))) (f j) =
      natCast R (m j * k) := by
  rw [pairSum (fun i a => R.mul (natCast R (m i)) (f i a))]
  rw [single j]
  · rw [pairMul, ortho, if_pos rfl, castMul]
  · intro i hi
    rw [pairMul, ortho, if_neg hi, mulZero]

private theorem pairFlip (f h : Fin k → R.Carrier) {n : Nat}
    (he : pair R f h = natCast R n) : pair R h f = natCast R n := by
  have hz : R.conj R.zero = R.zero := by
    apply cancelAdd (a := R.conj R.zero)
    rw [← R.conj_add, R.zero_add, addZero]
  have hc : R.conj (natCast R n) = natCast R n := by
    clear he
    induction n with
    | zero => exact hz
    | succ n ih => rw [natCast, R.conj_add, ih, R.conj_one]
  rw [← hc, ← he]
  clear he
  induction k with
  | zero => exact hz.symm
  | succ k ih =>
    unfold pair at *
    rw [finSum, finSum, R.conj_add, R.conj_mul, R.conj_conj, R.mul_comm (h (Fin.last k))]
    rw [ih (fun a => f a.castSucc) (fun a => h a.castSucc)]

private theorem invariantPair (g : Fin G.n) (f h : Fin N.m → R.Carrier) :
    pair R (conjFuncN G N R g f) (conjFuncN G N R g h) = pair R f h := by
  apply reindex (conjN G N g) _ (fun a => R.mul (f a) (R.conj (h a)))
  · intro a ha
    exact False.elim (ha (conjN G N (G.inv g) a) (by
      simpa only [invInv] using undo N (G.inv g) a))
  · intro a b hab
    rw [← undo N g a, ← undo N g b, hab]

variable (C : ResIndCompat G N R TG TN)

private theorem restriction (i : Fin TG.r) (j : Fin TN.r) :
    pair R (resFunc G N R (TG.chi i)) (TN.theta j) = natCast R (C.resMult i j * N.m) := by
  rw [funext (C.res_decomp i)]
  exact pairOrtho TN.theta TN.ortho _ j

private theorem fixedRes (TG : IrrTable G R) (N : NormalSubgroup G)
    (i : Fin TG.r) (g : Fin G.n) :
    conjFuncN G N R g (resFunc G N R (TG.chi i)) = resFunc G N R (TG.chi i) := by
  funext a
  unfold conjFuncN resFunc
  rw [inclTurn, turn]
  simpa only [invInv] using TG.isClass i (G.inv g) (N.incl a)

private theorem multInv (i : Fin TG.r) (g : Fin G.n) (j : Fin TN.r) :
    C.resMult i (TN.conjIdx g j) = C.resMult i j := by
  have e := invariantPair (N := N) (R := R) g (resFunc G N R (TG.chi i)) (TN.theta j)
  rw [fixedRes, funext (TN.conj_eq g j), restriction C, restriction C] at e
  exact Nat.eq_of_mul_eq_mul_right N.pos (castInj R e)

private theorem extIncl (N : NormalSubgroup G) (f : Fin N.m → R.Carrier) (a : Fin N.m) :
    extZeroN G N R f (N.incl a) = f a := by
  rw [extZeroN, if_pos ((N.mem_iff _).mpr ⟨a, rfl⟩), preIncl]

private theorem inducedRes (TN : NormalIrrTable G N R) (j : Fin TN.r) :
    resFunc G N R (scaledInd G N R (TN.theta j)) =
      fun a => finSum R (fun g => TN.theta (TN.conjIdx g j) a) := by
  funext a
  apply sumEq
  intro g
  change extZeroN G N R (TN.theta j) (turn G g (N.incl a)) = _
  rw [← inclTurn, extIncl]
  exact TN.conj_eq g j a

private theorem inducedPair (TN : NormalIrrTable G N R) (TG : IrrTable G R)
    (j : Fin TN.r) (i : Fin TG.r) :
    pair R (scaledInd G N R (TN.theta j)) (TG.chi i) =
      R.mul (natCast R G.n) (pair R (TN.theta j) (resFunc G N R (TG.chi i))) := by
  let f := scaledInd G N R (TN.theta j)
  have e : pair R (resFunc G N R f) (resFunc G N R (TG.chi i)) = pair R f (TG.chi i) := by
    apply reindex N.incl N.incl_inj (fun x => R.mul (f x) (R.conj (TG.chi i x)))
    intro y hy
    have z : f y = R.zero := by
      refine Eq.trans ?_ (sumZero R G.n)
      apply sumEq
      intro g
      apply if_neg
      intro hm
      obtain ⟨a, ha⟩ := (N.mem_iff _).mp hm
      apply hy (conjN G N (G.inv g) a)
      rw [inclTurn, ha]
      exact unturn G g y
    rw [z, zeroMul]
  unfold f at e
  rw [← e, inducedRes, pairSum (fun g => TN.theta (TN.conjIdx g j)), ← constantSum]
  apply sumEq
  intro g
  have h := invariantPair (N := N) (R := R) g (TN.theta j) (resFunc G N R (TG.chi i))
  rwa [fixedRes, funext (TN.conj_eq g j)] at h

private theorem reciprocity (j : Fin TN.r) (i : Fin TG.r) :
    C.indMult j i = C.resMult i j := by
  have e := inducedPair TN TG j i
  rw [funext (C.ind_decomp j), pairMul,
    pairOrtho TG.chi TG.ortho (C.indMult j) i, pairFlip _ _ (restriction C i j),
    ← castMul, ← castMul] at e
  have h := castInj R e
  rw [Nat.mul_comm G.n, Nat.mul_comm (C.resMult i j), Nat.mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right G.pos (Nat.eq_of_mul_eq_mul_left N.pos h)

private theorem sumWitness (R : CharRing) (f : Fin k → Nat) :
    ∃ n : Nat, finSum R (fun i => natCast R (f i)) = natCast R n ∧ ∀ i, f i ≤ n := by
  induction k with
  | zero => exact ⟨0, rfl, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨n, hn, hb⟩ := ih (fun i => f i.castSucc)
    refine ⟨n + f (Fin.last k), by rw [finSum, hn, castAdd], ?_⟩
    intro i
    by_cases h : i = Fin.last k
    · rw [h]; omega
    · have last : (Fin.last k).val = k := rfl
      let b : Fin k := ⟨i.val, by omega⟩
      have e : b.castSucc = i := Fin.ext rfl
      have t := hb b
      rw [e] at t
      omega

private theorem orbit (i : Fin TG.r) (j k : Fin TN.r)
    (hj : 0 < C.resMult i j) (hk : 0 < C.resMult i k) :
    ∃ g : Fin G.n, TN.conjIdx g j = k := by
  apply Decidable.byContradiction
  intro hn
  have h : pair R (resFunc G N R (scaledInd G N R (TN.theta j))) (TN.theta k) = R.zero := by
    rw [inducedRes, pairSum (fun g => TN.theta (TN.conjIdx g j))]
    refine Eq.trans ?_ (sumZero R G.n)
    apply sumEq
    intro g
    exact (TN.ortho _ _).trans (if_neg (fun e => hn ⟨g, e⟩))
  let p (x : Fin TG.r) := C.indMult j x * (C.resMult x k * N.m)
  obtain ⟨n, he, hb⟩ := sumWitness R p
  have expand : resFunc G N R (scaledInd G N R (TN.theta j)) =
      fun a => R.mul (natCast R N.m) (finSum R (fun x =>
        R.mul (natCast R (C.indMult j x)) (resFunc G N R (TG.chi x) a))) :=
    funext (fun a => C.ind_decomp j (N.incl a))
  rw [expand, pairMul, pairSum (fun x a =>
    R.mul (natCast R (C.indMult j x)) (resFunc G N R (TG.chi x) a))] at h
  have t : natCast R (N.m * n) = R.zero := by
    rw [castMul, ← he, ← h]
    apply congrArg (R.mul _)
    apply sumEq
    intro x
    unfold p
    rw [pairMul, restriction C, castMul]
  have z : N.m * n = 0 := castInj R t
  have pos : 0 < p i := by
    unfold p
    rw [reciprocity C]
    exact Nat.mul_pos hj (Nat.mul_pos hk N.pos)
  exact (Nat.ne_of_gt (Nat.mul_pos N.pos (Nat.lt_of_lt_of_le pos (hb i)))) z

private theorem strict (U : Fin TN.r → Prop) (i : Fin TG.r) :
    IsUnipotentDef2Strict TG TN U i ↔
      ∃ j, U j ∧ C.resMult i j = 1 ∧ ∀ g, TN.conjIdx g j = j := by
  constructor
  · rintro ⟨j, hj, he⟩
    have coeff (k : Fin TN.r) : C.resMult i k * N.m = if j = k then N.m else 0 := by
      have e := (restriction C i k).symm
      rw [funext he] at e
      apply castInj R
      rw [e]
      change scaledInnerN G N R (TN.theta j) (TN.theta k) = _
      rw [TN.ortho]
      split <;> rfl
    have one : C.resMult i j = 1 := by
      apply Nat.eq_of_mul_eq_mul_right N.pos
      rw [coeff, if_pos rfl, Nat.one_mul]
    refine ⟨j, hj, one, fun g => ?_⟩
    by_cases h : j = TN.conjIdx g j
    · exact h.symm
    · have e := coeff (TN.conjIdx g j)
      rw [if_neg h, multInv C, one, Nat.one_mul] at e
      exact False.elim (Nat.ne_of_gt N.pos e)
  · rintro ⟨j, hj, one, fixed⟩
    refine ⟨j, hj, fun a => ?_⟩
    rw [C.res_decomp, single j]
    · rw [one, natCast, natCast, R.zero_add, R.one_mul]
    · intro k hk
      have z : C.resMult i k = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro hp
        obtain ⟨g, hg⟩ := orbit C i j k (by omega) hp
        exact hk (hg.symm.trans (fixed g))
      rw [z, natCast, zeroMul]

end CharacterProof

open CharacterProof

theorem OMA.solution : type_of% @OMA.S_mo_251484.main := by
  refine ⟨?_, fun _ _ _ _ _ C => ⟨reciprocity C, multInv C, orbit C⟩,
    ?_, fun _ _ _ _ _ C => strict C, ?_, ?_, ?_⟩
  · intro G N R TN Idx act fam h g j
    rintro ⟨t, ht⟩
    refine ⟨act g t, ?_⟩
    have e := invariantPair (N := N) (R := R) g (TN.theta j) (fam t)
    rw [funext (TN.conj_eq g j), funext (h g t)] at e
    exact fun hz => ht (e.symm.trans hz)
  · intro G N R TG TN C U hu i
    constructor
    · rintro ⟨j, hj, hp⟩
      refine ⟨⟨j, hp⟩, fun k hk => ?_⟩
      obtain ⟨g, hg⟩ := orbit C i j k hp hk
      rw [← hg]
      exact hu g j hj
    · rintro ⟨⟨j, hp⟩, h⟩
      exact ⟨j, h j hp, hp⟩
  · dsimp only [IsGInvariant, IsUnipotentDef1, IsUnipotentDef2Sum, IsUnipotentDef2Strict]
    decide
  · dsimp only [IsUnipotentDef1, IsUnipotentDef2Strict]
    decide
  · dsimp only [IsUnipotentDef1, IsUnipotentDef2Strict]
    decide
