import OMAStatements.S_mo_206438

open OMA.S_mo_206438

namespace Mo206438

variable {G K V W : Type} {GG : GroupData G} {F : FieldData K}

private lemma cancel (F : FieldData K) {a b c : K}
    (h : F.add a c = F.add b c) : a = b := by
  have e := congrArg (fun t => F.add t (F.neg c)) h
  rw [F.add_assoc, F.add_assoc, F.add_comm c, F.add_left_neg, F.add_zero, F.add_zero] at e
  exact e

private lemma smulZero (M : GModule GG F V) {a : K} {v : V}
    (ha : a ≠ F.zero) (h : M.smul a v = M.vzero) : v = M.vzero := by
  have e := congrArg (M.smul (F.inv a)) h
  rw [← M.smul_assoc, F.mul_comm, F.mul_inv_cancel _ ha, M.smul_one, M.smul_zero_vec] at e
  exact e

private lemma vanish (M : GModule GG F V) (N : GModule GG F W)
    (Z : G → Prop) (χ ψ : G → K)
    (hM : HasCentralCharOn M Z χ) (hN : HasCentralCharOn N Z ψ)
    (hne : ∃ z, Z z ∧ χ z ≠ ψ z) (f : GHom M N) (v : V) :
    f.toFun v = N.vzero := by
  obtain ⟨z, hz, hd⟩ := hne
  have e := f.map_act z v
  rw [hM z hz, hN z hz, f.map_smul] at e
  have hn : F.add (χ z) (F.neg (ψ z)) ≠ F.zero := by
    intro h
    apply hd
    apply cancel F (c := F.neg (ψ z))
    rw [h, F.add_comm, F.add_left_neg]
  apply smulZero N hn
  rw [N.add_smul, e, ← N.add_smul, F.add_comm, F.add_left_neg, N.smul_zero_scalar]

private lemma jordanObstruction (M : GModule GG F V) (φ : AdditiveChar GG F)
    {z : G} {c : K} (h : ∀ v, M.act z v = M.smul c v) (hc : c ≠ F.zero)
    (a : V × V) (ha : a.2 ≠ M.vzero)
    (he : (jordanExt M φ).act z a = (jordanExt M φ).smul c a) :
    φ.toFun z = F.zero := by
  have e := congrArg Prod.fst he
  change M.vadd (M.act z a.1) (M.smul (φ.toFun z) (M.act z a.2)) = M.smul c a.1 at e
  rw [h, h] at e
  have d := congrArg (M.vadd (M.vneg (M.smul c a.1))) e
  rw [← M.vadd_assoc, M.vadd_left_neg, M.vzero_add] at d
  exact Classical.byContradiction fun hn => ha (smulZero M hc (smulZero M hn d))

private lemma castNatAdd (F : FieldData K) (a b : Nat) :
    natCastK F (a + b) = F.add (natCastK F a) (natCastK F b) := by
  induction b with
  | zero => exact (F.add_zero _).symm
  | succ b ih =>
    rw [Nat.add_succ, natCastK, ih, F.add_assoc]
    rfl

private lemma castShift (F : FieldData K) (x : Int) (a b : Nat)
    (h : x + (b : Int) = (a : Int)) :
    F.add (intCastK F x) (natCastK F b) = natCastK F a := by
  cases x with
  | ofNat n =>
    change (n : Int) + (b : Int) = (a : Int) at h
    rw [show a = n + b by omega, castNatAdd]
    rfl
  | negSucc n =>
    rw [Int.negSucc_eq] at h
    change F.add (F.neg (natCastK F (n + 1))) (natCastK F b) = _
    rw [show b = n + 1 + a by omega, castNatAdd F (n + 1) a, ← F.add_assoc, F.add_left_neg, F.zero_add]

private lemma castAdd (F : FieldData K) (x y : Int) :
    intCastK F (x + y) = F.add (intCastK F x) (intCastK F y) := by
  have hx := castShift F x x.toNat (-x).toNat (by omega)
  have hy := castShift F y y.toNat (-y).toNat (by omega)
  apply cancel F (c := natCastK F ((-x).toNat + (-y).toNat))
  rw [castShift F (x + y) (x.toNat + y.toNat) ((-x).toNat + (-y).toNat) (by omega), castNatAdd, castNatAdd,
    F.add_assoc, ← F.add_assoc (intCastK F y), F.add_comm (intCastK F y),
    F.add_assoc (natCastK F (-x).toNat), hy, ← F.add_assoc, hx]

private lemma sumZero (F : FieldData K) {n : Nat} (f : Fin n → K)
    (h : ∀ i, f i = F.zero) : kFinSum F f = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kFinSum, ih _ (fun i => h _), h, F.zero_add]

private lemma sumSingle (F : FieldData K) {n : Nat} (f : Fin n → K) (k : Fin n)
    (h : ∀ j, j.val ≠ k.val → f j = F.zero) : kFinSum F f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [kFinSum]
    by_cases hk : k.val = n
    · rw [sumZero F _ (fun i => h _ (by dsimp only; omega)), F.zero_add]
      exact congrArg f (Fin.ext hk.symm)
    · rw [h ⟨n, Nat.lt_succ_self n⟩ (Ne.symm hk), F.add_zero]
      exact ih _ ⟨k.val, by omega⟩ (fun i hi => h _ hi)

private lemma basis (F : FieldData K) {n : Nat} (j k : Fin n) :
    znCoordChar F j (znBasis k) = if j.val = k.val then F.one else F.zero := by
  unfold znCoordChar znBasis
  by_cases h : j.val = k.val
  · rw [if_pos h, if_pos h]
    exact F.zero_add F.one
  · rw [if_neg h, if_neg h]
    rfl

private lemma binomOne (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, binom, ih, Nat.add_comm]

private lemma sumHead (f : Nat → Nat) (k : Nat) :
    natSumIncl f (k + 1) = f 0 + natSumIncl (fun i => f (i + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [natSumIncl, ih, Nat.add_assoc]
    rfl

private lemma sumAdd (f g : Nat → Nat) (k : Nat) :
    natSumIncl (fun i => f i + g i) k = natSumIncl f k + natSumIncl g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [natSumIncl, ih]
    omega

variable (d : Nat → Nat)

private lemma degreeZero (n : Nat) : kunnethDim d n 0 = d 0 := by
  simp only [kunnethDim, natSumIncl, binom, Nat.one_mul, Nat.sub_zero]

private lemma rankZero : kunnethDim d 0 = d := by
  funext m
  cases m with
  | zero => exact degreeZero d 0
  | succ m =>
    have hz : natSumIncl (fun _ => 0) m = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [natSumIncl, ih]
    unfold kunnethDim
    rw [sumHead]
    simp only [binom, Nat.zero_mul, Nat.sub_zero, Nat.one_mul, hz, Nat.add_zero]

private lemma step (n m : Nat) :
    kunnethDim d (n + 1) (m + 1) = kunnethDim d n (m + 1) + kunnethDim d n m := by
  unfold kunnethDim
  rw [sumHead, sumHead (fun q => binom n q * d (m + 1 - q)) m]
  simp only [binom, Nat.succ_sub_succ_eq_sub, Nat.add_mul, sumAdd]
  rw [Nat.add_comm (natSumIncl _ m) (natSumIncl _ m), Nat.add_assoc]

private lemma support (D : Nat) (hd : ∀ p, D < p → d p = 0) (n m : Nat)
    (h : D + n < m) : kunnethDim d n m = 0 := by
  induction n generalizing m with
  | zero => rw [rankZero, hd m h]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => rw [step, ih _ (by omega), ih _ (by omega)]

private lemma totalStep (n k : Nat) :
    natSumIncl (kunnethDim d (n + 1)) (k + 1) =
      2 * natSumIncl (kunnethDim d n) k + kunnethDim d n (k + 1) := by
  induction k with
  | zero =>
    simp only [natSumIncl, step, degreeZero]
    omega
  | succ k ih =>
    rw [natSumIncl, ih, step, natSumIncl]
    omega

private lemma signStep (k : Nat) : altSign (k + 1) = -altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_neg (show (k + 1) % 2 ≠ 0 by omega)]
  · rw [if_neg h, if_pos (show (k + 1) % 2 = 0 by omega)]
    rfl

private lemma altStep (n k : Nat) :
    intAltSum (kunnethDim d (n + 1)) k = altSign k * (kunnethDim d n k : Int) := by
  induction k with
  | zero =>
    rw [intAltSum, degreeZero, degreeZero, show altSign 0 = 1 from rfl, Int.one_mul]
  | succ k ih =>
    have cast (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by omega
    rw [intAltSum, ih, step, signStep, cast, Int.mul_add, Int.neg_mul, Int.neg_mul]
    omega

end Mo206438

open Mo206438

theorem OMA.solution : type_of% @OMA.S_mo_206438.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨degreeZero, ?_, ?_, ?_⟩⟩
  · intro G K V W GG F M N Z χ ψ
    exact vanish M N Z χ ψ
  · intro G K W GG F P N Z χ ψ hP hN hd i
    exact vanish (P.mod i) N Z χ ψ (hP i) hN hd
  · intro G K V GG F M η Z χ h z hz v
    change M.smul (η.toFun z) (M.act z v) = M.smul (F.mul (η.toFun z) (χ z)) v
    rw [h z hz, M.smul_assoc]
  · intro G K V W GG F M N η
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · intro G K V GG F M φ
    exact ⟨fun _ => rfl, fun _ _ h => congrArg Prod.fst h, fun v => ⟨(M.vzero, v), rfl⟩⟩
  · intro G K V GG F M φ Z χ hM hχ ⟨v, hv⟩
    constructor
    · intro he z hz
      exact jordanObstruction M φ (hM z hz) (hχ z hz) (M.vzero, v) hv (he z hz _)
    · intro hφ z hz a
      simp only [jordanExt, hM z hz, hφ z hz, M.smul_zero_scalar, M.vadd_zero]
  · intro G K V GG F M φ Z χ hM ⟨v, hv⟩ ⟨z, hz, hc, hp⟩ ⟨s, hs⟩
    have e := s.map_act z v
    rw [hM z hz, s.map_smul] at e
    have hv' : (s.toFun v).2 = v := hs v
    apply hp
    exact jordanObstruction M φ (hM z hz) hc (s.toFun v) (fun h => hv (hv'.symm.trans h)) e.symm
  · intro K F n
    constructor
    · intro j
      exact ⟨rfl, fun a b => castAdd F (a j) (b j), basis F j⟩
    · intro c hc k
      have h := hc (znBasis k)
      rw [sumSingle F _ k, basis, if_pos rfl, F.mul_one] at h
      · exact h
      · intro j hj
        rw [basis, if_neg hj, F.mul_zero]
  · intro d n
    change binom n 0 * d 1 + binom n 1 * d 0 = _
    rw [binomOne, binom, Nat.one_mul]
  · intro d n D hd
    induction n with
    | zero => rw [rankZero, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    | succ n ih =>
      change natSumIncl (kunnethDim d (n + 1)) (D + n + 1) = 2 ^ (n + 1) * natSumIncl d D
      rw [totalStep, support d D hd n (D + n + 1) (by omega),
        Nat.add_zero, ih, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
  · intro d n D hn hd
    cases n with
    | zero => omega
    | succ n =>
      rw [altStep, support d D hd n (D + n.succ) (by omega)]
      exact Int.mul_zero _
