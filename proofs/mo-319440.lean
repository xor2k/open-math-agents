import OMAStatements.S_mo_319440

theorem OMA.solution : type_of% @OMA.S_mo_319440.main := by
  intro A V _ _ _ _ g symmetric d b dAdd dSmul dAddValue dMul bAdd bSkew bSmul
  have metricAdd (x y z : V) : g (x + y) z = g x z + g y z := by
    rw [map_add, LinearMap.add_apply]
  have metricAddRight (x y z : V) : g x (y + z) = g x y + g x z :=
    map_add (g x) y z
  have metricSub (x y z : V) : g (x - y) z = g x z - g y z := by
    rw [map_sub, LinearMap.sub_apply]
  have metricNeg (x y : V) : g (-x) y = -g x y := by
    rw [map_neg, LinearMap.neg_apply]
  have metricSmul (f : A) (x y : V) : g (f • x) y = f * g x y := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have metricSmulRight (f : A) (x y : V) : g x (f • y) = f * g x y := by
    rw [map_smul, smul_eq_mul]
  have bracketAddRight (x y z : V) : b x (y + z) = b x y + b x z := by
    rw [bSkew x (y + z), bAdd, neg_add, ← bSkew x y, ← bSkew x z]
  have bracketSmulRight (f : A) (x y : V) : b x (f • y) = f • b x y + d x f • y := by
    rw [bSkew x (f • y), bSmul, neg_sub, bSkew y x, smul_neg, sub_neg_eq_add, add_comm]
  let half : A := algebraMap ℂ A (2⁻¹)
  have halfMulTwo : half * 2 = 1 := by
    change algebraMap ℂ A (2⁻¹) * 2 = 1
    rw [← map_ofNat (algebraMap ℂ A) 2, ← map_mul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one]
  have twoMulHalf : 2 * half = 1 := (mul_comm _ _).trans halfMulTwo
  have cancelTwo {a a' : A} (h : 2 * a = 2 * a') : a = a' := by
    simpa only [← mul_assoc, halfMulTwo, one_mul] using congrArg (half * ·) h
  -- The Koszul expression is twice the pairing of the connection with its third argument.
  let K (x y z : V) : A :=
    d x (g y z) + d y (g x z) - d z (g x y) + g (b x y) z - g (b y z) x + g (b z x) y
  have KAddRight (x y z w : V) : K x y (z + w) = K x y z + K x y w := by
    simp only [K, metricAddRight, dAddValue, dAdd, bracketAddRight, bAdd, metricAdd]
    ring
  have KSmulRight (f : A) (x y z : V) : K x y (f • z) = f * K x y z := by
    simp only [K, metricSmulRight, dMul, dSmul, bracketSmulRight, bSmul, metricAdd, metricSub,
      metricSmul, symmetric z x, symmetric z y]
    ring
  have KAddLeft (x y z w : V) : K (x + y) z w = K x z w + K y z w := by
    simp only [K, dAdd, metricAdd, dAddValue, bAdd, metricAddRight, bracketAddRight]
    ring
  have KSmulLeft (f : A) (x y z : V) : K (f • x) y z = f * K x y z := by
    simp only [K, dSmul, metricSmul, dMul, bSmul, metricSub, metricSmulRight, bracketSmulRight,
      metricAdd]
    ring
  let koszulForm (x y : V) : Module.Dual A V :=
    { toFun := fun z => half * K x y z
      map_add' := fun z w => by rw [KAddRight, mul_add]
      map_smul' := fun f z => by
        change half * K x y (f • z) = f * (half * K x y z)
        rw [KSmulRight, mul_left_comm] }
  let C (x y : V) : V := g.symm (koszulForm x y)
  have pairC (x y z : V) : 2 * g (C x y) z = K x y z := by
    change 2 * g (g.symm (koszulForm x y)) z = K x y z
    rw [g.apply_symm_apply]
    change 2 * (half * K x y z) = K x y z
    rw [← mul_assoc, twoMulHalf, one_mul]
  have eqOfPair (u v : V) (h : ∀ z, 2 * g u z = 2 * g v z) : u = v := by
    apply g.injective
    exact LinearMap.ext (fun z => cancelTwo (h z))
  have connectionAdd (x y z : V) : C (x + y) z = C x z + C y z := by
    apply eqOfPair
    intro w
    rw [metricAdd, mul_add, pairC, pairC, pairC, KAddLeft]
  have connectionSmul (f : A) (x y : V) : C (f • x) y = f • C x y := by
    apply eqOfPair
    intro z
    rw [metricSmul, mul_left_comm (2 : A) f, pairC, pairC, KSmulLeft]
  have torsion (x y : V) : C x y - C y x = b x y := by
    apply eqOfPair
    intro z
    simp only [metricSub, mul_sub, pairC, K]
    rw [symmetric y x, bSkew y x, bSkew x z, bSkew z y]
    simp only [metricNeg]
    ring
  have swap (x y : V) : C x y = C y x + b x y := by
    simpa only [add_comm] using (sub_eq_iff_eq_add).mp (torsion x y)
  have connectionAddRight (x y z : V) : C x (y + z) = C x y + C x z := by
    rw [swap x (y + z), connectionAdd, bracketAddRight, swap x y, swap x z]
    abel
  have connectionLeibniz (f : A) (x y : V) : C x (f • y) = f • C x y + d x f • y := by
    rw [swap x (f • y), connectionSmul, bracketSmulRight, swap x y, smul_add, add_assoc]
  have metricCompatibility (x y z : V) : d x (g y z) = g (C x y) z + g y (C x z) := by
    apply cancelTwo
    rw [mul_add, symmetric y (C x z), pairC, pairC]
    dsimp only [K]
    rw [symmetric z y, bSkew z y, bSkew x z, bSkew y x]
    simp only [metricNeg]
    ring
  refine ⟨C, ⟨connectionAdd, connectionSmul, connectionAddRight, connectionLeibniz, torsion,
    metricCompatibility⟩, ?_⟩
  rintro D ⟨_, _, _, _, hTorsion, hMetric⟩
  funext x y
  apply eqOfPair
  intro z
  rw [pairC]
  -- Torsion and metric compatibility force the same Koszul expression for any connection.
  dsimp only [K]
  rw [hMetric x y z, hMetric y x z, hMetric z x y, ← hTorsion x y, ← hTorsion y z, ← hTorsion z x]
  simp only [metricSub, symmetric y (D x z), symmetric x (D y z), symmetric x (D z y)]
  ring
