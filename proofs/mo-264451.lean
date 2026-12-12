import OMAStatements.S_mo_264451

namespace OMA.S_mo_264451.Sol

private def ksub {K : Type} (R : CommRingHalf K) (a b : K) : K :=
  R.add a (R.neg b)

private lemma kadd_zero {K : Type} (R : CommRingHalf K) (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma kneg_add {K : Type} (R : CommRingHalf K) (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private lemma kadd_neg_cancel_right {K : Type} (R : CommRingHalf K) (a b : K) :
    R.add (R.add a b) (R.neg b) = a := by
  rw [R.add_assoc, R.add_neg, kadd_zero]

private lemma kadd_neg_cancel_left {K : Type} (R : CommRingHalf K) (a b : K) :
    R.add (R.neg a) (R.add a b) = b := by
  rw [← R.add_assoc, kneg_add, R.zero_add]

private lemma kadd_right_cancel {K : Type} (R : CommRingHalf K) {a b c : K}
    (h : R.add a c = R.add b c) : a = b := by
  have h1 := congrArg (fun x => R.add x (R.neg c)) h
  rwa [kadd_neg_cancel_right, kadd_neg_cancel_right] at h1

private lemma kneg_zero {K : Type} (R : CommRingHalf K) : R.neg R.zero = R.zero := by
  have h : R.add R.zero (R.neg R.zero) = R.add R.zero R.zero := by
    rw [R.add_neg, R.zero_add]
  rw [R.zero_add, R.zero_add] at h
  exact h

private lemma kneg_neg {K : Type} (R : CommRingHalf K) (a : K) : R.neg (R.neg a) = a := by
  apply kadd_right_cancel R (c := R.neg a)
  rw [kneg_add, R.add_neg]

private lemma kneg_add_distrib {K : Type} (R : CommRingHalf K) (a b : K) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply kadd_right_cancel R (c := R.add a b)
  rw [kneg_add, R.add_comm a b, R.add_assoc, ← R.add_assoc (R.neg b) b a,
    kneg_add, R.zero_add, kneg_add]

private lemma kright_distrib {K : Type} (R : CommRingHalf K) (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma kmul_one {K : Type} (R : CommRingHalf K) (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma kmul_zero {K : Type} (R : CommRingHalf K) (a : K) : R.mul a R.zero = R.zero := by
  apply kadd_right_cancel R (c := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, R.zero_add]

private lemma kzero_mul {K : Type} (R : CommRingHalf K) (a : K) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, kmul_zero]

private lemma kmul_neg {K : Type} (R : CommRingHalf K) (a b : K) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply kadd_right_cancel R (c := R.mul a b)
  rw [← R.left_distrib, kneg_add, kmul_zero, kneg_add]

private lemma kneg_mul {K : Type} (R : CommRingHalf K) (a b : K) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, kmul_neg, R.mul_comm]

private lemma keq_zero_of_eq_neg {K : Type} (R : CommRingHalf K) {a : K}
    (h : a = R.neg a) : a = R.zero := by
  have h1 : R.add a a = R.zero := Eq.trans (congrArg (R.add a) h) (R.add_neg a)
  have h2 : R.mul (R.add R.one R.one) a = R.zero := by
    rw [kright_distrib, R.one_mul, h1]
  have h3 := congrArg (R.mul R.half) h2
  rwa [← R.mul_assoc, R.mul_comm R.half, R.two_mul_half, R.one_mul, kmul_zero] at h3

private lemma ksub_add_sub_cancel {K : Type} (R : CommRingHalf K) (a b c : K) :
    R.add (R.add (ksub R a b) (ksub R b c)) (ksub R c a) = R.zero := by
  dsimp [ksub]
  have h1 : R.add (R.add a (R.neg b)) (R.add b (R.neg c)) = R.add a (R.neg c) := by
    rw [R.add_assoc, ← R.add_assoc (R.neg b) b (R.neg c), kneg_add, R.zero_add]
  rw [h1, R.add_assoc, ← R.add_assoc (R.neg c) c (R.neg a), kneg_add, R.zero_add, R.add_neg]

private lemma kneg_sub {K : Type} (R : CommRingHalf K) (a b : K) :
    R.neg (ksub R a b) = ksub R b a := by
  dsimp [ksub]
  rw [kneg_add_distrib, kneg_neg, R.add_comm]

private lemma ksub_self {K : Type} (R : CommRingHalf K) (a : K) : ksub R a a = R.zero :=
  R.add_neg a

private lemma ksub_zero {K : Type} (R : CommRingHalf K) (a : K) : ksub R a R.zero = a := by
  dsimp [ksub]; rw [kneg_zero, kadd_zero]

private lemma vadd_zero {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (v : V) :
    E.add v E.zero = v := by
  rw [E.add_comm, E.zero_add]

private lemma vneg_add {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (v : V) :
    E.add (E.neg v) v = E.zero := by
  rw [E.add_comm, E.add_neg]

private lemma vadd_neg_cancel_right {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (u v : V) : E.add (E.add u v) (E.neg v) = u := by
  rw [E.add_assoc, E.add_neg, vadd_zero]

private lemma vadd_neg_cancel_left {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (u v : V) : E.add (E.neg u) (E.add u v) = v := by
  rw [← E.add_assoc, vneg_add, E.zero_add]

private lemma vadd_right_cancel {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    {u v w : V} (h : E.add u w = E.add v w) : u = v := by
  have h1 := congrArg (fun x => E.add x (E.neg w)) h
  rwa [vadd_neg_cancel_right, vadd_neg_cancel_right] at h1

private lemma vneg_neg {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (v : V) :
    E.neg (E.neg v) = v := by
  apply vadd_right_cancel E (w := E.neg v)
  rw [vneg_add, E.add_neg]

private lemma vneg_add_distrib {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (u v : V) : E.neg (E.add u v) = E.add (E.neg u) (E.neg v) := by
  apply vadd_right_cancel E (w := E.add u v)
  rw [vneg_add, E.add_comm u v, E.add_assoc, ← E.add_assoc (E.neg v) v u,
    vneg_add, E.zero_add, vneg_add]

private lemma vsmul_zero {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (a : K) :
    E.smul a E.zero = E.zero := by
  apply vadd_right_cancel E (w := E.smul a E.zero)
  rw [← E.smul_add, E.zero_add, E.zero_add]

private lemma vzero_smul {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (v : V) :
    E.smul R.zero v = E.zero := by
  apply vadd_right_cancel E (w := E.smul R.zero v)
  rw [← E.add_smul, R.zero_add, E.zero_add]

private lemma vsmul_neg {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (a : K) (v : V) : E.smul a (E.neg v) = E.neg (E.smul a v) := by
  apply vadd_right_cancel E (w := E.smul a v)
  rw [← E.smul_add, vneg_add, vsmul_zero, vneg_add]

private lemma vsmul_two {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (v : V) :
    E.smul (R.add R.one R.one) v = E.add v v := by
  rw [E.add_smul, E.smul_one]

private lemma vg_add_right {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (u v w : V) : E.g u (E.add v w) = R.add (E.g u v) (E.g u w) := by
  rw [E.g_symm, E.g_add_left, E.g_symm v u, E.g_symm w u]

private lemma vg_smul_right {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (a : K) (u v : V) : E.g u (E.smul a v) = R.mul a (E.g u v) := by
  rw [E.g_symm, E.g_smul_left, E.g_symm v u]

private lemma vg_neg_left {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (u v : V) : E.g (E.neg u) v = R.neg (E.g u v) := by
  apply kadd_right_cancel R (c := E.g u v)
  rw [← E.g_add_left, vneg_add, kneg_add]
  rw [← vzero_smul E u, E.g_smul_left, kzero_mul]

private lemma vg_neg_right {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (u v : V) : E.g u (E.neg v) = R.neg (E.g u v) := by
  rw [E.g_symm, vg_neg_left, E.g_symm]

private lemma vadd_four_swap {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (a b c d : V) : E.add (E.add a b) (E.add c d) = E.add (E.add a c) (E.add b d) := by
  rw [E.add_assoc a b, ← E.add_assoc b c d, E.add_comm b c, E.add_assoc c b d, ← E.add_assoc]

private lemma reflect_X {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X : V)
    (hX : E.g X X = R.one) : reflect E X X = X := by
  dsimp [reflect, vsub]
  rw [hX, kmul_one, vsmul_two, vadd_neg_cancel_right]

private lemma reflect_perp {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X Y : V)
    (hY : IsPerp E X Y) : reflect E X Y = E.neg Y := by
  dsimp [reflect, vsub, IsPerp] at *
  rw [hY, kmul_zero, vzero_smul, E.zero_add]

private lemma reflect_add {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X u v : V) :
    reflect E X (E.add u v) = E.add (reflect E X u) (reflect E X v) := by
  dsimp [reflect, vsub]
  rw [E.g_add_left, R.left_distrib, E.add_smul, vneg_add_distrib, vadd_four_swap]

private lemma reflect_smul {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X : V)
    (a : K) (v : V) : reflect E X (E.smul a v) = E.smul a (reflect E X v) := by
  dsimp [reflect, vsub]
  rw [E.g_smul_left, ← R.mul_assoc, R.mul_comm (R.add R.one R.one) a, R.mul_assoc,
    E.smul_mul, E.smul_add, vsmul_neg]

private lemma g_reflect_X {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X v : V)
    (hX : E.g X X = R.one) : E.g (reflect E X v) X = E.g v X := by
  dsimp [reflect, vsub]
  rw [E.g_add_left, E.g_smul_left, hX, kmul_one, kright_distrib, R.one_mul,
    vg_neg_left, kadd_neg_cancel_right]

private lemma reflect_invol {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X v : V)
    (hX : E.g X X = R.one) : reflect E X (reflect E X v) = v := by
  have h1 : reflect E X (reflect E X v) =
      vsub E (E.smul (R.mul (R.add R.one R.one) (E.g (reflect E X v) X)) X) (reflect E X v) := rfl
  rw [h1, g_reflect_X E X v hX]
  dsimp [reflect, vsub]
  rw [vneg_add_distrib, vneg_neg, ← E.add_assoc, E.add_neg, E.zero_add]

private lemma reflect_isom_alg {K : Type} (R : CommRingHalf K) (a b c : K) :
    R.add
      (R.add (R.mul (R.mul (R.add R.one R.one) a) (R.mul (R.add R.one R.one) b))
        (R.neg (R.mul (R.mul (R.add R.one R.one) a) b)))
      (R.add (R.neg (R.mul (R.mul (R.add R.one R.one) b) a)) c) = c := by
  have t1 : R.mul (R.mul (R.add R.one R.one) a) (R.mul (R.add R.one R.one) b) =
      R.add (R.mul (R.mul (R.add R.one R.one) a) b) (R.mul (R.mul (R.add R.one R.one) a) b) := by
    rw [kright_distrib R R.one R.one b, R.one_mul, R.left_distrib]
  have t2 : R.mul (R.mul (R.add R.one R.one) b) a = R.mul (R.mul (R.add R.one R.one) a) b := by
    rw [R.mul_assoc, R.mul_comm b a, ← R.mul_assoc]
  rw [t1, t2, kadd_neg_cancel_right, ← R.add_assoc, R.add_neg, R.zero_add]

private lemma reflect_isom {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X u v : V)
    (hX : E.g X X = R.one) : E.g (reflect E X u) (reflect E X v) = E.g u v := by
  dsimp [reflect, vsub]
  rw [E.g_add_left, vg_add_right, vg_add_right, E.g_smul_left, vg_smul_right, hX, kmul_one,
    vg_smul_right, vg_neg_right, E.g_smul_left, vg_neg_left, vg_neg_left, vg_neg_right,
    kneg_neg, E.g_symm X v, kmul_neg]
  exact reflect_isom_alg R (E.g u X) (E.g v X) (E.g u v)

private lemma reflect_fix_iff {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X v : V) :
    reflect E X v = v ↔ v = E.smul (E.g v X) X := by
  constructor
  · intro h
    dsimp [reflect, vsub] at h
    have h1 := congrArg (fun w => E.add w v) h
    rw [E.add_assoc, vneg_add, vadd_zero, E.smul_mul, ← vsmul_two E v] at h1
    have h2 := congrArg (E.smul R.half) h1
    rw [← E.smul_mul R.half (R.add R.one R.one),
      ← E.smul_mul R.half (R.add R.one R.one),
      R.mul_comm R.half, R.two_mul_half, E.smul_one, E.smul_one] at h2
    exact h2.symm
  · intro h
    dsimp [reflect, vsub]
    rw [E.smul_mul, vsmul_two, ← h, vadd_neg_cancel_right]

private lemma reflect_neg_iff {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X v : V)
    (hX : E.g X X = R.one) : reflect E X v = E.neg v ↔ IsPerp E X v := by
  constructor
  · intro h
    dsimp [reflect, vsub] at h
    have h' : E.add (E.smul (R.mul (R.add R.one R.one) (E.g v X)) X) (E.neg v) =
        E.add E.zero (E.neg v) := h.trans (E.zero_add (E.neg v)).symm
    have h1 := vadd_right_cancel E h'
    have h2 := congrArg (fun w => E.g w X) h1
    have h0 : E.g E.zero X = R.zero := by
      rw [← vzero_smul E X, E.g_smul_left, kzero_mul]
    rw [E.g_smul_left, hX, kmul_one, h0] at h2
    have h3 := congrArg (R.mul R.half) h2
    rwa [← R.mul_assoc, R.mul_comm R.half, R.two_mul_half, R.one_mul, kmul_zero] at h3
  · exact reflect_perp E X v

private lemma ksum_eq_zero {K : Type} (R : CommRingHalf K) :
    ∀ (n : Nat) (f : Fin n → K), (∀ i, f i = R.zero) → ksum R f = R.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
    dsimp [ksum]
    rw [ksum_eq_zero R n _ (fun i => h _), h _, kadd_zero]

private structure SymBilin {K V : Type} (R : CommRingHalf K) (E : InnerProdSpace R V) where
  B : V → V → K
  symm : ∀ u v, B u v = B v u
  neg_left : ∀ u v, B (E.neg u) v = R.neg (B u v)

private lemma symBilin_neg_right {K V : Type} {R : CommRingHalf K} {E : InnerProdSpace R V}
    (S : SymBilin R E) (u v : V) : S.B u (E.neg v) = R.neg (S.B u v) := by
  rw [S.symm, S.neg_left, S.symm]

private def curvFromBilin {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V)
    (S : SymBilin R E) : AlgCurvature E where
  eval u v w z := ksub R (R.mul (S.B u z) (S.B v w)) (R.mul (S.B u w) (S.B v z))
  neg_1 u v w z := by
    dsimp [ksub]
    rw [S.neg_left, S.neg_left, kneg_mul, kneg_mul, kneg_add_distrib, kneg_neg]
  neg_2 u v w z := by
    dsimp [ksub]
    rw [S.neg_left, S.neg_left, kmul_neg, kmul_neg, kneg_add_distrib, kneg_neg]
  neg_3 u v w z := by
    dsimp [ksub]
    rw [symBilin_neg_right, symBilin_neg_right, kmul_neg, kneg_mul, kneg_add_distrib, kneg_neg]
  neg_4 u v w z := by
    dsimp [ksub]
    rw [symBilin_neg_right, symBilin_neg_right, kneg_mul, kmul_neg, kneg_add_distrib, kneg_neg]
  skew_12 u v w z := by
    rw [kneg_sub]
    dsimp [ksub]
    rw [R.mul_comm (S.B v z) (S.B u w), R.mul_comm (S.B v w) (S.B u z)]
  skew_34 u v w z := by
    rw [kneg_sub]
  pair_symm u v w z := by
    dsimp [ksub]
    rw [S.symm u z, S.symm v w, S.symm u w, S.symm v z,
      R.mul_comm (S.B z u) (S.B w v), R.mul_comm (S.B w u) (S.B z v)]
  bianchi u v w z := by
    have h1 : R.mul (S.B v z) (S.B w u) = R.mul (S.B u w) (S.B v z) := by
      rw [S.symm w u, R.mul_comm]
    have h2 : R.mul (S.B w z) (S.B u v) = R.mul (S.B v u) (S.B w z) := by
      rw [S.symm v u, R.mul_comm]
    have h3 : R.mul (S.B w v) (S.B u z) = R.mul (S.B u z) (S.B v w) := by
      rw [S.symm w v, R.mul_comm]
    rw [h1, h2, h3]
    exact ksub_add_sub_cancel R _ _ _

private def zeroCurv {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) : AlgCurvature E where
  eval _ _ _ _ := R.zero
  neg_1 _ _ _ _ := (kneg_zero R).symm
  neg_2 _ _ _ _ := (kneg_zero R).symm
  neg_3 _ _ _ _ := (kneg_zero R).symm
  neg_4 _ _ _ _ := (kneg_zero R).symm
  skew_12 _ _ _ _ := (kneg_zero R).symm
  skew_34 _ _ _ _ := (kneg_zero R).symm
  pair_symm _ _ _ _ := rfl
  bianchi _ _ _ _ := by rw [R.zero_add, R.zero_add]

private def vec3FullBilin {K : Type} (R : CommRingHalf K) : SymBilin R (vec3Space R) where
  B := (vec3Space R).g
  symm := (vec3Space R).g_symm
  neg_left := vg_neg_left (vec3Space R)

private def vec3YZBilin {K : Type} (R : CommRingHalf K) : SymBilin R (vec3Space R) where
  B u v := R.add (R.mul u.y v.y) (R.mul u.z v.z)
  symm u v := by rw [R.mul_comm u.y v.y, R.mul_comm u.z v.z]
  neg_left u v := by
    dsimp [vec3Space]
    rw [kneg_mul, kneg_mul, kneg_add_distrib]

private lemma reflect_vec3E0 {K : Type} (R : CommRingHalf K) (u : Vec3 K) :
    reflect (vec3Space R) (vec3E0 R) u = ⟨u.x, R.neg u.y, R.neg u.z⟩ := by
  have hx : (vec3Space R).g u (vec3E0 R) = u.x := by
    dsimp [vec3Space, vec3E0]
    rw [kmul_one, kmul_zero, kmul_zero, kadd_zero, kadd_zero]
  dsimp [reflect, vsub]
  rw [hx]
  dsimp [vec3Space, vec3E0]
  have hx2 : R.add (R.mul (R.mul (R.add R.one R.one) u.x) R.one) (R.neg u.x) = u.x := by
    rw [kmul_one, kright_distrib, R.one_mul, kadd_neg_cancel_right]
  have hy : R.add (R.mul (R.mul (R.add R.one R.one) u.x) R.zero) (R.neg u.y) = R.neg u.y := by
    rw [kmul_zero, R.zero_add]
  have hz : R.add (R.mul (R.mul (R.add R.one R.one) u.x) R.zero) (R.neg u.z) = R.neg u.z := by
    rw [kmul_zero, R.zero_add]
  rw [hx2, hy, hz]

end OMA.S_mo_264451.Sol

open OMA.S_mo_264451 OMA.S_mo_264451.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_264451.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V R E X hX
    exact ⟨reflect_X E X hX, reflect_perp E X, reflect_add E X, reflect_smul E X,
      fun v => reflect_invol E X v hX, fun u v => reflect_isom E X u v hX,
      reflect_fix_iff E X, fun v => reflect_neg_iff E X v hX⟩
  · intro K V R E X hX
    refine ⟨?_, ?_⟩
    · intro Rm hInv
      refine ⟨?_, ?_⟩
      · intro Y₁ Y₂ Y₃ h1 h2 h3
        have pX := reflect_X E X hX
        have p1 := reflect_perp E X Y₁ h1
        have p2 := reflect_perp E X Y₂ h2
        have p3 := reflect_perp E X Y₃ h3
        refine ⟨?_, ?_, ?_, ?_⟩
        · apply keq_zero_of_eq_neg R
          have h := (hInv Y₁ Y₂ Y₃ X).symm
          rwa [p1, p2, p3, pX, Rm.neg_1, Rm.neg_2, Rm.neg_3, kneg_neg] at h
        · apply keq_zero_of_eq_neg R
          have h := (hInv Y₁ Y₂ X Y₃).symm
          rwa [p1, p2, pX, p3, Rm.neg_1, Rm.neg_2, Rm.neg_4, kneg_neg] at h
        · apply keq_zero_of_eq_neg R
          have h := (hInv Y₁ X Y₂ Y₃).symm
          rwa [p1, pX, p2, p3, Rm.neg_1, Rm.neg_3, Rm.neg_4, kneg_neg] at h
        · apply keq_zero_of_eq_neg R
          have h := (hInv X Y₁ Y₂ Y₃).symm
          rwa [pX, p1, p2, p3, Rm.neg_2, Rm.neg_3, Rm.neg_4, kneg_neg] at h
      · intro n e he0 hei Y hY
        apply ksum_eq_zero R
        intro i
        rcases i with ⟨_ | k, hk⟩
        · have he0' : e ⟨0, hk⟩ = X := he0
          rw [he0']
          apply keq_zero_of_eq_neg R
          exact Rm.skew_12 X X Y X
        · have hi : IsPerp E X (e ⟨k + 1, hk⟩) := hei ⟨k, by omega⟩
          apply keq_zero_of_eq_neg R
          have h := (hInv (e ⟨k + 1, hk⟩) X Y (e ⟨k + 1, hk⟩)).symm
          rwa [reflect_perp E X _ hi, reflect_X E X hX, reflect_perp E X Y hY,
            Rm.neg_1, Rm.neg_3, Rm.neg_4, kneg_neg] at h
    · intro DR hInv Y₀ Y₁ Y₂ Y₃ Y₄ h0 h1 h2 h3 h4
      have pX := reflect_X E X hX
      have p0 := reflect_perp E X Y₀ h0
      have p1 := reflect_perp E X Y₁ h1
      have p2 := reflect_perp E X Y₂ h2
      have p3 := reflect_perp E X Y₃ h3
      have p4 := reflect_perp E X Y₄ h4
      refine ⟨?_, ?_, ?_⟩
      · apply keq_zero_of_eq_neg R
        have h := (hInv Y₀ Y₁ Y₂ Y₃ Y₄).symm
        rwa [p0, p1, p2, p3, p4, DR.neg_1, DR.neg_2, DR.neg_3, DR.neg_4, DR.neg_5,
          kneg_neg, kneg_neg] at h
      · apply keq_zero_of_eq_neg R
        have h := (hInv X Y₁ Y₂ Y₃ X).symm
        rwa [pX, p1, p2, p3, DR.neg_2, DR.neg_3, DR.neg_4, kneg_neg] at h
      · apply keq_zero_of_eq_neg R
        have h := (hInv Y₀ Y₁ X X Y₂).symm
        rwa [p0, p1, pX, p2, DR.neg_1, DR.neg_2, DR.neg_5, kneg_neg] at h
  · intro K V R E X nablaXX hX hFix hPerp
    have hNeg : nablaXX = E.neg nablaXX := hFix.symm.trans (reflect_perp E X nablaXX hPerp)
    have h1 : E.add nablaXX nablaXX = E.zero := by
      conv => lhs; rhs; rw [hNeg]
      exact E.add_neg nablaXX
    have h2 : E.smul (R.add R.one R.one) nablaXX = E.zero := by
      rw [vsmul_two, h1]
    have h3 := congrArg (E.smul R.half) h2
    rwa [← E.smul_mul, R.mul_comm R.half, R.two_mul_half, E.smul_one, vsmul_zero] at h3
  · intro K R hne
    refine ⟨zeroCurv (vec3Space R), curvFromBilin (vec3Space R) (vec3FullBilin R),
      curvFromBilin (vec3Space R) (vec3YZBilin R), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v w z; rfl
    · intro u v w z
      have hE0 : (vec3Space R).g (vec3E0 R) (vec3E0 R) = R.one := by
        dsimp [vec3Space, vec3E0]
        simp only [R.one_mul, kmul_zero, kadd_zero]
      dsimp [curvFromBilin, vec3FullBilin]
      rw [reflect_isom _ _ _ _ hE0, reflect_isom _ _ _ _ hE0,
        reflect_isom _ _ _ _ hE0, reflect_isom _ _ _ _ hE0]
    · intro u v w z
      have hB : ∀ a b, (vec3YZBilin R).B (reflect (vec3Space R) (vec3E0 R) a)
          (reflect (vec3Space R) (vec3E0 R) b) = (vec3YZBilin R).B a b := by
        intro a b
        rw [reflect_vec3E0, reflect_vec3E0]
        dsimp [vec3YZBilin]
        rw [kneg_mul, kmul_neg, kneg_neg, kneg_mul, kmul_neg, kneg_neg]
      dsimp [curvFromBilin]
      rw [hB, hB, hB, hB]
    · rfl
    · rfl
    · dsimp [curvFromBilin, vec3FullBilin, vec3Space, vec3E0, vec3E1]
      simp only [R.one_mul, kmul_one, kmul_zero, R.zero_add, kadd_zero, ksub_zero]
    · dsimp [curvFromBilin, vec3FullBilin, vec3Space, vec3E1, vec3E2]
      simp only [R.one_mul, kmul_one, kmul_zero, R.zero_add, kadd_zero, ksub_zero]
    · dsimp [curvFromBilin, vec3YZBilin, vec3E0, vec3E1]
      simp only [R.one_mul, kmul_one, kmul_zero, R.zero_add, kadd_zero, ksub_self]
    · dsimp [curvFromBilin, vec3YZBilin, vec3E1, vec3E2]
      simp only [R.one_mul, kmul_one, kmul_zero, R.zero_add, kadd_zero, ksub_zero]
    · intro h
      have h1 := congrArg (fun Rm => Rm.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R)) h
      dsimp [zeroCurv, curvFromBilin, vec3FullBilin, vec3Space, vec3E0, vec3E1] at h1
      simp only [R.one_mul, kmul_one, kmul_zero, R.zero_add, kadd_zero, ksub_zero] at h1
      exact hne h1.symm
    · intro h
      have h1 := congrArg (fun Rm => Rm.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R)) h
      dsimp [zeroCurv, curvFromBilin, vec3YZBilin, vec3E1, vec3E2] at h1
      simp only [R.one_mul, kmul_one, kmul_zero, R.zero_add, kadd_zero, ksub_zero] at h1
      exact hne h1.symm
    · intro h
      have h1 := congrArg (fun Rm => Rm.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R)) h
      dsimp [curvFromBilin, vec3FullBilin, vec3YZBilin, vec3Space, vec3E0, vec3E1] at h1
      simp only [R.one_mul, kmul_one, kmul_zero, R.zero_add, kadd_zero, ksub_zero, ksub_self] at h1
      exact hne h1
