import OMAStatements.S_mo_218232

open OMA.S_mo_218232

namespace Sol_mo_218232

variable {m : ℕ} {K : Type} [Field K]

theorem assoc (a b c : A m K) : mul (mul a b) c = mul a (mul b c) := by
  (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
theorem one_mul' (a : A m K) : mul one a = a := by
  (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
theorem mul_one' (a : A m K) : mul a one = a := by
  (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
theorem add_mul' (a b c : A m K) : mul (a + b) c = mul a c + mul b c := by
  (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
theorem mul_add' (a b c : A m K) : mul a (b + c) = mul a b + mul a c := by
  (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
theorem smul_mul' (t : K) (a b : A m K) : mul (t • a) b = t • mul a b := by
  (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
theorem mul_smul' (t : K) (a b : A m K) : mul a (t • b) = t • mul a b := by
  (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
theorem zero_mul' (a : A m K) : mul 0 a = 0 := by
  (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
theorem mul_zero' (a : A m K) : mul a 0 = 0 := by
  (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)

theorem center (hm : 0 < m) (z : A m K) :
    (∀ a, mul z a = mul a z) ↔ ∃ t : K, z = t • one := by
  constructor
  · intro h
    have h1 := congrArg Prod.snd (h ((1, 0), 0))
    have hz : z.2 = 0 := by
      funext i
      have := congrFun h1 i
      simp [mul] at this
      simpa using this.symm
    have h2 := congrFun (congrArg Prod.snd (h ((0, 0), Pi.single ⟨0, hm⟩ 1))) ⟨0, hm⟩
    simp [mul] at h2
    refine ⟨z.1.1, Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)⟩
    · simp [one]
    · simp [one, h2]
    · simp [one, hz]
  · rintro ⟨t, rfl⟩ a
    rw [smul_mul', mul_smul', one_mul', mul_one']

/-- derivation attached to a matrix acting on the arrows -/
def DM (M : Matrix (Fin m) (Fin m) K) : A m K →ₗ[K] A m K :=
  LinearMap.prod 0 ((Matrix.mulVecLin M).comp (LinearMap.snd K (K × K) (Fin m → K)))

theorem DM_apply (M : Matrix (Fin m) (Fin m) K) (a : A m K) :
    DM M a = ((0, 0), M.mulVec a.2) := rfl

theorem DM_der (M : Matrix (Fin m) (Fin m) K) : DM M ∈ Der m K := by
  intro a b
  have h : (mul a b).2 = a.1.1 • b.2 + b.1.2 • a.2 := by
    funext i; simp [mul]; ring
  rw [DM_apply, DM_apply, DM_apply, h, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)

def psi : Matrix (Fin m) (Fin m) K →ₗ[K] (Der m K ⧸ Inner m K) :=
  (Inner m K).mkQ.comp
    ({
      toFun := fun M => ⟨DM M, DM_der M⟩
      map_add' := by
        intro M N
        refine Subtype.ext (LinearMap.ext fun a => ?_)
        change DM (M + N) a = DM M a + DM N a
        simp only [DM_apply, Matrix.add_mulVec]
        (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
      map_smul' := by
        intro t M
        refine Subtype.ext (LinearMap.ext fun a => ?_)
        change DM (t • M) a = t • DM M a
        simp only [DM_apply, Matrix.smul_mulVec]
        (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring) } : Matrix (Fin m) (Fin m) K →ₗ[K] Der m K)

def adz (z : A m K) : A m K →ₗ[K] A m K where
  toFun a := mul z a - mul a z
  map_add' a b := by rw [mul_add', add_mul']; abel
  map_smul' t a := by rw [mul_smul', smul_mul', RingHom.id_apply, smul_sub]

theorem adz_der (z : A m K) : adz z ∈ Der m K := by
  intro a b
  change mul z (mul a b) - mul (mul a b) z
    = mul a (mul z b - mul b z) + mul (mul z a - mul a z) b
  (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)

theorem mem_inner (D : Der m K) :
    D ∈ Inner m K ↔ ∃ z : A m K, ∀ a, D.1 a = mul z a - mul a z := by
  constructor
  · intro h
    refine Submodule.span_induction (p := fun D _ => ∃ z : A m K, ∀ a, D.1 a = mul z a - mul a z)
      (fun x hx => hx) ⟨0, fun a => ?_⟩ ?_ ?_ h
    · rw [zero_mul', mul_zero', sub_zero]; rfl
    · rintro x y _ _ ⟨z, hz⟩ ⟨w, hw⟩
      refine ⟨z + w, fun a => ?_⟩
      change x.1 a + y.1 a = _
      rw [hz, hw, add_mul', mul_add']; abel
    · rintro t x _ ⟨z, hz⟩
      refine ⟨t • z, fun a => ?_⟩
      change t • x.1 a = _
      rw [hz, smul_mul', mul_smul', smul_sub]
  · exact fun h => Submodule.subset_span h

theorem psi_surj : Function.Surjective (psi (m := m) (K := K)) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ D =>
    obtain ⟨D, hD⟩ := D
    set e1 : A m K := ((1, 0), 0) with he1
    set u := (D e1).2 with hu
    let z : A m K := ((0, 0), u)
    -- D e1 is an arrow
    have De1 : D e1 = ((0, 0), u) := by
      have h := hD e1 e1
      have hee : mul e1 e1 = e1 := by
        simp only [e1]
        (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
      rw [hee] at h
      have h11 := congrArg (fun x : A m K => x.1.1) h
      have h12 := congrArg (fun x : A m K => x.1.2) h
      simp [mul, e1] at h11 h12
      exact Prod.ext (Prod.ext h11 h12) rfl
    let E := D + adz z
    have hE : E ∈ Der m K := Submodule.add_mem _ hD (adz_der z)
    have Ee1 : E e1 = 0 := by
      change D e1 + (mul z e1 - mul e1 z) = 0
      rw [De1]
      simp only [z, e1]
      (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
    have E1 : E one = 0 := by
      have h := hE one one
      rw [one_mul', one_mul', mul_one'] at h
      simpa using h
    have Ee2 : E ((0, 1), 0) = 0 := by
      have h : ((0, 1), 0) = (one : A m K) - e1 := by
        simp only [e1]
        (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
      rw [h, map_sub, E1, Ee1, sub_zero]
    let ι : (Fin m → K) →ₗ[K] A m K := LinearMap.inr K (K × K) (Fin m → K)
    have Earr : ∀ v, E (ι v) = ((0, 0), (E (ι v)).2) := by
      intro v
      have h1 : mul e1 (ι v) = ι v := by
        simp only [e1, ι, LinearMap.inr_apply]
        (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
      have h2 : mul (ι v) ((0, 1), 0) = ι v := by
        simp only [ι, LinearMap.inr_apply]
        (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
      have a1 := hE e1 (ι v)
      have a2 := hE (ι v) ((0, 1), 0)
      rw [h1, Ee1, zero_mul', add_zero] at a1
      rw [h2, Ee2, mul_zero', zero_add] at a2
      have b1 := congrArg (fun x : A m K => x.1.2) a1
      have b2 := congrArg (fun x : A m K => x.1.1) a2
      simp [mul, e1] at b1 b2
      exact Prod.ext (Prod.ext b2 b1) rfl
    let M : Matrix (Fin m) (Fin m) K :=
      LinearMap.toMatrix' ((LinearMap.snd K (K × K) (Fin m → K)).comp (E.comp ι))
    have EM : E = DM M := by
      refine LinearMap.ext fun a => ?_
      have ha : a = a.1.1 • e1 + a.1.2 • ((0, 1), 0) + ι a.2 := by
        simp only [e1, ι, LinearMap.inr_apply]
        (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
      have hMv : M.mulVec a.2 = (E (ι a.2)).2 := by
        change (Matrix.toLin' M) a.2 = _
        simp only [M, Matrix.toLin'_toMatrix']
        rfl
      conv_lhs => rw [ha]
      rw [map_add, map_add, map_smul, map_smul, Ee1, Ee2, smul_zero, smul_zero, zero_add,
        zero_add, DM_apply, hMv]
      exact Earr a.2
    refine ⟨M, ?_⟩
    change (Inner m K).mkQ ⟨DM M, DM_der M⟩ = (Inner m K).mkQ ⟨D, hD⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_inner]
    refine ⟨z, fun a => ?_⟩
    change DM M a - D a = mul z a - mul a z
    rw [← EM]
    change D a + (mul z a - mul a z) - D a = _
    abel

theorem psi_ker (hm : 0 < m) :
    LinearMap.ker (psi (m := m) (K := K)) = Submodule.span K {1} := by
  ext M
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change (Inner m K).mkQ ⟨DM M, DM_der M⟩ = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_inner]
  constructor
  · rintro ⟨z, hz⟩
    have hz2 : z.2 = 0 := by
      funext i
      have h := congrFun (congrArg Prod.snd (hz ((1, 0), 0))) i
      change M.mulVec 0 i = (mul z ((1, 0), 0) - mul ((1, 0), 0) z).2 i at h
      rw [Matrix.mulVec_zero] at h
      simp [mul] at h
      simpa using h
    refine ⟨z.1.1 - z.1.2, ?_⟩
    refine Matrix.toLin'.injective (LinearMap.ext fun v => funext fun i => ?_)
    have h := congrFun (congrArg Prod.snd (hz ((0, 0), v))) i
    change M.mulVec v i = (mul z ((0, 0), v) - mul ((0, 0), v) z).2 i at h
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [mul, hz2]
    ring
  · rintro ⟨t, rfl⟩
    refine ⟨((t, 0), 0), fun a => ?_⟩
    change ((0, 0), (t • (1 : Matrix (Fin m) (Fin m) K)).mulVec a.2) = _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)

theorem hh1 (hm : 0 < m) : Module.finrank K (Der m K ⧸ Inner m K) = m ^ 2 - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (psi (m := m) (K := K))
  rw [LinearMap.range_eq_top.2 psi_surj, finrank_top, psi_ker hm,
    Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at h
  have h1 : (1 : Matrix (Fin m) (Fin m) K) ≠ 0 := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact one_ne_zero
  rw [finrank_span_singleton h1] at h
  rw [pow_two]; omega

def Sq (X : Type) : Type := X × X

instance (X : Type) [AddCommGroup X] : AddCommGroup (Sq X) :=
  inferInstanceAs (AddCommGroup (X × X))

instance (X : Type) [AddCommGroup X] [Module K X] : Module K (Sq X) :=
  inferInstanceAs (Module K (X × X))

theorem hh2 (c : A m K →ₗ[K] A m K →ₗ[K] A m K)
    (hc : ∀ a b d, mul a (c b d) - c (mul a b) d + c a (mul b d) - mul (c a b) d = 0) :
    ∃ f : A m K →ₗ[K] A m K, ∀ a b, c a b = mul a (f b) - f (mul a b) + mul (f a) b := by
  let P := Sq (A m K)
  let M : P → P → P := fun x y => (mul x.1 y.1, mul x.1 y.2 + mul x.2 y.1 + c x.1 y.1)
  have Massoc : ∀ x y z, M (M x y) z = M x (M y z) := by
    intro x y z
    refine Prod.ext (assoc _ _ _) ?_
    have h := hc x.1 y.1 z.1
    have h' : mul x.1 (c y.1 z.1) + c x.1 (mul y.1 z.1)
        = c (mul x.1 y.1) z.1 + mul (c x.1 y.1) z.1 := by
      rw [← sub_eq_zero]; rw [← h]; abel
    simp only [M, add_mul', mul_add', assoc]
    rw [eq_comm, ← sub_eq_zero, ← sub_eq_zero.2 h']
    abel
  have MaddL : ∀ x y z, M (x + y) z = M x z + M y z := by
    intro x y z
    refine Prod.ext (add_mul' _ _ _) ?_
    change mul (x.1 + y.1) z.2 + mul (x.2 + y.2) z.1 + c (x.1 + y.1) z.1
      = (mul x.1 z.2 + mul x.2 z.1 + c x.1 z.1) + (mul y.1 z.2 + mul y.2 z.1 + c y.1 z.1)
    simp only [add_mul', map_add, LinearMap.add_apply]
    abel
  have MaddR : ∀ x y z, M x (y + z) = M x y + M x z := by
    intro x y z
    refine Prod.ext (mul_add' _ _ _) ?_
    change mul x.1 (y.2 + z.2) + mul x.2 (y.1 + z.1) + c x.1 (y.1 + z.1)
      = (mul x.1 y.2 + mul x.2 y.1 + c x.1 y.1) + (mul x.1 z.2 + mul x.2 z.1 + c x.1 z.1)
    simp only [mul_add', map_add]
    abel
  have MsmulL : ∀ (t : K) x y, M (t • x) y = t • M x y := by
    intro t x y
    refine Prod.ext (smul_mul' _ _ _) ?_
    change mul (t • x.1) y.2 + mul (t • x.2) y.1 + c (t • x.1) y.1
      = t • (mul x.1 y.2 + mul x.2 y.1 + c x.1 y.1)
    rw [smul_mul', smul_mul', map_smul, LinearMap.smul_apply, smul_add, smul_add]
  have MsmulR : ∀ (t : K) x y, M x (t • y) = t • M x y := by
    intro t x y
    refine Prod.ext (mul_smul' _ _ _) ?_
    change mul x.1 (t • y.2) + mul x.2 (t • y.1) + c x.1 (t • y.1)
      = t • (mul x.1 y.2 + mul x.2 y.1 + c x.1 y.1)
    rw [mul_smul', mul_smul', map_smul, smul_add, smul_add]
  -- the unit of the extension
  let u : P := (one, -c one one)
  have cl : ∀ b, c one b = mul (c one one) b := by
    intro b
    have h := hc one one b
    rw [one_mul', one_mul', one_mul', sub_self, zero_add, sub_eq_zero] at h
    exact h
  have cr : ∀ a, c a one = mul a (c one one) := by
    intro a
    have h := hc a one one
    rw [mul_one', one_mul', mul_one', sub_add_cancel, sub_eq_zero] at h
    exact h.symm
  have mul_neg' : ∀ a b : A m K, mul a (-b) = -mul a b := by
    intro a b; rw [← neg_one_smul K b, mul_smul', neg_one_smul]
  have neg_mul' : ∀ a b : A m K, mul (-a) b = -mul a b := by
    intro a b; rw [← neg_one_smul K a, smul_mul', neg_one_smul]
  have ul : ∀ x, M u x = x := by
    intro x
    refine Prod.ext (one_mul' _) ?_
    change mul one x.2 + mul (-c one one) x.1 + c one x.1 = x.2
    rw [cl x.1, one_mul', neg_mul']
    abel
  have ur : ∀ x, M x u = x := by
    intro x
    refine Prod.ext (mul_one' _) ?_
    change mul x.1 (-c one one) + mul x.2 one + c x.1 one = x.2
    rw [cr x.1, mul_one', mul_neg']
    abel
  letI ringI : Ring P :=
    { (inferInstance : AddCommGroup P) with
      mul := M
      one := u
      mul_assoc := Massoc
      one_mul := ul
      mul_one := ur
      left_distrib := MaddR
      right_distrib := MaddL
      zero_mul := fun x => by
        have h := MaddL 0 0 x
        rw [add_zero] at h
        exact left_eq_add.1 h
      mul_zero := fun x => by
        have h := MaddR x 0 0
        rw [add_zero] at h
        exact left_eq_add.1 h
      natCast := fun n => n • u
      natCast_zero := zero_nsmul _
      natCast_succ := fun n => succ_nsmul _ _
      intCast := fun n => n • u
      intCast_ofNat := fun n => natCast_zsmul _ _
      intCast_negSucc := fun n => negSucc_zsmul _ _ }
  letI algI : Algebra K P := Algebra.ofModule MsmulL MsmulR
  have fstM : ∀ x y : P, (x * y).1 = mul x.1 y.1 := fun _ _ => rfl
  -- lift the vertex idempotent
  set e1 : A m K := ((1, 0), 0) with he1
  set x : P := (e1, 0) with hx
  set y : P := x * x - x with hy
  have ee : mul e1 e1 = e1 := by
        simp only [e1]
        (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
  have y1 : y.1 = 0 := by
    change mul e1 e1 - e1 = 0
    rw [ee, sub_self]
  have yy : y * y = 0 := by
    refine Prod.ext ?_ ?_
    · rw [fstM, y1, zero_mul']; rfl
    · change mul y.1 y.2 + mul y.2 y.1 + c y.1 y.1 = 0
      rw [y1, zero_mul', mul_zero', map_zero]
      simp
  set ε : P := 3 * x ^ 2 - 2 * x ^ 3 with hε
  have idem : ε * ε = ε := by
    have h : ε * ε - ε = (y * y) * (4 * x ^ 2 - 4 * x - 3) := by
      simp only [hε, hy]; noncomm_ring
    rw [yy, zero_mul, sub_eq_zero] at h
    exact h
  have ε1 : ε.1 = e1 := by
    have h : ε = x + y - 2 * (x * y) := by
      simp only [hε, hy]; noncomm_ring
    have h2 : (2 : P) * (x * y) = x * y + x * y := two_mul _
    rw [h, h2]
    change e1 + y.1 - (mul e1 y.1 + mul e1 y.1) = e1
    rw [y1, mul_zero', add_zero, add_zero, sub_zero]
  set η : P := 1 - ε with hη
  have εη : ε * η = 0 := by rw [hη, mul_sub, mul_one, idem, sub_self]
  have ηε : η * ε = 0 := by rw [hη, sub_mul, one_mul, idem, sub_self]
  have ηη : η * η = η := by
    nth_rewrite 2 [hη]
    rw [mul_sub, mul_one, ηε, sub_zero]
  -- lift the arrows
  let ι : (Fin m → K) →ₗ[K] A m K := LinearMap.inr K (K × K) (Fin m → K)
  let J : (Fin m → K) →ₗ[K] P :=
    (show A m K →ₗ[K] P from LinearMap.inl K (A m K) (A m K)).comp ι
  let w : (Fin m → K) → P := fun v => ε * J v * η
  have wadd : ∀ v v', w (v + v') = w v + w v' := by
    intro v v'
    simp only [w, map_add, mul_add, add_mul]
  have wsmul : ∀ (t : K) v, w (t • v) = t • w v := by
    intro t v
    simp only [w, map_smul, mul_smul_comm, smul_mul_assoc]
  have w1 : ∀ v, (w v).1 = ι v := by
    intro v
    change mul (mul ε.1 (ι v)) (1 - ε : P).1 = ι v
    have h : (1 - ε : P).1 = one - e1 := by
      change one - ε.1 = one - e1
      rw [ε1]
    rw [h, ε1]
    simp only [e1, ι, LinearMap.inr_apply]
    (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
  have εw : ∀ v, ε * w v = w v := fun v => by simp only [w, ← mul_assoc, idem]
  have wη : ∀ v, w v * η = w v := fun v => by simp only [w, mul_assoc, ηη]
  have wε : ∀ v, w v * ε = 0 := fun v => by simp only [w, mul_assoc, ηε, mul_zero]
  have ηw : ∀ v, η * w v = 0 := fun v => by simp only [w, ← mul_assoc, ηε, zero_mul]
  have ww : ∀ v v', w v * w v' = 0 := by
    intro v v'
    nth_rewrite 1 [← wη v]
    rw [mul_assoc, ηw, mul_zero]
  -- the multiplicative linear section
  let s : A m K →ₗ[K] P :=
    { toFun := fun a => a.1.1 • ε + a.1.2 • η + w a.2
      map_add' := by
        intro a b
        simp only [Prod.fst_add, Prod.snd_add, add_smul, wadd]
        abel
      map_smul' := by
        intro t a
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, wsmul, smul_add,
          RingHom.id_apply] }
  have s1 : ∀ a, (s a).1 = a := by
    intro a
    change a.1.1 • ε.1 + a.1.2 • (one - ε.1) + (w a.2).1 = a
    rw [ε1, w1]
    simp only [e1, ι, LinearMap.inr_apply]
    (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring)
  have smul_s : ∀ a b, s a * s b = s (mul a b) := by
    intro a b
    have h2 : (mul a b).2 = a.1.1 • b.2 + b.1.2 • a.2 := by
      funext i; simp [mul]; ring
    change (a.1.1 • ε + a.1.2 • η + w a.2) * (b.1.1 • ε + b.1.2 • η + w b.2)
      = (a.1.1 * b.1.1) • ε + (a.1.2 * b.1.2) • η + w (mul a b).2
    rw [h2, wadd, wsmul, wsmul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, idem, εη, ηε, ηη, εw, ηw,
      wε, wη, ww, smul_zero, add_zero, zero_add, smul_smul]
    module
  refine ⟨-((show P →ₗ[K] A m K from LinearMap.snd K (A m K) (A m K)).comp s), fun a b => ?_⟩
  have h := congrArg Prod.snd (smul_s a b)
  change mul (s a).1 (s b).2 + mul (s a).2 (s b).1 + c (s a).1 (s b).1 = (s (mul a b)).2 at h
  rw [s1, s1] at h
  change c a b = mul a (-(s b).2) - -(s (mul a b)).2 + mul (-(s a).2) b
  rw [← h, mul_neg', neg_mul']
  abel

theorem sol : type_of% @OMA.S_mo_218232.main := by
  intro K _ m hm
  exact ⟨assoc, fun a => ⟨one_mul' a, mul_one' a⟩, center hm, hh1 hm, hh2⟩

end Sol_mo_218232

theorem OMA.solution : type_of% @OMA.S_mo_218232.main := by
  exact Sol_mo_218232.sol
