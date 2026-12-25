import OMAStatements.S_mo_319053

open OMA.S_mo_319053
open TensorProduct

lemma b1_tmul (k A : Type) [Field k] [Ring A] [Algebra k A] (a b : A) :
    b1 k A (a ⊗ₜ b) = a * b - b * a := by
  simp [b1]

lemma le_ker (k A : Type) [Field k] [Ring A] [Algebra k A] :
    hochB k A ⊔ cyc k A ≤ LinearMap.ker (b1 k A) := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨a, b, c, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub, b1_tmul, mul_assoc]
    abel
  · rintro _ ⟨a, b, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, b1_tmul]
    abel

section
variable (k X : Type) [Field k]

/-- The class of `a ⊗ b` modulo Hochschild boundaries and cyclic relations. -/
noncomputable def q (a b : FreeAlgebra k X) :
    (FreeAlgebra k X ⊗[k] FreeAlgebra k X) ⧸
      (hochB k (FreeAlgebra k X) ⊔ cyc k (FreeAlgebra k X)) :=
  Submodule.Quotient.mk (a ⊗ₜ b)

lemma q_rel (a b c : FreeAlgebra k X) : q k X (a * b) c - q k X a (b * c) + q k X (c * a) b = 0 := by
  have : (a * b) ⊗ₜ[k] c - a ⊗ₜ[k] (b * c) + (c * a) ⊗ₜ[k] b ∈
      hochB k (FreeAlgebra k X) ⊔ cyc k (FreeAlgebra k X) :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨a, b, c, rfl⟩)
  exact (Submodule.Quotient.mk_eq_zero _).2 this

lemma q_anti (a b : FreeAlgebra k X) : q k X a b + q k X b a = 0 := by
  have : a ⊗ₜ[k] b + b ⊗ₜ[k] a ∈ hochB k (FreeAlgebra k X) ⊔ cyc k (FreeAlgebra k X) :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨a, b, rfl⟩)
  exact (Submodule.Quotient.mk_eq_zero _).2 this

lemma q_one (a : FreeAlgebra k X) : q k X a 1 = 0 := by
  have := q_rel k X 1 1 a
  simpa using this

/-- The monomial attached to a word. -/
noncomputable def W (w : List X) : FreeAlgebra k X := (w.map (FreeAlgebra.ι k)).prod

/-- The sum over splittings `w = u x v` of `(p + length u)` times the class of `v c u ⊗ x`. -/
noncomputable def T : List X → FreeAlgebra k X → ℕ →
    (FreeAlgebra k X ⊗[k] FreeAlgebra k X) ⧸
      (hochB k (FreeAlgebra k X) ⊔ cyc k (FreeAlgebra k X))
  | [], _, _ => 0
  | x :: w, c, p => (p : k) • q k X (W k X w * c) (FreeAlgebra.ι k x) +
      T w (c * FreeAlgebra.ι k x) (p + 1)

lemma W_cons (x : X) (w : List X) : W k X (x :: w) = FreeAlgebra.ι k x * W k X w := by
  simp [W]

lemma W_append (u v : List X) : W k X (u ++ v) = W k X u * W k X v := by
  simp [W]

lemma T_shift (w : List X) : ∀ (c : FreeAlgebra k X) (p s : ℕ),
    T k X w c (p + s) = T k X w c p + (s : k) • q k X c (W k X w) := by
  induction w with
  | nil => intro c p s; simp [T, W, q_one]
  | cons x w ih =>
      intro c p s
      have h := q_rel k X c (FreeAlgebra.ι k x) (W k X w)
      have h' : q k X c (W k X (x :: w)) = q k X (c * FreeAlgebra.ι k x) (W k X w) +
          q k X (W k X w * c) (FreeAlgebra.ι k x) := by
        rw [W_cons, ← sub_eq_zero, ← neg_eq_zero, ← h]
        abel
      simp only [T]
      rw [show p + s + 1 = (p + 1) + s by ring, ih, h', Nat.cast_add, add_smul, smul_add]
      abel

lemma T_append (u v : List X) : ∀ (c : FreeAlgebra k X) (p : ℕ),
    T k X (u ++ v) c p = T k X u (W k X v * c) p + T k X v (c * W k X u) (p + u.length) := by
  induction u with
  | nil => intro c p; simp [T, W]
  | cons x u ih =>
      intro c p
      simp only [List.cons_append, T, ih, W_append, W_cons, List.length_cons, mul_assoc]
      rw [show p + 1 + u.length = p + (u.length + 1) by ring]
      abel

/-- The contraction on words. -/
noncomputable def hw (w : List X) :
    (FreeAlgebra k X ⊗[k] FreeAlgebra k X) ⧸
      (hochB k (FreeAlgebra k X) ⊔ cyc k (FreeAlgebra k X)) :=
  (w.length : k)⁻¹ • T k X w 1 0

lemma hw_comm [CharZero k] (u v : List X) :
    hw k X (u ++ v) - hw k X (v ++ u) = q k X (W k X u) (W k X v) := by
  have hl : (v ++ u).length = (u ++ v).length := by simp [add_comm]
  rw [hw, hw, hl, ← smul_sub]
  have h1 := T_append k X u v 1 0
  have h2 := T_append k X v u 1 0
  rw [mul_one, one_mul, T_shift] at h1 h2
  have h3 := q_anti k X (W k X u) (W k X v)
  have e : T k X (u ++ v) 1 0 - T k X (v ++ u) 1 0 =
      ((u ++ v).length : k) • q k X (W k X u) (W k X v) := by
    rw [h1, h2, List.length_append, Nat.cast_add, add_smul, eq_neg_of_add_eq_zero_right h3,
      smul_neg]
    abel
  rw [e]
  by_cases h0 : (u ++ v).length = 0
  · have : u = [] ∧ v = [] := by simpa using h0
    obtain ⟨rfl, rfl⟩ := this
    simp [W, q_one]
  · rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h0), one_smul]

lemma basis_apply (w : FreeMonoid X) :
    FreeAlgebra.basisFreeMonoid k X w = W k X (FreeMonoid.toList w) := by
  have : FreeAlgebra.basisFreeMonoid k X w =
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.of k (FreeMonoid X) w) := by
    simp [FreeAlgebra.basisFreeMonoid, MonoidAlgebra.of_apply]
    try rfl
  rw [this]
  change MonoidAlgebra.lift k (FreeAlgebra k X) (FreeMonoid X) (FreeMonoid.lift (FreeAlgebra.ι k))
    (MonoidAlgebra.of k (FreeMonoid X) w) = _
  rw [MonoidAlgebra.lift_of, FreeMonoid.lift_apply]
  rfl

lemma hc_zero [CharZero k] : Subsingleton (HC1 k (FreeAlgebra k X)) := by
  let H := (FreeAlgebra.basisFreeMonoid k X).constr k (fun w => hw k X (FreeMonoid.toList w))
  have hH : ∀ w : List X, H (W k X w) = hw k X w := by
    intro w
    have := (FreeAlgebra.basisFreeMonoid k X).constr_basis k
      (fun w => hw k X (FreeMonoid.toList w)) (FreeMonoid.ofList w)
    rw [basis_apply] at this
    simpa using this
  have key : H ∘ₗ b1 k (FreeAlgebra k X) =
      (hochB k (FreeAlgebra k X) ⊔ cyc k (FreeAlgebra k X)).mkQ := by
    refine ((FreeAlgebra.basisFreeMonoid k X).tensorProduct
      (FreeAlgebra.basisFreeMonoid k X)).ext fun i => ?_
    rw [Module.Basis.tensorProduct_apply, basis_apply, basis_apply, LinearMap.comp_apply, b1_tmul,
      map_sub, ← W_append, ← W_append, hH, hH, hw_comm]
    rfl
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 ?_)
  rintro ⟨y, hy⟩ -
  rw [Submodule.mem_comap]
  have h1 := LinearMap.congr_fun key y
  rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hy, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm

open Polynomial in
/-- The map `a ⊗ b ↦ a b'` to polynomials. -/
noncomputable def D : FreeAlgebra k X ⊗[k] FreeAlgebra k X →ₗ[k] k[X] :=
  LinearMap.mul' k k[X] ∘ₗ TensorProduct.map
    (FreeAlgebra.lift k (fun _ : X => (Polynomial.X : k[X]))).toLinearMap
    (Polynomial.derivative ∘ₗ
      (FreeAlgebra.lift k (fun _ : X => (Polynomial.X : k[X]))).toLinearMap)

lemma D_tmul (a b : FreeAlgebra k X) : D k X (a ⊗ₜ b) =
    FreeAlgebra.lift k (fun _ : X => (Polynomial.X : Polynomial k)) a *
      Polynomial.derivative (FreeAlgebra.lift k (fun _ : X => (Polynomial.X : Polynomial k)) b) := by
  simp [D]

lemma D_hoch : hochB k (FreeAlgebra k X) ≤ LinearMap.ker (D k X) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, c, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub, D_tmul, map_mul,
    Polynomial.derivative_mul]
  ring

end

theorem OMA.solution : type_of% @OMA.S_mo_319053.main := by
  refine ⟨fun k A _ _ _ => le_ker k A, fun k X _ _ => hc_zero k X, ?_, ?_⟩
  · intro k X _ hX
    obtain ⟨x⟩ := hX
    rw [Submodule.Quotient.nontrivial_iff]
    intro htop
    have hm : (1 : FreeAlgebra k X) ⊗ₜ[k] FreeAlgebra.ι k x ∈
        LinearMap.ker (b1 k (FreeAlgebra k X)) := by
      rw [LinearMap.mem_ker, b1_tmul]; simp
    have h1 : (⟨_, hm⟩ : LinearMap.ker (b1 k (FreeAlgebra k X))) ∈
        (hochB k (FreeAlgebra k X)).comap (LinearMap.ker (b1 k (FreeAlgebra k X))).subtype := by
      rw [htop]; trivial
    have h2 := D_hoch k X (Submodule.mem_comap.1 h1)
    rw [LinearMap.mem_ker] at h2
    change D k X (1 ⊗ₜ FreeAlgebra.ι k x) = 0 at h2
    rw [D_tmul] at h2
    simp at h2
  · intro p hp k _ _
    rw [Submodule.Quotient.nontrivial_iff]
    intro htop
    let x : FreeAlgebra k Unit := FreeAlgebra.ι k ()
    have hm : (x ^ (p - 1)) ⊗ₜ[k] x ∈ LinearMap.ker (b1 k (FreeAlgebra k Unit)) := by
      rw [LinearMap.mem_ker, b1_tmul, ← pow_succ, ← pow_succ', sub_self]
    have h1 : (⟨_, hm⟩ : LinearMap.ker (b1 k (FreeAlgebra k Unit))) ∈
        (hochB k (FreeAlgebra k Unit) ⊔ cyc k (FreeAlgebra k Unit)).comap
          (LinearMap.ker (b1 k (FreeAlgebra k Unit))).subtype := by
      rw [htop]; trivial
    have hle : hochB k (FreeAlgebra k Unit) ⊔ cyc k (FreeAlgebra k Unit) ≤
        LinearMap.ker (Polynomial.lcoeff k (p - 1) ∘ₗ D k Unit) := by
      refine sup_le (fun t ht => ?_) (Submodule.span_le.2 ?_)
      · rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.1 (D_hoch k Unit ht),
          map_zero]
      · rintro _ ⟨a, b, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, map_add, D_tmul]
        rw [← map_add]
        set u := FreeAlgebra.lift k (fun _ : Unit => (Polynomial.X : Polynomial k)) a
        set v := FreeAlgebra.lift k (fun _ : Unit => (Polynomial.X : Polynomial k)) b
        have : u * Polynomial.derivative v + v * Polynomial.derivative u =
            Polynomial.derivative (u * v) := by
          rw [Polynomial.derivative_mul]; ring
        rw [this, Polynomial.lcoeff_apply, Polynomial.coeff_derivative]
        have hc : ((p - 1 : ℕ) : k) + 1 = 0 := by
          rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_le,
            CharP.cast_eq_zero]
        rw [hc, mul_zero]
    have h2 := hle (Submodule.mem_comap.1 h1)
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at h2
    change Polynomial.lcoeff k (p - 1) (D k Unit ((x ^ (p - 1)) ⊗ₜ x)) = 0 at h2
    rw [D_tmul] at h2
    simp [x, Polynomial.coeff_X_pow] at h2
