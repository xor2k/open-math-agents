import OMAStatements.S_mo_490405

open Matrix OMA.S_mo_490405

private lemma classify (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : A →ₐ[ℂ] Module.End ℂ V) :
    ∃ (m n : ℕ) (e : V ≃ₗ[ℂ] (Fin m → ℂ) × (Fin 2 → Fin n → ℂ)),
      (∀ a v, e (π a v) = (a.1 • (e v).1, fun i => ∑ j, a.2 i j • (e v).2 j)) ∧
      Module.finrank ℂ V = m + 2 * n ∧
      (Function.Injective π → 3 ≤ Module.finrank ℂ V) := by
  set P : Module.End ℂ V := π (1, 0) with hP
  set E : Fin 2 → Fin 2 → Module.End ℂ V := fun i j => π (0, single i j 1) with hE
  have mulv : ∀ (a b : A) (v : V), π a (π b v) = π (a * b) v := by
    intro a b v
    rw [map_mul]
    rfl
  have PP : ∀ v, P (P v) = P v := by
    intro v
    simp only [hP, mulv, Prod.mk_mul_mk, mul_one, mul_zero]
  have PE : ∀ i j v, P (E i j v) = 0 := by
    intro i j v
    simp only [hP, hE, mulv, Prod.mk_mul_mk, mul_zero, zero_mul]
    rw [Prod.mk_zero_zero, map_zero]
    rfl
  have EP : ∀ i j v, E i j (P v) = 0 := by
    intro i j v
    simp only [hP, hE, mulv, Prod.mk_mul_mk, mul_zero, zero_mul]
    rw [Prod.mk_zero_zero, map_zero]
    rfl
  have EE : ∀ i j l v, E i j (E j l v) = E i l v := by
    intro i j l v
    simp only [hE, mulv, Prod.mk_mul_mk, mul_zero, single_mul_single_same, mul_one]
  have EE0 : ∀ i j k l v, j ≠ k → E i j (E k l v) = 0 := by
    intro i j k l v h
    simp only [hE, mulv, Prod.mk_mul_mk, mul_zero]
    rw [single_mul_single_of_ne (h := h), Prod.mk_zero_zero, map_zero]
    rfl
  have one_dec : ∀ v, P v + (E 0 0 v + E 1 1 v) = v := by
    intro v
    have h1 : (1 : A) = (1, 0) + ((0, single 0 0 1) + (0, single 1 1 1)) := by
      refine Prod.ext (by simp) ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [single]
    have h2 : π 1 v = v := by rw [map_one]; rfl
    rw [h1, map_add, map_add] at h2
    exact h2
  set U : Submodule ℂ V := LinearMap.range P with hU
  set W : Submodule ℂ V := LinearMap.range (E 0 0) with hW
  have hUP : ∀ u ∈ U, P u = u := by
    rintro u ⟨v, rfl⟩
    exact PP v
  have hWE : ∀ w ∈ W, E 0 0 w = w := by
    rintro w ⟨v, rfl⟩
    exact EE 0 0 0 v
  -- decomposition map
  let c1 : V →ₗ[ℂ] U := P.codRestrict U fun v => ⟨v, rfl⟩
  let c2 : V →ₗ[ℂ] W := (E 0 0).codRestrict W fun v => ⟨v, rfl⟩
  let c3 : V →ₗ[ℂ] W := (E 0 1).codRestrict W fun v => ⟨E 0 1 v, EE 0 0 1 v⟩
  let T : V →ₗ[ℂ] U × (Fin 2 → W) := c1.prod (LinearMap.pi ![c2, c3])
  let S : U × (Fin 2 → W) →ₗ[ℂ] V :=
    U.subtype.comp (LinearMap.fst ℂ _ _) +
      ((W.subtype.comp ((LinearMap.proj 0).comp (LinearMap.snd ℂ _ _))) +
        (E 1 0).comp (W.subtype.comp ((LinearMap.proj 1).comp (LinearMap.snd ℂ _ _))))
  have Sdef : ∀ x : U × (Fin 2 → W),
      S x = (x.1 : V) + ((x.2 0 : V) + E 1 0 (x.2 1 : V)) := fun x => rfl
  have T1 : ∀ v, ((T v).1 : V) = P v := fun v => rfl
  have T20 : ∀ v, (((T v).2 0 : W) : V) = E 0 0 v := fun v => rfl
  have T21 : ∀ v, (((T v).2 1 : W) : V) = E 0 1 v := fun v => rfl
  have ST : S.comp T = LinearMap.id := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, Sdef, T1, T20, T21, EE]
    exact one_dec v
  have TS : T.comp S = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨u, w⟩
    have hu := hUP u u.2
    have h0 := hWE (w 0) (w 0).2
    have h1 := hWE (w 1) (w 1).2
    have Pw : ∀ i, P (w i : V) = 0 := by
      intro i
      rw [← hWE (w i) (w i).2, PE]
    have Eu : ∀ i j, E i j (u : V) = 0 := by
      intro i j
      rw [← hu, EP]
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    refine Prod.ext (Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
    · rw [T1, Sdef, map_add, map_add, hu, Pw, PE, add_zero, add_zero]
    · have a1 : E 0 0 (E 1 0 (w 1 : V)) = 0 := EE0 0 0 1 0 _ (by decide)
      have a2 : E 0 1 (w 0 : V) = 0 := by
        rw [← h0]; exact EE0 0 1 0 0 _ (by decide)
      have a3 : E 0 1 (E 1 0 (w 1 : V)) = (w 1 : V) := by rw [EE, h1]
      fin_cases i
      · change (((T (S (u, w))).2 0 : W) : V) = (w 0 : V)
        rw [T20, Sdef, map_add, map_add, Eu, h0, a1, zero_add, add_zero]
      · change (((T (S (u, w))).2 1 : W) : V) = (w 1 : V)
        rw [T21, Sdef, map_add, map_add, Eu, a2, a3, zero_add, zero_add]
  let e0 : V ≃ₗ[ℂ] U × (Fin 2 → W) := LinearEquiv.ofLinear T S TS ST
  let bU := (Module.finBasis ℂ U).equivFun
  let bW := (Module.finBasis ℂ W).equivFun
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) × (Fin 2 → Fin (Module.finrank ℂ W) → ℂ) :=
    e0.trans (bU.prodCongr (LinearEquiv.piCongrRight fun _ => bW))
  have edef : ∀ v, e v = (bU (T v).1, fun i => bW ((T v).2 i)) := fun v => rfl
  have dec : ∀ a : A, π a = a.1 • P + ∑ i, ∑ j, a.2 i j • E i j := by
    intro a
    have h1 : a = a.1 • ((1, 0) : A) +
        ∑ i, ∑ j, a.2 i j • ((0, single i j 1) : A) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum,
          smul_single, smul_eq_mul, mul_one]
        exact matrix_eq_sum_single a.2
    conv_lhs => rw [h1]
    simp only [map_add, map_sum, map_smul, hP, hE]
  have act1 : ∀ (a : A) v, P (π a v) = a.1 • P v := by
    intro a v
    rw [dec a]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_add, map_smul,
      map_sum, PP, PE, smul_zero, Finset.sum_const_zero, add_zero]
  have act2 : ∀ (a : A) (i : Fin 2) v,
      E 0 i (π a v) = a.2 i 0 • E 0 0 v + a.2 i 1 • E 0 1 v := by
    intro a i v
    rw [dec a]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_add, map_smul,
      map_sum, EP, smul_zero, zero_add, Fin.sum_univ_two]
    fin_cases i
    · simp [EE, EE0]
    · simp [EE, EE0]
  have hdim : Module.finrank ℂ V = Module.finrank ℂ U + 2 * Module.finrank ℂ W := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype]
    simp [Fin.sum_univ_two, two_mul]
  refine ⟨_, _, e, ?_, hdim, ?_⟩
  · intro a v
    rw [edef, edef]
    refine Prod.ext ?_ (funext fun i => ?_)
    · change bU (T (π a v)).1 = a.1 • bU (T v).1
      rw [← map_smul]
      congr 1
      exact Subtype.ext (act1 a v)
    · change bW ((T (π a v)).2 i) = ∑ j, a.2 i j • bW ((T v).2 j)
      rw [Fin.sum_univ_two, ← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Subtype.ext
      have h := act2 a i v
      fin_cases i
      · exact h
      · exact h
  · intro hinj
    have hm : Module.finrank ℂ U ≠ 0 := by
      intro h
      have hbot : U = ⊥ := Submodule.finrank_eq_zero.1 h
      have hP0 : P = 0 := LinearMap.range_eq_bot.1 hbot
      have : ((1, 0) : A) = 0 := hinj (by rw [← hP, hP0, map_zero])
      exact one_ne_zero (congrArg Prod.fst this)
    have hn : Module.finrank ℂ W ≠ 0 := by
      intro h
      have hbot : W = ⊥ := Submodule.finrank_eq_zero.1 h
      have hE0 : E 0 0 = 0 := LinearMap.range_eq_bot.1 hbot
      have : ((0, single 0 0 1) : A) = 0 := hinj (by
        have : π (0, single 0 0 1) = E 0 0 := rfl
        rw [this, hE0, map_zero])
      have := congrFun (congrFun (congrArg Prod.snd this) 0) 0
      simp at this
    omega

private lemma rep_part : Function.Injective rep ∧ rep 1 = 1 ∧
    (∀ a b, rep (a * b) = rep a * rep b) ∧
    (∀ a b, rep (a + b) = rep a + rep b) ∧ (∀ a, rep (star a) = (rep a)ᴴ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    unfold rep at h
    rw [fromBlocks_inj] at h
    refine Prod.ext ?_ h.2.2.2
    have := congrFun (congrFun h.1 0) 0
    simpa [Matrix.smul_apply] using this
  · unfold rep
    rw [← fromBlocks_one, Prod.fst_one, one_smul]
    rfl
  · intro a b
    unfold rep
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, Prod.fst_mul, Prod.snd_mul]
  · intro a b
    unfold rep
    rw [fromBlocks_add]
    simp only [add_zero, add_smul, Prod.fst_add, Prod.snd_add]
  · intro a
    unfold rep
    rw [fromBlocks_conjTranspose, conjTranspose_smul, conjTranspose_one, conjTranspose_zero,
      conjTranspose_zero]
    rfl

private lemma triple (m : ℂ) : (dirac m)ᴴ = dirac m ∧ gam * gam = 1 ∧
    gam * dirac m = -(dirac m * gam) ∧ ∀ a, gam * rep a = rep a * gam := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dirac
    rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
      conjTranspose_conjTranspose]
  · unfold gam
    rw [fromBlocks_multiply]
    simp [fromBlocks_one]
  · unfold gam dirac
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
    simp
  · intro a
    unfold gam rep
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp

private lemma comm_form (m : ℂ) (a : A) :
    dirac m * rep a - rep a * dirac m =
      fromBlocks 0 ((yuk m)ᴴ * a.2 - a.1 • (yuk m)ᴴ)
        (a.1 • yuk m - a.2 * yuk m) 0 := by
  unfold dirac rep
  rw [fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_zero, ← sub_eq_add_neg]

private lemma forms (m : ℂ) (hm : m ≠ 0) :
    (Submodule.span ℂ (Set.range fun p : A × A =>
        rep p.1 * (dirac m * rep p.2 - rep p.2 * dirac m)) : Set (Matrix Idx Idx ℂ))
      = {M | M.toBlocks₁₁ = 0 ∧ M.toBlocks₂₂ = 0} := by
  apply Set.Subset.antisymm
  · intro M hM
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      simp only [Set.mem_setOf_eq, comm_form]
      unfold rep
      rw [fromBlocks_multiply]
      simp
    | zero => exact ⟨rfl, rfl⟩
    | add x y _ _ hx hy =>
      exact ⟨by
          change x.toBlocks₁₁ + y.toBlocks₁₁ = 0
          rw [hx.1, hy.1, add_zero], by
          change x.toBlocks₂₂ + y.toBlocks₂₂ = 0
          rw [hx.2, hy.2, add_zero]⟩
    | smul c x _ hx =>
      exact ⟨by
          change c • x.toBlocks₁₁ = 0
          rw [hx.1, smul_zero], by
          change c • x.toBlocks₂₂ = 0
          rw [hx.2, smul_zero]⟩
  · rintro M ⟨h1, h2⟩
    set X := M.toBlocks₁₂ with hX
    set Y := M.toBlocks₂₁ with hY
    -- upper doublet
    let q : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = 1 then X 0 j / (starRingEnd ℂ m) else 0
    -- lower doublet
    let N : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if j = 1 then Y i 0 / m else 0
    have hm' : (starRingEnd ℂ) m ≠ 0 := by simpa using hm
    have g1 : rep (1, 0) * (dirac m * rep (0, q) - rep (0, q) * dirac m)
        = fromBlocks 0 X 0 0 := by
      rw [comm_form]
      unfold rep
      have hXq : (yuk m)ᴴ * q = X := by
        ext i j
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        have : ((yuk m)ᴴ * q) 0 j = (starRingEnd ℂ) m * (X 0 j / (starRingEnd ℂ) m) := by
          rw [mul_apply, Fin.sum_univ_two]
          change star (0 : ℂ) * 0 + star m * (X 0 j / (starRingEnd ℂ) m) = _
          rw [star_zero, zero_mul, zero_add]
          rfl
        rw [this, mul_div_cancel₀ _ hm']
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, zero_smul, sub_zero,
        one_smul, Matrix.smul_mul, Matrix.one_mul, smul_zero, hXq]
    have g2 : rep (0, N) * (dirac m * rep (1, 0) - rep (1, 0) * dirac m)
        = fromBlocks 0 0 Y 0 := by
      rw [comm_form]
      unfold rep
      have hNY : N * yuk m = Y := by
        ext i j
        have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        have : (N * yuk m) i 0 = Y i 0 / m * m := by
          rw [mul_apply, Fin.sum_univ_two]
          change (0 : ℂ) * 0 + Y i 0 / m * m = _
          rw [zero_mul, zero_add]
        rw [this, div_mul_cancel₀ _ hm]
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, zero_smul, sub_zero,
        one_smul, smul_zero, hNY]
    have hM : M = fromBlocks 0 X 0 0 + fromBlocks 0 0 Y 0 := by
      rw [fromBlocks_add]
      simp only [add_zero, zero_add]
      conv_lhs => rw [← fromBlocks_toBlocks M, h1, h2]
    rw [hM, ← g1, ← g2]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨((1, 0), (0, q)), rfl⟩)
      (Submodule.subset_span ⟨((0, N), (1, 0)), rfl⟩)

private lemma stab (m : ℂ) (hm : m ≠ 0) (a : A) :
    rep a * dirac m = dirac m * rep a ↔ a.2 0 1 = 0 ∧ a.2 1 0 = 0 ∧ a.2 1 1 = a.1 := by
  have hm' : (starRingEnd ℂ) m ≠ 0 := by simpa using hm
  rw [eq_comm, ← sub_eq_zero, comm_form, ← fromBlocks_zero, fromBlocks_inj]
  simp only [true_and, and_true, sub_eq_zero]
  have U : ∀ j, ((yuk m)ᴴ * a.2) 0 j = (starRingEnd ℂ) m * a.2 1 j := by
    intro j
    rw [mul_apply, Fin.sum_univ_two]
    change star (0 : ℂ) * a.2 0 j + star m * a.2 1 j = _
    rw [star_zero, zero_mul, zero_add]
    rfl
  have L : ∀ i, (a.2 * yuk m) i 0 = a.2 i 1 * m := by
    intro i
    rw [mul_apply, Fin.sum_univ_two]
    change a.2 i 0 * 0 + a.2 i 1 * m = _
    rw [mul_zero, zero_add]
  have V0 : (a.1 • (yuk m)ᴴ) 0 0 = 0 := by
    change a.1 * star (0 : ℂ) = 0
    rw [star_zero, mul_zero]
  have V1 : (a.1 • (yuk m)ᴴ) 0 1 = a.1 * (starRingEnd ℂ) m := rfl
  have Y0 : (a.1 • yuk m) 0 0 = 0 := by
    change a.1 * 0 = 0
    rw [mul_zero]
  have Y1 : (a.1 • yuk m) 1 0 = a.1 * m := rfl
  constructor
  · rintro ⟨h1, h2⟩
    have u0 := congrFun (congrFun h1 0) 0
    have u1 := congrFun (congrFun h1 0) 1
    have l0 := congrFun (congrFun h2 0) 0
    rw [U, V0] at u0
    rw [U, V1, mul_comm a.1] at u1
    rw [L, Y0] at l0
    refine ⟨?_, ?_, mul_left_cancel₀ hm' u1⟩
    · exact (mul_eq_zero.1 l0.symm).resolve_right hm
    · exact (mul_eq_zero.1 u0).resolve_left hm'
  · rintro ⟨h01, h10, h11⟩
    constructor
    · ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      fin_cases j
      · change ((yuk m)ᴴ * a.2) 0 0 = (a.1 • (yuk m)ᴴ) 0 0
        rw [U, V0, h10, mul_zero]
      · change ((yuk m)ᴴ * a.2) 0 1 = (a.1 • (yuk m)ᴴ) 0 1
        rw [U, V1, h11, mul_comm]
    · ext i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      fin_cases i
      · change (a.1 • yuk m) 0 0 = (a.2 * yuk m) 0 0
        rw [L, Y0, h01, zero_mul]
      · change (a.1 • yuk m) 1 0 = (a.2 * yuk m) 1 0
        rw [L, Y1, h11]

theorem OMA.solution : type_of% @OMA.S_mo_490405.main := by
  refine ⟨?_, rep_part, triple, forms, stab⟩
  intro V _ _ _ π
  exact classify V π
