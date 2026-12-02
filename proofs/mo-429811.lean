import OMAStatements.S_mo_429811

open OMA.S_mo_429811
open scoped TensorProduct InnerProductSpace

namespace OMA.Mo429811

noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pair the vectors of a Hilbert basis and rotate each pair through a quarter turn. -/
private theorem exists_rotation [CompleteSpace H] (hH : ¬ FiniteDimensional ℝ H) :
    ∃ (J : H ≃ₗᵢ[ℝ] H) (e : Bool × ℕ → H), Orthonormal ℝ e ∧
      (∀ v, J (J v) = -v) ∧ (∀ n, J (e (false, n)) = e (true, n)) := by
  classical
  obtain ⟨s, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := H)
  have : Infinite s := not_finite_iff_infinite.mp fun hs => by
    let := Fintype.ofFinite s
    exact hH (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  have hs : Cardinal.aleph0 ≤ Cardinal.mk s := Cardinal.aleph0_le_mk s
  let idx : Bool × s ≃ s := (Cardinal.eq.mp (by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool]
    exact Cardinal.mul_eq_right hs ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hs)
      (by norm_num))).some
  let v : Bool × s → H := fun i => b (idx i)
  have hv : Orthonormal ℝ v := b.orthonormal.comp idx idx.injective
  have hd : Dense (Submodule.span ℝ (Set.range v) : Set H) := by
    have hr : Set.range v = Set.range b := idx.surjective.range_comp b
    rw [hr]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  let flip : Bool × s ≃ Bool × s := (Equiv.swap false true).prodCongr (Equiv.refl s)
  let w : Bool × s → H := fun i => if i.1 then -v (flip i) else v (flip i)
  have hw : Orthonormal ℝ w := by
    apply (hv.comp flip flip.injective).orthonormal_of_forall_eq_or_eq_neg
    rintro ⟨a, i⟩
    cases a <;> simp [w]
  have hspan : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range w) := by
    apply Submodule.span_le.2
    rintro _ ⟨⟨a, i⟩, rfl⟩
    cases a
    · have hmem := (Submodule.subset_span (R := ℝ) (Set.mem_range_self (true, i)) :
          w (true, i) ∈ Submodule.span ℝ (Set.range w))
      simpa [w, flip] using (Submodule.span ℝ (Set.range w)).neg_mem hmem
    · have hmem := (Submodule.subset_span (R := ℝ) (Set.mem_range_self (false, i)) :
          w (false, i) ∈ Submodule.span ℝ (Set.range w))
      simpa [w, flip] using hmem
  let B := HilbertBasis.mk hv (by simpa [Submodule.dense_iff_topologicalClosure_eq_top] using hd)
  let D := HilbertBasis.mk hw (by
    have h := hd.mono (show (Submodule.span ℝ (Set.range v) : Set H) ⊆
      Submodule.span ℝ (Set.range w) from hspan)
    simpa [Submodule.dense_iff_topologicalClosure_eq_top] using h)
  have hB (i) : B i = v i := congrFun (HilbertBasis.coe_mk hv _) i
  have hD (i) : D i = w i := congrFun (HilbertBasis.coe_mk hw _) i
  let J := B.repr.trans D.repr.symm
  have hJ (i) : J (v i) = w i := by
    rw [← hB i, ← hD i]
    change D.repr.symm (B.repr (B i)) = D i
    rw [B.repr_self, D.repr_symm_single]
  have hJf (i : s) : J (v (false, i)) = v (true, i) := by simpa [w, flip] using hJ (false, i)
  have hJt (i : s) : J (v (true, i)) = -v (false, i) := by simpa [w, flip] using hJ (true, i)
  let u : ℕ ↪ s := Infinite.natEmbedding s
  let embed : Bool × ℕ ↪ Bool × s := (Equiv.refl Bool).toEmbedding.prodMap u
  refine ⟨J, v ∘ embed, hv.comp embed embed.injective, ?_, ?_⟩
  · have hcomp : J.toContinuousLinearEquiv.toContinuousLinearMap.comp
        J.toContinuousLinearEquiv.toContinuousLinearMap = -(ContinuousLinearMap.id ℝ H) := by
      apply ContinuousLinearMap.ext_on hd
      rintro _ ⟨⟨a, i⟩, rfl⟩
      change J (J (v (a, i))) = -v (a, i)
      cases a
      · rw [hJf, hJt]
      · rw [hJt, map_neg, hJf]
    exact fun x => DFunLike.congr_fun hcomp x
  · exact fun n => hJf (u n)

private abbrev cliffordForm (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    QuadraticForm ℝ V := LinearMap.BilinMap.toQuadraticMap (innerₗ (F := V))

private def gen : H →ₗ[ℝ] ComplexClifford H :=
  (TensorProduct.mk ℝ ℂ _ 1).comp (CliffordAlgebra.ι (cliffordForm H))

private theorem gen_sq (v : H) : gen v * gen v = algebraMap ℝ (ComplexClifford H) ⟪v, v⟫_ℝ := by
  let f : CliffordAlgebra (cliffordForm H) →ₐ[ℝ] ComplexClifford H :=
    Algebra.TensorProduct.includeRight
  change f _ * f _ = _
  rw [← map_mul f, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes]
  rfl

private theorem gen_mul_add_swap (v w : H) :
    gen v * gen w + gen w * gen v =
      algebraMap ℝ (ComplexClifford H) (⟪v, w⟫_ℝ + ⟪w, v⟫_ℝ) := by
  let f : CliffordAlgebra (cliffordForm H) →ₐ[ℝ] ComplexClifford H :=
    Algebra.TensorProduct.includeRight
  change f _ * f _ + f _ * f _ = _
  rw [← map_mul f, ← map_mul f, ← map_add f, CliffordAlgebra.ι_mul_ι_add_swap,
    AlgHom.commutes, LinearMap.BilinMap.polar_toQuadraticMap]
  rfl

private theorem gen_ext {f g : ComplexClifford H →ₐ[ℂ] ComplexClifford H}
    (h : ∀ v, f (gen v) = g (gen v)) : f = g := by
  apply Algebra.TensorProduct.ext_ring
  apply CliffordAlgebra.hom_ext
  ext v
  exact h v

private def rotationHom (J : H ≃ₗᵢ[ℝ] H) (hJ : ∀ v, J (J v) = -v)
    (a b : ℂ) (hab : a * a + b * b = 1) : ComplexClifford H →ₐ[ℂ] ComplexClifford H :=
  AlgHom.liftEquiv ℝ ℂ _ (ComplexClifford H) (CliffordAlgebra.lift (cliffordForm H)
    ⟨a • gen + b • gen.comp J.toLinearEquiv.toLinearMap, by
      intro v
      change (a • gen v + b • gen (J v)) * (a • gen v + b • gen (J v)) =
        algebraMap ℝ (ComplexClifford H) ⟪v, v⟫_ℝ
      have hv : ⟪v, J v⟫_ℝ + ⟪J v, v⟫_ℝ = 0 := by
        have he := J.inner_map_map v (J v)
        rw [hJ, inner_neg_right] at he
        exact eq_neg_iff_add_eq_zero.mp he.symm
      calc
        _ = (a * a) • (gen v * gen v) + (b * b) • (gen (J v) * gen (J v)) +
            (a * b) • (gen v * gen (J v) + gen (J v) * gen v) := by
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
              module
        _ = _ := by
          rw [gen_sq, gen_sq, J.inner_map_map, gen_mul_add_swap, hv, map_zero,
            smul_zero, add_zero, ← add_smul, hab, one_smul]⟩)

private theorem rotationHom_gen (J : H ≃ₗᵢ[ℝ] H) (hJ : ∀ v, J (J v) = -v)
    (a b : ℂ) (hab : a * a + b * b = 1) (v : H) :
    rotationHom J hJ a b hab (gen v) = a • gen v + b • gen (J v) := by
  change AlgHom.liftEquiv ℝ ℂ _ (ComplexClifford H) _
    (1 ⊗ₜ[ℝ] CliffordAlgebra.ι (cliffordForm H) v) = _
  rw [AlgHom.liftEquiv_tmul, one_smul]
  exact CliffordAlgebra.lift_ι_apply _ _ v

private theorem rotationHom_comp (J : H ≃ₗᵢ[ℝ] H) (hJ : ∀ v, J (J v) = -v)
    (a b : ℂ) (hab : a * a + b * b = 1) (hab' : a * a + (-b) * (-b) = 1) :
    (rotationHom J hJ a (-b) hab').comp (rotationHom J hJ a b hab) =
      AlgHom.id ℂ (ComplexClifford H) := by
  apply gen_ext
  intro v
  simp only [AlgHom.comp_apply, AlgHom.id_apply, rotationHom_gen, map_add, map_smul,
    hJ, map_neg, smul_add, smul_smul, smul_neg, mul_neg]
  trans (a * a + b * b) • gen v
  · module
  · rw [hab, one_smul]

private def orderedProducts {R : Type*} [Monoid R] (p : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => p n * orderedProducts p n

/-- The diagonal anticommutator detects a new factor in an ordered product. -/
private theorem orderedProducts_ne_zero {R : Type*} [Ring R] [Algebra ℂ R] [Nontrivial R]
    (p q : ℕ → R) (hdiag : ∀ n, q n * p n + p n * q n = (2 : ℂ) • (1 : R))
    (hoff : ∀ m n, m ≠ n → q m * p n + p n * q m = 0) (n : ℕ) :
    orderedProducts p n ≠ 0 := by
  let X := orderedProducts p
  have hmove (n m : ℕ) (hm : n ≤ m) : q m * X n = (-1 : ℂ) ^ n • (X n * q m) := by
    induction n with
    | zero => simp [X, orderedProducts]
    | succ n ih =>
      have hn : q m * p n = -(p n * q m) := eq_neg_iff_add_eq_zero.mpr (hoff m n (by omega))
      change q m * (p n * X n) = _
      rw [← mul_assoc, hn, neg_mul, mul_assoc, ih (by omega), mul_smul_comm, ← mul_assoc,
        pow_succ', mul_smul, neg_one_smul]
      rfl
  change X n ≠ 0
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    intro hz
    change p n * X n = 0 at hz
    have h₁ : q n * (p n * X n) = 0 := by rw [hz, mul_zero]
    have h₂ : p n * (q n * X n) = 0 := by
      rw [hmove n n le_rfl, mul_smul_comm, ← mul_assoc, hz, zero_mul, smul_zero]
    have h := congrArg (fun z => z * X n) (hdiag n)
    rw [add_mul, mul_assoc, mul_assoc, h₁, h₂, add_zero, smul_mul_assoc, one_mul] at h
    exact (smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ih) h.symm

private theorem automorphism_unbounded {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [CompleteSpace H] (hH : ¬ FiniteDimensional ℝ H)
    (ρ : ComplexClifford H →ₐ[ℂ] (K →L[ℂ] K)) (hρ : Function.Injective ρ) :
    ∃ α : ComplexClifford H ≃ₐ[ℂ] ComplexClifford H,
      ∀ C : ℝ, ∃ x : ComplexClifford H, C * ‖ρ x‖ < ‖ρ (α x)‖ := by
  classical
  obtain ⟨J, e, he, hJ, hJe⟩ := exists_rotation hH
  let a : ℂ := 5 / 4
  let b : ℂ := (3 / 4) * Complex.I
  have hab : a * a + b * b = 1 := by
    dsimp [a, b]
    rw [show (3 / 4 * Complex.I) * (3 / 4 * Complex.I) =
      (3 / 4 : ℂ) * (3 / 4) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
    norm_num
  have hab' : a * a + (-b) * (-b) = 1 := by simpa only [neg_mul_neg] using hab
  let f := rotationHom J hJ a b hab
  let g := rotationHom J hJ a (-b) hab'
  have hgf : g.comp f = AlgHom.id ℂ (ComplexClifford H) := rotationHom_comp J hJ a b hab hab'
  have hfg : f.comp g = AlgHom.id ℂ (ComplexClifford H) := by
    simpa only [neg_neg] using rotationHom_comp J hJ a (-b) hab' (by simpa only [neg_neg] using hab)
  let α := AlgEquiv.ofAlgHom f g hfg hgf
  let p : ℕ → ComplexClifford H := fun n => gen (e (false, n)) + Complex.I • gen (e (true, n))
  let q : ℕ → ComplexClifford H := fun n => gen (e (false, n))
  have hpair (m n : ℕ) :
      q m * p n + p n * q m = if m = n then (2 : ℂ) • (1 : ComplexClifford H) else 0 := by
    dsimp only [p, q]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, add_add_add_comm, ← smul_add,
      gen_mul_add_swap, gen_mul_add_swap]
    have he' := orthonormal_iff_ite.mp he
    by_cases h : m = n
    · subst n
      have hself : ⟪e (false, m), e (false, m)⟫_ℝ = 1 := (he' _ _).trans (if_pos rfl)
      have hft : ⟪e (false, m), e (true, m)⟫_ℝ = 0 := he.inner_eq_zero (by simp)
      have htf : ⟪e (true, m), e (false, m)⟫_ℝ = 0 := he.inner_eq_zero (by simp)
      rw [hself, hft, htf]
      simp only [add_zero, map_add, map_one, map_zero, smul_zero, if_true, two_smul]
    · simp [he', h, Ne.symm h]
  have hp (n : ℕ) : α (p n) = (2 : ℂ) • p n := by
    have hJ' : J (e (true, n)) = -e (false, n) := by rw [← hJe n, hJ]
    change f (gen (e (false, n)) + Complex.I • gen (e (true, n))) = _
    simp only [p, f, map_add, map_smul, rotationHom_gen, hJe, hJ', map_neg, smul_neg,
      smul_add, smul_smul]
    have hIb : Complex.I * b = - (3 / 4 : ℂ) := by
      rw [show Complex.I * b = (3 / 4 : ℂ) * (Complex.I * Complex.I) by dsimp [b]; ring,
        Complex.I_mul_I, mul_neg_one]
    rw [hIb]
    dsimp [a, b]
    module
  have : Nontrivial (ComplexClifford H) :=
    (CliffordAlgebra.equivBaseChange ℂ (cliffordForm H)).injective.nontrivial
  have hnonzero (n : ℕ) : orderedProducts p n ≠ 0 :=
    orderedProducts_ne_zero p q (fun n => (hpair n n).trans (if_pos rfl))
      (fun m n h => (hpair m n).trans (if_neg h)) n
  have hgrow (n : ℕ) : α (orderedProducts p n) = (2 : ℂ) ^ n • orderedProducts p n := by
    induction n with
    | zero => simp [orderedProducts]
    | succ n ih =>
      simp only [orderedProducts, map_mul, hp, ih, smul_mul_assoc, mul_smul_comm, smul_smul,
        pow_succ]
  refine ⟨α, fun C => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨orderedProducts p n, ?_⟩
  have hpos : 0 < ‖ρ (orderedProducts p n)‖ := norm_pos_iff.mpr fun h =>
    hnonzero n (hρ (h.trans ρ.map_zero.symm))
  rw [hgrow, map_smul, norm_smul, norm_pow, Complex.norm_two]
  exact mul_lt_mul_of_pos_right hn hpos

end
end OMA.Mo429811

theorem OMA.solution : type_of% @OMA.S_mo_429811.main := by
  intro H _ _ _ _ hH K _ _ _ ρ hρ _
  exact OMA.Mo429811.automorphism_unbounded hH ρ hρ
