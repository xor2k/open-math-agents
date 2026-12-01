import OMAStatements.S_mo_72928

namespace OMA.Mo72928

open OMA.S_mo_72928

variable {G : Type} [Group G]

private abbrev AugQuotient (G : Type) [Group G] := AugIdeal G ⧸ augSquare G

/-- The differences `g - 1` span the augmentation ideal
(adapted from `GroupTheory.Augmentation.deltaCombination_eq_of_mem_ideal` in proofs/mo-208745.lean). -/
private theorem delta_sum (x : AugIdeal G) :
    ∑ g ∈ x.val.coeff.support, x.val.coeff g • delta G g = x := by
  classical
  have hx : augmentation G x.val = 0 := x.property
  have hsum : ∑ g ∈ x.val.coeff.support, x.val.coeff g = 0 := by
    calc
      _ = augmentation G (x.val.coeff.sum MonoidAlgebra.single) := by
        simp [Finsupp.sum, map_sum]
      _ = 0 := by rw [MonoidAlgebra.sum_coeff_single, hx]
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul, delta]
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]
  simpa only [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    Finsupp.sum] using MonoidAlgebra.sum_coeff_single x.val

private theorem span_delta :
    Submodule.span ℤ (Set.range (delta G)) = ⊤ := by
  refine top_unique fun x _ => ?_
  rw [← delta_sum x]
  exact Submodule.sum_mem _ fun g _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self g))

/-- The defect of additivity is the product of the two augmentation differences
(adapted from `GroupTheory.Augmentation.deltaClass_mul` in proofs/mo-208745.lean). -/
private theorem delta_mul_sub (g h : G) :
    ((delta G (g * h) - (delta G g + delta G h) : AugIdeal G) : MonoidAlgebra ℤ G) =
      (delta G g : MonoidAlgebra ℤ G) * (delta G h : MonoidAlgebra ℤ G) := by
  simp only [Submodule.coe_sub, Submodule.coe_add, delta, map_mul]
  noncomm_ring

private theorem delta_class_mul (g h : G) :
    (augSquare G).mkQ (delta G (g * h)) =
      (augSquare G).mkQ (delta G g) + (augSquare G).mkQ (delta G h) := by
  apply sub_eq_zero.mp
  rw [← map_add, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨delta G g, delta G h, delta_mul_sub g h⟩

private noncomputable def fromAbelianization :
    Additive (Abelianization G) →+ AugQuotient G :=
  (Abelianization.lift
    (MonoidHom.mk' (fun g => Multiplicative.ofAdd ((augSquare G).mkQ (delta G g)))
      delta_class_mul)).toAdditiveLeft

private theorem fromAbelianization_of (g : G) :
    fromAbelianization (Additive.ofMul (Abelianization.of g)) =
      (augSquare G).mkQ (delta G g) := rfl

/-- The additive extension of the abelianization map on the group-ring basis. -/
private noncomputable def linearization :
    MonoidAlgebra ℤ G →ₗ[ℤ] Additive (Abelianization G) :=
  (MonoidAlgebra.basis G ℤ).constr ℤ fun g => Additive.ofMul (Abelianization.of g)

private theorem linearization_delta (g : G) :
    linearization (delta G g : MonoidAlgebra ℤ G) =
      Additive.ofMul (Abelianization.of g) := by
  change linearization (MonoidAlgebra.basis G ℤ g - MonoidAlgebra.basis G ℤ 1) = _
  simp only [map_sub, linearization, Module.Basis.constr_basis, map_one,
    ofMul_one, sub_zero]

/-- The additive extension kills products of augmentation-zero elements
(adapted from `GroupTheory.Augmentation.linearization_mul_eq_zero_of_mem_ideal` in proofs/mo-208745.lean). -/
private theorem linearization_mul (a b : AugIdeal G) :
    linearization ((a : MonoidAlgebra ℤ G) * (b : MonoidAlgebra ℤ G)) = 0 := by
  have hmem (x : AugIdeal G) : x ∈ Submodule.span ℤ (Set.range (delta G)) := by
    rw [span_delta]
    exact Submodule.mem_top
  refine Submodule.span_induction₂
    (p := fun (x y : AugIdeal G) _ _ =>
      linearization ((x : MonoidAlgebra ℤ G) * (y : MonoidAlgebra ℤ G)) = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hmem a) (hmem b)
  · rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    rw [← delta_mul_sub]
    simp only [Submodule.coe_sub, Submodule.coe_add, map_sub, map_add, linearization_delta,
      map_mul, ofMul_mul, sub_self]
  · intro y hy
    simp
  · intro x hx
    simp
  · intro x y z hx hy hz h₁ h₂
    simp [add_mul, h₁, h₂]
  · intro x y z hx hy hz h₁ h₂
    simp [mul_add, h₁, h₂]
  · intro r x y hx hy h
    simp only [Submodule.coe_smul, smul_mul_assoc, map_smul, h, smul_zero]
  · intro r x y hx hy h
    simp only [Submodule.coe_smul, mul_smul_comm, map_smul, h, smul_zero]

private noncomputable def toAbelianization :
    AugQuotient G →ₗ[ℤ] Additive (Abelianization G) :=
  (augSquare G).liftQ (linearization.domRestrict _) (by
    apply Submodule.span_le.mpr
    rintro x ⟨a, b, h⟩
    change linearization (x : MonoidAlgebra ℤ G) = 0
    rw [h, linearization_mul a b])

private theorem toAbelianization_delta (g : G) :
    toAbelianization ((augSquare G).mkQ (delta G g)) =
      Additive.ofMul (Abelianization.of g) :=
  linearization_delta g

end OMA.Mo72928

open OMA.S_mo_72928 OMA.Mo72928 in
theorem OMA.solution : type_of% @OMA.S_mo_72928.main := by
  intro G _
  let e : AugQuotient G ≃+ Additive (Abelianization G) :=
    { toFun := toAbelianization
      invFun := fromAbelianization
      left_inv := by
        intro y
        obtain ⟨x, rfl⟩ := (augSquare G).mkQ_surjective y
        have h : fromAbelianization.toIntLinearMap.comp
            (toAbelianization.comp (augSquare G).mkQ) = (augSquare G).mkQ := by
          refine LinearMap.ext_on_range span_delta ?_
          intro g
          change fromAbelianization (toAbelianization ((augSquare G).mkQ (delta G g))) = _
          rw [toAbelianization_delta, fromAbelianization_of]
        exact LinearMap.congr_fun h x
      right_inv := by
        intro a
        obtain ⟨g, rfl⟩ : ∃ g : G, Additive.ofMul (Abelianization.of g) = a :=
          QuotientGroup.mk_surjective a.toMul
        rw [fromAbelianization_of, toAbelianization_delta]
      map_add' := map_add toAbelianization }
  exact ⟨e, toAbelianization_delta⟩
