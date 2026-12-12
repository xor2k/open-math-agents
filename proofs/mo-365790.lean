import OMAStatements.S_mo_365790

namespace OMA.S_mo_365790.ProofHelpers

private lemma elemUpper_mem {R : Type} [Ring R] (r : R) :
    elemUpperUnit r ∈ elementarySubgroup2 R :=
  Subgroup.subset_closure (Or.inl ⟨r, rfl⟩)

private lemma elemLower_mem {R : Type} [Ring R] (r : R) :
    elemLowerUnit r ∈ elementarySubgroup2 R :=
  Subgroup.subset_closure (Or.inr ⟨r, rfl⟩)

private lemma diagUnit2_inv_mem {R : Type} [Ring R] (u : Rˣ) :
    diagUnit2 u u⁻¹ ∈ elementarySubgroup2 R := by
  have h_eq : diagUnit2 u u⁻¹ =
      elemUpperUnit (u : R) * elemLowerUnit (-(u⁻¹ : Rˣ) : R) * elemUpperUnit (u : R) *
      elemUpperUnit (-1 : R) * elemLowerUnit (1 : R) * elemUpperUnit (-1 : R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagUnit2, elemUpperUnit, elemLowerUnit, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h_eq]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (elemUpper_mem _) (elemLower_mem _)) (elemUpper_mem _))
      (elemUpper_mem _)) (elemLower_mem _)) (elemUpper_mem _)

private lemma diagUnit2_comm_mem {R : Type} [Ring R] (a b : Rˣ) :
    diagUnit2 (a * b * a⁻¹ * b⁻¹) 1 ∈ elementarySubgroup2 R := by
  have h_eq : diagUnit2 (a * b * a⁻¹ * b⁻¹) 1 =
      diagUnit2 a a⁻¹ * diagUnit2 b b⁻¹ * diagUnit2 (b * a)⁻¹ ((b * a)⁻¹)⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagUnit2, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  rw [h_eq]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (diagUnit2_inv_mem a) (diagUnit2_inv_mem b))
    (diagUnit2_inv_mem (b * a)⁻¹)

private lemma whitehead_unit_subsingleton : Subsingleton (WhiteheadAb Unit) := by
  refine ⟨fun x y => ?_⟩
  have h1 : ∀ z : WhiteheadAb Unit, z = 1 := by
    intro z
    induction z using QuotientGroup.induction_on with
    | H u =>
      rw [QuotientGroup.eq_one_iff]
      let s : ℤ := (u : MonoidAlgebra ℤ Unit).coeff ()
      let t : ℤ := (u⁻¹ : (MonoidAlgebra ℤ Unit)ˣ).val.coeff ()
      have hu : (u : MonoidAlgebra ℤ Unit) = MonoidAlgebra.single () s := by
        ext
        simp [s]
      have hv : ((u⁻¹ : (MonoidAlgebra ℤ Unit)ˣ) : MonoidAlgebra ℤ Unit) =
          MonoidAlgebra.single () t := by
        ext
        simp [t]
      have hmul : s * t = 1 := by
        have h : ((u : MonoidAlgebra ℤ Unit) * ((u⁻¹ : (MonoidAlgebra ℤ Unit)ˣ) : MonoidAlgebra ℤ Unit)).coeff () =
            (1 : MonoidAlgebra ℤ Unit).coeff () := by rw [Units.mul_inv]
        rw [hu, hv, MonoidAlgebra.single_mul_single] at h
        simpa [MonoidAlgebra.one_def] using h
      have hs : s = 1 ∨ s = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmul
      exact ⟨s, (), hs, hu⟩
  rw [h1 x, h1 y]

private lemma whitehead_functorial (G H : Type) [CommGroup G] [CommGroup H] (φ : G →* H) :
    ∃ Φ : WhiteheadAb G →* WhiteheadAb H,
      ∀ u : (MonoidAlgebra ℤ G)ˣ,
        Φ (QuotientGroup.mk u) =
          QuotientGroup.mk (Units.map (MonoidAlgebra.mapDomainRingHom ℤ φ).toMonoidHom u) := by
  let f : (MonoidAlgebra ℤ G)ˣ →* (MonoidAlgebra ℤ H)ˣ :=
    Units.map (MonoidAlgebra.mapDomainRingHom ℤ φ).toMonoidHom
  refine ⟨QuotientGroup.lift (trivialUnits G) ((QuotientGroup.mk' (trivialUnits H)).comp f) ?_, ?_⟩
  · intro u hu
    rcases hu with ⟨s, g, hs, hgu⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ⟨s, φ g, hs, ?_⟩
    change (MonoidAlgebra.mapDomainRingHom ℤ φ) (u : MonoidAlgebra ℤ G) =
      MonoidAlgebra.single (φ g) s
    rw [hgu]
    simp [MonoidAlgebra.mapDomain_single]
  · intro u
    rfl

private lemma whitehead_zmod5_nontrivial :
    ∃ x : WhiteheadAb (Multiplicative (ZMod 5)), x ≠ 1 := by
  let t : Multiplicative (ZMod 5) := Multiplicative.ofAdd (1 : ZMod 5)
  let uVal : MonoidAlgebra ℤ (Multiplicative (ZMod 5)) :=
    MonoidAlgebra.single 1 (-1) + MonoidAlgebra.single t 1 + MonoidAlgebra.single (t ^ 4) 1
  let vVal : MonoidAlgebra ℤ (Multiplicative (ZMod 5)) :=
    MonoidAlgebra.single 1 (-1) + MonoidAlgebra.single (t ^ 2) 1 + MonoidAlgebra.single (t ^ 3) 1
  have ht1 : (1 : Multiplicative (ZMod 5)) ≠ t := by decide
  have ht4 : (1 : Multiplicative (ZMod 5)) ≠ t ^ 4 := by decide
  have htt4 : t ≠ t ^ 4 := by decide
  have huv : uVal * vVal = 1 := by
    simp only [uVal, vVal, add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    have ht1_1 : t * t ^ 2 = t ^ 3 := by decide
    have ht1_2 : t * t ^ 3 = t ^ 4 := by decide
    have ht4_2 : t ^ 4 * t ^ 2 = t := by decide
    have ht4_3 : t ^ 4 * t ^ 3 = t ^ 2 := by decide
    rw [ht1_1, ht1_2, ht4_2, ht4_3]
    rw [MonoidAlgebra.one_def]
    ext x
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_apply]
    split_ifs <;> norm_num
  have hvu : vVal * uVal = 1 := by rw [mul_comm]; exact huv
  let u : (MonoidAlgebra ℤ (Multiplicative (ZMod 5)))ˣ := ⟨uVal, vVal, huv, hvu⟩
  refine ⟨QuotientGroup.mk u, ?_⟩
  intro h1
  rw [QuotientGroup.eq_one_iff] at h1
  rcases h1 with ⟨s, g, _, hg⟩
  have h_at_1 : uVal.coeff 1 = -1 := by
    simp [uVal, ht1.symm, ht4.symm]
  have h_at_t : uVal.coeff t = 1 := by
    simp [uVal, ht1, htt4.symm]
  have hg' : uVal = MonoidAlgebra.single g s := hg
  by_cases hg1 : g = 1
  · subst hg1
    have := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 5)) => f.coeff t) hg'
    simp [ht1, h_at_t] at this
  · have := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 5)) => f.coeff 1) hg'
    simp [hg1, h_at_1] at this

private lemma cw_independence
    (Obj : Type) (W : Obj → Type) [∀ X, AddCommGroup (W X)]
    (Hom : Obj → Obj → Type)
    (idHom : ∀ X, Hom X X)
    (compHom : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z)
    (isHomeo : ∀ {X Y}, Hom X Y → Prop)
    (push : ∀ {X Y}, Hom X Y → W X →+ W Y)
    (τ : ∀ {X Y}, Hom X Y → W Y)
    (h_id : ∀ X, push (idHom X) = AddMonoidHom.id (W X))
    (h_comp_push : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
      push (compHom g f) = (push g).comp (push f))
    (h_comp_tau : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
      τ (compHom g f) = τ g + push g (τ f))
    (h_chapman : ∀ {X Y} (h : Hom X Y), isHomeo h → τ h = 0)
    (h_homeo_inv : ∀ {X Y} (h : Hom X Y), isHomeo h →
      ∃ hinv : Hom Y X, compHom hinv h = idHom X ∧ compHom h hinv = idHom Y)
    {X' X Y Y' : Obj} (hX : Hom X' X) (f : Hom X Y) (hY : Hom Y Y')
    (hhX : isHomeo hX) (hhY : isHomeo hY) :
    τ (compHom hY (compHom f hX)) = push hY (τ f) ∧
    (τ (compHom hY (compHom f hX)) = 0 ↔ τ f = 0) := by
  have htau : τ (compHom hY (compHom f hX)) = push hY (τ f) := by
    rw [h_comp_tau, h_chapman hY hhY, zero_add, h_comp_tau, h_chapman hX hhX, map_zero, add_zero]
  refine ⟨htau, ?_⟩
  rw [htau]
  constructor
  · intro hp
    rcases h_homeo_inv hY hhY with ⟨hYinv, hinvL, _⟩
    have h1 := congrArg (push hYinv) hp
    rw [map_zero, ← AddMonoidHom.comp_apply, ← h_comp_push, hinvL, h_id Y, AddMonoidHom.id_apply] at h1
    exact h1
  · intro hf
    rw [hf, map_zero]

end OMA.S_mo_365790.ProofHelpers

theorem OMA.solution : type_of% @OMA.S_mo_365790.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro R _ u a b
    exact ⟨OMA.S_mo_365790.ProofHelpers.diagUnit2_inv_mem u,
      OMA.S_mo_365790.ProofHelpers.diagUnit2_comm_mem a b⟩
  · exact OMA.S_mo_365790.ProofHelpers.whitehead_unit_subsingleton
  · exact OMA.S_mo_365790.ProofHelpers.whitehead_functorial
  · exact OMA.S_mo_365790.ProofHelpers.whitehead_zmod5_nontrivial
  · exact OMA.S_mo_365790.ProofHelpers.cw_independence
