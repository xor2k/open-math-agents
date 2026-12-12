import OMAStatements.S_mo_279517

namespace OMA.S_mo_279517.Doubled

open Filter

universe u

variable {p : ℕ} [Fact p.Prime]

private def integralLocus (A : Affinoid.{u} p) (t : A.Ring) : Set A.Point :=
  fun x => ∃ P : Polynomial ℤ_[p], P.Monic ∧
    P.eval₂ ((algebraMap ℚ_[p] A.Ring).comp (algebraMap ℤ_[p] ℚ_[p])) t ∈ x.val

private theorem eval_comp {A B : Type u} [CommRing A] [CommRing B]
    [Algebra ℚ_[p] A] [Algebra ℚ_[p] B] (f : A →ₐ[ℚ_[p]] B)
    (P : Polynomial ℤ_[p]) (t : A) :
    f (P.eval₂ ((algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] ℚ_[p])) t) =
      P.eval₂ ((algebraMap ℚ_[p] B).comp (algebraMap ℤ_[p] ℚ_[p])) (f t) := by
  change f.toRingHom (P.eval₂ _ t) = _
  rw [Polynomial.hom_eval₂ P _ f.toRingHom]
  have h : f.toRingHom.comp (algebraMap ℚ_[p] A) = algebraMap ℚ_[p] B :=
    RingHom.ext fun x => f.commutes x
  rw [← RingHom.comp_assoc, h]
  rfl

private theorem mem_locus_iff {A : Affinoid.{u} p} (t : A.Ring)
    (L : ResidueField.{u} p) (x : A.Ring →ₐ[ℚ_[p]] L.Ring) :
    (⟨RingHom.ker x.toRingHom, ⟨L, x, rfl⟩⟩ : A.Point) ∈ integralLocus A t ↔
      InValuationRing L (x t) := by
  change (∃ P : Polynomial ℤ_[p], P.Monic ∧ x (P.eval₂ _ t) = 0) ↔ _
  unfold InValuationRing IsIntegral RingHom.IsIntegralElem
  simp only [eval_comp]
  rfl

private theorem integral_rational (A : Affinoid.{u} p) (t : A.Ring) :
    A.IsRational (integralLocus A t) := by
  refine ⟨1, fun _ => t, 1, (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (Set.mem_insert _ _)), ?_⟩
  intro L x
  rw [mem_locus_iff]
  simp

private theorem locus_pullback {A T : Affinoid.{u} p} (a : A.Ring →ₐ[ℚ_[p]] T.Ring)
    (t : A.Ring) (x : T.Point) :
    Affinoid.pointMap a x ∈ integralLocus A t ↔ x ∈ integralLocus T (a t) := by
  change (∃ P : Polynomial ℤ_[p], P.Monic ∧ a (P.eval₂ _ t) ∈ x.val) ↔ _
  simp only [eval_comp]
  rfl

private theorem integral_open (A : Affinoid.{u} p) (t : A.Ring) :
    A.IsAdmissibleOpen (integralLocus A t) := by
  classical
  refine ⟨{integralLocus A t}, ?_, Set.sUnion_singleton _, ?_⟩
  · intro V hV
    rw [Set.mem_singleton_iff.mp hV]
    exact integral_rational A t
  · intro T a ha
    refine ⟨{integralLocus T (a t)}, ?_, ?_⟩
    · intro W hW
      rw [Finset.mem_singleton.mp hW]
      exact ⟨integral_rational T (a t), integralLocus A t, rfl,
        fun x hx => (locus_pullback a t x).mpr hx⟩
    · exact fun x => ⟨integralLocus T (a t), Finset.mem_singleton.mpr rfl,
        (locus_pullback a t x).mp (ha x)⟩

private theorem univ_open (A : Affinoid.{u} p) : A.IsAdmissibleOpen Set.univ := by
  have h : integralLocus A 0 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact ⟨Polynomial.X, Polynomial.monic_X, by simp⟩
  rw [← h]
  exact integral_open A 0

private abbrev K (p : ℕ) [Fact p.Prime] := ℚ_[p]

private noncomputable def toSeries :
    TateAlgebra p 1 →ₐ[K p] PowerSeries (K p) :=
  (MvPowerSeries.renameEquiv (K p) (Equiv.ofUnique (Fin 1) Unit)).toAlgHom.comp
    (TateAlgebra p 1).val

private theorem toSeries_coeff (f : TateAlgebra p 1) (n : ℕ) :
    PowerSeries.coeff n (toSeries f) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) n) f.val := by
  let e := Equiv.ofUnique (Fin 1) Unit
  change MvPowerSeries.coeff (Finsupp.single () n) (MvPowerSeries.rename e f.val) = _
  have he : e 0 = () := Subsingleton.elim _ _
  simpa [he] using MvPowerSeries.coeff_embDomain_rename e.toEmbedding f.val
    (Finsupp.single (0 : Fin 1) n)

private theorem norm_summable (f : TateAlgebra p 1) (z : K p) (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖PowerSeries.coeff n (toSeries f) * z ^ n‖ := by
  have hf : Tendsto (fun d => ‖MvPowerSeries.coeff d f.val‖) cofinite (nhds 0) := by
    have h : MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) f.val := f.property
    simpa [MvPowerSeries.IsRestricted, Finsupp.prod] using h
  have hi : Function.Injective (Finsupp.single (0 : Fin 1) : ℕ → (Fin 1 →₀ ℕ)) :=
    fun m n h => by simpa using congrArg (fun d : Fin 1 →₀ ℕ => d 0) h
  have ht := hf.comp hi.tendsto_cofinite
  rw [Metric.tendsto_nhds] at ht
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (norm_nonneg z) hz) ?_
  filter_upwards [ht 1 zero_lt_one] with n hn
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_norm] at hn
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, toSeries_coeff]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hn.le

private noncomputable def evaluate (z : K p) (hz : ‖z‖ < 1) :
    TateAlgebra p 1 →ₐ[K p] K p where
  toFun f := ∑' n : ℕ, PowerSeries.coeff n (toSeries f) * z ^ n
  map_zero' := by simp
  map_one' := by
    simp only [map_one]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [PowerSeries.coeff_one, hn]
  map_add' f g := by
    simp only [map_add, add_mul]
    exact ((norm_summable f z hz).of_norm).tsum_add ((norm_summable g z hz).of_norm)
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (norm_summable f z hz) (norm_summable g z hz)]
    congr 1
    funext n
    rw [map_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    rw [← h, pow_add]
    ring
  commutes' r := by
    simp only [AlgHom.commutes]
    change (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.C r) * z ^ n) = r
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [PowerSeries.coeff_C, hn]

private noncomputable def variableX : TateAlgebra p 1 :=
  ⟨MvPowerSeries.X (0 : Fin 1), MvPowerSeries.isRestricted_monomial _ _ _⟩

private theorem evaluate_X (z : K p) (hz : ‖z‖ < 1) :
    evaluate z hz variableX = z := by
  have h : toSeries (variableX : TateAlgebra p 1) = PowerSeries.X := by
    change MvPowerSeries.rename (Equiv.ofUnique (Fin 1) Unit)
      (MvPowerSeries.X (0 : Fin 1)) = _
    rw [MvPowerSeries.rename_X]
    rfl
  change (∑' n : ℕ, PowerSeries.coeff n (toSeries (variableX : TateAlgebra p 1)) * z ^ n) = z
  rw [h, tsum_eq_single 1]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_X, hn]

private noncomputable abbrev tateLift : TateAlgebra p 1 ≃ₐ[K p] ULift.{u} (TateAlgebra p 1) :=
  ULift.algEquiv.symm

private noncomputable abbrev disc (p : ℕ) [Fact p.Prime] : Affinoid.{u} p where
  Ring := ULift.{u} (TateAlgebra p 1)
  commRing := inferInstance
  algebra := inferInstance
  quotient := ⟨1, tateLift.toAlgHom, tateLift.surjective⟩

private noncomputable abbrev kLift : K p ≃ₐ[K p] ULift.{u} (K p) :=
  ULift.algEquiv.symm

private noncomputable abbrev residue (p : ℕ) [Fact p.Prime] : ResidueField.{u} p where
  Ring := ULift.{u} (K p)
  field := inferInstance
  algebra := inferInstance
  finite := Module.Finite.of_surjective kLift.toLinearMap kLift.surjective

private noncomputable def testMap (z : K p) (hz : ‖z‖ < 1) :
    (disc.{u} p).Ring →ₐ[K p] (residue.{u} p).Ring :=
  kLift.toAlgHom.comp ((evaluate z hz).comp tateLift.symm.toAlgHom)

private noncomputable def testPoint (z : K p) (hz : ‖z‖ < 1) : (disc.{u} p).Point :=
  ⟨RingHom.ker (testMap z hz).toRingHom, ⟨residue p, testMap z hz, rfl⟩⟩

private noncomputable def parameter (p : ℕ) [Fact p.Prime] : (disc.{u} p).Ring :=
  algebraMap (K p) (disc p).Ring ((p : K p) ^ 2)⁻¹ * tateLift variableX

private theorem eval_parameter (z : K p) (hz : ‖z‖ < 1) :
    testMap.{u} z hz (parameter p) = kLift.{u} (((p : K p) ^ 2)⁻¹ * z) := by
  change kLift.{u} (evaluate z hz (tateLift.{u}.symm (parameter p))) = _
  congr 1
  simp [parameter, evaluate_X]

private noncomputable abbrev small (p : ℕ) [Fact p.Prime] : Set (disc.{u} p).Point :=
  integralLocus (disc p) (parameter p)

private theorem testPoint_zero_mem :
    testPoint (0 : K p) (by simp) ∈ small.{u} p := by
  exact (mem_locus_iff (parameter p) (residue p) (testMap 0 (by simp))).mpr (by
    rw [eval_parameter, mul_zero, map_zero]
    unfold InValuationRing
    exact isIntegral_zero)

private theorem not_integral_inv : ¬ IsIntegral ℤ_[p] ((p : K p)⁻¹) := by
  intro hi
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [PadicInt.algebraMap_apply] at ha
  have hb : ‖(p : K p)⁻¹‖ ≤ 1 := by
    rw [← ha]
    exact PadicInt.norm_le_one a
  rw [norm_inv, Padic.norm_p, inv_inv] at hb
  exact (not_le_of_gt (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)) hb

private theorem testPoint_p_not_mem :
    testPoint (p : K p) Padic.norm_p_lt_one ∉ small.{u} p := by
  intro h
  have hi := (mem_locus_iff (parameter p) (residue p)
    (testMap (p : K p) Padic.norm_p_lt_one)).mp h
  have hp : (p : K p) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hv : ((p : K p) ^ 2)⁻¹ * (p : K p) = (p : K p)⁻¹ := by
    field_simp
  rw [eval_parameter, hv] at hi
  change (((algebraMap (K p) (residue p).Ring).comp (algebraMap ℤ_[p] (K p)))).IsIntegralElem
    (kLift ((p : K p)⁻¹)) at hi
  have hd := hi.map (kLift.symm.toRingEquiv.toRingHom)
  have he : kLift.symm.toRingEquiv.toRingHom.comp
      ((algebraMap (K p) (residue p).Ring).comp (algebraMap ℤ_[p] (K p))) =
        algebraMap ℤ_[p] (K p) := RingHom.ext fun _ => rfl
  rw [he] at hd
  exact not_integral_inv hd

private abbrev Copies (A : Affinoid.{u} p) (U : Set A.Point) :=
  {q : A.Point × Bool // q.1 ∈ U → q.2 = false}

private noncomputable def inclusion (A : Affinoid.{u} p) (U : Set A.Point)
    (i : ULift.{u} Bool) : A.Point ↪ Copies A U := by
  classical
  exact
    { toFun := fun x => ⟨(x, if x ∈ U then false else i.down), fun hx => if_pos hx⟩
      inj' := fun _ _ h => congrArg (fun q : Copies A U => q.val.1) h }

private theorem inclusion_eq (A : Affinoid.{u} p) (U : Set A.Point)
    (i j : ULift.{u} Bool) (x y : A.Point) :
    inclusion A U i x = inclusion A U j y ↔ x = y ∧ (i = j ∨ x ∈ U) := by
  classical
  constructor
  · intro h
    have e : x = y := congrArg (fun q : Copies A U => q.val.1) h
    subst y
    refine ⟨rfl, ?_⟩
    by_cases hx : x ∈ U
    · exact Or.inr hx
    · left
      apply ULift.ext
      have hh := congrArg (fun q : Copies A U => q.val.2) h
      simpa [inclusion, hx] using hh
  · rintro ⟨rfl, rfl | hx⟩
    · rfl
    · apply Subtype.ext
      simp [inclusion, hx]

private theorem inclusion_mem (A : Affinoid.{u} p) (U : Set A.Point)
    (i j : ULift.{u} Bool) (x : A.Point) :
    inclusion A U i x ∈ Set.range (inclusion A U j) ↔ i = j ∨ x ∈ U := by
  constructor
  · rintro ⟨y, hy⟩
    exact ((inclusion_eq A U i j x y).mp hy.symm).2
  · intro h
    exact ⟨x, ((inclusion_eq A U i j x x).mpr ⟨rfl, h⟩).symm⟩

private theorem point_comp {A T S : Affinoid.{u} p}
    (a : A.Ring →ₐ[K p] T.Ring) (c : T.Ring →ₐ[K p] S.Ring) (x : S.Point) :
    Affinoid.pointMap (c.comp a) x = Affinoid.pointMap a (Affinoid.pointMap c x) :=
  Subtype.ext rfl

private noncomputable def doubled (A : Affinoid.{u} p) (U : Set A.Point)
    (hU : A.IsAdmissibleOpen U) : RigidSpace.{u} p where
  Point := Copies A U
  Index := ULift.{u} Bool
  chart := fun _ => A
  incl := inclusion A U
  covers := by
    classical
    rintro ⟨⟨x, b⟩, hb⟩
    refine ⟨⟨b⟩, x, Subtype.ext ?_⟩
    change (x, if x ∈ U then false else b) = (x, b)
    by_cases hx : x ∈ U
    · rw [if_pos hx]
      exact congrArg (Prod.mk x) (hb hx).symm
    · simp [hx]
  overlapOpen i j := by
    classical
    by_cases hij : i = j
    · have h : (inclusion A U i) ⁻¹' Set.range (inclusion A U j) = Set.univ := by
        ext x
        exact (inclusion_mem A U i j x).trans (iff_of_true (Or.inl hij) trivial)
      rw [h]
      exact univ_open A
    · have h : (inclusion A U i) ⁻¹' Set.range (inclusion A U j) = U := by
        ext x
        exact (inclusion_mem A U i j x).trans (by simp [hij])
      rwa [h]
  agrees := fun {T i j} a b =>
    a = b ∧ (i = j ∨ ∀ x : T.Point, Affinoid.pointMap a x ∈ U)
  agreesOnPoints := by
    rintro T i j a b ⟨rfl, h⟩ x
    exact (inclusion_eq A U i j _ _).mpr ⟨rfl, h.imp id (fun hx => hx x)⟩
  transition := by
    classical
    intro T i j a h
    refine ⟨a, ⟨rfl, ?_⟩, fun b hb => hb.1.symm⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr fun x => ((inclusion_mem A U i j _).mp (h x)).resolve_left hij
  agreesRefl := fun a => ⟨rfl, Or.inl rfl⟩
  agreesSymm := by
    rintro T i j a b ⟨rfl, h⟩
    exact ⟨rfl, h.imp Eq.symm id⟩
  agreesTrans := by
    rintro T i j k a b c ⟨rfl, h₁⟩ ⟨rfl, h₂⟩
    exact ⟨rfl, h₁.elim (fun hij => h₂.imp (hij.trans) id) Or.inr⟩
  agreesComp := by
    rintro T S i j a b ⟨rfl, h⟩ c
    exact ⟨rfl, h.imp id (fun hu x => by rw [point_comp]; exact hu _)⟩

private noncomputable def projection (A : Affinoid.{u} p) (U : Set A.Point)
    (hU : A.IsAdmissibleOpen U) : (doubled A U hU).MapToAffinoid A where
  pullback := fun _ => AlgHom.id _ _
  compatible := fun h => congrArg (fun a => a.comp (AlgHom.id _ _)) h.1

private theorem projection_point (A : Affinoid.{u} p) (U : Set A.Point)
    (hU : A.IsAdmissibleOpen U) (i : ULift.{u} Bool) (x : A.Point) :
    Affinoid.pointMap ((projection A U hU).pullback i) x = x :=
  Subtype.ext (Ideal.comap_id _)

private noncomputable abbrev glued (p : ℕ) [Fact p.Prime] : RigidSpace.{u} p :=
  doubled (disc p) (small p) (integral_open _ _)

private noncomputable abbrev gluedMap (p : ℕ) [Fact p.Prime] :
    (glued.{u} p).MapToAffinoid (disc.{u} p) :=
  projection (disc p) (small p) (integral_open _ _)

private theorem no_separator (p : ℕ) [Fact p.Prime] :
    ¬ ∃ e : (glued.{u} p).GlobalSection,
        (∀ i, e.onChart i ^ 2 = e.onChart i) ∧
        ∀ (i : (glued.{u} p).Index) (x : ((glued.{u} p).chart i).Point),
          (glued.{u} p).incl i x ∈ Set.range ((glued.{u} p).incl ⟨false⟩) ↔
            e.onChart i - 1 ∈ x.val := by
  rintro ⟨e, he, hl⟩
  let j : (glued.{u} p).Index := ⟨true⟩
  let s : (disc.{u} p).Ring := e.onChart j
  have hsq : s ^ 2 = s := he j
  have hd : (tateLift.{u}.symm s) ^ 2 = tateLift.{u}.symm s := by
    rw [← map_pow, hsq]
  have hcases : s = 0 ∨ s = 1 := by
    rcases eq_zero_or_one_of_sq_eq_self hd with h | h
    · exact Or.inl (tateLift.symm.injective (h.trans (map_zero _).symm))
    · exact Or.inr (tateLift.symm.injective (h.trans (map_one _).symm))
  rcases hcases with hs | hs
  · have hx := (inclusion_mem (disc.{u} p) (small p) j ⟨false⟩
      (testPoint 0 (by simp))).mpr (Or.inr testPoint_zero_mem)
    have h := (hl j (testPoint 0 (by simp))).mp hx
    change testMap (0 : K p) (by simp) (s - 1) = 0 at h
    simp [hs] at h
  · have hv : s - 1 ∈ (testPoint.{u} (p : K p) Padic.norm_p_lt_one).val := by
      rw [hs, sub_self]
      exact Ideal.zero_mem _
    have h := (hl j (testPoint (p : K p) Padic.norm_p_lt_one)).mpr hv
    rcases (inclusion_mem (disc.{u} p) (small p) j ⟨false⟩ _).mp h with hij | hm
    · exact Bool.noConfusion (congrArg ULift.down hij)
    · exact testPoint_p_not_mem hm

end OMA.S_mo_279517.Doubled

open OMA.S_mo_279517 OMA.S_mo_279517.Doubled in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279517.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine no_separator 2 (h (p := 2) (disc 2) (glued 2) (gluedMap 2) ⟨false⟩ ?_ ?_ ?_ ?_)
  · intro i
    exact RingHom.Flat.id _
  · intro b
    exact ⟨⟨false⟩, b, projection_point _ _ _ _ _⟩
  · exact AlgHom.Finite.id _ _
  · intro b
    exact ⟨b, projection_point _ _ _ _ _⟩
