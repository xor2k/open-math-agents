import OMAStatements.S_mo_370593

/-!
The unit quaternions act transitively on the complex projective line.
Every global regular coordinate on the line is constant by Liouville's theorem.
-/

namespace Mo370593

open MvPolynomial OMA.S_mo_370593
open scoped Quaternion LinearAlgebra.Projectivization

noncomputable section

private abbrev G := Metric.sphere (0 : ℍ[ℝ]) 1
private abbrev V := Fin 2 → ℂ
private abbrev P := ℙ ℂ V

private instance : CompactSpace G :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

private instance : ConnectedSpace G := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere _ _ zero_le_one
  let e : ℍ[ℝ] ≃ₗ[ℝ] (Fin 4 → ℝ) := QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)
  rw [e.rank_eq, rank_eq_card_basis (Pi.basisFun ℝ (Fin 4))]
  simp

private lemma zeroLocus_singleton {ι : Type} {k : Type} [Field k]
    (f : MvPolynomial ι k) (v : ι → k) :
    v ∈ zeroLocus k (Ideal.span {f}) ↔ eval v f = 0 := by
  change (∀ g ∈ Ideal.span {f}, eval v g = 0) ↔ _
  constructor
  · intro h
    exact h f (Ideal.subset_span (Set.mem_singleton f))
  · intro h g hg
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hg
    simp [h]

private def sphereEquation : MvPolynomial (Fin 4) ℝ :=
  (∑ j, X j ^ 2) - 1

private lemma sphereEquation_eval (z : Fin 4 → ℝ) :
    eval z sphereEquation = (∑ j, z j ^ 2) - 1 := by
  simp [sphereEquation]

private def sphereTuple : ℍ[ℝ] ≃ₜ (Fin 4 → ℝ) :=
  Quaternion.linearIsometryEquivTuple.toHomeomorph.trans (PiLp.homeomorph 2 _)

private lemma sphereTuple_apply (a : ℍ[ℝ]) :
    sphereTuple a = Quaternion.equivTuple ℝ a := rfl

private lemma sphereTuple_mem (a : ℍ[ℝ]) :
    sphereTuple a ∈ zeroLocus ℝ (Ideal.span {sphereEquation}) ↔
      a ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
  rw [zeroLocus_singleton, sphereEquation_eval, sub_eq_zero, sphereTuple_apply,
    Metric.mem_sphere, dist_zero_right, Fin.sum_univ_four]
  change a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1 ↔ ‖a‖ = 1
  rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self]
  constructor
  · intro h
    nlinarith [norm_nonneg a]
  · intro h
    simp [h]

private def sphereChartEquiv :
    (zeroLocus ℝ (Ideal.span {sphereEquation})) ≃ₜ G where
  toEquiv := {
    toFun := fun z => ⟨sphereTuple.symm z.val, (sphereTuple_mem _).mp
      (by simpa only [Homeomorph.apply_symm_apply] using z.property)⟩
    invFun := fun a => ⟨sphereTuple a.val, (sphereTuple_mem _).mpr a.property⟩
    left_inv := fun z => Subtype.ext (sphereTuple.apply_symm_apply z.val)
    right_inv := fun a => Subtype.ext (sphereTuple.symm_apply_apply a.val) }
  continuous_toFun := (sphereTuple.symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (sphereTuple.continuous.comp continuous_subtype_val).subtype_mk _

private abbrev groupChart : AffineChart ℝ G where
  dim := 4
  ideal := Ideal.span {sphereEquation}
  place := sphereChartEquiv.toEquiv.toEmbedding

private def groupPoint (g : G) : groupChart.param.Points := sphereChartEquiv.symm g

@[simp] private lemma groupPoint_place (g : G) :
    groupChart.param.place (groupPoint g) = g := sphereChartEquiv.apply_symm_apply g

@[simp] private lemma groupPoint_coords (g : G) :
    groupChart.param.coords (groupPoint g) = Quaternion.equivTuple ℝ g.val := rfl

private lemma groupChart_coords (p : groupChart.param.Points) :
    groupChart.param.coords p = Quaternion.equivTuple ℝ (groupChart.param.place p).val :=
  (sphereTuple.apply_symm_apply p.val).symm

private abbrev groupAtlas : Atlas ℝ G where
  size := 1
  chart := fun _ => groupChart
  cover g := ⟨0, groupPoint g, groupPoint_place g⟩
  transition _ _ p _ := by
    refine ⟨1, X, by simp, fun t _ => ⟨t, rfl, ?_⟩⟩
    intro j
    simp

private lemma group_separated : groupAtlas.IsSeparated := by
  intro i j
  change ∃ s : Set (MvPolynomial (Fin 4 ⊕ Fin 4) ℝ),
    ∀ p q : groupChart.param.Points, groupChart.param.place p = groupChart.param.place q ↔
      ∀ f ∈ s, eval (Sum.elim (groupChart.param.coords p) (groupChart.param.coords q)) f = 0
  refine ⟨Set.range (fun j : Fin 4 => X (Sum.inl j) - X (Sum.inr j)), ?_⟩
  intro p q
  simp only [Set.forall_mem_range, map_sub, eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  constructor
  · rintro h
    exact fun j => congrFun (congrArg Subtype.val (groupChart.place.injective h)) j
  · intro h
    exact congrArg groupChart.place (Subtype.ext (funext h))

private lemma group_nonsingular : groupChart.IsNonsingular := by
  intro p
  refine ⟨1, 1, fun _ => sphereEquation, by simp, ?_, ?_⟩
  · intro z _
    rw [zeroLocus_singleton]
    exact ⟨fun h _ => h, fun h => h 0⟩
  · rw [linearIndependent_unique_iff]
    intro h
    have hzero (j : Fin 4) : p.val j = 0 := by
      have hj := congrFun h j
      change eval p.val (pderiv j sphereEquation) = 0 at hj
      have hpderiv : pderiv j sphereEquation = 2 * X j := by
        classical
        simp [sphereEquation, pderiv_X, Finset.sum_ite_eq, Pi.single_apply,
          eq_comm, mul_comm]
      rw [hpderiv, map_mul, map_ofNat, eval_X] at hj
      exact (mul_eq_zero.mp hj).resolve_left two_ne_zero
    have hp := (zeroLocus_singleton sphereEquation p.val).mp p.property
    simp [sphereEquation_eval, hzero] at hp

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private lemma other_ne (i : Fin 2) : other i ≠ i := by
  fin_cases i <;> decide

private lemma eq_other_of_ne {i j : Fin 2} (h : j ≠ i) : j = other i := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private def vec {R : Type} [One R] (i : Fin 2) (z : R) (j : Fin 2) : R :=
  if j = i then 1 else z

@[simp] private lemma vec_self {R : Type} [One R] (i : Fin 2) (z : R) :
    vec i z i = 1 := if_pos rfl

@[simp] private lemma vec_other {R : Type} [One R] (i : Fin 2) (z : R) :
    vec i z (other i) = z := if_neg (other_ne i)

private lemma vec_ne_zero (i : Fin 2) (z : ℂ) : vec i z ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

private def linePoint (i : Fin 2) (z : ℂ) : P :=
  Projectivization.mk ℂ (vec i z) (vec_ne_zero i z)

private lemma linePoint_injective (i : Fin 2) : Function.Injective (linePoint i) := by
  intro z w h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have ha1 : a = 1 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun ha i
  simpa [ha1, Pi.smul_apply] using (congrFun ha (other i)).symm

private lemma linePoint_normalize {v : V} (hv : v ≠ 0) (i : Fin 2) (hi : v i ≠ 0) :
    linePoint i (v (other i) / v i) = Projectivization.mk ℂ v hv := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  use (v i)⁻¹
  ext j
  by_cases hj : j = i
  · subst j
    simp [Pi.smul_apply, smul_eq_mul, hi]
  · have := eq_other_of_ne hj
    subst j
    simp [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma exists_nonzero_coord {v : V} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  contrapose! hv
  exact funext hv

private abbrev lineChart (i : Fin 2) : AffineChart ℂ P where
  dim := 1
  ideal := ⊥
  place := ⟨fun p => linePoint i (p.val 0), by
    intro p q h
    apply Subtype.ext
    ext j
    fin_cases j
    exact linePoint_injective i h⟩

private def lineParam (i : Fin 2) (z : ℂ) : (lineChart i).param.Points :=
  ⟨fun _ => z, by simp [lineChart]⟩

@[simp] private lemma lineParam_place (i : Fin 2) (z : ℂ) :
    (lineChart i).param.place (lineParam i z) = linePoint i z := rfl

@[simp] private lemma lineParam_coords (i : Fin 2) (z : ℂ) (j : Fin 1) :
    (lineChart i).param.coords (lineParam i z) j = z := rfl

private lemma lineChart_range {v : V} (hv : v ≠ 0) (i : Fin 2) :
    Projectivization.mk ℂ v hv ∈ Set.range (lineChart i).place ↔ v i ≠ 0 := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hp
    intro hz
    have := congrFun ha i
    simp [Pi.smul_apply, smul_eq_mul, hz] at this
  · intro hi
    exact ⟨lineParam i _, linePoint_normalize hv i hi⟩

@[simp] private lemma eval_vec {R : Type} [CommSemiring R] {ι : Type} (x : ι → R)
    (i j : Fin 2) (p : MvPolynomial ι R) :
    eval x (vec i p j) = vec i (eval x p) j := by
  by_cases h : j = i <;> simp [vec, h]

private lemma hasComplexFormula {Y : Type} (A : Param ℂ Y) (f : Y → P)
    (v : A.Points → V) (hv : ∀ t, v t ≠ 0)
    (hf : ∀ t, f (A.place t) = Projectivization.mk ℂ (v t) (hv t))
    (p : A.Points) (j : Fin 2) (hj : v p j ≠ 0)
    (F : Fin 2 → MvPolynomial A.Index ℂ)
    (hF : ∀ t i, eval (A.coords t) (F i) = v t i) :
    A.HasFormula (lineChart j).param f p := by
  refine ⟨F j, fun _ => F (other j), by rwa [hF], ?_⟩
  intro q hq
  rw [hF] at hq
  refine ⟨lineParam j (v q (other j) / v q j), ?_, fun _ => ?_⟩
  · rw [hf]
    exact linePoint_normalize (hv q) j hq
  · change v q (other j) / v q j = _
    simp [hF]

private abbrev lineAtlas : Atlas ℂ P where
  size := 2
  chart := lineChart
  cover x := by
    induction x using Projectivization.ind with
    | h v hv =>
      obtain ⟨i, hi⟩ := exists_nonzero_coord hv
      exact ⟨i, (lineChart_range hv i).mpr hi⟩
  transition i j p hp := by
    have hj : vec i (p.val 0) j ≠ 0 := (lineChart_range (vec_ne_zero i _) j).mp hp
    apply hasComplexFormula (lineChart i).param id (fun t => vec i (t.val 0))
      (fun t => vec_ne_zero i _) (fun _ => rfl) p j hj (vec i (X 0))
    intro t l
    simp [AffineChart.param]

private lemma projective_det {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw ↔
      v 0 * w 1 - v 1 * w 0 = 0 := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := by
        intro h1
        apply hw
        ext i
        fin_cases i
        · exact hw0
        · exact h1
      have hv0 : v 0 = 0 := by
        have hprod : v 0 * w 1 = 0 := by simpa [hw0] using h
        exact (mul_eq_zero.mp hprod).resolve_right hw1
      refine ⟨v 1 / w 1, ?_⟩
      ext i
      fin_cases i
      · simp [Pi.smul_apply, smul_eq_mul, hw0, hv0]
      · simp [Pi.smul_apply, smul_eq_mul, hw1]
    · refine ⟨v 0 / w 0, ?_⟩
      ext i
      fin_cases i
      · simp [Pi.smul_apply, smul_eq_mul, hw0]
      · change (v 0 / w 0) * w 1 = v 1
        rw [div_mul_eq_mul_div, div_eq_iff hw0]
        exact sub_eq_zero.mp h

private lemma line_separated : lineAtlas.IsSeparated := by
  intro i j
  let L : Fin 2 → MvPolynomial (Fin 1 ⊕ Fin 1) ℂ := vec i (X (Sum.inl 0))
  let R : Fin 2 → MvPolynomial (Fin 1 ⊕ Fin 1) ℂ := vec j (X (Sum.inr 0))
  refine ⟨{L 0 * R 1 - L 1 * R 0}, ?_⟩
  intro p q
  simp only [Set.mem_singleton_iff, forall_eq, map_sub, map_mul, L, R, eval_vec, eval_X,
    Sum.elim_inl, Sum.elim_inr]
  exact projective_det (vec_ne_zero i _) (vec_ne_zero j _)

private lemma line_nonsingular : lineAtlas.IsNonsingular := by
  intro i p
  refine ⟨1, 0, Fin.elim0, by simp, ?_, ?_⟩
  · intro z _
    simp [lineAtlas, lineChart]
  · exact linearIndependent_empty_type

private def evalQuaternion {ι : Type} (x : ι → ℝ)
    (Q : ℍ[MvPolynomial ι ℝ]) : ℍ[ℝ] :=
  ⟨eval x Q.re, eval x Q.imI, eval x Q.imJ, eval x Q.imK⟩

@[simp] private lemma evalQuaternion_re {ι : Type} (x : ι → ℝ)
    (Q : ℍ[MvPolynomial ι ℝ]) : (evalQuaternion x Q).re = eval x Q.re := rfl

@[simp] private lemma evalQuaternion_imI {ι : Type} (x : ι → ℝ)
    (Q : ℍ[MvPolynomial ι ℝ]) : (evalQuaternion x Q).imI = eval x Q.imI := rfl

@[simp] private lemma evalQuaternion_imJ {ι : Type} (x : ι → ℝ)
    (Q : ℍ[MvPolynomial ι ℝ]) : (evalQuaternion x Q).imJ = eval x Q.imJ := rfl

@[simp] private lemma evalQuaternion_imK {ι : Type} (x : ι → ℝ)
    (Q : ℍ[MvPolynomial ι ℝ]) : (evalQuaternion x Q).imK = eval x Q.imK := rfl

private lemma evalQuaternion_mul {ι : Type} (x : ι → ℝ)
    (Q R : ℍ[MvPolynomial ι ℝ]) :
    evalQuaternion x (Q * R) = evalQuaternion x Q * evalQuaternion x R := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]

private lemma evalQuaternion_star {ι : Type} (x : ι → ℝ)
    (Q : ℍ[MvPolynomial ι ℝ]) : evalQuaternion x (star Q) = star (evalQuaternion x Q) := by
  ext <;> simp

private lemma evalQuaternion_tuple {ι : Type} (x : ι → ℝ)
    (Q : ℍ[MvPolynomial ι ℝ]) (j : Fin 4) :
    eval x (Quaternion.equivTuple _ Q j) = Quaternion.equivTuple _ (evalQuaternion x Q) j := by
  fin_cases j <;> rfl

private def quaternionVars {ι : Type} (e : Fin 4 → ι) : ℍ[MvPolynomial ι ℝ] :=
  ⟨X (e 0), X (e 1), X (e 2), X (e 3)⟩

private lemma evalQuaternion_vars {ι : Type} (x : ι → ℝ) (e : Fin 4 → ι) (q : ℍ[ℝ])
    (h : ∀ j, x (e j) = Quaternion.equivTuple ℝ q j) :
    evalQuaternion x (quaternionVars e) = q := by
  ext
  · simpa [evalQuaternion, quaternionVars] using h 0
  · simpa [evalQuaternion, quaternionVars] using h 1
  · simpa [evalQuaternion, quaternionVars] using h 2
  · simpa [evalQuaternion, quaternionVars] using h 3

private lemma group_inv_val (g : G) : (g⁻¹ : G).val = star g.val := by
  have hg : ‖g.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using g.property
  have hnorm : Quaternion.normSq g.val = 1 := by
    simp [Quaternion.normSq_eq_norm_mul_self, hg]
  rw [Metric.unitSphere.coe_inv, Quaternion.inv_def, hnorm, inv_one, one_smul]

private lemma group_algebraic : groupAtlas.IsRealAlgebraicGroup := by
  refine ⟨group_separated, fun _ => group_nonsingular, fun _ => sphereChartEquiv.isOpenEmbedding,
    ?_, ?_⟩
  · intro i p
    let Q := star (quaternionVars (id : Fin 4 → Fin 4))
    refine ⟨0, 1, Quaternion.equivTuple _ Q, by simp, fun t _ => ?_⟩
    let g := groupChart.param.place t
    refine ⟨groupPoint g⁻¹, groupPoint_place _, fun j => ?_⟩
    change groupChart.param.coords (groupPoint g⁻¹) j =
      eval (groupChart.param.coords t) (Quaternion.equivTuple _ Q j) / eval t.val 1
    rw [groupPoint_coords, evalQuaternion_tuple, map_one, div_one, group_inv_val]
    dsimp only [Q]
    rw [evalQuaternion_star,
      evalQuaternion_vars _ id g.val (congrFun (groupChart_coords t))]
  · intro i j p
    let Q := quaternionVars (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 4)
      * quaternionVars (Sum.inr : Fin 4 → Fin 4 ⊕ Fin 4)
    refine ⟨0, 1, Quaternion.equivTuple _ Q, by simp, fun t _ => ?_⟩
    let g := groupChart.param.place t.1
    let h := groupChart.param.place t.2
    let x := Sum.elim (groupChart.param.coords t.1) (groupChart.param.coords t.2)
    refine ⟨groupPoint (g * h), groupPoint_place _, fun j => ?_⟩
    change groupChart.param.coords (groupPoint (g * h)) j =
      eval x (Quaternion.equivTuple _ Q j) / eval x 1
    rw [groupPoint_coords, evalQuaternion_tuple, map_one, div_one, Metric.unitSphere.coe_mul]
    dsimp only [Q]
    rw [evalQuaternion_mul,
      evalQuaternion_vars x Sum.inl g.val (congrFun (groupChart_coords t.1)),
      evalQuaternion_vars x Sum.inr h.val (congrFun (groupChart_coords t.2))]

/-- The two complex coordinates of a quaternion written as `a + j b`. -/
private def quatA (q : ℍ[ℝ]) : ℂ := ⟨q.re, q.imI⟩
private def quatB (q : ℍ[ℝ]) : ℂ := ⟨q.imJ, -q.imK⟩

private def quaternionVector : ℍ[ℝ] ≃ V where
  toFun q := ![quatA q, quatB q]
  invFun v := ⟨(v 0).re, (v 0).im, (v 1).re, -(v 1).im⟩
  left_inv q := by ext <;> simp [quatA, quatB]
  right_inv v := by
    funext j
    fin_cases j <;> apply Complex.ext <;> simp [quatA, quatB]

@[simp] private lemma quaternionVector_zero_coord (q : ℍ[ℝ]) :
    quaternionVector q 0 = quatA q := rfl

@[simp] private lemma quaternionVector_one_coord (q : ℍ[ℝ]) :
    quaternionVector q 1 = quatB q := rfl

private lemma quaternionVector_symm (v : V) :
    quaternionVector.symm v = ⟨(v 0).re, (v 0).im, (v 1).re, -(v 1).im⟩ := rfl

@[simp] private lemma quaternionVector_symm_re (v : V) :
    (quaternionVector.symm v).re = (v 0).re := rfl

@[simp] private lemma quaternionVector_symm_imI (v : V) :
    (quaternionVector.symm v).imI = (v 0).im := rfl

@[simp] private lemma quaternionVector_symm_imJ (v : V) :
    (quaternionVector.symm v).imJ = (v 1).re := rfl

@[simp] private lemma quaternionVector_symm_imK (v : V) :
    (quaternionVector.symm v).imK = -(v 1).im := rfl

private lemma quaternionVector_zero : quaternionVector 0 = 0 := by
  funext j
  fin_cases j <;> apply Complex.ext <;> simp [quatA, quatB]

private def leftMul (q : ℍ[ℝ]) : V →ₗ[ℂ] V where
  toFun v := ![quatA q * v 0 - (star (quatB q)) * v 1,
    quatB q * v 0 + (star (quatA q)) * v 1]
  map_add' u v := by
    funext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' c v := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

private lemma leftMul_eq (q : ℍ[ℝ]) (v : V) :
    leftMul q v = quaternionVector (q * quaternionVector.symm v) := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [leftMul, quatA, quatB, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

private lemma leftMul_injective (g : G) : Function.Injective (leftMul g.val) := by
  intro u v h
  simp only [leftMul_eq, EmbeddingLike.apply_eq_iff_eq] at h
  have hg := ne_zero_of_mem_unit_sphere g
  exact quaternionVector.symm.injective (mul_left_cancel₀ hg h)

private lemma leftMul_ne_zero (g : G) {v : V} (hv : v ≠ 0) : leftMul g.val v ≠ 0 := by
  rw [← map_zero (leftMul g.val)]
  exact (leftMul_injective g).ne hv

private abbrev action : MulAction G P where
  smul g := Projectivization.map (leftMul g.val) (leftMul_injective g)
  one_smul x := by
    induction x using Projectivization.ind with
    | h v hv =>
      change Projectivization.map _ _ _ = _
      rw [Projectivization.map_mk]
      simp only [Metric.unitSphere.coe_one, leftMul_eq, one_mul, Equiv.apply_symm_apply]
  mul_smul g h x := by
    induction x using Projectivization.ind with
    | h v hv =>
      change Projectivization.map (leftMul (g * h).val) _ _ =
        Projectivization.map (leftMul g.val) _ (Projectivization.map (leftMul h.val) _ _)
      simp only [Projectivization.map_mk, Metric.unitSphere.coe_mul, leftMul_eq,
        Equiv.symm_apply_apply, mul_assoc]

private lemma action_mk (g : G) {v : V} (hv : v ≠ 0) :
    action.smul g (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (leftMul g.val v) (leftMul_ne_zero g hv) := rfl

private lemma leftMul_base (g : G) : leftMul g.val (vec 0 (0 : ℂ)) = quaternionVector g.val := by
  have hb : quaternionVector.symm (vec 0 0) = 1 := by
    rw [quaternionVector_symm]
    ext <;> simp [vec]
  rw [leftMul_eq, hb, mul_one]

private lemma orbit_base (x : P) : ∃ g : G, action.smul g (linePoint 0 0) = x := by
  induction x using Projectivization.ind with
  | h v hv =>
    let q := quaternionVector.symm v
    have hq : q ≠ 0 := by
      intro h
      apply hv
      have h' := congrArg quaternionVector h
      simpa only [q, Equiv.apply_symm_apply, quaternionVector_zero] using h'
    have hnorm : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    let g : G := ⟨‖q‖⁻¹ • q, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg q)), inv_mul_cancel₀ hnorm]⟩
    refine ⟨g, ?_⟩
    simp only [linePoint, action_mk]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨(‖q‖⁻¹ : ℝ), ?_⟩
    rw [leftMul_base]
    change _ = quaternionVector (‖q‖⁻¹ • q)
    rw [show v = quaternionVector q from (quaternionVector.apply_symm_apply v).symm]
    funext j
    fin_cases j <;> apply Complex.ext <;>
      simp [quatA, quatB, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
        Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul]

private lemma linePoint_inv (z : ℂ) (hz : z ≠ 0) :
    linePoint 0 z = linePoint 1 z⁻¹ := by
  symm
  change linePoint 1 z⁻¹ = Projectivization.mk ℂ (vec 0 z) (vec_ne_zero 0 z)
  simpa [vec, other] using linePoint_normalize (vec_ne_zero 0 z) 1
    (show vec 0 z 1 ≠ 0 from hz)

open Filter Topology in
private lemma regular_coordinate_differentiable (B : AffineChart ℂ P)
    (b : P → B.param.Points) (hb : ∀ x, B.place (b x) = x)
    (hreg : ∀ i (p : (lineChart i).param.Points), (lineChart i).param.HasFormula B.param id p)
    (i : Fin 2) (j : Fin B.dim) :
    Differentiable ℂ (fun z => B.param.coords (b (linePoint i z)) j) := by
  intro z
  obtain ⟨d, n, hd, hformula⟩ := hreg i (lineParam i z)
  have hpoly (r : MvPolynomial (Fin 1) ℂ) :
      Differentiable ℂ (fun w : ℂ => eval (fun _ : Fin 1 => w) r) := by
    intro w
    exact (AnalyticAt.aeval_mvPolynomial
      (f := fun w : ℂ => fun _ : Fin 1 => w) (fun _ => analyticAt_id) r).differentiableAt
  change eval (fun _ : Fin 1 => z) d ≠ 0 at hd
  refine (((hpoly (n j) z).div (hpoly d z) hd).congr_of_eventuallyEq ?_)
  filter_upwards [(hpoly d z).continuousAt.eventually_ne hd] with w hw
  obtain ⟨t, ht, hcoords⟩ := hformula (lineParam i w) hw
  have ht' : t = b (linePoint i w) := B.place.injective (ht.trans (hb _).symm)
  exact ht' ▸ hcoords j

private lemma line_not_affine : ¬ lineAtlas.IsAffine Set.univ := by
  rintro ⟨B, hsurj, _, hreg⟩
  have hs : Function.Surjective B.place := Set.range_eq_univ.mp hsurj
  let b := Function.surjInv hs
  have hb (x : P) : B.place (b x) = x := Function.rightInverse_surjInv hs x
  have hdiff (i : Fin 2) (j : Fin B.dim) :
      Differentiable ℂ (fun z => B.param.coords (b (linePoint i z)) j) :=
    regular_coordinate_differentiable B b hb (fun i p => hreg i p (Set.mem_univ _)) i j
  have heq (j : Fin B.dim) : B.param.coords (b (linePoint 0 0)) j =
      B.param.coords (b (linePoint 0 1)) j := by
    let f (i : Fin 2) (z : ℂ) := B.param.coords (b (linePoint i z)) j
    let D := Metric.closedBall (0 : ℂ) 1
    have hc (i : Fin 2) : IsCompact (f i '' D) :=
      (isCompact_closedBall _ _).image (hdiff i j).continuous
    have hr : Set.range (f 0) ⊆ f 0 '' D ∪ f 1 '' D := by
      rintro _ ⟨z, rfl⟩
      by_cases hz : ‖z‖ ≤ 1
      · exact Or.inl ⟨z, by simpa [D, Metric.mem_closedBall] using hz, rfl⟩
      · have hz' : z ≠ 0 := by
          intro h
          simp [h] at hz
        have hInv : ‖z⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ (le_of_not_ge hz)
        exact Or.inr ⟨z⁻¹, by simpa [D, Metric.mem_closedBall] using hInv,
          congrArg (fun x => B.param.coords (b x) j) (linePoint_inv z hz').symm⟩
    exact (hdiff 0 j).apply_eq_apply_of_bounded ((hc 0 |>.union (hc 1)).isBounded.subset hr) 0 1
  have hp : b (linePoint 0 0) = b (linePoint 0 1) := Subtype.ext (funext heq)
  have hx := congrArg B.place hp
  rw [hb, hb] at hx
  exact zero_ne_one (linePoint_injective 0 hx)

private lemma action_complex (g : G) : lineAtlas.IsRegularMap lineAtlas (action.smul g) := by
  intro i p
  let v (t : (lineChart i).param.Points) := leftMul g.val (vec i (t.val 0))
  have hv (t) : v t ≠ 0 := leftMul_ne_zero g (vec_ne_zero i _)
  obtain ⟨j, hj⟩ := exists_nonzero_coord (hv p)
  let W : Fin 2 → MvPolynomial (Fin 1) ℂ := vec i (X 0)
  let F : Fin 2 → MvPolynomial (Fin 1) ℂ :=
    ![C (quatA g.val) * W 0 - C (star (quatB g.val)) * W 1,
      C (quatB g.val) * W 0 + C (star (quatA g.val)) * W 1]
  refine ⟨j, hasComplexFormula (lineChart i).param (action.smul g) v hv
    (fun t => action_mk g (vec_ne_zero i _)) p j hj F ?_⟩
  intro t l
  fin_cases l <;> simp [F, W, v, leftMul, AffineChart.param]

/-- Divide homogeneous complex coordinates using real polynomial numerators and denominator. -/
private lemma hasRealFormula {Y : Type} (A : Param ℝ Y) (f : Y → P)
    (v : A.Points → V) (hv : ∀ t, v t ≠ 0)
    (hf : ∀ t, f (A.place t) = Projectivization.mk ℂ (v t) (hv t))
    (p : A.Points) (j : Fin 2) (hj : v p j ≠ 0)
    (R I : Fin 2 → MvPolynomial A.Index ℝ)
    (hR : ∀ t l, eval (A.coords t) (R l) = (v t l).re)
    (hI : ∀ t l, eval (A.coords t) (I l) = (v t l).im) :
    A.HasFormula (lineChart j).param.real f p := by
  let D := R j * R j + I j * I j
  let N : Fin 1 ⊕ Fin 1 → MvPolynomial A.Index ℝ := Sum.elim
    (fun _ => R (other j) * R j + I (other j) * I j)
    (fun _ => I (other j) * R j - R (other j) * I j)
  have hD (t) : eval (A.coords t) D = Complex.normSq (v t j) := by
    simp [D, hR, hI, Complex.normSq_apply]
  refine ⟨D, N, by rw [hD]; exact mt Complex.normSq_eq_zero.mp hj, ?_⟩
  intro q hq
  have hq' : v q j ≠ 0 := mt Complex.normSq_eq_zero.mpr (by rwa [hD] at hq)
  let w := v q (other j) / v q j
  refine ⟨lineParam j w, ?_, ?_⟩
  · change linePoint j w = f (A.place q)
    rw [hf]
    exact linePoint_normalize (hv q) j hq'
  · intro l
    cases l with
    | inl l =>
      change w.re = eval (A.coords q) (N (Sum.inl l)) / eval (A.coords q) D
      simp only [N, Sum.elim_inl, map_add, map_mul, hR, hI, hD]
      rw [show w.re = _ from Complex.div_re _ _, add_div]
    | inr l =>
      change w.im = eval (A.coords q) (N (Sum.inr l)) / eval (A.coords q) D
      simp only [N, Sum.elim_inr, map_sub, map_mul, hR, hI, hD]
      rw [show w.im = _ from Complex.div_im _ _, sub_div]

private lemma action_real :
    groupAtlas.IsRealRegularAction lineAtlas (fun t => action.smul t.1 t.2) := by
  intro i j p
  let A := groupChart.param.prod (lineChart j).param.real
  let v (t : A.Points) :=
    leftMul (groupChart.param.place t.1).val (vec j (t.2.val 0))
  have hv (t : A.Points) : v t ≠ 0 := leftMul_ne_zero _ (vec_ne_zero j _)
  obtain ⟨l, hl⟩ := exists_nonzero_coord (hv p)
  let R : Fin 2 → MvPolynomial A.Index ℝ := vec j (X (Sum.inr (Sum.inl 0)))
  let I : Fin 2 → MvPolynomial A.Index ℝ :=
    fun k => if k = j then 0 else X (Sum.inr (Sum.inr 0))
  let W : ℍ[MvPolynomial A.Index ℝ] := ⟨R 0, I 0, R 1, -(I 1)⟩
  let Q : ℍ[MvPolynomial A.Index ℝ] := quaternionVars Sum.inl * W
  let QR : Fin 2 → MvPolynomial A.Index ℝ := ![Q.re, Q.imJ]
  let QI : Fin 2 → MvPolynomial A.Index ℝ := ![Q.imI, -Q.imK]
  have hQ (t : A.Points) : evalQuaternion (A.coords t) Q =
      (groupChart.param.place t.1).val * quaternionVector.symm (vec j (t.2.val 0)) := by
    have hR (k : Fin 2) : eval (A.coords t) (R k) = (vec j (t.2.val 0) k).re := by
      by_cases hk : k = j <;> simp [R, vec, hk, A, Param.prod, Param.real, AffineChart.param]
    have hI (k : Fin 2) : eval (A.coords t) (I k) = (vec j (t.2.val 0) k).im := by
      by_cases hk : k = j <;> simp [I, vec, hk, A, Param.prod, Param.real, AffineChart.param]
    have hW : evalQuaternion (A.coords t) W = quaternionVector.symm (vec j (t.2.val 0)) := by
      ext
      · exact hR 0
      · exact hI 0
      · exact hR 1
      · change eval (A.coords t) (-(I 1)) = -(vec j (t.2.val 0) 1).im
        rw [map_neg, hI]
    change evalQuaternion (A.coords t) (quaternionVars Sum.inl * W) = _
    rw [evalQuaternion_mul, evalQuaternion_vars (A.coords t) Sum.inl _
      (congrFun (groupChart_coords t.1)), hW]
  refine ⟨l, hasRealFormula A (fun t => action.smul t.1 t.2) v hv
    (fun t => action_mk _ (vec_ne_zero j _)) p l hl QR QI ?_ ?_⟩
  · intro t k
    change eval (A.coords t) (QR k) = (leftMul _ _ k).re
    rw [leftMul_eq, ← hQ t]
    fin_cases k <;> rfl
  · intro t k
    change eval (A.coords t) (QI k) = (leftMul _ _ k).im
    rw [leftMul_eq, ← hQ t]
    fin_cases k
    · rfl
    · change eval (A.coords t) (-Q.imK) = -(evalQuaternion (A.coords t) Q).imK
      simp

private theorem counterexample : ¬ (type_of% @OMA.S_mo_370593.main) := by
  intro h
  obtain ⟨U, hU, _, haff, hinv⟩ := h P G lineAtlas groupAtlas action line_separated
    line_nonsingular group_algebraic action_real action_complex (linePoint 0 0)
  have hAll : U = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨g, hg⟩ := orbit_base x
    rw [← hg]
    exact hinv g _ hU
  exact line_not_affine (hAll ▸ haff)

end

end Mo370593

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370593.main) :=
  Mo370593.counterexample
