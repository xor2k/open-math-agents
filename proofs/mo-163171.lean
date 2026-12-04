import OMAStatements.S_mo_163171
open OMA.S_mo_163171
open Set

private theorem mo_sep {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : X → ℤ → unitInterval) (hf : Continuous f)
    (g : X → unitInterval) (hg : Continuous g)
    (h : ∀ x y, (∀ j : ℤ, j < 0 → f x j = f y j) → g x = g y) :
    ∃ B : ℤ, B ≤ 0 ∧ ∀ x y, g x = 0 → g y = 1 →
      ∃ j : ℤ, B ≤ j ∧ j < 0 ∧ f x j ≠ f y j := by
  classical
  let K : Set (X × X) := {p | g p.1 = 0} ∩ {p | g p.2 = 1}
  have hK : IsCompact K := ((isClosed_eq (hg.comp continuous_fst) continuous_const).inter
    (isClosed_eq (hg.comp continuous_snd) continuous_const)).isCompact
  let U (j : {j : ℤ // j < 0}) : Set (X × X) := {p | f p.1 j ≠ f p.2 j}
  have hU (j : {j : ℤ // j < 0}) : IsOpen (U j) :=
    ((isClosed_eq (show Continuous (fun p : X × X => f p.1 j.val) from
      (continuous_apply j.val).comp (hf.comp continuous_fst))
      (show Continuous (fun p : X × X => f p.2 j.val) from
        (continuous_apply j.val).comp (hf.comp continuous_snd))).isOpen_compl)
  have hcover : K ⊆ ⋃ j, U j := by
    intro p hp
    apply mem_iUnion.mpr
    by_contra! hnone
    have hh := h p.1 p.2 (fun j hj => by simpa [U] using hnone ⟨j, hj⟩)
    rw [hp.1, hp.2] at hh
    exact zero_ne_one hh
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  let a : {j : ℤ // j < 0} := ⟨-1, by norm_num⟩
  let B := (insert a s).inf' (⟨a, Finset.mem_insert_self a s⟩) Subtype.val
  refine ⟨B, (Finset.inf'_le _ (Finset.mem_insert_self a s)).trans (le_of_lt a.property), ?_⟩
  intro x y hx hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hs (show (x,y) ∈ K from ⟨hx,hy⟩))
  obtain ⟨hj', hj''⟩ := mem_iUnion.mp hj
  exact ⟨j, Finset.inf'_le _ (Finset.mem_insert_of_mem hj'), j.property, hj''⟩

private theorem mo_translate (f : (ℤ → unitInterval) → ℤ → unitInterval)
    (hf : ∀ x, f (shift x) = shift (f x)) (x : ℤ → unitInterval) :
    ∀ t n : ℤ, f (fun k => x (k+t)) n = f x (n+t) := by
  intro t
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih =>
    intro n
    have h := congrFun (hf (fun k => x (k+t))) n
    convert h.trans (ih (n+1)) using 2 <;> try omega
    funext k
    unfold shift
    congr 1
    omega
  | pred t ih =>
    intro n
    have h := congrFun (hf (fun k => x (k+(-(t : ℤ)-1)))) (n-1)
    have h₁ : shift (fun k => x (k+(-(t : ℤ)-1))) = (fun k => x (k+ -(t : ℤ))) := by
      funext k
      unfold shift
      apply congrArg x
      omega
    rw [h₁] at h
    change f (fun k => x (k+ -(t : ℤ))) (n-1) = f (fun k => x (k+(-(t : ℤ)-1))) (n-1+1) at h
    rw [show n-1+1 = n by omega] at h
    rw [← h, ih]
    congr 1
    omega

private theorem mo_periodic_obstruction
    (width : ∀ (n : ℕ) (g : (Fin (n+1) → unitInterval) → (Fin n → unitInterval)),
      Continuous g → ∃ x y i, g x = g y ∧ x i = 0 ∧ y i = 1) :
    type_of% @OMA.S_mo_163171.main := by
  classical
  refine ⟨univ, ⟨isCompact_univ, ?_⟩, ?_⟩
  · apply eq_univ_of_forall
    intro x
    exact ⟨fun n => x (n-1), mem_univ _, funext fun n => by simp [shift]⟩
  intro Ω _ hd hc
  obtain ⟨φ, hφ⟩ := hc
  let f (x : ℤ → unitInterval) : ℤ → unitInterval := (φ ⟨x, mem_univ x⟩).val
  have hf : Continuous f := continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.subtype_mk _))
  have hs : ∀ x, f (shift x) = shift (f x) :=
    fun x => hφ ⟨x, mem_univ x⟩ ⟨shift x, mem_univ _⟩ rfl
  have hinj : ∀ x y, (∀ j : ℤ, j < 0 → f x j = f y j) → x = y := by
    intro x y he
    have hsub : (⟨x, mem_univ x⟩ : (univ : Set (ℤ → unitInterval))) = ⟨y, mem_univ y⟩ :=
      φ.injective (Subtype.ext (hd _ (φ ⟨x, mem_univ x⟩).property _ (φ ⟨y, mem_univ y⟩).property he))
    exact congrArg Subtype.val hsub
  have hsep (i : ℤ) := mo_sep f hf (fun x => x i) (continuous_apply i)
    (fun x y h => congrFun (hinj x y h) i)
  obtain ⟨B, hB, h_sep₀⟩ := hsep 0
  choose L hL h_sep using hsep
  let A := (Finset.Icc 0 (-B)).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ L
  have hA (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ -B) : A ≤ L i :=
    Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hi, hi'⟩)
  let N := (-A).toNat + 1
  let p : ℤ := (N : ℤ) + 1
  have hp : 0 < p := by dsimp [p]; positivity
  have hAp : -p < A := by dsimp [p, N]; omega
  let idx (j : ℤ) : Fin (N+1) :=
    ⟨(j % p).toNat, by
      have h₁ := Int.emod_lt_of_pos j hp
      have h₂ := Int.emod_nonneg j (ne_of_gt hp)
      change j % p < (N : ℤ) + 1 at h₁
      omega⟩
  let e (x : Fin (N+1) → unitInterval) : ℤ → unitInterval := fun j => x (idx j)
  have he (x) (i : Fin (N+1)) : e x (i.val : ℤ) = x i := by
    change x (idx _) = x i
    congr 1
    apply Fin.ext
    dsimp [idx]
    rw [Int.emod_eq_of_lt (by positivity) (by dsimp [p]; omega)]
    simp
  have hper (x) (j : ℤ) : f (e x) j = f (e x) (j % p) := by
    have heq : (fun k => e x (k+j)) = (fun k => e x (k+j%p)) := by
      funext k
      simp only [e, idx, Int.add_emod k j p, Int.add_emod k (j%p) p, Int.emod_emod]
    have h₁ := mo_translate f hs (e x) j 0
    have h₂ := mo_translate f hs (e x) (j % p) 0
    rw [heq] at h₁
    simpa only [zero_add] using h₁.symm.trans h₂
  let g (x : Fin (N+1) → unitInterval) (j : Fin N) := f (e x) ((j.val : ℤ)+1)
  have hg : Continuous g := continuous_pi fun j => (continuous_apply _).comp
    (hf.comp (continuous_pi fun k => continuous_apply (idx k)))
  obtain ⟨x, y, i, hxy, hx, hy⟩ := width N g hg
  have heq (j : ℤ) (hj : 0 < j % p) : f (e x) j = f (e y) j := by
    rw [hper x j, hper y j]
    have hj' := Int.emod_lt_of_pos j hp
    let k : Fin N := ⟨(j % p - 1).toNat, by change j % p < (N : ℤ) + 1 at hj'; omega⟩
    have hk : (k.val : ℤ) + 1 = j % p := by dsimp [k]; omega
    simpa only [g, hk] using congrFun hxy k
  let t : ℤ := i.val
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t < p := by dsimp [t, p]; omega
  have hx' : e x t = 0 := (he x i).trans hx
  have hy' : e y t = 1 := (he y i).trans hy
  by_cases hit : t ≤ -B
  · obtain ⟨j, hj, hj', hne⟩ := h_sep t (e x) (e y) hx' hy'
    have hpos : 0 < j+p := by have := hA t ht hit; omega
    have hmod : j % p = j+p := by
      have hh := Int.add_emod_right j p
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hh
      omega
    exact hne (heq j (by omega))
  · obtain ⟨j, hj, hj', hne⟩ :=
      h_sep₀ (fun k => e x (k+t)) (fun k => e y (k+t))
        (by simpa using hx') (by simpa using hy')
    rw [mo_translate f hs, mo_translate f hs] at hne
    exact hne (heq (j+t) (by rw [Int.emod_eq_of_lt] <;> omega))
open MeasureTheory Polynomial Filter Topology
open scoped NNReal

private theorem mo_det_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E)
    (L : E → E →L[ℝ] E)
    (hi : ∀ t : ℝ, Integrable (fun x => (1 + t • L x).det) μ) :
    ∃ Q : Polynomial ℝ, ∀ t, Q.eval t = ∫ x, (1 + t • L x).det ∂μ := by
  classical
  let n := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let s := Finset.range (n+1)
  have hs : Set.InjOn (fun j : ℕ => (j : ℝ)) s :=
    fun i _ j _ h => Nat.cast_injective h
  refine ⟨Lagrange.interpolate s (fun j : ℕ => (j : ℝ))
    (fun j => ∫ x, (1 + (j : ℝ) • L x).det ∂μ), fun t => ?_⟩
  have he (x : E) (u : ℝ) :
      let M := LinearMap.toMatrix b b (L x : E →ₗ[ℝ] E)
      (Matrix.det ((X : Polynomial ℝ) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C)).eval u =
        (1 + u • L x).det := by
    let M := LinearMap.toMatrix b b (L x : E →ₗ[ℝ] E)
    change (Matrix.det ((X : Polynomial ℝ) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C)).eval u = _
    have hmat : ((evalRingHom u : Polynomial ℝ →+* ℝ).mapMatrix) ((X : Polynomial ℝ) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C) =
        1 + u • M := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        map_add, smul_eq_mul, coe_evalRingHom, eval_mul, eval_X, eval_C]
      ring
    have hlin : LinearMap.toMatrix b b (1 + u • (L x : E →ₗ[ℝ] E)) = 1 + u • M := by
      rw [map_add, map_smul, LinearMap.toMatrix_one]
    rw [← coe_evalRingHom, RingHom.map_det, hmat, ← hlin, LinearMap.det_toMatrix]
    rfl
  have hpt (x : E) : (1 + t • L x).det =
      ∑ j ∈ s, (1 + (j : ℝ) • L x).det * (Lagrange.basis s (fun j : ℕ => (j : ℝ)) j).eval t := by
    let M := LinearMap.toMatrix b b (L x : E →ₗ[ℝ] E)
    let p := Matrix.det ((X : Polynomial ℝ) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C)
    have hdeg : p.degree < s.card := by
      have hh : p.natDegree ≤ n := by simpa [p] using natDegree_det_X_add_C_le M (1 : Matrix (Fin n) (Fin n) ℝ)
      exact (degree_le_of_natDegree_le hh).trans_lt (by simp [s]; exact_mod_cast Nat.lt_succ_self n)
    have hpe (u : ℝ) : p.eval u = (1 + u • L x).det := he x u
    rw [← hpe t]
    conv_lhs => rw [Lagrange.eq_interpolate hs hdeg]
    simp [Lagrange.interpolate_apply, eval_finsetSum, hpe]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ => (hi _).mul_const _]
  simp [Lagrange.interpolate_apply, eval_finsetSum, integral_mul_const]

private theorem mo_nonsingular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] E} {t : ℝ} (h : |t| * ‖L‖ < 1) :
    Function.Injective ((1 + t • L : E →L[ℝ] E) : E → E) := by
  intro x y he
  have he' : x - y = (-(t • L) : E →L[ℝ] E) (x-y) := by
    change x + t • L x = y + t • L y at he
    change x-y = -(t • L (x-y))
    rw [map_sub, smul_sub]
    linear_combination (norm := module) he
  have hn := (-(t • L)).le_opNorm (x-y)
  rw [← he', norm_neg, norm_smul, Real.norm_eq_abs] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))

private theorem mo_det_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : E →L[ℝ] E} {t : ℝ} (ht : 0 ≤ t) (h : t * ‖L‖ < 1) :
    0 < (1 + t • L).det := by
  by_contra! hneg
  have hc : ContinuousOn (fun u : ℝ => (1 + u • L).det) (Icc 0 t) :=
    (ContinuousLinearMap.continuous_det.comp (continuous_const.add
      (continuous_id.smul continuous_const))).continuousOn
  obtain ⟨u, hu, hz⟩ := intermediate_value_Icc' ht hc ⟨hneg, by simp [ContinuousLinearMap.det]⟩
  change LinearMap.det ((1 + u • L : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 at hz
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at hz
  exact hz (LinearMap.ker_eq_bot.2 (mo_nonsingular
    (by rw [abs_of_nonneg hu.1]; exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg L)).trans_lt h)))

private theorem mo_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K U : Set E}
    (hK : IsCompact K) (hcv : Convex ℝ K) (ho : IsOpen U) (hne : U.Nonempty)
    (hUK : U ⊆ K) (hUcv : IsPreconnected U)
    (g : E → E) (L : E → E →L[ℝ] E)
    (hd : ∀ x ∈ K, HasStrictFDerivAt g (L x) x)
    (hc : ContinuousOn L K)
    (hm : ∀ t : ℝ, 0 ≤ t → t < 1 →
      MapsTo (fun x => x+t • g x) U U ∧ ∀ x ∈ K, x+t • g x ∈ U → x ∈ U)
    (hz : ∀ x ∈ U, (1 + L x).det = 0) : False := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨x₀, hx₀⟩ := hne
  have hC0 := (norm_nonneg (L x₀)).trans (hC x₀ (hUK hx₀))
  have hi (t : ℝ) : Integrable (fun x => (1 + t • L x).det) (μ.restrict U) :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hc.const_smul t).const_add 1)).integrableOn_compact hK).mono_set hUK
  obtain ⟨P, hP⟩ := mo_det_poly (μ.restrict U) L hi
  have hv (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (htC : t*C < 1) :
      (∫ x in U, (1 + t • L x).det ∂μ) = μ.real U := by
    let f (x : E) := x+t • g x
    have hf (x) (hx : x ∈ K) : HasStrictFDerivAt f (1+t • L x) x :=
      (hasStrictFDerivAt_id x).add ((hd x hx).const_smul t)
    have hsmall (x) (hx : x ∈ K) : t * ‖L x‖ < 1 :=
      (mul_le_mul_of_nonneg_left (hC x hx) ht).trans_lt htC
    have hj : InjOn f K := by
      intro x hx y hy he
      have hl := hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt) hC hx hy
      have e : x-y = t • (g y-g x) := by
        dsimp [f] at he
        rw [smul_sub]
        linear_combination (norm := module) he
      have h : ‖x-y‖ ≤ t*C*‖x-y‖ := calc
        ‖x-y‖ = t * ‖g y-g x‖ := by rw [e, norm_smul, Real.norm_of_nonneg ht]
        _ ≤ t * (C * ‖y-x‖) := mul_le_mul_of_nonneg_left hl ht
        _ = _ := by rw [norm_sub_rev]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))
    have him : f '' U = U := by
      refine Subset.antisymm (image_subset_iff.2 (hm t ht ht').1) ?_
      have hop : IsOpen (f '' U) := by
        refine isOpen_iff_mem_nhds.2 ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [← (hf x (hUK hx)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2
          (LinearMap.injective_iff_surjective.1 (mo_nonsingular
            (by rw [abs_of_nonneg ht]; exact hsmall x (hUK hx)))))]
        exact image_mem_map (ho.mem_nhds hx)
      refine hUcv.subset_of_closure_inter_subset hop
        ⟨f x₀, (hm t ht ht').1 hx₀, x₀, hx₀, rfl⟩ ?_
      rintro y ⟨hy, hyU⟩
      obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono hUK)
        (hK.image_of_continuousOn (fun x hx => (hf x hx).continuousAt.continuousWithinAt)).isClosed hy
      exact ⟨x, (hm t ht ht').2 x hx hyU, rfl⟩
    have he := integral_image_eq_integral_abs_det_fderiv_smul μ ho.measurableSet
      (fun x hx => (hf x (hUK hx)).hasFDerivAt.hasFDerivWithinAt)
      (hj.mono hUK) (fun _ => (1 : ℝ))
    rw [him, setIntegral_const, smul_eq_mul, mul_one] at he
    rw [he]
    exact setIntegral_congr_fun ho.measurableSet (fun x hx => by
      rw [smul_eq_mul, mul_one, abs_of_pos (mo_det_pos ht (hsmall x (hUK hx)))])
  have hPc : P = Polynomial.C (μ.real U) := by
    apply sub_eq_zero.mp
    refine eq_zero_of_infinite_isRoot _
      ((Set.Ico_infinite (show (0 : ℝ) < 1 / (C+1) by positivity)).mono fun t ht => ?_)
    have h := ht.2
    rw [lt_div_iff₀ (by positivity)] at h
    simp only [mem_ofPred_eq, IsRoot.def, eval_sub, eval_C, hP,
      hv t ht.1 (by nlinarith [ht.1]) (by nlinarith [ht.1]), sub_self]
  have hz' : (∫ x in U, (1 + (1 : ℝ) • L x).det ∂μ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simpa using hz x hx
  have hh := hP 1
  rw [hPc, eval_C, hz'] at hh
  have hfin : μ U < ⊤ := (measure_mono hUK).trans_lt hK.measure_lt_top
  exact (ENNReal.toReal_pos (ho.measure_ne_zero μ ⟨x₀, hx₀⟩) hfin.ne).ne' hh

private theorem mo_smooth_sep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {s t : Set F} (hs : IsCompact s) (ht : IsCompact t)
    (hd : Disjoint s t) : ∃ r : F → ℝ, ContDiff ℝ 1 r ∧ range r ⊆ Icc 0 1 ∧
    (∀ ⦃x⦄, x ∈ s → r x = 0) ∧ (∀ ⦃x⦄, x ∈ t → r x = 1) := by
  classical
  have hex (x : F) (hx : x ∈ t) : ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ sᶜ :=
    Metric.isOpen_iff.mp hs.isClosed.isOpen_compl x (fun h => disjoint_left.mp hd h hx)
  let ε (x : t) := Classical.choose (hex x x.property)
  have he (x : t) := Classical.choose_spec (hex x x.property)
  let b (x : t) : ContDiffBump (x : F) :=
    ⟨ε x / 2, ε x, half_pos (he x).1, half_lt_self (he x).1⟩
  have hc : t ⊆ ⋃ x : t, Metric.ball (x : F) (ε x/2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (half_pos (he ⟨x,hx⟩).1)⟩
  obtain ⟨u, hu⟩ := ht.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hc
  let r (x : F) := 1 - ∏ j ∈ u, (1 - b j x)
  have hb (j : t) : ContDiff ℝ 1 (b j : F → ℝ) := (b j).contDiff
  refine ⟨r, contDiff_const.sub ?_, ?_, ?_, ?_⟩
  · first
    | exact ContDiff.finsetProd fun j _ => contDiff_const.sub (hb j)
    | fun_prop
  · rintro _ ⟨x, rfl⟩
    have hlo := Finset.prod_nonneg (s := u) (f := fun j => 1 - b j x)
      (fun j _ => sub_nonneg.mpr (b j).le_one)
    have hhi := Finset.prod_le_one (s := u) (f := fun j => 1 - b j x)
      (fun j _ => sub_nonneg.mpr (b j).le_one) (fun j _ => sub_le_self _ (b j).nonneg)
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  · intro x hx
    have hz (j : t) : b j x = 0 := by
      by_contra hn
      have hh : x ∈ Function.support (b j) := hn
      rw [(b j).support_eq] at hh
      exact (he j).2 hh hx
    simp [r, hz]
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hu hx)
    obtain ⟨hju, hjx⟩ := mem_iUnion.mp hj
    have hh := (b j).one_of_mem_closedBall (Metric.ball_subset_closedBall hjx)
    have hz : ∏ k ∈ u, (1 - b k x) = 0 :=
      Finset.prod_eq_zero hju (by rw [hh, sub_self])
    simp [r, hz]

private theorem mo_width (n : ℕ) (g : (Fin (n+1) → unitInterval) → (Fin n → unitInterval))
    (hg : Continuous g) : ∃ x y i, g x = g y ∧ x i = 0 ∧ y i = 1 := by
  classical
  by_contra! h
  let E := Fin (n+1) → ℝ
  let F := Fin n → ℝ
  let K : Set E := univ.pi (fun _ => Icc 0 1)
  let U : Set E := univ.pi (fun _ => Ioo 0 1)
  have hcK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcvK : Convex ℝ K := convex_pi fun _ _ => convex_Icc _ _
  have hcvU : Convex ℝ U := convex_pi fun _ _ => convex_Ioo _ _
  have hoU : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hUK : U ⊆ K := fun _ hx i hi => Ioo_subset_Icc_self (hx i hi)
  have hnU : U.Nonempty := ⟨fun _ => 1/2, by intro i hi; constructor <;> norm_num⟩
  let clamp (x : E) (i : Fin (n+1)) : unitInterval :=
    ⟨max 0 (min 1 (x i)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp : Continuous clamp := continuous_pi fun i =>
    (continuous_const.max (continuous_const.min (continuous_apply i))).subtype_mk _
  let f (x : E) : F := fun j => (g (clamp x) j : ℝ)
  have hf : Continuous f := continuous_pi fun j => continuous_subtype_val.comp
    ((continuous_apply j).comp (hg.comp hclamp))
  have hcl (x : E) (hx : x ∈ K) (i : Fin (n+1)) : (clamp x i : ℝ) = x i := by
    have hh := hx i (mem_univ i)
    simp [clamp, min_eq_right hh.2, max_eq_right hh.1]
  let face (i : Fin (n+1)) (a : ℝ) : Set E := K ∩ {x | x i = a}
  have hface (i) (a) : IsCompact (face i a) := hcK.inter_right
    (isClosed_eq (continuous_apply i) continuous_const)
  let P : Set (E × E) := ⋃ i, (face i 0) ×ˢ (face i 1)
  have hP : IsCompact P := isCompact_iUnion fun i => (hface i 0).prod (hface i 1)
  have hnP : P.Nonempty := ⟨(0,1), mem_iUnion.mpr ⟨0, 
    ⟨⟨by intro i hi; change (0 : ℝ) ∈ Icc 0 1; simp, rfl⟩,
      ⟨by intro i hi; change (1 : ℝ) ∈ Icc 0 1; simp, rfl⟩⟩⟩⟩
  obtain ⟨z, hz, hzmin⟩ := hP.exists_isMinOn hnP
    ((hf.comp continuous_fst).dist (hf.comp continuous_snd)).continuousOn
  let δ := dist (f z.1) (f z.2)
  have hsep (x y : E) (i) (hx : x ∈ face i 0) (hy : y ∈ face i 1) : f x ≠ f y := by
    intro he
    apply h (clamp x) (clamp y) i
    · funext j
      exact Subtype.ext (congrFun he j)
    · apply Subtype.ext
      exact (hcl x hx.1 i).trans hx.2
    · apply Subtype.ext
      exact (hcl y hy.1 i).trans hy.2
  have hδ : 0 < δ := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact dist_pos.mpr (hsep z.1 z.2 i hi.1 hi.2)
  have hKball : K ⊆ Metric.closedBall (0 : E) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hh := hx i (mem_univ i)
    simpa only [Real.norm_of_nonneg hh.1] using hh.2
  obtain ⟨ε, hε, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E) 2).uniformContinuousOn_of_continuous hf.continuousOn)
      (δ/3) (by positivity)
  obtain ⟨q, hq, hqa⟩ := hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min hε zero_lt_one)
  have hclose (x) (hx : x ∈ K) : dist (q x) (f x) ≤ δ/3 := by
    apply hqa
    intro y hy
    have hy' := Metric.mem_ball.mp hy
    have hx' := Metric.mem_closedBall.mp (hKball hx)
    apply le_of_lt (hmod y ?_ x ?_ (hy'.trans_le (min_le_left _ _)))
    · exact Metric.mem_closedBall.mpr (by
        have := dist_triangle y x (0 : E)
        have := hy'.trans_le (min_le_right ε 1)
        linarith)
    · exact Metric.mem_closedBall.mpr (by linarith)
  have hdis (i) : Disjoint (q '' face i 0) (q '' face i 1) := by
    refine disjoint_left.2 ?_
    rintro a ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hlow : δ ≤ dist (f x) (f y) :=
      hzmin (mem_iUnion.mpr ⟨i, hx, hy⟩ : (x,y) ∈ P)
    have htri := dist_triangle (f x) (q x) (f y)
    rw [dist_comm (f x) (q x)] at htri
    have hy' := hclose y hy.1
    rw [he] at hy'
    linarith [hclose x hx.1]
  have hchoose (i : Fin (n+1)) :=
    mo_smooth_sep ((hface i 0).image hq.continuous) ((hface i 1).image hq.continuous) (hdis i)
  choose r hr hr01 hr0 hr1 using hchoose
  let R (y : F) : E := fun i => r i y
  have hR : ContDiff ℝ 1 R := contDiff_pi.mpr hr
  let H := R ∘ q
  have hH : ContDiff ℝ 1 H := hR.comp (hq.of_le (by simp))
  let v (x : E) := H x - x
  have hv : ContDiff ℝ 1 v := hH.sub contDiff_id
  have hv' (x : E) : HasStrictFDerivAt v (fderiv ℝ v x) x :=
    (hv.contDiffAt (x := x)).hasStrictFDerivAt one_ne_zero
  have hv'c : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  have hHmem (x : E) (i) : H x i ∈ Icc (0 : ℝ) 1 := hr01 i (mem_range_self (q x))
  have hfix0 (x : E) (hx : x ∈ K) (i) (hi : x i = 0) : H x i = 0 :=
    hr0 i ⟨x, ⟨hx, hi⟩, rfl⟩
  have hfix1 (x : E) (hx : x ∈ K) (i) (hi : x i = 1) : H x i = 1 :=
    hr1 i ⟨x, ⟨hx, hi⟩, rfl⟩
  refine mo_volume (Measure.addHaar : Measure E) hcK hcvK hoU hnU hUK
    hcvU.isPreconnected v (fderiv ℝ v) (fun x _ => hv' x) hv'c.continuousOn ?_ ?_
  · intro t ht ht'
    have hform (x : E) (i) : (x+t • v x) i = (1-t)*x i+t*H x i := by
      change x i + t * (H x i - x i) = _
      ring
    constructor
    · intro x hx i hi
      have hh := hx i hi
      have hb := hHmem x i
      rw [mem_Ioo] at hh ⊢
      rw [mem_Icc] at hb
      change 0 < (x+t • v x) i ∧ (x+t • v x) i < 1
      rw [hform]
      constructor <;> nlinarith [mul_pos (sub_pos.mpr ht') hh.1,
        mul_pos (sub_pos.mpr ht') (sub_pos.mpr hh.2), mul_nonneg ht hb.1,
        mul_nonneg ht (sub_nonneg.mpr hb.2)]
    · intro x hx hx' i hi
      have hh := hx i hi
      have hh' := hx' i hi
      rw [mem_Icc] at hh
      change (x+t • v x) i ∈ Ioo (0 : ℝ) 1 at hh'
      rw [mem_Ioo, hform] at hh'
      constructor
      · rcases hh.1.eq_or_lt with he | he
        · rw [← he, hfix0 x hx i he.symm] at hh'
          linarith [hh'.1]
        · exact he
      · rcases hh.2.eq_or_lt with he | he
        · rw [he, hfix1 x hx i he] at hh'
          linarith [hh'.2]
        · exact he
  · intro x hx
    let A := fderiv ℝ R (q x)
    let B := fderiv ℝ q x
    have hdH : HasFDerivAt H (A.comp B) x :=
      ((hR.differentiable one_ne_zero _).hasFDerivAt).comp x
        ((hq.differentiable (by simp) _).hasFDerivAt)
    have hdv : HasFDerivAt v (A.comp B - 1) x := hdH.sub (hasFDerivAt_id x)
    have hadd : 1 + (A.comp B - 1) = A.comp B := by abel
    rw [hdv.fderiv, hadd]
    change LinearMap.det ((A.comp B : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hk
    have hB : Function.Injective (B : E →ₗ[ℝ] F) :=
      Function.Injective.of_comp (LinearMap.ker_eq_bot.mp hk)
    have hb := LinearMap.finrank_le_finrank_of_injective hB
    simp [E, F] at hb

theorem OMA.solution : type_of% @OMA.S_mo_163171.main := by
  exact mo_periodic_obstruction mo_width
