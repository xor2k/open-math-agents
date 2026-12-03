import OMAStatements.S_mo_447679
open OMA.S_mo_447679
open MeasureTheory Set Filter

lemma oma447679_eq_dirac {F : Type} [MeasurableSpace F] [MeasurableSingletonClass F]
    (x : F) (μ : Measure F) [IsProbabilityMeasure μ] (h : μ {x}ᶜ = 0) :
    μ = Measure.dirac x := by
  have hm : μ {x} = 1 := by
    have hh := measure_add_measure_compl (μ := μ) (measurableSet_singleton x)
    simpa [h] using hh
  have hr : μ.restrict {x} = μ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact h)
  rw [← hr, Measure.restrict_singleton, hm, one_smul]

lemma oma447679_closed {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F] [LocallyConvexSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {D : Set F} (hD : IsChoquetSimplex D) :
    IsClosed (D.extremePoints ℝ) := by
  classical
  rcases hD with ⟨hc, _, hu⟩
  apply isClosed_of_closure_subset
  intro x hx
  have hxD : x ∈ D := (closure_minimal (fun _ h => h.1) hc.isClosed) hx
  apply mem_extremePoints.mpr
  refine ⟨hxD, ?_⟩
  intro y hy z hz hseg
  rcases hseg with ⟨a, b, ha, hb, hab, he⟩
  let P (w : F) (μ : Measure F) :=
    IsProbabilityMeasure μ ∧ HasBarycenter μ w ∧ IsSupportedOnExtreme μ D
  obtain ⟨μ, hμ, _⟩ : ∃! μ, P y μ := hu y hy
  obtain ⟨ν, hν, _⟩ : ∃! ν, P z ν := hu z hz
  obtain ⟨ρ, _, hρ⟩ : ∃! ρ, P x ρ := hu x hxD
  have hdir : P x (Measure.dirac x) := by
    refine ⟨inferInstance, ?_, ?_⟩
    · intro φ
      exact ⟨integrable_dirac (by simp), integral_dirac _ _⟩
    · intro C hC hsub
      exact Measure.dirac_apply_of_mem ((closure_minimal hsub hC) hx)
  let A := ENNReal.ofReal a
  let B := ENNReal.ofReal b
  have hAB : A + B = 1 := by
    dsimp [A, B]
    rw [← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one]
  let m := A • μ + B • ν
  have hm : P x m := by
    refine ⟨isProbabilityMeasure_iff.mpr ?_, ?_, ?_⟩
    · simp [m, Measure.add_apply, Measure.smul_apply, hμ.1.measure_univ,
        hν.1.measure_univ, hAB]
    · intro φ
      have hi := (hμ.2.1 φ).1.smul_measure (c := A) ENNReal.ofReal_ne_top
      have hj := (hν.2.1 φ).1.smul_measure (c := B) ENNReal.ofReal_ne_top
      refine ⟨hi.add_measure hj, ?_⟩
      change ∫ w, φ w ∂(A • μ + B • ν) = φ x
      rw [integral_add_measure hi hj, integral_smul_measure, integral_smul_measure,
        (hμ.2.1 φ).2, (hν.2.1 φ).2, ← he]
      simp [A, B, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le]
    · intro C hC hsub
      simp [m, Measure.add_apply, Measure.smul_apply, hμ.2.2 C hC hsub,
        hν.2.2 C hC hsub, hAB]
  have heq : m = Measure.dirac x := (hρ _ hm).trans (hρ _ hdir).symm
  have hzero : (A • μ + B • ν) ({x}ᶜ) = 0 := by
    change m ({x}ᶜ) = 0
    rw [heq, Measure.dirac_apply' _ (measurableSet_singleton x).compl]
    simp
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply] at hzero
  have hzμ : μ ({x}ᶜ) = 0 := by
    have hh : A * μ ({x}ᶜ) = 0 := (add_eq_zero.mp hzero).1
    exact (mul_eq_zero.mp hh).resolve_left (by simp [A, ha.not_ge])
  have hzν : ν ({x}ᶜ) = 0 := by
    have hh : B * ν ({x}ᶜ) = 0 := (add_eq_zero.mp hzero).2
    exact (mul_eq_zero.mp hh).resolve_left (by simp [B, hb.not_ge])
  have eμ := @oma447679_eq_dirac F _ _ x μ hμ.1 hzμ
  have eν := @oma447679_eq_dirac F _ _ x ν hν.1 hzν
  constructor
  · apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro φ
    have h := (hμ.2.1 φ).2
    rw [eμ, integral_dirac] at h
    exact h.symm
  · apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro φ
    have h := (hν.2.1 φ).2
    rw [eν, integral_dirac] at h
    exact h.symm

abbrev Oma447679Space := ℝ × ℝ × ℝ

def oma447679_slabs (t : ℝ) : Set Oma447679Space :=
  {p | 2 * t * p.2.1 ≤ p.1 + t^2 * (1 + p.2.2) ∧
       2 * t * p.2.1 ≤ p.1 + t^2 * (1 - p.2.2)}

def oma447679_set : Set Oma447679Space :=
  Icc (0, -1, -1) (1, 1, 1) ∩ ⋂ t : ℝ, oma447679_slabs t

lemma oma447679_compact : IsCompact oma447679_set := by
  apply isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
  apply isClosed_Icc.inter
  apply isClosed_iInter
  intro t
  apply IsClosed.inter
  · exact isClosed_le (f := fun p : Oma447679Space => 2*t*p.2.1)
      (g := fun p => p.1 + t^2*(1+p.2.2)) (by fun_prop) (by fun_prop)
  · exact isClosed_le (f := fun p : Oma447679Space => 2*t*p.2.1)
      (g := fun p => p.1 + t^2*(1-p.2.2)) (by fun_prop) (by fun_prop)

lemma oma447679_convex : Convex ℝ oma447679_set := by
  apply (convex_Icc _ _).inter
  apply convex_iInter
  intro t p hp q hq a b ha hb hab
  change _ ∧ _ at hp hq
  change
    2*t*(a*p.2.1 + b*q.2.1) ≤ a*p.1 + b*q.1 + t^2*(1+(a*p.2.2+b*q.2.2)) ∧
    2*t*(a*p.2.1 + b*q.2.1) ≤ a*p.1 + b*q.1 + t^2*(1-(a*p.2.2+b*q.2.2))
  constructor
  · nlinarith only [mul_nonneg ha (sub_nonneg.mpr hp.1),
      mul_nonneg hb (sub_nonneg.mpr hq.1), congrArg (fun r : ℝ => r * t^2) hab]
  · nlinarith only [mul_nonneg ha (sub_nonneg.mpr hp.2),
      mul_nonneg hb (sub_nonneg.mpr hq.2), congrArg (fun r : ℝ => r * t^2) hab]

def oma447679_curve (t : ℝ) : Oma447679Space := (t^2, t, 0)

lemma oma447679_curve_extreme {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    oma447679_curve t ∈ oma447679_set.extremePoints ℝ := by
  apply mem_extremePoints_iff_left.mpr
  constructor
  · constructor
    · change ((0 ≤ t^2 ∧ -1 ≤ t ∧ -1 ≤ (0 : ℝ)) ∧
        (t^2 ≤ 1 ∧ t ≤ 1 ∧ (0 : ℝ) ≤ 1))
      exact ⟨⟨sq_nonneg _, by linarith, by norm_num⟩,
        ⟨by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht')], ht', by norm_num⟩⟩
    · apply mem_iInter.mpr
      intro s
      change 2 * s * t ≤ t^2 + s^2 * (1 + 0) ∧ 2 * s * t ≤ t^2 + s^2 * (1 - 0)
      constructor <;> nlinarith only [sq_nonneg (s-t)]
  · intro p hp q hq hseg
    rcases hseg with ⟨a, b, ha, hb, hab, he⟩
    have hx : a*p.1 + b*q.1 = t^2 := congrArg Prod.fst he
    have hy : a*p.2.1 + b*q.2.1 = t := congrArg (fun w : Oma447679Space => w.2.1) he
    have hslabs (w : Oma447679Space) (hw : w ∈ oma447679_set) (s : ℝ) :
        2*s*w.2.1 ≤ w.1 + s^2*(1+w.2.2) ∧
        2*s*w.2.1 ≤ w.1 + s^2*(1-w.2.2) :=
      mem_iInter.mp hw.2 s
    let gap (w : Oma447679Space) := w.1 - 2*t*w.2.1 + t^2
    have hgap (w : Oma447679Space) (hw : w ∈ oma447679_set) : 0 ≤ gap w := by
      have hs := hslabs w hw t
      dsimp [gap]
      nlinarith only [hs.1, hs.2]
    have hg_sum : a * gap p + b * gap q = 0 := by
      dsimp [gap]
      linear_combination hx - 2*t*hy + t^2*hab
    have hg : gap p = 0 := by
      by_contra hn
      have hpos : 0 < gap p := lt_of_le_of_ne (hgap p hp) (Ne.symm hn)
      exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ha hpos)
        (mul_nonneg hb.le (hgap q hq)))) hg_sum
    have hsq_le : p.2.1^2 ≤ p.1 := by
      have hs := hslabs p hp p.2.1
      nlinarith only [hs.1, hs.2]
    dsimp [gap] at hg
    have hsq : (p.2.1 - t)^2 = 0 := by
      nlinarith only [sq_nonneg (p.2.1-t), hsq_le, hg]
    have hmul : (p.2.1 - t) * (p.2.1 - t) = 0 := by simpa only [pow_two] using hsq
    have hp_y : p.2.1 = t := sub_eq_zero.mp ((mul_eq_zero.mp hmul).elim id id)
    have hp_x : p.1 = t^2 := by
      rw [hp_y] at hg
      nlinarith only [hg]
    have hp_z : p.2.2 = 0 := by
      have hs := hslabs p hp t
      have hn : t^2 * p.2.2 = 0 := by
        nlinarith only [hg, hs.1, hs.2]
      exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ ht.ne')
    exact Prod.ext hp_x (Prod.ext hp_y hp_z)

lemma oma447679_not_closed : ¬ IsClosed (oma447679_set.extremePoints ℝ) := by
  intro hclosed
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have hmaps : MapsTo oma447679_curve (Ioo 0 1) (oma447679_set.extremePoints ℝ) :=
    fun _ ht => oma447679_curve_extreme ht.1 ht.2.le
  have hc : Continuous oma447679_curve := by
    unfold oma447679_curve
    fun_prop
  have he := (hmaps.closure hc) h0
  rw [hclosed.closure_eq] at he
  let p : Oma447679Space := (0, 0, 1)
  let q : Oma447679Space := (0, 0, -1)
  have hp : p ∈ oma447679_set := by
    constructor
    · change ((0 : ℝ) ≤ 0 ∧ (-1 : ℝ) ≤ 0 ∧ (-1 : ℝ) ≤ 1) ∧
        ((0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1)
      norm_num
    · apply mem_iInter.mpr
      intro s
      change 2*s*0 ≤ 0 + s^2*(1+1) ∧ 2*s*0 ≤ 0 + s^2*(1-1)
      constructor <;> nlinarith only [sq_nonneg s]
  have hq : q ∈ oma447679_set := by
    constructor
    · change ((0 : ℝ) ≤ 0 ∧ (-1 : ℝ) ≤ 0 ∧ (-1 : ℝ) ≤ -1) ∧
        ((0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (-1 : ℝ) ≤ 1)
      norm_num
    · apply mem_iInter.mpr
      intro s
      change 2*s*0 ≤ 0 + s^2*(1+(-1)) ∧ 2*s*0 ≤ 0 + s^2*(1-(-1))
      constructor <;> nlinarith only [sq_nonneg s]
  have hs : oma447679_curve 0 ∈ openSegment ℝ p q := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply Prod.ext
    · change (1/2 : ℝ) * 0 + (1/2 : ℝ) * 0 = (0 : ℝ)^2
      norm_num
    · apply Prod.ext
      · change (1/2 : ℝ) * 0 + (1/2 : ℝ) * 0 = 0
        norm_num
      · change (1/2 : ℝ) * 1 + (1/2 : ℝ) * (-1) = 0
        norm_num
  have hf := (mem_extremePoints_iff_left.mp he).2 p hp q hq hs
  have hz : (1 : ℝ) = 0 := congrArg (fun w : Oma447679Space => w.2.2) hf
  exact one_ne_zero hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447679.main) := by
  intro h
  obtain ⟨F, iA, iM, iT, iG, iS, iH, iL, iMeas, iB, Δ, hΔ, f, _, ⟨e, he⟩⟩ :=
    h Oma447679Space oma447679_set oma447679_compact oma447679_convex
  have hd : IsCompact (Δ.extremePoints ℝ) :=
    hΔ.1.of_isClosed_subset (oma447679_closed hΔ) (fun _ hw => hw.1)
  have heq : f '' (Δ.extremePoints ℝ) = oma447679_set.extremePoints ℝ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [he ⟨y, hy⟩]
      exact (e ⟨y, hy⟩).property
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      refine ⟨y.1, y.2, ?_⟩
      rw [he y, hy]
  exact oma447679_not_closed (heq ▸ (hd.image f.continuous).isClosed)
