import OMAStatements.S_mo_352243

open Set OMA.S_mo_352243

namespace Approx352243

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

lemma vertex (s : Finset (Fin m)) {i : Fin m} (hi : i ∈ s) :
    Pi.single i (1 : ℝ) ∈ simplexOn s := by
  refine ⟨single_mem_stdSimplex ℝ i, fun j hj => ?_⟩
  exact Pi.single_eq_of_ne (show j ≠ i by aesop) _

lemma atVertex (v : Fin m → E) (i : Fin m) :
    interpolate v (Pi.single i 1) = v i := by
  simp [interpolate, Pi.single_apply, ite_smul]

lemma hull (v : Fin m → E) (s : Finset (Fin m)) :
    interpolate v '' simplexOn s = convexHull ℝ (v '' (s : Set (Fin m))) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hs : ∑ i ∈ s, x i = 1 :=
      (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hx.2 i hi)).trans hx.1.2
    unfold interpolate
    rw [← Finset.sum_subset (Finset.subset_univ s)
      (show ∀ i ∈ Finset.univ, i ∉ s → x i • v i = 0 from
        fun i _ hi => by rw [hx.2 i hi, zero_smul])]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1.1 i) hs
      (fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
  · apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨_, vertex s hi, atVertex v i⟩
    have hc : Convex ℝ (simplexOn s) := by
      intro x hx y hy a b ha hb hab
      refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
      simp [hx.2 i hi, hy.2 i hi]
    apply hc.is_linear_image
    constructor
    · intro x y
      simp [interpolate, add_smul, Finset.sum_add_distrib]
    · intro a x
      simp [interpolate, Finset.smul_sum, mul_smul]

lemma cont (v : Fin m → E) : Continuous (interpolate v) := by
  unfold interpolate
  fun_prop

lemma approx {d : ℕ} (D : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → E)
    (U : Set E) (ε : ℝ) (hD : IsCompact D) (hU : IsOpen U) (he : 0 < ε)
    (hf : ContinuousOn f D) (hu : MapsTo f D U) :
    ∃ δ : ℝ, 0 < δ ∧
        ∀ {k : ℕ} (v : Fin k → (Fin d → ℝ)) (F : Finset (Finset (Fin k))),
        let S := ⋃ s ∈ F, simplexOn s
        MapsTo (interpolate v) S D →
        (∀ s ∈ F, ∀ x ∈ simplexOn s, ∀ i ∈ s, dist (v i) (interpolate v x) < δ) →
        Continuous (interpolate (f ∘ v)) ∧
        (interpolate (f ∘ v) '' S =
          ⋃ s ∈ F, convexHull ℝ ((f ∘ v) '' (s : Set (Fin k)))) ∧
        ContinuousOn (deform f v) (Icc (0 : ℝ) 1 ×ˢ S) ∧
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ S,
          dist (deform f v p) (f (interpolate v p.2)) < ε ∧ deform f v p ∈ U) ∧
        (∀ x, f (interpolate v x) = interpolate (f ∘ v) x →
          ∀ t : ℝ, deform f v (t, x) = f (interpolate v x)) := by
  obtain ⟨r, hr, hsub⟩ := (hD.image_of_continuousOn hf).exists_cthickening_subset_open
    hU hu.image_subset
  have hp := lt_min he hr
  obtain ⟨δ, hd, hc⟩ := Metric.uniformContinuousOn_iff.mp
    (hD.uniformContinuousOn_of_continuous hf) _ hp
  refine ⟨δ, hd, ?_⟩
  intro k v F S hv hmesh
  refine ⟨cont _, ?_, ?_, ?_, ?_⟩
  · simp only [S, image_iUnion, hull]
  · have h : ContinuousOn (fun p : ℝ × (Fin k → ℝ) => f (interpolate v p.2))
        (Icc (0 : ℝ) 1 ×ˢ S) :=
      hf.comp ((cont v).comp continuous_snd).continuousOn (fun _ h => hv h.2)
    exact (continuous_const.sub continuous_fst).continuousOn.smul h |>.add
      (continuous_fst.smul ((cont (f ∘ v)).comp continuous_snd)).continuousOn
  · intro p h
    have hx := hv h.2
    obtain ⟨s, hs, hps⟩ := mem_iUnion₂.mp h.2
    let y := f (interpolate v p.2)
    have hball : interpolate (f ∘ v) p.2 ∈ Metric.ball y (min ε r) := by
      apply (show convexHull ℝ ((f ∘ v) '' (s : Set (Fin k))) ⊆ Metric.ball y (min ε r) from
        convexHull_min ?_ (convex_ball y _))
      · rw [← hull]
        exact ⟨_, hps, rfl⟩
      · rintro _ ⟨i, hi, rfl⟩
        have hvi := hv (mem_iUnion₂.mpr ⟨s, hs, vertex s hi⟩)
        rw [atVertex] at hvi
        exact hc _ hvi _ hx (hmesh s hs _ hps i hi)
    have hb : deform f v p ∈ Metric.ball y (min ε r) :=
      convex_ball y _ (Metric.mem_ball_self hp) hball (sub_nonneg.mpr h.1.2) h.1.1
        (sub_add_cancel _ _)
    obtain ⟨h1, h2⟩ := lt_min_iff.mp (Metric.mem_ball.mp hb)
    exact ⟨h1, hsub (Metric.mem_cthickening_of_dist_le _ y r _ ⟨_, hx, rfl⟩ h2.le)⟩
  · intro x h t
    simp only [deform, ← h, ← add_smul, sub_add_cancel, one_smul]

open Real

noncomputable def wave (t : unitInterval) : ℝ :=
  (t : ℝ) * cos ((t : ℝ)⁻¹ * π)

lemma waveBound (t : unitInterval) : |wave t| ≤ (t : ℝ) := by
  rw [wave, abs_mul, abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right t.property.1 (abs_cos_le_one _)

lemma waveCont : Continuous wave := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases ht : (t : ℝ) = 0
  · have hw : wave t = 0 := by simp [wave, ht]
    rw [ContinuousAt, hw, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun u : unitInterval => (u : ℝ)) (fun _ => dist_nonneg)
      (fun u => ?_) ?_
    · simpa [Real.dist_eq] using waveBound u
    · simpa only [ht] using (continuous_subtype_val.tendsto t)
  · unfold wave
    fun_prop (disch := assumption)

noncomputable def path : C(unitInterval, ℝ × ℝ) :=
  ⟨fun t => (wave t, (t : ℝ) * wave t), waveCont.prodMk (continuous_subtype_val.mul waveCont)⟩

lemma start : path 0 = 0 := by
  ext <;> simp [path, wave]

lemma finish : path 0 ≠ path 1 := by
  simp [path, wave]

lemma bound : range path ⊆ Metric.ball (path 0) 2 ∪ Metric.ball (path 1) 2 := by
  rintro _ ⟨t, rfl⟩
  left
  rw [start, Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  have h := (waveBound t).trans t.property.2
  change ‖wave t‖ < 2 ∧ ‖(t : ℝ) * wave t‖ < 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg t.property.1]
  exact ⟨by linarith, by nlinarith [t.property.2, abs_nonneg (wave t)]⟩

noncomputable def ratio (p : ℝ × ℝ) := p.1 / p.2

lemma regular {p : ℝ × ℝ} (hp : p ∈ range path) (hn : p ≠ 0) :
    p.2 ≠ 0 ∧ cos (ratio p * π) ≠ 0 := by
  obtain ⟨t, rfl⟩ := hp
  have hw : wave t ≠ 0 := by
    intro h
    apply hn
    ext <;> simp [path, h]
  obtain ⟨ht, hc⟩ := mul_ne_zero_iff.mp hw
  change (t : ℝ) * wave t ≠ 0 ∧ cos (wave t / ((t : ℝ) * wave t) * π) ≠ 0
  rw [show wave t / ((t : ℝ) * wave t) = (t : ℝ)⁻¹ by field_simp]
  exact ⟨mul_ne_zero ht hw, hc⟩

lemma samples (n : ℕ) : ∃ p : range path, p.val ≠ 0 ∧ ratio p.val = (n : ℝ) + 1 := by
  let t : unitInterval := ⟨((n : ℝ) + 1)⁻¹, by
    constructor
    · positivity
    · exact inv_le_one_of_one_le₀ (by simp)⟩
  have ht : (t : ℝ) ≠ 0 := by dsimp [t]; positivity
  have hi : (t : ℝ)⁻¹ = (n : ℝ) + 1 := inv_inv _
  have hw : wave t ≠ 0 := by
    rw [wave, hi, ← Nat.cast_succ, cos_nat_mul_pi]
    exact mul_ne_zero ht (pow_ne_zero _ (by norm_num))
  refine ⟨⟨path t, t, rfl⟩, fun h => hw (congrArg Prod.fst h), ?_⟩
  change wave t / ((t : ℝ) * wave t) = _
  rw [← hi]
  field_simp

lemma separate {m : ℕ} {S : Set (Fin m → ℝ)} (e : range path ≃ₜ S)
    (z : range path) (hz : z.val = 0)
    (T : Set (Fin m → ℝ)) (ht : Convex ℝ T) (hs : T ⊆ S) (ho : (e z).val ∉ T)
    {p q : range path} (hp : (e p).val ∈ T) (hq : (e q).val ∈ T)
    {i j : ℕ} (hi : ratio p.val = (i : ℝ) + 1) (hj : ratio q.val = (j : ℝ) + 1)
    (hij : i < j) : False := by
  let g : T → range path := fun x => e.symm ⟨x.val, hs x.property⟩
  have cg : Continuous g := e.symm.continuous.comp
    (continuous_subtype_val.subtype_mk (fun x => hs x.property))
  have hg (x : T) : (g x).val ≠ 0 := by
    intro h
    have he : g x = z := Subtype.ext (h.trans hz.symm)
    apply ho
    rw [← he]
    simpa [g] using x.property
  have cr : Continuous (fun x : T => ratio (g x).val) :=
    (continuous_subtype_val.comp cg).fst.div (continuous_subtype_val.comp cg).snd
      (fun x => (regular (g x).property (hg x)).1)
  letI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp ht.isPreconnected
  obtain ⟨x, hx⟩ := intermediate_value_univ (⟨_, hp⟩ : T) (⟨_, hq⟩ : T) cr
    (show (1 : ℝ) / 2 + ((i + 1 : ℕ) : ℝ) ∈ _ from by
      change _ ∈ Icc (ratio (e.symm (e p)).val) (ratio (e.symm (e q)).val)
      simp only [mem_Icc, Homeomorph.symm_apply_apply, hi, hj, Nat.cast_add, Nat.cast_one]
      have h : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      constructor <;> linarith)
  apply (regular (g x).property (hg x)).2
  change ratio (g x).val = _ at hx
  rw [hx, add_mul, show 1 / 2 * π = π / 2 by ring,
    cos_add_nat_mul_pi, cos_pi_div_two, mul_zero]

lemma obstruction : ¬ IsFinitePolyhedron (range path) := by
  classical
  rintro ⟨m, K, hK, ⟨e⟩⟩
  let z : range path := ⟨path 0, 0, rfl⟩
  choose p hn hr using samples
  letI : Finite K.faces := hK.to_subtype
  let side (i : Fin m) (b : Bool) : Set (Fin m → ℝ) :=
    if b then {x | x i < (e z).val i} else {x | (e z).val i < x i}
  let piece (a : K.faces × Fin m × Bool) :=
    convexHull ℝ (a.1.val : Set (Fin m → ℝ)) ∩ side a.2.1 a.2.2
  have cover (n : ℕ) : ∃ a, (e (p n)).val ∈ piece a := by
    obtain ⟨s, hs, hx⟩ := K.mem_space_iff.mp (e (p n)).property
    have hne : (e (p n)).val ≠ (e z).val := by
      intro h
      have he := e.injective (Subtype.ext h)
      apply hn n
      rw [he]
      exact start
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨(⟨s, hs⟩, i, true), hx, h⟩
    · exact ⟨(⟨s, hs⟩, i, false), hx, h⟩
  choose a ha using cover
  have diff (i j : ℕ) (hij : i < j) (he : a i = a j) : False := by
    apply separate e z start (piece (a j)) _ _ _ (he ▸ ha i) (ha j) (hr i) (hr j) hij
    · apply (convex_convexHull ℝ _).inter
      have hl : IsLinearMap ℝ (fun x : Fin m → ℝ => x (a j).2.1) :=
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      unfold side
      split
      · exact convex_halfSpace_lt hl _
      · exact convex_halfSpace_gt hl _
    · exact fun x hx => K.mem_space_iff.mpr ⟨_, (a j).1.property, hx.1⟩
    · intro h
      have h' := h.2
      unfold side at h'
      split at h' <;> exact lt_irrefl ((e z).val (a j).2.1) h'
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite a
  exact (lt_or_gt_of_ne hne).elim (fun h => diff i j h he) (fun h => diff j i h he.symm)

end Approx352243

open Approx352243

theorem OMA.solution : type_of% @OMA.S_mo_352243.main := by
  constructor
  · intro E inst norm d D f U ε
    exact approx D f U ε
  · exact ⟨path, finish, bound, obstruction⟩
