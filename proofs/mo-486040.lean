import OMAStatements.S_mo_486040
open OMA.S_mo_486040
open Set
open Metric

lemma oma_extend {X : Type*} [MetricSpace X] [CompactSpace X]
    (G : ∀ x y : X, ∃ c : unitInterval → X, IsConstantSpeedGeodesic x y c)
    {a b : ℝ} {S : Set ℝ} (hS : IsCompact S) (ha : a ∈ S) (hb : b ∈ S)
    (f : ℝ → X) (hf : ContinuousOn f S) :
    ∃ F : ℝ → X, ContinuousOn F (Icc a b) ∧ EqOn F f (S ∩ Icc a b) := by
  classical
  choose c hc using G
  let L (t : ℝ) := sSup (S ∩ Iic t)
  let R (t : ℝ) := sInf (S ∩ Ici t)
  have lh (t : ℝ) (ht : t ∈ Icc a b) : IsGreatest (S ∩ Iic t) (L t) := by
    have H := hS.inter_right (isClosed_Iic : IsClosed (Iic t))
    have N : (S ∩ Iic t).Nonempty := ⟨a, ha, ht.1⟩
    exact ⟨H.sSup_mem N, fun z hz => le_csSup H.bddAbove hz⟩
  have rh (t : ℝ) (ht : t ∈ Icc a b) : IsLeast (S ∩ Ici t) (R t) := by
    have H := hS.inter_right (isClosed_Ici : IsClosed (Ici t))
    have N : (S ∩ Ici t).Nonempty := ⟨b, hb, ht.2⟩
    exact ⟨H.sInf_mem N, fun z hz => csInf_le H.bddBelow hz⟩
  let p (t : ℝ) : unitInterval :=
    ⟨max 0 (min 1 ((t - L t) / (R t - L t))),
      le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  have hp (t : ℝ) (ht : t ∈ Icc a b) (h : L t < R t) :
      (p t : ℝ) = (t - L t) / (R t - L t) := by
    dsimp [p]
    rw [min_eq_right ((div_le_one (sub_pos.mpr h)).2 (sub_le_sub_right (rh t ht).1.2 _)),
      max_eq_right (div_nonneg (sub_nonneg.mpr (lh t ht).1.2) (sub_nonneg.mpr h.le))]
  let F (t : ℝ) := c (f (L t)) (f (R t)) (p t)
  have hF (t : ℝ) (ht : t ∈ Icc a b) (hs : t ∈ S) : F t = f t := by
    have hl : L t = t := le_antisymm (lh t ht).1.2 ((lh t ht).2 ⟨hs, show t ∈ Iic t by change t ≤ t; exact le_rfl⟩)
    have hr : R t = t := le_antisymm ((rh t ht).2 ⟨hs, show t ∈ Ici t by change t ≤ t; exact le_rfl⟩) (rh t ht).1.2
    have h := (hc (f t) (f t)).2.2 (p t) 0
    rw [(hc (f t) (f t)).1] at h
    simpa [F, hl, hr] using h
  have bound (t : ℝ) (ht : t ∈ Icc a b) (h : L t < R t) :
      dist (F t) (f (L t)) = ((t - L t) / (R t - L t)) * dist (f (L t)) (f (R t)) ∧
      dist (F t) (f (R t)) = ((R t - t) / (R t - L t)) * dist (f (L t)) (f (R t)) := by
    have h₀ := (hc (f (L t)) (f (R t))).2.2 (p t) 0
    have h₁ := (hc (f (L t)) (f (R t))).2.2 (p t) 1
    rw [(hc (f (L t)) (f (R t))).1] at h₀
    rw [(hc (f (L t)) (f (R t))).2.1] at h₁
    change dist (F t) (f (L t)) = _ at h₀
    change dist (F t) (f (R t)) = _ at h₁
    simp only [Subtype.dist_eq, Real.dist_eq, (show ((0 : unitInterval) : ℝ) = 0 from rfl),
      (show ((1 : unitInterval) : ℝ) = 1 from rfl),
      sub_zero, hp t ht h] at h₀ h₁
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (lh t ht).1.2) (sub_nonneg.mpr h.le))] at h₀
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one (sub_pos.mpr h)).2
      (sub_le_sub_right (rh t ht).1.2 _)))] at h₁
    refine ⟨h₀, h₁.trans (congrArg (fun z => z * dist (f (L t)) (f (R t))) ?_)⟩
    field_simp [ne_of_gt (sub_pos.mpr h)] <;> ring
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp (isCompact_univ : IsCompact (univ : Set X)).isBounded
  have hD' (x y : X) : dist x y ≤ max D 1 :=
    (hD (x := x) (y := y) (mem_univ _) (mem_univ _)).trans (le_max_left ..)
  refine ⟨F, Metric.continuousOn_iff.mpr ?_, fun t ht => hF t ht.2 ht.1⟩
  intro s hs ε hε
  by_cases h : s ∈ S
  · have U := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hf)
    obtain ⟨δ, hδ, hU⟩ := U (ε / 2) (by positivity)
    let d := min δ (ε / 2 * δ / max D 1)
    have hDpos : 0 < max D 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
    have hd : 0 < d := lt_min hδ (by positivity)
    refine ⟨d, hd, ?_⟩
    intro t ht hst
    have H : |t - s| < d := by simpa [Real.dist_eq] using hst
    have hds : |t - s| < δ := H.trans_le (min_le_left ..)
    have hsmall : |t - s| * max D 1 < ε / 2 * δ :=
      (lt_div_iff₀ hDpos).mp (H.trans_le (min_le_right ..))
    rw [hF s hs h]
    by_cases hts : t ∈ S
    · rw [hF t ht hts]
      exact (hU t hts s h (by simpa [Real.dist_eq] using hds)).trans (by linarith)
    have hl := (lh t ht).1
    have hr := (rh t ht).1
    have hgap : L t < R t := by
      exact lt_of_le_of_lt hl.2 (lt_of_le_of_ne hr.2 (fun e => hts (e.symm ▸ hr.1)))
    have hh := bound t ht hgap
    have small (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ |t - s|) (hqr : q ≤ R t - L t) :
        (q / (R t - L t)) * dist (f (L t)) (f (R t)) < ε / 2 := by
      by_cases hg : R t - L t < δ
      · have hh' : dist (f (L t)) (f (R t)) < ε / 2 := hU (L t) hl.1 (R t) hr.1 (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hgap.le)]
          linarith)
        exact (mul_le_of_le_one_left dist_nonneg ((div_le_one (sub_pos.mpr hgap)).2 hqr)).trans_lt hh'
      · rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.mpr hgap)]
        exact (mul_le_mul hq' (hD' _ _) dist_nonneg (abs_nonneg _)).trans_lt
          (hsmall.trans_le (mul_le_mul_of_nonneg_left (le_of_not_gt hg) (by positivity)))
    by_cases htt : s ≤ t
    · have hsl : s ≤ L t := (lh t ht).2 ⟨h, htt⟩
      have h₁ : dist (F t) (f (L t)) < ε / 2 := by
        rw [hh.1]
        apply small _ (sub_nonneg.mpr hl.2)
        · rw [abs_of_nonneg (sub_nonneg.mpr htt)]
          linarith
        · linarith [show t ≤ R t from hr.2]
      have h₂ : dist (f (L t)) (f s) < ε / 2 := hU (L t) hl.1 s h (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsl)]
        rw [abs_of_nonneg (sub_nonneg.mpr htt)] at hds
        linarith [show L t ≤ t from hl.2])
      linarith [dist_triangle (F t) (f (L t)) (f s)]
    · have htt' := le_of_not_ge htt
      have hsr : R t ≤ s := (rh t ht).2 ⟨h, htt'⟩
      have h₁ : dist (F t) (f (R t)) < ε / 2 := by
        rw [hh.2]
        apply small _ (sub_nonneg.mpr hr.2)
        · rw [abs_of_nonpos (sub_nonpos.mpr htt')]
          linarith
        · linarith [show L t ≤ t from hl.2]
      have h₂ : dist (f (R t)) (f s) < ε / 2 := hU (R t) hr.1 s h (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsr)]
        rw [abs_of_nonpos (sub_nonpos.mpr htt')] at hds
        linarith [show t ≤ R t from hr.2])
      linarith [dist_triangle (F t) (f (R t)) (f s)]
  · have hl := (lh s hs).1
    have hr := (rh s hs).1
    have hl' : L s < s := lt_of_le_of_ne hl.2 (fun e => h (e ▸ hl.1))
    have hr' : s < R s := lt_of_le_of_ne hr.2 (fun e => h (e.symm ▸ hr.1))
    have gap (z : ℝ) (hz : z ∈ S) : z ≤ L s ∨ R s ≤ z := by
      by_cases hz' : z ≤ s
      · exact Or.inl ((lh s hs).2 ⟨hz, hz'⟩)
      · exact Or.inr ((rh s hs).2 ⟨hz, le_of_not_ge hz'⟩)
    let P (t : ℝ) : unitInterval :=
      ⟨max 0 (min 1 ((t - L s) / (R s - L s))),
        le_max_left .., max_le zero_le_one (min_le_left ..)⟩
    have hP : Continuous P := Continuous.subtype_mk (by fun_prop) _
    have hc' : Continuous (c (f (L s)) (f (R s))) := by
      apply (LipschitzWith.of_dist_le_mul (K := nndist (f (L s)) (f (R s))) ?_).continuous
      intro x y
      rw [(hc (f (L s)) (f (R s))).2.2, mul_comm]
      rfl
    obtain ⟨d, hd, hU⟩ := Metric.continuousAt_iff.mp (hc'.comp hP).continuousAt ε hε
    refine ⟨min d (min (s - L s) (R s - s)), lt_min hd (lt_min (sub_pos.mpr hl') (sub_pos.mpr hr')), ?_⟩
    intro t ht hst
    have hdt : dist t s < min d (min (s - L s) (R s - s)) := by
      simpa [dist_comm] using hst
    have habs : |t - s| < min (s - L s) (R s - s) := by
      exact (by simpa [Real.dist_eq] using hdt.trans_le (min_le_right d _))
    have hlt : L s < t := by
      have := (abs_lt.mp (habs.trans_le (min_le_left ..))).1
      linarith
    have htr : t < R s := by
      have := (abs_lt.mp (habs.trans_le (min_le_right ..))).2
      linarith
    have hLt : L t = L s := le_antisymm
      ((gap _ (lh t ht).1.1).resolve_right (not_le_of_gt ((lh t ht).1.2.trans_lt htr)))
      ((lh t ht).2 ⟨hl.1, hlt.le⟩)
    have hRt : R t = R s := le_antisymm ((rh t ht).2 ⟨hr.1, htr.le⟩)
      ((gap _ (rh t ht).1.1).resolve_left (not_le_of_gt (hlt.trans_le (rh t ht).1.2)))
    simpa [F, p, P, hLt, hRt] using hU (hdt.trans_le (min_le_left d _))
lemma oma_curve {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (G : ∀ x y : X, ∃ c : unitInterval → X, IsConstantSpeedGeodesic x y c)
    {n : ℕ} (hn : 1 < n) (x : Fin n → X) :
    ∃ F : ℝ → X, ContinuousOn F (Icc 0 ((n - 1 : ℕ) : ℝ)) ∧
      (∀ i, F (i.val : ℝ) = x i) ∧
      (∀ y : X, ∃ t ∈ Icc 0 ((n - 1 : ℕ) : ℝ), F t = y) := by
  classical
  obtain ⟨g, hgc, hg⟩ := exists_nat_bool_continuous_surjective_of_compact X
  let B : ℝ := ((n - 1 : ℕ) : ℝ)
  let v (i : Fin n) : ℝ := i.val
  let A (t : ℝ) := (t + 1) / 3
  let C := A '' cantorSet
  let V := range v
  have hc : IsCompact C := isCompact_cantorSet.image (by fun_prop)
  have vf : V.Finite := finite_range _
  have Hv : ∀ i, v i ∈ Icc 0 B := by
    intro i
    exact ⟨by dsimp [v]; positivity, by
      dsimp [v, B]
      exact_mod_cast (show i.val ≤ n - 1 by omega)⟩
  have hB : 1 ≤ B := by dsimp [B]; exact_mod_cast (show 1 ≤ n - 1 by omega)
  have cv {t : ℝ} (ht : t ∈ C) : 0 < t ∧ t < 1 := by
    obtain ⟨u, hu, rfl⟩ := ht
    have hu' := cantorSet_subset_unitInterval hu
    change 0 ≤ u ∧ u ≤ 1 at hu'
    dsimp [A]
    constructor <;> linarith [hu'.1, hu'.2]
  have cval (t : C) : 3 * (t : ℝ) - 1 ∈ cantorSet := by
    obtain ⟨u, hu, htu⟩ := t.property
    change A u = (t : ℝ) at htu
    rwa [show 3 * (t : ℝ) - 1 = u by dsimp [A] at htu; linarith]
  have vn (i : Fin n) : 3 * v i - 1 ∉ cantorSet := by
    intro h
    have hm : v i ∈ C := ⟨_, h, by dsimp [A]; ring⟩
    have hi := cv hm
    by_cases hz : i.val = 0
    · simpa [v, hz] using hi.1
    · have h₁ : 1 ≤ v i := by
        dsimp [v]
        exact_mod_cast (show 1 ≤ i.val by omega)
      exact (not_lt_of_ge h₁) hi.2
  have vi : Function.Injective v := by
    intro i j h
    apply Fin.ext
    dsimp [v] at h
    exact_mod_cast h
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let f (t : ℝ) : X :=
    if h : 3 * t - 1 ∈ cantorSet then g (cantorSetHomeomorphNatToBool ⟨_, h⟩)
    else x (Function.invFun v t)
  have hfv (i : Fin n) : f (v i) = x i := by
    simp [f, vn, Function.leftInverse_invFun vi i]
  have hfC : ContinuousOn f C := by
    rw [continuousOn_iff_continuous_domRestrict]
    let m (t : C) : cantorSet := ⟨_, cval t⟩
    have hm : Continuous m := Continuous.subtype_mk (by fun_prop) _
    have hcomp := hgc.comp (cantorSetHomeomorphNatToBool.continuous.comp hm)
    apply hcomp.congr
    intro t
    simp [Set.domRestrict, Function.comp_def, f, cval t, m]
  have hfV : ContinuousOn f V := vf.continuousOn f
  have hf : ContinuousOn f (C ∪ V) := by
    exact ContinuousOn.union_of_isClosed hfC hfV hc.isClosed vf.isClosed
  let z : Fin n := ⟨0, by omega⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  have hz : v z = 0 := by simp [v, z]
  have hl : v l = B := rfl
  obtain ⟨F, hF, hEq⟩ := oma_extend G (hc.union vf.isCompact)
    (show (0 : ℝ) ∈ C ∪ V from Or.inr ⟨z, hz⟩)
    (show B ∈ C ∪ V from Or.inr ⟨l, hl⟩) f hf
  refine ⟨F, hF, fun i => (hEq ⟨Or.inr (mem_range_self i), Hv i⟩).trans (hfv i), ?_⟩
  intro y
  obtain ⟨u, hu⟩ := hg y
  let t := A (cantorSetHomeomorphNatToBool.symm u)
  have ht : t ∈ C := ⟨_, (cantorSetHomeomorphNatToBool.symm u).property, rfl⟩
  have hb : t ∈ Icc 0 B := ⟨(cv ht).1.le, ((cv ht).2.le).trans hB⟩
  refine ⟨t, hb, (hEq ⟨Or.inl ht, hb⟩).trans ?_⟩
  have htu : 3 * t - 1 = (cantorSetHomeomorphNatToBool.symm u : ℝ) := by
    dsimp [t, A]
    ring
  have hm : 3 * t - 1 ∈ cantorSet := by
    rw [htu]
    exact (cantorSetHomeomorphNatToBool.symm u).property
  have he : (⟨3 * t - 1, hm⟩ : cantorSet) = cantorSetHomeomorphNatToBool.symm u :=
    Subtype.ext htu
  simpa only [f, dif_pos hm, he, Homeomorph.apply_symm_apply] using hu
lemma oma_tile_single {X : Type*} [MetricSpace X] :
    AdmitsTiling X 1 ↔ Finite X := by
  classical
  have hw (w : stdSimplex ℝ (Fin 1)) : w = vertex 0 := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa [vertex, Fin.sum_univ_one] using w.property.2
  constructor
  · rintro ⟨η, _, hη, m, tiles, _, hc, _⟩
    apply Finite.of_surjective (fun j => tiles j 0)
    intro a
    obtain ⟨j, w, h⟩ := hc a
    exact ⟨j, (hη (tiles j) 0).symm.trans ((congrArg (fun z => η z (tiles j)) (hw w)).symm.trans h)⟩
  · intro h
    let := Fintype.ofFinite X
    let e := Fintype.equivFin X
    refine ⟨fun _ x => x 0, fun _ => uniformContinuous_const, ?_,
      Fintype.card X, fun j _ => e.symm j, ?_, ?_, ?_⟩
    · intro x i
      rw [show i = 0 from Subsingleton.elim _ _]
    · intro j i k _
      exact Subsingleton.elim _ _
    · intro a
      exact ⟨e a, vertex 0, e.symm_apply_apply a⟩
    · intro j k _
      have hE : {w : stdSimplex ℝ (Fin 1) | ∀ i, 0 < w.val i ∧ w.val i < 1} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w h
        have h₀ := (h 0).2
        rw [hw w] at h₀
        simp [vertex] at h₀
      simp only [hE, image_empty, disjoint_empty]

lemma oma_scores {n : ℕ} (hn : 1 < n) :
    ∃ q : stdSimplex ℝ (Fin n) → ℝ,
      Continuous q ∧ (∀ i, q (vertex i) = (i.val : ℝ)) ∧
      range q = Icc 0 ((n - 1 : ℕ) : ℝ) := by
  let B : ℝ := ((n - 1 : ℕ) : ℝ)
  let q (w : stdSimplex ℝ (Fin n)) : ℝ := ∑ i : Fin n, (i.val : ℝ) * w.val i
  have hq (i : Fin n) : q (vertex i) = (i.val : ℝ) := by
    unfold q
    rw [Finset.sum_eq_single i]
    · simp [vertex]
    · intro j hj hji
      simp [vertex, hji]
    · simp
  refine ⟨q, ?_, hq, le_antisymm ?_ ?_⟩
  · exact continuous_finsetSum _ (fun i _ =>
      continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
  · rintro t ⟨w, rfl⟩
    refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (w.property.1 i)), ?_⟩
    change q w ≤ B
    calc
      q w ≤ ∑ i : Fin n, B * w.val i :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
          (by dsimp [B]; exact_mod_cast (show i.val ≤ n - 1 by omega)) (w.property.1 i))
      _ = B := by rw [← Finset.mul_sum, w.property.2, mul_one]
  · intro t ht
    let z : Fin n := ⟨0, by omega⟩
    let l : Fin n := ⟨n - 1, by omega⟩
    have hB : 0 < B := by dsimp [B]; exact_mod_cast (show 0 < n - 1 by omega)
    let u : ℝ := t / B
    have hu : 0 ≤ u := div_nonneg ht.1 hB.le
    have hu' : u ≤ 1 := (div_le_one hB).mpr ht.2
    let w : stdSimplex ℝ (Fin n) := ⟨(1 - u) • (vertex z).val + u • (vertex l).val,
      convex_stdSimplex ℝ (Fin n) (vertex z).property (vertex l).property
        (sub_nonneg.mpr hu') hu (by ring)⟩
    refine ⟨w, ?_⟩
    calc
      q w = (1 - u) * q (vertex z) + u * q (vertex l) := by
        simp only [q, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = t := by
        rw [hq, hq]
        simp only [z, l, Nat.cast_zero, mul_zero, zero_add]
        exact div_mul_cancel₀ t hB.ne'

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_486040.main := by
  classical
  intro X _ _ _ n hn G
  by_cases h : n = 1
  · subst n
    simpa using (oma_tile_single (X := X))
  simp only [if_neg h]
  constructor
  · rintro ⟨η, hη, hv, m, tiles, hi, hc, hd⟩
    obtain ⟨a⟩ := (inferInstance : Nonempty X)
    obtain ⟨j, w, hw⟩ := hc a
    exact ⟨⟨tiles j, hi j⟩⟩
  · rintro ⟨e⟩
    have hn' : 1 < n := by omega
    obtain ⟨q, hq, hqv, hqr⟩ := oma_scores hn'
    have G' (x y : X) : ∃ c : unitInterval → X, IsConstantSpeedGeodesic x y c :=
      (G x y).exists
    have H (x : Fin n → X) : ∃ η : stdSimplex ℝ (Fin n) → X,
        UniformContinuous η ∧ (∀ i, η (vertex i) = x i) ∧ Function.Surjective η := by
      obtain ⟨F, hF, hFx, hFs⟩ := oma_curve G' hn' x
      have hqm : MapsTo q univ (Icc 0 ((n - 1 : ℕ) : ℝ)) := by
        intro w _
        rw [← hqr]
        exact mem_range_self w
      refine ⟨F ∘ q, ?_, fun i => by simp [hqv, hFx], ?_⟩
      · let : CompactSpace (stdSimplex ℝ (Fin n)) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin n))
        exact CompactSpace.uniformContinuous_of_continuous
          (hF.comp_continuous hq (fun w => hqm (mem_univ w)))
      · intro a
        obtain ⟨t, ht, hta⟩ := hFs a
        rw [← hqr] at ht
        obtain ⟨w, rfl⟩ := ht
        exact ⟨w, hta⟩
    choose η hη hv hs using H
    refine ⟨fun w x => η x w, hη, hv, 1, fun _ => e, fun _ => e.injective, ?_, ?_⟩
    · intro a
      obtain ⟨w, hw⟩ := hs e a
      exact ⟨0, w, hw⟩
    · intro j k hjk
      exact (hjk (Subsingleton.elim _ _)).elim
