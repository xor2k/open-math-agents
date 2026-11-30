import OMAStatements.S_mo_268729
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
Order probabilities of three independent real random variables:
characterization via finite discrete distributions on at most 21 ranked atoms,
proved by reducing each marginal to at most 7 points using finite-dimensional
barycenter membership in the convex hull and Carathéodory's theorem.
-/

namespace Mo268729Proof

open MeasureTheory
open OMA.S_mo_268729
open scoped Classical

private lemma measurableSet_orderEvent (pi : Ranking) :
    MeasurableSet (orderEvent pi) := by
  have hopen : IsOpen (orderEvent pi) :=
    (isOpen_lt (continuous_apply (pi 0)) (continuous_apply (pi 1))).inter
      (isOpen_lt (continuous_apply (pi 1)) (continuous_apply (pi 2)))
  exact hopen.measurableSet

private noncomputable def discMeas {m : ℕ} (w pt : Fin m → ℝ) : Measure ℝ :=
  ∑ j : Fin m, ENNReal.ofReal (w j) • Measure.dirac (pt j)

private lemma isProbabilityMeasure_discMeas {m : ℕ} {w pt : Fin m → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin m, w j = 1) :
    IsProbabilityMeasure (discMeas w pt) := by
  constructor
  simp only [discMeas, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw0 j), hw1, ENNReal.ofReal_one]

private lemma measure_pi_discMeas {m : ℕ} {w pt : Fin 3 → Fin m → ℝ}
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j : Fin m, w i j = 1) :
    Measure.pi (fun i => discMeas (w i) (pt i)) =
      ∑ a : Fin 3 → Fin m,
        (∏ i : Fin 3, ENNReal.ofReal (w i (a i))) • Measure.dirac (fun i => pt i (a i)) := by
  have : ∀ i, IsProbabilityMeasure (discMeas (w i) (pt i)) :=
    fun i => isProbabilityMeasure_discMeas (hw0 i) (hw1 i)
  refine Measure.pi_eq (μ := fun i => discMeas (w i) (pt i)) fun s hs => ?_
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ a : Fin 3 → Fin m,
      (Set.univ.pi s).indicator (1 : (Fin 3 → ℝ) → ENNReal) (fun i => pt i (a i)) =
        ∏ i : Fin 3, (s i).indicator (1 : ℝ → ENNReal) (pt i (a i)) := by
    intro a
    by_cases h : (fun i => pt i (a i)) ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Set.indicator_of_mem (h i (Set.mem_univ i))]
      rfl
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_univ_pi, not_forall] at h
      rcases h with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Set.indicator_of_notMem hi]
  simp_rw [hind, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => ENNReal.ofReal (w i j) * (s i).indicator 1 (pt i j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [discMeas, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (hs i)]

private lemma measure_pi_discMeas_orderEvent {m : ℕ} {w pt : Fin 3 → Fin m → ℝ}
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j : Fin m, w i j = 1) (pi : Ranking) :
    Measure.pi (fun i => discMeas (w i) (pt i)) (orderEvent pi) =
      ENNReal.ofReal (∑ a : Fin 3 → Fin m,
        if pt (pi 0) (a (pi 0)) < pt (pi 1) (a (pi 1)) ∧
           pt (pi 1) (a (pi 1)) < pt (pi 2) (a (pi 2)) then
          ∏ i : Fin 3, w i (a i)
        else 0) := by
  rw [measure_pi_discMeas hw0 hw1, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_orderEvent pi)]
  have hterm : ∀ a : Fin 3 → Fin m,
      (∏ i : Fin 3, ENNReal.ofReal (w i (a i))) *
        (orderEvent pi).indicator (1 : (Fin 3 → ℝ) → ENNReal) (fun i => pt i (a i)) =
        ENNReal.ofReal (if pt (pi 0) (a (pi 0)) < pt (pi 1) (a (pi 1)) ∧
            pt (pi 1) (a (pi 1)) < pt (pi 2) (a (pi 2)) then
          ∏ i : Fin 3, w i (a i) else 0) := by
    intro a
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hw0 i (a i))]
    by_cases h : pt (pi 0) (a (pi 0)) < pt (pi 1) (a (pi 1)) ∧
        pt (pi 1) (a (pi 1)) < pt (pi 2) (a (pi 2))
    · have hm : (fun i => pt i (a i)) ∈ orderEvent pi := h
      rw [Set.indicator_of_mem hm, if_pos h]
      simp
    · have hm : (fun i => pt i (a i)) ∉ orderEvent pi := h
      rw [Set.indicator_of_notMem hm, if_neg h]
      simp
  simp_rw [hterm]
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro a _
  split_ifs
  · exact Finset.prod_nonneg fun i _ => hw0 i (a i)
  · exact le_rfl

private abbrev E := Ranking → ℝ

private lemma integral_mem_convexHull_aux {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {F : ℝ → E} (hF : Integrable F ν) :
    ∀ k : ℕ, ∀ s : Set E, (∀ᵐ x ∂ν, F x ∈ s) → Module.finrank ℝ (vectorSpan ℝ s) ≤ k →
      ∫ x, F x ∂ν ∈ convexHull ℝ s := by
  intro k
  induction k with
  | zero =>
    intro s hFs hdim
    have hne : s.Nonempty := by
      rcases hFs.exists with ⟨x, hx⟩
      exact ⟨F x, hx⟩
    rcases hne with ⟨p₀, hp₀⟩
    have hbot : vectorSpan ℝ s = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hdim)
    have hconst : ∀ᵐ x ∂ν, F x = p₀ := by
      refine hFs.mono fun x hx => ?_
      have hv : F x -ᵥ p₀ ∈ vectorSpan ℝ s := vsub_mem_vectorSpan ℝ hx hp₀
      rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
      exact hv
    rw [integral_congr_ae hconst, integral_const]
    simp only [probReal_univ, one_smul]
    exact subset_convexHull ℝ s hp₀
  | succ k ih =>
    intro s hFs hdim
    have hne : s.Nonempty := by
      rcases hFs.exists with ⟨x, hx⟩
      exact ⟨F x, hx⟩
    rcases hne with ⟨p₀, hp₀⟩
    let m : E := ∫ x, F x ∂ν
    have hm_aff : m ∈ affineSpan ℝ s := by
      have hconv : Convex ℝ (affineSpan ℝ s : Set E) := (affineSpan ℝ s).convex
      have hclosed : IsClosed (affineSpan ℝ s : Set E) := by
        have hsub : (affineSpan ℝ s : Set E) =
            (fun y : E => y - p₀) ⁻¹' (vectorSpan ℝ s : Set E) := by
          ext y
          simp only [SetLike.mem_coe, Set.mem_preimage]
          rw [← vsub_eq_sub, ← direction_affineSpan (k := ℝ) (s := s)]
          constructor
          · intro hy
            exact AffineSubspace.vsub_mem_direction hy (subset_affineSpan ℝ s hp₀)
          · intro hy
            have := AffineSubspace.vadd_mem_of_mem_direction hy (subset_affineSpan ℝ s hp₀)
            simpa [vsub_vadd] using this
        rw [hsub]
        exact (vectorSpan ℝ s).closed_of_finiteDimensional.preimage (continuous_sub_right p₀)
      exact hconv.integral_mem hclosed (hFs.mono fun _ hx => subset_affineSpan ℝ s hx) hF
    by_contra hmC
    let V : Submodule ℝ E := vectorSpan ℝ s
    let C' : Set V := {v : V | p₀ + (v : E) ∈ convexHull ℝ s}
    have hC'_conv : Convex ℝ C' := by
      intro u hu v hv a b ha hb hab
      change p₀ + (a • (u : E) + b • (v : E)) ∈ convexHull ℝ s
      have heq : p₀ + (a • (u : E) + b • (v : E)) =
          a • (p₀ + (u : E)) + b • (p₀ + (v : E)) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      rw [heq]
      exact (convex_convexHull ℝ s) hu hv ha hb hab
    have h0C' : (0 : V) ∈ C' := by
      change p₀ + (0 : E) ∈ convexHull ℝ s
      rw [add_zero]
      exact subset_convexHull ℝ s hp₀
    have hC'_span : affineSpan ℝ C' = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_mem : (v : E) ∈ V := v.2
      have hspan : (vectorSpan ℝ C').map V.subtype = V := by
        refine le_antisymm ?_ ?_
        · intro w hw
          rcases Submodule.mem_map.mp hw with ⟨u, _, rfl⟩
          exact u.2
        · change (Submodule.span ℝ (s -ᵥ s)) ≤ _
          rw [Submodule.span_le]
          rintro w ⟨x, hx, y, hy, rfl⟩
          have hxV : x - p₀ ∈ V := vsub_mem_vectorSpan ℝ hx hp₀
          have hyV : y - p₀ ∈ V := vsub_mem_vectorSpan ℝ hy hp₀
          let ux : V := ⟨x - p₀, hxV⟩
          let uy : V := ⟨y - p₀, hyV⟩
          have hux : ux ∈ C' := by
            change p₀ + (x - p₀) ∈ convexHull ℝ s
            rw [add_sub_cancel]
            exact subset_convexHull ℝ s hx
          have huy : uy ∈ C' := by
            change p₀ + (y - p₀) ∈ convexHull ℝ s
            rw [add_sub_cancel]
            exact subset_convexHull ℝ s hy
          refine Submodule.mem_map.mpr ⟨ux -ᵥ uy, vsub_mem_vectorSpan ℝ hux huy, ?_⟩
          simp [ux, uy, vsub_eq_sub]
      have hv_vec : v ∈ vectorSpan ℝ C' := by
        have hv1 : (v : E) ∈ (vectorSpan ℝ C').map V.subtype := hspan.symm ▸ hv_mem
        rcases Submodule.mem_map.mp hv1 with ⟨u, hu, huv⟩
        have : u = v := Subtype.ext huv
        exact this ▸ hu
      have hmem : v -ᵥ (0 : V) ∈ (affineSpan ℝ C').direction := by
        simpa [direction_affineSpan] using hv_vec
      simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ C' h0C')
    have hint_ne : (interior C').Nonempty :=
      (hC'_conv.interior_nonempty_iff_affineSpan_eq_top).mpr hC'_span
    rcases hint_ne with ⟨v₀, hv₀⟩
    have hm_dir : m - p₀ ∈ V := by
      change m - p₀ ∈ vectorSpan ℝ s
      rw [← vsub_eq_sub, ← direction_affineSpan (k := ℝ) (s := s)]
      exact AffineSubspace.vsub_mem_direction hm_aff (subset_affineSpan ℝ s hp₀)
    let m' : V := ⟨m - p₀, hm_dir⟩
    have hm'_not : m' ∉ C' := by
      intro hmem
      change p₀ + (m - p₀) ∈ convexHull ℝ s at hmem
      rw [add_sub_cancel] at hmem
      exact hmC hmem
    have hm'_not_int : m' ∉ interior C' := fun hmem => hm'_not (interior_subset hmem)
    obtain ⟨f, hf⟩ := _root_.geometric_hahn_banach_open_point hC'_conv.interior isOpen_interior hm'_not_int
    have hf_le : ∀ v ∈ C', f v ≤ f m' := by
      intro v hv
      by_contra hlt
      push Not at hlt
      have hv₀_lt : f v₀ < f m' := hf v₀ hv₀
      let t : ℝ := (f v - f m') / (2 * (f v - f v₀))
      have hden : 0 < 2 * (f v - f v₀) := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hden
      have ht1 : t < 1 := by
        rw [div_lt_one hden]
        linarith
      have hcomb : (1 - t) • v + t • v₀ ∈ interior C' :=
        hC'_conv.combo_self_interior_mem_interior hv hv₀ (by linarith) ht0 (by ring)
      have hflt := hf _ hcomb
      simp only [map_add, map_smul, smul_eq_mul] at hflt
      have hcalc : (1 - t) * f v + t * f v₀ = f v - t * (f v - f v₀) := by ring
      have ht_mul : t * (f v - f v₀) = (f v - f m') / 2 := by
        dsimp [t]
        have hne : f v - f v₀ ≠ 0 := by linarith
        field_simp
      linarith
    obtain ⟨L₀, hL₀⟩ := f.toLinearMap.exists_extend
    let L : E →L[ℝ] ℝ := L₀.toContinuousLinearMap
    have hLV : ∀ v : V, L (v : E) = f v := fun v => by
      have hcomp : L₀ (V.subtype v) = (L₀.comp V.subtype) v := rfl
      change L₀ (V.subtype v) = f v
      rw [hcomp, hL₀]
      rfl
    have hLy_le : ∀ y ∈ s, L y ≤ L m := by
      intro y hy
      have hyV : y - p₀ ∈ V := vsub_mem_vectorSpan ℝ hy hp₀
      let y' : V := ⟨y - p₀, hyV⟩
      have hy' : y' ∈ C' := by
        change p₀ + (y - p₀) ∈ convexHull ℝ s
        rw [add_sub_cancel]
        exact subset_convexHull ℝ s hy
      have h1 : L (y - p₀) ≤ L (m - p₀) := by
        change L (y' : E) ≤ L (m' : E)
        rw [hLV, hLV]
        exact hf_le y' hy'
      simp only [map_sub] at h1
      linarith
    have hnonneg : ∀ᵐ x ∂ν, 0 ≤ L m - L (F x) :=
      hFs.mono fun x hx => sub_nonneg.mpr (hLy_le (F x) hx)
    have hint_zero : ∫ x, (L m - L (F x)) ∂ν = 0 := by
      rw [integral_sub (integrable_const _) (L.integrable_comp hF), integral_const,
        probReal_univ, one_smul, L.integral_comp_comm hF]
      exact sub_self _
    have hLF_eq : ∀ᵐ x ∂ν, L (F x) = L m := by
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg
        ((integrable_const _).sub (L.integrable_comp hF))).mp hint_zero
      exact hae.mono fun x hx => by
        simp only [Pi.zero_apply] at hx
        linarith
    let s₁ : Set E := s ∩ {y : E | L y = L m}
    have hFs₁ : ∀ᵐ x ∂ν, F x ∈ s₁ := hFs.and hLF_eq
    have hlt_sub : vectorSpan ℝ s₁ < V := by
      refine lt_of_le_of_ne ?_ ?_
      · exact vectorSpan_mono ℝ Set.inter_subset_left
      · intro heq
        have hw₀ : (v₀ : E) - (m' : E) ∈ V := V.sub_mem v₀.2 m'.2
        have hw₀_span : (v₀ : E) - (m' : E) ∈ vectorSpan ℝ s₁ := heq.symm ▸ hw₀
        have hker : vectorSpan ℝ s₁ ≤ LinearMap.ker L.toLinearMap := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro w ⟨x, ⟨_, hxL⟩, y, ⟨_, hyL⟩, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
            vsub_eq_sub, map_sub]
          rw [hxL, hyL, sub_self]
        have hL0 : L ((v₀ : E) - (m' : E)) = 0 := hker hw₀_span
        rw [map_sub, hLV, hLV] at hL0
        linarith [hf v₀ hv₀]
    have hdim₁ : Module.finrank ℝ (vectorSpan ℝ s₁) ≤ k :=
      Nat.le_of_lt_succ (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt_sub) hdim)
    exact hmC (convexHull_mono Set.inter_subset_left (ih s₁ hFs₁ hdim₁))

private lemma integral_mem_convexHull {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {F : ℝ → E} (hF : Integrable F ν) :
    ∫ x, F x ∂ν ∈ convexHull ℝ (Set.range F) :=
  integral_mem_convexHull_aux hF (Module.finrank ℝ (vectorSpan ℝ (Set.range F)))
    (Set.range F) (Filter.Eventually.of_forall fun x => ⟨x, rfl⟩) le_rfl

private lemma finrank_E : Module.finrank ℝ E = 6 := by
  have h1 : Module.finrank ℝ E = Fintype.card Ranking := by
    simp [E, Module.finrank_fintype_fun_eq_card]
  rw [h1, Fintype.card_perm, Fintype.card_fin]
  decide

private lemma measure_pi_update_eq_lintegral {μ : Fin 3 → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (i₀ : Fin 3) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (pi : Ranking) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i₀
    let A := e.symm ⁻¹' orderEvent pi
    let μ_rest : Measure (Fin 2 → ℝ) := Measure.pi (fun j => μ (i₀.succAbove j))
    Measure.pi (Function.update μ i₀ ν) (orderEvent pi) =
      ∫⁻ x, μ_rest (Prod.mk x ⁻¹' A) ∂ν := by
  intro e A μ_rest
  let μ' := Function.update μ i₀ ν
  have : ∀ i, IsProbabilityMeasure (μ' i) := fun i => by
    by_cases hi : i = i₀
    · subst hi; simp [μ']; infer_instance
    · simp [μ', Function.update_of_ne hi]; infer_instance
  have hrest : (fun j : Fin 2 => μ' (i₀.succAbove j)) = fun j => μ (i₀.succAbove j) := by
    funext j
    exact Function.update_of_ne (Fin.succAbove_ne i₀ j) ν μ
  have hmp : MeasurePreserving e (Measure.pi μ') (ν.prod μ_rest) := by
    have h : MeasurePreserving e (Measure.pi μ')
        ((μ' i₀).prod (Measure.pi fun j => μ' (i₀.succAbove j))) :=
      measurePreserving_piFinSuccAbove μ' i₀
    have hi₀ : μ' i₀ = ν := Function.update_self i₀ ν μ
    rwa [hi₀, hrest] at h
  have hA : MeasurableSet A :=
    e.symm.measurable (measurableSet_orderEvent pi)
  have hmap : Measure.pi μ' (orderEvent pi) = (ν.prod μ_rest) A := by
    have h1 : Measure.map e (Measure.pi μ') = ν.prod μ_rest := hmp.map_eq
    rw [← h1, Measure.map_apply e.measurable hA]
    congr 1
    ext x
    simp [A]
  rw [hmap, Measure.prod_apply hA]

private lemma reduce_marginal {μ : Fin 3 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (i₀ : Fin 3) :
    ∃ (S : Finset ℝ) (c : ℝ → ℝ),
      S.card ≤ 7 ∧ (∀ r, 0 ≤ c r) ∧ (∑ r ∈ S, c r = 1) ∧
      ∃ μ' : Measure ℝ,
        μ' = ∑ r ∈ S, ENNReal.ofReal (c r) • Measure.dirac r ∧
        IsProbabilityMeasure μ' ∧
        ∀ pi : Ranking, Measure.pi (Function.update μ i₀ μ') (orderEvent pi) =
          Measure.pi μ (orderEvent pi) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i₀
  let μ_rest : Measure (Fin 2 → ℝ) := Measure.pi (fun j => μ (i₀.succAbove j))
  have : IsProbabilityMeasure μ_rest := Measure.pi.instIsProbabilityMeasure _
  let A : Ranking → Set (ℝ × (Fin 2 → ℝ)) := fun pi => e.symm ⁻¹' orderEvent pi
  have hA : ∀ pi, MeasurableSet (A pi) := fun pi =>
    e.symm.measurable (measurableSet_orderEvent pi)
  let g : Ranking → ℝ → ENNReal := fun pi x => μ_rest (Prod.mk x ⁻¹' A pi)
  have hg_meas : ∀ pi, Measurable (g pi) := fun pi =>
    measurable_measure_prodMk_left (hA pi)
  have hg_le : ∀ pi x, g pi x ≤ 1 := fun pi x => by
    calc g pi x ≤ μ_rest Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  let F : ℝ → E := fun x pi => (g pi x).toReal
  have hF_meas : Measurable F :=
    measurable_pi_lambda _ fun pi => (hg_meas pi).ennreal_toReal
  have hF_nonneg : ∀ x pi, 0 ≤ F x pi := fun _ _ => ENNReal.toReal_nonneg
  have hF_le : ∀ x, ‖F x‖ ≤ 1 := fun x => by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro pi
    rw [Real.norm_of_nonneg (hF_nonneg x pi)]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg_le pi x)
  have hF_int : Integrable F (μ i₀) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hF_le)
  have hofReal_F : ∀ pi x, ENNReal.ofReal (F x pi) = g pi x := fun pi x =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hg_le pi x))
  have hm_conv : ∫ x, F x ∂(μ i₀) ∈ convexHull ℝ (Set.range F) :=
    integral_mem_convexHull hF_int
  obtain ⟨ι, hιfin, z, w, hz_range, hz_ind, hw_pos, hw_sum, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hm_conv
  have hcard : Fintype.card ι ≤ 7 := by
    have h1 := hz_ind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le _
    rw [finrank_E] at h2
    exact le_trans h1 (Nat.add_le_add_right h2 1)
  have hx_exists : ∀ k : ι, ∃ r : ℝ, F r = z k := fun k => hz_range ⟨k, rfl⟩
  let x : ι → ℝ := fun k => (hx_exists k).choose
  have hx_spec : ∀ k : ι, F (x k) = z k := fun k => (hx_exists k).choose_spec
  have hx_inj : Function.Injective x := by
    intro k₁ k₂ h12
    apply hz_ind.injective
    rw [← hx_spec k₁, ← hx_spec k₂, h12]
  let S : Finset ℝ := Finset.univ.image x
  have hS_card : S.card ≤ 7 := le_trans Finset.card_image_le (by simpa using hcard)
  let c : ℝ → ℝ := fun r => if h : ∃ k : ι, x k = r then w h.choose else 0
  have hc_nonneg : ∀ r, 0 ≤ c r := fun r => by
    dsimp [c]
    split_ifs with h
    · exact (hw_pos _).le
    · exact le_rfl
  have hc_x : ∀ k : ι, c (x k) = w k := fun k => by
    dsimp [c]
    have hex : ∃ k' : ι, x k' = x k := ⟨k, rfl⟩
    rw [dif_pos hex]
    congr 1
    exact hx_inj hex.choose_spec
  have hc_sum : ∑ r ∈ S, c r = 1 := by
    rw [Finset.sum_image (fun a _ b _ hab => hx_inj hab)]
    simp_rw [hc_x]
    exact hw_sum
  let μ' : Measure ℝ := ∑ r ∈ S, ENNReal.ofReal (c r) • Measure.dirac r
  have hμ'_prob : IsProbabilityMeasure μ' := by
    constructor
    simp only [μ', Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => hc_nonneg r), hc_sum, ENNReal.ofReal_one]
  refine ⟨S, c, hS_card, hc_nonneg, hc_sum, μ', rfl, hμ'_prob, fun pi => ?_⟩
  have hupd_eq : Measure.pi (Function.update μ i₀ μ') (orderEvent pi) =
      ∫⁻ r, g pi r ∂μ' := measure_pi_update_eq_lintegral i₀ μ' pi
  have horig_eq : Measure.pi μ (orderEvent pi) = ∫⁻ r, g pi r ∂(μ i₀) := by
    have h := measure_pi_update_eq_lintegral (μ := μ) i₀ (μ i₀) pi
    rw [Function.update_eq_self] at h
    exact h
  rw [hupd_eq, horig_eq]
  have hlhs : ∫⁻ r, g pi r ∂μ' = ENNReal.ofReal ((∫ r, F r ∂(μ i₀)) pi) := by
    simp only [μ']
    rw [lintegral_finsetSum_measure]
    simp_rw [lintegral_smul_measure, smul_eq_mul]
    rw [Finset.sum_congr rfl fun r _ => by rw [lintegral_dirac' _ (hg_meas pi)]]
    rw [Finset.sum_image (fun a _ b _ hab => hx_inj hab)]
    simp_rw [hc_x, ← hofReal_F pi]
    have hprod : ∀ k : ι, ENNReal.ofReal (w k) * ENNReal.ofReal (F (x k) pi) =
        ENNReal.ofReal (w k * F (x k) pi) := fun k =>
      (ENNReal.ofReal_mul (hw_pos k).le).symm
    simp_rw [hprod]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hw_pos k).le (hF_nonneg _ _))]
    congr 1
    have happly := congrFun hw_eq pi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hx_spec] at happly
    exact happly
  have hrhs : ∫⁻ r, g pi r ∂(μ i₀) = ENNReal.ofReal ((∫ r, F r ∂(μ i₀)) pi) := by
    have hproj : (∫ r, F r ∂(μ i₀)) pi = ∫ r, F r pi ∂(μ i₀) := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ranking => ℝ) pi).integral_comp_comm hF_int
      exact hp.symm
    rw [hproj]
    have hFi : Integrable (fun r => F r pi) (μ i₀) :=
      Integrable.of_bound ((measurable_pi_apply pi).comp hF_meas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun r => by
          rw [Real.norm_of_nonneg (hF_nonneg r pi)]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg_le pi r))
    simp_rw [← hofReal_F pi]
    rw [← ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall fun r => hF_nonneg r pi)]
  rw [hlhs, hrhs]

theorem solution : type_of% @OMA.S_mo_268729.main := by
  intro p hp0 hp1
  constructor
  · rintro ⟨μ₀, hμ₀_prob, hμ₀_eq⟩
    have hμ₀_prob' : ∀ i, IsProbabilityMeasure (μ₀ i) := hμ₀_prob
    obtain ⟨S0, c0, hS0_card, hc0_0, hc0_1, μ0', hμ0'_eq, hμ0'_prob, hμ0'_pi⟩ :=
      reduce_marginal (μ := μ₀) 0
    let μ₁ := Function.update μ₀ 0 μ0'
    have : ∀ i, IsProbabilityMeasure (μ₁ i) := fun i => by
      by_cases hi : i = 0
      · subst hi; simp [μ₁]; exact hμ0'_prob
      · simp [μ₁, Function.update_of_ne hi]; exact hμ₀_prob i
    obtain ⟨S1, c1, hS1_card, hc1_0, hc1_1, μ1', hμ1'_eq, hμ1'_prob, hμ1'_pi⟩ :=
      reduce_marginal (μ := μ₁) 1
    let μ₂ := Function.update μ₁ 1 μ1'
    have : ∀ i, IsProbabilityMeasure (μ₂ i) := fun i => by
      by_cases hi : i = 1
      · subst hi; simp [μ₂]; exact hμ1'_prob
      · simp [μ₂, Function.update_of_ne hi]; infer_instance
    obtain ⟨S2, c2, hS2_card, hc2_0, hc2_1, μ2', hμ2'_eq, hμ2'_prob, hμ2'_pi⟩ :=
      reduce_marginal (μ := μ₂) 2
    let μ₃ := Function.update μ₂ 2 μ2'
    have hμ₃_pi : ∀ pi : Ranking, Measure.pi μ₃ (orderEvent pi) = ENNReal.ofReal (p pi) := by
      intro pi
      rw [hμ2'_pi, hμ1'_pi, hμ0'_pi, hμ₀_eq]
    let S : Fin 3 → Finset ℝ := ![S0, S1, S2]
    let c : Fin 3 → ℝ → ℝ := ![c0, c1, c2]
    have hS_card : ∀ i : Fin 3, (S i).card ≤ 7 := fun i => by
      fin_cases i <;> assumption
    have hc_0 : ∀ i : Fin 3, ∀ r, 0 ≤ c i r := fun i => by
      fin_cases i <;> assumption
    have hc_1 : ∀ i : Fin 3, ∑ r ∈ S i, c i r = 1 := fun i => by
      fin_cases i <;> assumption
    have hμ₃_eq : ∀ i : Fin 3, μ₃ i = ∑ r ∈ S i, ENNReal.ofReal (c i r) • Measure.dirac r := by
      intro i
      fin_cases i
      · simp [μ₃, μ₂, μ₁, S, c, hμ0'_eq]
      · simp [μ₃, μ₂, S, c, hμ1'_eq]
      · simp [μ₃, S, c, hμ2'_eq]
    let U : Finset ℝ := S 0 ∪ S 1 ∪ S 2
    have hU_card : U.card ≤ 21 := by
      calc U.card ≤ (S 0 ∪ S 1).card + (S 2).card := Finset.card_union_le _ _
        _ ≤ (S 0).card + (S 1).card + (S 2).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 7 + 7 + 7 := add_le_add (add_le_add (hS_card 0) (hS_card 1)) (hS_card 2)
        _ = 21 := rfl
    have hSU : ∀ i : Fin 3, S i ⊆ U := fun i => by
      fin_cases i
      · exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
      · exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
      · exact Finset.subset_union_right
    have hU_pos : 0 < U.card := by
      have hne : (S 0).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        have := hc_1 0
        simp [h0] at this
      obtain ⟨r₀, hr₀⟩ := hne
      exact Finset.card_pos.mpr ⟨r₀, hSU 0 hr₀⟩
    let e : Fin U.card ≃o U := U.orderIsoOfFin rfl
    let pt : Fin 21 → ℝ := fun j => if h : j.1 < U.card then (e ⟨j.1, h⟩ : ℝ) else 0
    let w : Fin 3 → Fin 21 → ℝ := fun i j =>
      if h : j.1 < U.card then
        if (e ⟨j.1, h⟩ : ℝ) ∈ S i then c i (e ⟨j.1, h⟩ : ℝ) else 0
      else 0
    have hw0 : ∀ i j, 0 ≤ w i j := fun i j => by
      dsimp [w]
      split_ifs
      · exact hc_0 i _
      · exact le_rfl
      · exact le_rfl
    have hw1 : ∀ i, ∑ j : Fin 21, w i j = 1 := fun i => by
      let f_U : U → ℝ := fun x => if (x : ℝ) ∈ S i then c i (x : ℝ) else 0
      have h1 : ∑ j : Fin 21, w i j = ∑ k : Fin U.card, f_U (e k) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 21))
          (fun j => j.1 < U.card)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin 21 => ¬ j.1 < U.card), w i j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [w, hj]
        rw [hzero, add_zero]
        refine Finset.sum_nbij' (fun j => if h : j.1 < U.card then ⟨j.1, h⟩ else ⟨0, hU_pos⟩)
          (fun k => ⟨k.1, Nat.lt_of_lt_of_le k.2 hU_card⟩) ?_ ?_ ?_ ?_ ?_
        · intro j _
          simp
        · intro k _
          simp [Finset.mem_filter]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          ext
          simp [hj]
        · intro k _
          ext
          simp
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [w, f_U, hj]
      rw [h1]
      rw [Fintype.sum_equiv e.toEquiv (fun k => f_U (e k)) f_U (fun _ => rfl)]
      rw [Finset.univ_eq_attach, Finset.sum_attach U (fun r => if r ∈ S i then c i r else 0)]
      rw [← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hSU i)]
      exact hc_1 i
    have hμ₃_disc : ∀ i : Fin 3, μ₃ i = discMeas (w i) pt := fun i => by
      rw [hμ₃_eq i]
      dsimp [discMeas]
      let g_U : U → Measure ℝ := fun x =>
        (if (x : ℝ) ∈ S i then ENNReal.ofReal (c i (x : ℝ)) else 0) • Measure.dirac (x : ℝ)
      have h1 : ∑ j : Fin 21, ENNReal.ofReal (w i j) • Measure.dirac (pt j) =
          ∑ k : Fin U.card, g_U (e k) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 21))
          (fun j => j.1 < U.card)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin 21 => ¬ j.1 < U.card),
            ENNReal.ofReal (w i j) • Measure.dirac (pt j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [w, hj]
        rw [hzero, add_zero]
        refine Finset.sum_nbij' (fun j => if h : j.1 < U.card then ⟨j.1, h⟩ else ⟨0, hU_pos⟩)
          (fun k => ⟨k.1, Nat.lt_of_lt_of_le k.2 hU_card⟩) ?_ ?_ ?_ ?_ ?_
        · intro j _; simp
        · intro k _; simp [Finset.mem_filter]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          ext; simp [hj]
        · intro k _; ext; simp
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [w, pt, g_U, dif_pos hj]
          split_ifs <;> simp
      rw [h1, Fintype.sum_equiv e.toEquiv (fun k => g_U (e k)) g_U (fun _ => rfl)]
      rw [Finset.univ_eq_attach, Finset.sum_attach U (fun r =>
        (if r ∈ S i then ENNReal.ofReal (c i r) else 0) • Measure.dirac r)]
      have hsplit : ∀ r ∈ U,
          (if r ∈ S i then ENNReal.ofReal (c i r) else 0) • Measure.dirac r =
            if r ∈ S i then ENNReal.ofReal (c i r) • Measure.dirac r else 0 := fun r _ => by
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hSU i)]
    refine ⟨w, hw0, hw1, fun pi => ?_⟩
    have hmeas : Measure.pi μ₃ (orderEvent pi) =
        Measure.pi (fun i => discMeas (w i) pt) (orderEvent pi) := by
      have hpi : Measure.pi μ₃ = Measure.pi (fun i => discMeas (w i) pt) :=
        congrArg Measure.pi (funext hμ₃_disc)
      rw [hpi]
    have h3 := hμ₃_pi pi
    rw [hmeas, measure_pi_discMeas_orderEvent hw0 hw1 pi] at h3
    have hpoly_eq : (∑ a : Fin 3 → Fin 21,
        if pt (a (pi 0)) < pt (a (pi 1)) ∧ pt (a (pi 1)) < pt (a (pi 2)) then
          ∏ i : Fin 3, w i (a i) else 0) = orderingPolynomial w pi := by
      unfold orderingPolynomial
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hlt : ∀ i : Fin 3, (a i).1 < U.card
      · have h01 : pt (a (pi 0)) < pt (a (pi 1)) ↔ a (pi 0) < a (pi 1) := by
          simp only [pt, dif_pos (hlt _)]
          rw [Subtype.coe_lt_coe, e.lt_iff_lt, Fin.mk_lt_mk]
          rfl
        have h12 : pt (a (pi 1)) < pt (a (pi 2)) ↔ a (pi 1) < a (pi 2) := by
          simp only [pt, dif_pos (hlt _)]
          rw [Subtype.coe_lt_coe, e.lt_iff_lt, Fin.mk_lt_mk]
          rfl
        simp only [h01, h12]
      · simp only [not_forall] at hlt
        rcases hlt with ⟨i₀, hi₀⟩
        have hprod0 : ∏ i : Fin 3, w i (a i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [w, hi₀]
        simp [hprod0]
    have hofReal : ENNReal.ofReal (orderingPolynomial w pi) = ENNReal.ofReal (p pi) := by
      rw [← hpoly_eq]
      exact h3
    have hpoly_nonneg : 0 ≤ orderingPolynomial w pi := by
      unfold orderingPolynomial
      refine Finset.sum_nonneg fun a _ => ?_
      split_ifs
      · exact Finset.prod_nonneg fun i _ => hw0 i (a i)
      · exact le_rfl
    exact (ENNReal.ofReal_eq_ofReal_iff hpoly_nonneg (hp0 pi)).mp hofReal
  · rintro ⟨w, hw0, hw1, hpoly⟩
    let pt : Fin 21 → ℝ := fun j => (j.1 : ℝ)
    refine ⟨fun i => discMeas (w i) pt,
      fun i => isProbabilityMeasure_discMeas (hw0 i) (hw1 i), fun pi => ?_⟩
    rw [measure_pi_discMeas_orderEvent hw0 hw1 pi, ← hpoly pi]
    congr 1
    unfold orderingPolynomial
    refine Finset.sum_congr rfl fun a _ => ?_
    have h01 : pt (a (pi 0)) < pt (a (pi 1)) ↔ a (pi 0) < a (pi 1) := by
      dsimp [pt]
      rw [Nat.cast_lt]
      rfl
    have h12 : pt (a (pi 1)) < pt (a (pi 2)) ↔ a (pi 1) < a (pi 2) := by
      dsimp [pt]
      rw [Nat.cast_lt]
      rfl
    simp only [h01, h12]

end Mo268729Proof

theorem OMA.solution : type_of% @OMA.S_mo_268729.main :=
  Mo268729Proof.solution
