import OMAStatements.S_mo_462839
import Mathlib

namespace OMA.P_mo_462839

open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-- Lemma A (proved): the restriction of `g` to the unit interval is Lipschitz. Route: `g` is
holomorphic on the open set `Ω`, hence `C^1`; `deriv g` is bounded on a compact convex
neighbourhood of `[0,1]` inside `Ω`; apply the mean value inequality along the segment. -/
lemma lip_part (Ω : Set ℂ) (g : ℂ → ℂ) (hΩ : IsOpen Ω) (hI : ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ) ∈ Ω)
    (hg : DifferentiableOn ℂ g Ω) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t : ℝ => g (t:ℂ)) (Icc 0 1) := by
  have hd : ContinuousOn (deriv g) Ω := (hg.deriv hΩ).continuousOn
  have hc : ContinuousOn (fun t : ℝ => deriv g (t:ℂ)) (Icc 0 1) :=
    hd.comp Complex.continuous_ofReal.continuousOn (fun t ht => hI t ht)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hder : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => g (t:ℂ)) (deriv g (t:ℂ)) (Icc 0 1) t := by
    intro t ht
    have h1 : DifferentiableAt ℂ g (t:ℂ) := hg.differentiableAt (hΩ.mem_nhds (hI t ht))
    exact (h1.hasDerivAt.comp_ofReal).hasDerivWithinAt
  refine ⟨Real.toNNReal M, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hM hy hx
  calc _ ≤ M * ‖x - y‖ := this
    _ ≤ _ := by gcongr; exact Real.le_coe_toNNReal M

lemma diam_aux (H H' : ℝ → ℝ) (a b c : ℝ)
    (hH : ∀ t ∈ Icc a b, HasDerivAt H (H' t) t) (hH' : ∀ t ∈ Icc a b, c ≤ |H' t|) :
    ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc a b, c * |t2 - t1| ≤ |H t2 - H t1| := by
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → c * (y - x) ≤ |H y - H x| := by
    intro x hx y hy hxy
    rcases hxy.lt_or_eq with hlt | heq
    · have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope H H' hlt
        (fun t ht => (hH t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hH t (hsub (Ioo_subset_Icc_self ht)))
      have hpos : 0 < y - x := by linarith
      have : H y - H x = H' ξ * (y - x) := by
        rw [hξeq]; field_simp
      rw [this, abs_mul, abs_of_pos hpos]
      have := hH' ξ (hsub (Ioo_subset_Icc_self hξ))
      nlinarith
    · subst heq; simp
  intro t1 h1 t2 h2
  rcases le_total t1 t2 with h | h
  · rw [abs_of_nonneg (by linarith)]; exact key t1 h1 t2 h2 h
  · rw [abs_sub_comm t2 t1, abs_of_nonneg (by linarith), abs_sub_comm]
    exact key t2 h2 t1 h1 h

/-- Van der Corput sublevel lemma, phrased with an auxiliary parameter `l` to avoid
fractional powers: if `|D k| ≥ c` on `[a,b]` and `ε ≤ c l^k` then the sublevel set has
measure at most `4^k l`. -/
lemma vdc (k : ℕ) (hk : 1 ≤ k) : ∀ (D : ℕ → ℝ → ℝ) (a b c y ε l : ℝ), 0 < c → 0 < l →
    ε ≤ c * l ^ k → (∀ j < k, ∀ t ∈ Icc a b, HasDerivAt (D j) (D (j+1) t) t) →
    (∀ t ∈ Icc a b, c ≤ |D k t|) →
    volume {t ∈ Icc a b | |D 0 t - y| ≤ ε} ≤ ENNReal.ofReal (4 ^ k * l) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro D a b c y ε l hc hl hε hD hDk
    rcases eq_empty_or_nonempty {t ∈ Icc a b | |D 0 t - y| ≤ ε} with he | ⟨t0, ht0, ht0'⟩
    · rw [he, measure_empty]; exact zero_le
    have hdi := diam_aux (D 0) (D 1) a b c (fun t ht => hD 0 (by norm_num) t ht) hDk
    have hsub : {t ∈ Icc a b | |D 0 t - y| ≤ ε} ⊆ Icc (t0 - 2 * l) (t0 + 2 * l) := by
      rintro t ⟨ht, ht'⟩
      have h1 := hdi t0 ht0 t ht
      have h2 : |D 0 t - D 0 t0| ≤ |D 0 t - y| + |D 0 t0 - y| := by
        rw [abs_sub_comm (D 0 t0) y]; exact abs_sub_le _ _ _
      have h3 : c * |t - t0| ≤ c * (2 * l) := by simp only [pow_one] at hε; linarith
      have h4 : |t - t0| ≤ 2 * l := le_of_mul_le_mul_left h3 hc
      rw [abs_le] at h4
      constructor <;> linarith
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    linarith
  | succ k hk ih =>
    intro D a b c y ε l hc hl hε hD hDk
    set η := c * l with hη
    have hη0 : 0 < η := by positivity
    have hε' : ε ≤ η * l ^ k := by rw [hη, pow_succ] at *; linarith
    have hDk' : ∀ j < k, ∀ t ∈ Icc a b, HasDerivAt (D j) (D (j+1) t) t :=
      fun j hj => hD j (by omega)
    have h4 : (4:ℝ) ^ k * l ≤ 4 ^ (k+1) * l := by
      gcongr
      · norm_num
      · omega
    rcases eq_empty_or_nonempty {t ∈ Icc a b | |D k t| < η} with he | ⟨t0, ht0, ht0'⟩
    · have hall : ∀ t ∈ Icc a b, η ≤ |D k t| := by
        intro t ht
        by_contra hcon
        have : t ∈ {t ∈ Icc a b | |D k t| < η} := ⟨ht, lt_of_not_ge hcon⟩
        rw [he] at this; exact this
      exact (ih D a b η y ε l hη0 hl hε' hDk' hall).trans (ENNReal.ofReal_le_ofReal h4)
    have hdi := diam_aux (D k) (D (k+1)) a b c (fun t ht => hD k (by omega) t ht) hDk
    have hin : ∀ t ∈ Icc a b, |D k t| < η → t ∈ Ioo (t0 - 2 * l) (t0 + 2 * l) := by
      intro t ht htη
      have h1 := hdi t0 ht0 t ht
      have h2 : |D k t - D k t0| ≤ |D k t| + |D k t0| := abs_sub _ _
      have h3 : c * |t - t0| < c * (2 * l) := by linarith
      have h5 : |t - t0| < 2 * l := lt_of_mul_lt_mul_left h3 hc.le
      rw [abs_lt] at h5
      constructor <;> linarith
    have hpiece : ∀ a' b', Icc a' b' ⊆ Icc a b →
        (∀ t ∈ Icc a' b', t ∉ Ioo (t0 - 2 * l) (t0 + 2 * l)) →
        volume {t ∈ Icc a' b' | |D 0 t - y| ≤ ε} ≤ ENNReal.ofReal (4 ^ k * l) := by
      intro a' b' hsub hout
      apply ih D a' b' η y ε l hη0 hl hε' (fun j hj t ht => hDk' j hj t (hsub ht))
      intro t ht
      by_contra hcon
      exact hout t ht (hin t (hsub ht) (lt_of_not_ge hcon))
    have hS : {t ∈ Icc a b | |D 0 t - y| ≤ ε} ⊆ (Ioo (t0 - 2 * l) (t0 + 2 * l) ∪
        {t ∈ Icc a (min b (t0 - 2 * l)) | |D 0 t - y| ≤ ε}) ∪
        {t ∈ Icc (max a (t0 + 2 * l)) b | |D 0 t - y| ≤ ε} := by
      rintro t ⟨ht, ht'⟩
      by_cases hI : t ∈ Ioo (t0 - 2 * l) (t0 + 2 * l)
      · exact Or.inl (Or.inl hI)
      · simp only [mem_Ioo, not_and_or, not_lt] at hI
        rcases hI with hI | hI
        · exact Or.inl (Or.inr ⟨⟨ht.1, le_min ht.2 hI⟩, ht'⟩)
        · exact Or.inr ⟨⟨max_le ht.1 hI, ht.2⟩, ht'⟩
    have hA := hpiece a (min b (t0 - 2 * l)) (Icc_subset_Icc le_rfl (min_le_left _ _))
      (by
        intro t ht hI
        have := ht.2
        have := min_le_right b (t0 - 2 * l)
        exact absurd hI.1 (by linarith))
    have hB := hpiece (max a (t0 + 2 * l)) b (Icc_subset_Icc (le_max_left _ _) le_rfl)
      (by
        intro t ht hI
        have := ht.1
        have := le_max_right a (t0 + 2 * l)
        exact absurd hI.2 (by linarith))
    calc volume {t ∈ Icc a b | |D 0 t - y| ≤ ε}
        ≤ volume (Ioo (t0 - 2 * l) (t0 + 2 * l)) +
          volume {t ∈ Icc a (min b (t0 - 2 * l)) | |D 0 t - y| ≤ ε} +
          volume {t ∈ Icc (max a (t0 + 2 * l)) b | |D 0 t - y| ≤ ε} :=
          (measure_mono hS).trans ((measure_union_le _ _).trans
            (add_le_add_left (measure_union_le _ _) _))
      _ ≤ ENNReal.ofReal (4 * l) + ENNReal.ofReal (4 ^ k * l) +
          ENNReal.ofReal (4 ^ k * l) := by
          gcongr
          rw [Real.volume_Ioo]
          apply ENNReal.ofReal_le_ofReal; linarith
      _ = ENNReal.ofReal (4 * l + 4 ^ k * l + 4 ^ k * l) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (4 ^ (k+1) * l) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (4:ℝ) ≤ 4 ^ k := by
            calc (4:ℝ) = 4 ^ 1 := by norm_num
              _ ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hk
          rw [pow_succ]
          nlinarith

lemma deriv_chain (Ω : Set ℂ) (g : ℂ → ℂ) (hΩ : IsOpen Ω)
    (hI : ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ) ∈ Ω) (hg : DifferentiableOn ℂ g Ω) (s : ℝ) :
    ∀ j : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (iteratedDeriv j (fun x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2))
        (iteratedDeriv (j+1) (fun x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2) t) t := by
  set U : Set ℝ := Complex.ofReal ⁻¹' Ω with hU
  have hUo : IsOpen U := hΩ.preimage Complex.continuous_ofReal
  have hgC : ContDiffOn ℂ ⊤ g Ω := hg.contDiffOn hΩ
  have h1 : ContDiffOn ℝ ⊤ (fun x : ℝ => g (Complex.ofRealCLM x)) U :=
    (hgC.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
      (fun x hx => hx)
  have h2 : ContDiffOn ℝ ⊤ (fun x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2) U :=
    (contDiff_norm_sq ℝ).comp_contDiffOn (h1.sub contDiffOn_const)
  intro j t ht
  have htU : t ∈ U := hI t ht
  have h3 := h2.differentiableOn_iteratedDerivWithin (m := j) (WithTop.coe_lt_top _)
    hUo.uniqueDiffOn
  have h4 : DifferentiableOn ℝ (iteratedDeriv j (fun x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2)) U :=
    h3.congr (fun x hx => (iteratedDerivWithin_of_isOpen hUo hx).symm)
  have h5 := (h4.differentiableAt (hUo.mem_nhds htU)).hasDerivAt
  rwa [← iteratedDeriv_succ] at h5

lemma cover_of_uniform (φ : ℝ → ℝ → ℝ) (N : ℕ) (c η : ℝ) (hc : 0 < c) (hη : 0 < η)
    (P : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧
      ∀ t' ∈ Icc t (t + η) ∩ Icc (0:ℝ) 1, c ≤ |iteratedDeriv k (φ s) t'|) :
    ∃ (N L : ℕ) (c : ℝ), 0 < c ∧ ∀ s ∈ Icc (0:ℝ) 1, ∃ (a b : Fin L → ℝ) (k : Fin L → ℕ),
      Icc (0:ℝ) 1 ⊆ ⋃ i, Icc (a i) (b i) ∧ ∀ i, Icc (a i) (b i) ⊆ Icc (0:ℝ) 1 ∧
        1 ≤ k i ∧ k i ≤ N ∧ ∀ t ∈ Icc (a i) (b i), c ≤ |iteratedDeriv (k i) (φ s) t| := by
  refine ⟨N, ⌈1 / η⌉₊ + 1, c, hc, ?_⟩
  intro s hs
  have P' := P s hs
  choose! kf hkf using P'
  have hN : 1 ≤ N := by
    obtain ⟨h1, h2, _⟩ := hkf 0 ⟨le_rfl, zero_le_one⟩
    omega
  refine ⟨fun i => (i : ℕ) * η, fun i => min (((i : ℕ) + 1) * η) 1,
    fun i => if (i : ℕ) * η ≤ 1 then kf ((i : ℕ) * η) else 1, ?_, ?_⟩
  · intro t ht
    have h0 : 0 ≤ t / η := div_nonneg ht.1 hη.le
    have hfl := Nat.floor_le h0
    have hlt := Nat.lt_floor_add_one (t / η)
    have hi : ⌊t / η⌋₊ < ⌈1 / η⌉₊ + 1 := by
      have : ⌊t / η⌋₊ ≤ ⌈1 / η⌉₊ := by
        apply Nat.floor_le_of_le
        calc t / η ≤ 1 / η := by gcongr; exact ht.2
          _ ≤ ⌈1 / η⌉₊ := Nat.le_ceil _
      omega
    refine mem_iUnion.mpr ⟨⟨⌊t / η⌋₊, hi⟩, ?_, ?_⟩
    · simp only
      rwa [le_div_iff₀ hη] at hfl
    · simp only
      refine le_min ?_ ht.2
      rw [div_lt_iff₀ hη] at hlt
      push_cast
      linarith
  · intro i
    have hsub : Icc ((i : ℕ) * η) (min (((i : ℕ) + 1) * η) 1) ⊆ Icc (0:ℝ) 1 :=
      Icc_subset_Icc (by positivity) (min_le_right _ _)
    refine ⟨hsub, ?_⟩
    simp only
    split_ifs with h
    · have hmem : ((i : ℕ) : ℝ) * η ∈ Icc (0:ℝ) 1 := ⟨by positivity, h⟩
      obtain ⟨h1, h2, h3⟩ := hkf _ hmem
      refine ⟨h1, h2, fun t ht => h3 t ⟨⟨ht.1, ?_⟩, hsub ht⟩⟩
      have := ht.2.trans (min_le_left _ _)
      linarith
    · refine ⟨le_rfl, hN, fun t ht => ?_⟩
      exfalso
      have := ht.1.trans (ht.2.trans (min_le_right _ _))
      exact h this

lemma uniform_of_pointwise (φ : ℝ → ℝ → ℝ)
    (Q : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∃ k : ℕ, 1 ≤ k ∧ iteratedDeriv k (φ s) t ≠ 0)
    (R : ∀ k : ℕ, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (φ p.1) p.2)
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) :
    ∃ (N : ℕ) (c η : ℝ), 0 < c ∧ 0 < η ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧
        ∀ t' ∈ Icc t (t + η) ∩ Icc (0:ℝ) 1, c ≤ |iteratedDeriv k (φ s) t'| := by
  set K : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hO : ∀ i : ℕ × ℕ, ∃ u : Set (ℝ × ℝ), IsOpen u ∧
      (fun p : ℝ × ℝ => |iteratedDeriv (i.1 + 1) (φ p.1) p.2|) ⁻¹'
        Ioi (1 / ((i.2 : ℝ) + 1)) ∩ K = u ∩ K := by
    intro i
    exact continuousOn_iff'.mp (R (i.1 + 1)).abs _ isOpen_Ioi
  choose O hOo hOeq using hO
  have hcov : K ⊆ ⋃ i, O i := by
    rintro ⟨s, t⟩ hp
    obtain ⟨k, hk1, hk⟩ := Q s hp.1 t hp.2
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr hk)
    have hmem : ((s, t) : ℝ × ℝ) ∈
        (fun p : ℝ × ℝ => |iteratedDeriv ((k - 1, m).1 + 1) (φ p.1) p.2|) ⁻¹'
          Ioi (1 / (((k - 1, m) : ℕ × ℕ).2 + 1 : ℝ)) ∩ K := by
      refine ⟨?_, hp⟩
      simp only [mem_preimage, mem_Ioi]
      rw [Nat.sub_add_cancel hk1]
      exact hm
    rw [hOeq] at hmem
    exact mem_iUnion.mpr ⟨_, hmem.1⟩
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover O hOo hcov
  classical
  set U : ℕ × ℕ → Set (ℝ × ℝ) := fun i => if i ∈ T then O i else ∅ with hU
  have hUo : ∀ i, IsOpen (U i) := by
    intro i; simp only [hU]; split_ifs
    · exact hOo i
    · exact isOpen_empty
  have hUcov : K ⊆ ⋃ i, U i := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hT hp)
    exact mem_iUnion.mpr ⟨i, by simp only [hU, if_pos hi]; exact hpi⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hKc hUo hUcov
  set N : ℕ := T.sup Prod.fst with hN
  set M : ℕ := T.sup Prod.snd with hM
  refine ⟨N + 1, 1 / ((M : ℝ) + 1), δ / 2, by positivity, by positivity, ?_⟩
  intro s hs t ht
  obtain ⟨i, hi⟩ := hleb (s, t) ⟨hs, ht⟩
  have hiT : i ∈ T := by
    by_contra hn
    have := hi (Metric.mem_ball_self hδ)
    simp only [hU, if_neg hn] at this
    exact this
  have hUi : U i = O i := by simp only [hU, if_pos hiT]
  refine ⟨i.1 + 1, by omega, by
    have := Finset.le_sup (f := Prod.fst) hiT; omega, ?_⟩
  intro t' ht'
  have hp' : ((s, t') : ℝ × ℝ) ∈ K := ⟨hs, ht'.2⟩
  have hball : ((s, t') : ℝ × ℝ) ∈ Metric.ball (s, t) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    rw [abs_of_nonneg (by linarith [ht'.1.1])]
    apply max_lt hδ
    linarith [ht'.1.2]
  have h1 : ((s, t') : ℝ × ℝ) ∈ O i ∩ K := ⟨hUi ▸ hi hball, hp'⟩
  rw [← hOeq] at h1
  have h2 : 1 / ((i.2 : ℝ) + 1) < |iteratedDeriv (i.1 + 1) (φ s) t'| := h1.1
  have h3 : 1 / ((M : ℝ) + 1) ≤ 1 / ((i.2 : ℝ) + 1) := by
    have : i.2 ≤ M := Finset.le_sup (f := Prod.snd) hiT
    gcongr
  linarith

lemma nd_analytic (Ω : Set ℂ) (g : ℂ → ℂ) (hΩ : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω)
    (s x : ℝ) (hx : (x:ℂ) ∈ Ω) :
    AnalyticAt ℝ (fun y : ℝ => ‖g (y:ℂ) - g (s:ℂ)‖ ^ 2) x := by
  have h1 : AnalyticAt ℂ g (x:ℂ) := hg.analyticAt (hΩ.mem_nhds hx)
  have h2 : AnalyticAt ℝ g (x:ℂ) := h1.restrictScalars
  have h3 : AnalyticAt ℝ (fun y : ℝ => g (y:ℂ) - g (s:ℂ)) x := by
    have hc : AnalyticAt ℝ (fun y : ℝ => (y:ℂ)) x := Complex.ofRealCLM.analyticAt x
    exact (h2.comp hc).sub analyticAt_const
  have hre : AnalyticAt ℝ (fun y : ℝ => (g (y:ℂ) - g (s:ℂ)).re) x :=
    Complex.reCLM.analyticAt _ |>.comp h3
  have him : AnalyticAt ℝ (fun y : ℝ => (g (y:ℂ) - g (s:ℂ)).im) x :=
    Complex.imCLM.analyticAt _ |>.comp h3
  have := (hre.mul hre).add (him.mul him)
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [Complex.sq_norm, Complex.normSq_apply]

lemma nondeg_pointwise (Ω : Set ℂ) (g : ℂ → ℂ) (hΩ : IsOpen Ω)
    (hI : ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ) ∈ Ω) (hg : DifferentiableOn ℂ g Ω)
    (hd : ∀ w ∈ Ω, deriv g w ≠ 0) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∃ k : ℕ, 1 ≤ k ∧
      iteratedDeriv k (fun x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2) t ≠ 0 := by
  intro s hs t ht
  set u : ℝ → ℝ := fun x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2 with hu
  set U : Set ℝ := {x : ℝ | (x:ℂ) ∈ Ω} with hU
  have hUo : IsOpen U := hΩ.preimage Complex.continuous_ofReal
  have hIU : Icc (0:ℝ) 1 ⊆ U := fun x hx => hI x hx
  set J := connectedComponentIn U t with hJ
  have hJo : IsOpen J := hUo.connectedComponentIn
  have hJc : IsPreconnected J := isPreconnected_connectedComponentIn
  have hIJ : Icc (0:ℝ) 1 ⊆ J := isPreconnected_Icc.subset_connectedComponentIn ht hIU
  have hJU : J ⊆ U := connectedComponentIn_subset U t
  set v : ℝ → ℝ := fun x => -u t + u x with hv
  have hvan : AnalyticOnNhd ℝ v J := fun x hx =>
    analyticAt_const.add (nd_analytic Ω g hΩ hg s x (hJU hx))
  by_contra hcon
  push Not at hcon
  have htop : analyticOrderAt v t = ⊤ := by
    cases hn : analyticOrderAt v t with
    | top => rfl
    | coe n =>
      exfalso
      have := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hvan t (hIJ ht))).1 hn
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        apply this.2
        simp [hv]
      · apply this.2
        rw [hv, iteratedDeriv_const_add hpos]
        exact hcon n hpos
  have hev : v =ᶠ[𝓝 t] 0 := analyticOrderAt_eq_top.1 htop
  have heq : EqOn v 0 J :=
    hvan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hJc (hIJ ht) hev
  -- near s, u is constant equal to u s = 0
  have hsJ : s ∈ J := hIJ hs
  have hus : u s = 0 := by simp [hu]
  have hvs : v s = 0 := heq hsJ
  have hut : u t = 0 := by
    simp only [hv, hus] at hvs
    linarith
  have hsU : (s:ℂ) ∈ Ω := hI s hs
  have hgd : HasDerivAt g (deriv g s) (s:ℂ) :=
    (hg.differentiableAt (hΩ.mem_nhds hsU)).hasDerivAt
  have hreal : HasDerivAt (fun y : ℝ => g (y:ℂ)) (deriv g s) s := hgd.comp_ofReal
  have hne := hreal.eventually_ne (c := g (s:ℂ)) (hd _ hsU)
  have hJn : J ∈ 𝓝[≠] s := mem_nhdsWithin_of_mem_nhds (hJo.mem_nhds hsJ)
  obtain ⟨x, hx1, hx2⟩ := (hne.and hJn).exists
  have hvx : v x = 0 := heq hx2
  simp only [hv, hu] at hvx
  apply hx1
  have : ‖g (x:ℂ) - g (s:ℂ)‖ = 0 := by nlinarith [norm_nonneg (g (x:ℂ) - g (s:ℂ))]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

lemma joint_cont (Ω : Set ℂ) (g : ℂ → ℂ) (hΩ : IsOpen Ω)
    (hI : ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ) ∈ Ω) (hg : DifferentiableOn ℂ g Ω) :
    ∀ k : ℕ, ContinuousOn (fun p : ℝ × ℝ =>
      iteratedDeriv k (fun x : ℝ => ‖g (x:ℂ) - g (p.1:ℂ)‖ ^ 2) p.2)
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
  intro k
  set U : Set ℝ := {x : ℝ | (x:ℂ) ∈ Ω} with hUdef
  have hU : IsOpen U := hΩ.preimage Complex.continuous_ofReal
  have hUu : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hIU : Icc (0:ℝ) 1 ⊆ U := fun t ht => hI t ht
  have hh : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x : ℝ => g (x:ℂ)) U := by
    have h1 : ContDiffOn ℝ (k : WithTop ℕ∞) g Ω := (hg.contDiffOn hΩ).restrict_scalars ℝ
    exact h1.comp Complex.ofRealCLM.contDiff.contDiffOn (fun x hx => hx)
  have hR : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x : ℝ => (g (x:ℂ)).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn hh
  have hIm : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x : ℝ => (g (x:ℂ)).im) U :=
    Complex.imCLM.contDiff.comp_contDiffOn hh
  have hS : ContDiffOn ℝ (k : WithTop ℕ∞)
      (fun x : ℝ => (g (x:ℂ)).re ^ 2 + (g (x:ℂ)).im ^ 2) U := (hR.pow 2).add (hIm.pow 2)
  have hgc : ContinuousOn (fun p : ℝ × ℝ => g (p.1:ℂ)) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    hh.continuousOn.comp continuous_fst.continuousOn (fun p hp => hIU hp.1)
  have hgc2 : ContinuousOn (fun p : ℝ × ℝ => g (p.2:ℂ)) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    hh.continuousOn.comp continuous_snd.continuousOn (fun p hp => hIU hp.2)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [iteratedDeriv_zero]
    exact ((hgc2.sub hgc).norm).pow 2
  have key : ∀ c : ℂ, ∀ x ∈ U,
      iteratedDeriv k (fun x : ℝ => ‖g (x:ℂ) - c‖ ^ 2) x =
        iteratedDerivWithin k (fun x : ℝ => (g (x:ℂ)).re ^ 2 + (g (x:ℂ)).im ^ 2) U x
        + (-2 * c.re) * iteratedDerivWithin k (fun x : ℝ => (g (x:ℂ)).re) U x
        + (-2 * c.im) * iteratedDerivWithin k (fun x : ℝ => (g (x:ℂ)).im) U x := by
    intro c x hx
    have hfun : (fun x : ℝ => ‖g (x:ℂ) - c‖ ^ 2) = fun x : ℝ =>
        (c.re ^ 2 + c.im ^ 2) + (((fun x : ℝ => (g (x:ℂ)).re ^ 2 + (g (x:ℂ)).im ^ 2)
          + (fun x : ℝ => (-2 * c.re) * (g (x:ℂ)).re))
          + (fun x : ℝ => (-2 * c.im) * (g (x:ℂ)).im)) x := by
      funext x
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Pi.add_apply, Complex.sub_re, Complex.sub_im]
      ring
    rw [← iteratedDerivWithin_of_isOpen hU hx, hfun, iteratedDerivWithin_const_add hk,
      iteratedDerivWithin_add hx hUu, iteratedDerivWithin_add hx hUu,
      iteratedDerivWithin_const_mul hx hUu, iteratedDerivWithin_const_mul hx hUu]
    · exact hIm x hx
    · exact hR x hx
    · exact hS x hx
    · exact (hR.const_smul (-2 * c.re)) x hx
    · exact (hS.add (hR.const_smul (-2 * c.re))) x hx
    · exact (hIm.const_smul (-2 * c.im)) x hx
  have cS := (hS.continuousOn_iteratedDerivWithin le_rfl hUu).comp
    continuous_snd.continuousOn (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => hIU hp.2)
  have cR := (hR.continuousOn_iteratedDerivWithin le_rfl hUu).comp
    continuous_snd.continuousOn (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => hIU hp.2)
  have cI := (hIm.continuousOn_iteratedDerivWithin le_rfl hUu).comp
    continuous_snd.continuousOn (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => hIU hp.2)
  have cre : ContinuousOn (fun p : ℝ × ℝ => (g (p.1:ℂ)).re) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn hgc
  have cim : ContinuousOn (fun p : ℝ × ℝ => (g (p.1:ℂ)).im) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    Complex.continuous_im.comp_continuousOn hgc
  have cm : ∀ q : ℝ × ℝ, Continuous (fun _ : ℝ × ℝ => (-2:ℝ)) := fun _ => continuous_const
  refine ((cS.add (((cm (0,0)).continuousOn.mul cre).mul cR)).add
    (((cm (0,0)).continuousOn.mul cim).mul cI)).congr ?_
  intro p hp
  exact key _ p.2 (hIU hp.2)

/-- Nondegeneracy cover: proved from `nondeg_pointwise` and `joint_cont` by compactness. -/
lemma nondeg_cover (Ω : Set ℂ) (g : ℂ → ℂ) (hΩ : IsOpen Ω)
    (hI : ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ) ∈ Ω) (hg : DifferentiableOn ℂ g Ω)
    (hd : ∀ w ∈ Ω, deriv g w ≠ 0) :
    ∃ (N L : ℕ) (c : ℝ), 0 < c ∧ ∀ s ∈ Icc (0:ℝ) 1, ∃ (a b : Fin L → ℝ) (k : Fin L → ℕ),
      Icc (0:ℝ) 1 ⊆ ⋃ i, Icc (a i) (b i) ∧ ∀ i, Icc (a i) (b i) ⊆ Icc (0:ℝ) 1 ∧
        1 ≤ k i ∧ k i ≤ N ∧ ∀ t ∈ Icc (a i) (b i),
          c ≤ |iteratedDeriv (k i) (fun x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2) t| := by
  obtain ⟨N, c, η, hc, hη, P⟩ := uniform_of_pointwise
    (fun s x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2) (nondeg_pointwise Ω g hΩ hI hg hd)
    (joint_cont Ω g hΩ hI hg)
  exact cover_of_uniform _ N c η hc hη P

lemma sublevel_sq (Ω : Set ℂ) (g : ℂ → ℂ) (hΩ : IsOpen Ω)
    (hI : ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ) ∈ Ω) (hg : DifferentiableOn ℂ g Ω)
    (hd : ∀ w ∈ Ω, deriv g w ≠ 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ a ε : ℝ, 0 < ε →
      volume {t ∈ Icc (0:ℝ) 1 | |‖g (t:ℂ) - g (s:ℂ)‖ ^ 2 - a| ≤ ε}
        ≤ ENNReal.ofReal (C * ε ^ δ) := by
  obtain ⟨N, L, c, hc, H⟩ := nondeg_cover Ω g hΩ hI hg hd
  set N1 : ℕ := max N 1 with hN1
  have hN1pos : 0 < N1 := by omega
  set δ : ℝ := (N1 : ℝ)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  set B : ℝ := max 1 (L * 4 ^ N1) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨B / c ^ δ, δ, by positivity, hδ0, ?_⟩
  intro s hs y ε hε
  set l : ℝ := (ε / c) ^ δ with hl
  have hl0 : 0 < l := by positivity
  have hCe : B / c ^ δ * ε ^ δ = B * l := by
    rw [hl, Real.div_rpow hε.le hc.le]; ring
  rw [hCe]
  rcases le_or_gt l 1 with hl1 | hl1
  · obtain ⟨a, b, k, hcov, hk⟩ := H s hs
    have hlN : l ^ N1 = ε / c := by
      rw [hl, hδ]; exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
    have hsub : {t ∈ Icc (0:ℝ) 1 | |‖g (t:ℂ) - g (s:ℂ)‖ ^ 2 - y| ≤ ε} ⊆
        ⋃ i, {t ∈ Icc (a i) (b i) | |iteratedDeriv 0
          (fun x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2) t - y| ≤ ε} := by
      rintro t ⟨ht, ht'⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ht)
      exact mem_iUnion.mpr ⟨i, hi, by simpa using ht'⟩
    have hpiece : ∀ i, volume {t ∈ Icc (a i) (b i) | |iteratedDeriv 0
          (fun x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2) t - y| ≤ ε} ≤
          ENNReal.ofReal (4 ^ N1 * l) := by
      intro i
      obtain ⟨hsi, hk1, hkN, hlow⟩ := hk i
      have hkN1 : k i ≤ N1 := le_trans hkN (le_max_left _ _)
      have hε' : ε ≤ c * l ^ (k i) := by
        have : l ^ N1 ≤ l ^ (k i) := pow_le_pow_of_le_one hl0.le hl1 hkN1
        rw [hlN] at this
        rw [div_le_iff₀ hc] at this
        nlinarith
      refine (vdc (k i) hk1 (fun j => iteratedDeriv j
        (fun x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2)) (a i) (b i) c y ε l hc hl0 hε'
        (fun j _ t ht => deriv_chain Ω g hΩ hI hg s j t (hsi ht)) hlow).trans ?_
      apply ENNReal.ofReal_le_ofReal
      gcongr
      · norm_num
    calc volume {t ∈ Icc (0:ℝ) 1 | |‖g (t:ℂ) - g (s:ℂ)‖ ^ 2 - y| ≤ ε}
        ≤ ∑ i, volume {t ∈ Icc (a i) (b i) | |iteratedDeriv 0
          (fun x : ℝ => ‖g (x:ℂ) - g (s:ℂ)‖ ^ 2) t - y| ≤ ε} :=
          (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _i : Fin L, ENNReal.ofReal (4 ^ N1 * l) := Finset.sum_le_sum (fun i _ => hpiece i)
      _ = ENNReal.ofReal (L * (4 ^ N1 * l)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (B * l) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← mul_assoc]
          gcongr
          exact le_max_right _ _
  · calc volume {t ∈ Icc (0:ℝ) 1 | |‖g (t:ℂ) - g (s:ℂ)‖ ^ 2 - y| ≤ ε}
        ≤ volume (Icc (0:ℝ) 1) := measure_mono (fun t ht => ht.1)
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (B * l) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith

lemma annulus_aux (n r ρ : ℝ) (hn : 0 ≤ n) (h1 : r - ρ ≤ n) (h2 : n < r + ρ)
    (hr : 0 < r) (hρ : 0 < ρ) : |n ^ 2 - (r ^ 2 + ρ ^ 2)| ≤ 2 * ρ * (r + ρ) := by
  rw [abs_le]
  constructor
  · rcases le_total ρ r with h | h
    · nlinarith
    · nlinarith
  · nlinarith

lemma sublevel_part (Ω : Set ℂ) (g : ℂ → ℂ) (hΩ : IsOpen Ω)
    (hI : ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ) ∈ Ω) (hg : DifferentiableOn ℂ g Ω)
    (hd : ∀ w ∈ Ω, deriv g w ≠ 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      volume {t ∈ Icc (0:ℝ) 1 | g (t:ℂ) ∈ Metric.ball (g (s:ℂ)) (r + ρ) \
        Metric.ball (g (s:ℂ)) (r - ρ)} ≤ ENNReal.ofReal (C * ρ ^ δ) := by
  obtain ⟨C, δ, hC, hδ, H⟩ := sublevel_sq Ω g hΩ hI hg hd
  have hcont : ContinuousOn (fun t : ℝ => g (t:ℂ)) (Icc (0:ℝ) 1) :=
    hg.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => hI t ht)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set D := 2 * max M 0 with hD
  have hD0 : 0 ≤ D := by positivity
  have hdist : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖g (t:ℂ) - g (s:ℂ)‖ ≤ D := by
    intro s hs t ht
    have h1 := hM t ht
    have h2 := hM s hs
    calc ‖g (t:ℂ) - g (s:ℂ)‖ ≤ ‖g (t:ℂ)‖ + ‖g (s:ℂ)‖ := norm_sub_le _ _
      _ ≤ D := by rw [hD]; linarith [le_max_left M 0]
  set K := C * (2 * (D + 2)) ^ δ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max 1 K, δ, by positivity, hδ, ?_⟩
  intro s hs r ρ hr hρ
  rcases le_or_gt ρ 1 with hρ1 | hρ1
  · rcases le_or_gt r (D + 1) with hrD | hrD
    · have hsub : {t ∈ Icc (0:ℝ) 1 | g (t:ℂ) ∈ Metric.ball (g (s:ℂ)) (r + ρ) \
          Metric.ball (g (s:ℂ)) (r - ρ)} ⊆
          {t ∈ Icc (0:ℝ) 1 | |‖g (t:ℂ) - g (s:ℂ)‖ ^ 2 - (r ^ 2 + ρ ^ 2)| ≤
            2 * ρ * (r + ρ)} := by
        rintro t ⟨ht, hb1, hb2⟩
        refine ⟨ht, ?_⟩
        simp only [Metric.mem_ball, dist_eq_norm, not_lt] at hb1 hb2
        exact annulus_aux _ r ρ (norm_nonneg _) hb2 hb1 hr hρ
      refine (measure_mono hsub).trans ((H s hs _ _ (by positivity)).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      have he : 2 * ρ * (r + ρ) ≤ (2 * (D + 2)) * ρ := by nlinarith
      calc C * (2 * ρ * (r + ρ)) ^ δ ≤ C * ((2 * (D + 2)) * ρ) ^ δ := by
            gcongr
        _ = K * ρ ^ δ := by
            rw [hK, Real.mul_rpow (by positivity) hρ.le]; ring
        _ ≤ max 1 K * ρ ^ δ := by gcongr; exact le_max_right _ _
    · have hemp : {t ∈ Icc (0:ℝ) 1 | g (t:ℂ) ∈ Metric.ball (g (s:ℂ)) (r + ρ) \
          Metric.ball (g (s:ℂ)) (r - ρ)} = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        rintro t ⟨ht, _, hb2⟩
        apply hb2
        simp only [Metric.mem_ball, dist_eq_norm]
        have := hdist s hs t ht
        linarith
      rw [hemp, measure_empty]
      exact zero_le
  · calc volume {t ∈ Icc (0:ℝ) 1 | g (t:ℂ) ∈ Metric.ball (g (s:ℂ)) (r + ρ) \
          Metric.ball (g (s:ℂ)) (r - ρ)} ≤ volume (Icc (0:ℝ) 1) :=
          measure_mono (fun t ht => ht.1)
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (max 1 K * ρ ^ δ) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 1 ≤ ρ ^ δ := Real.one_le_rpow hρ1.le hδ.le
          calc (1:ℝ) = 1 * 1 := by ring
            _ ≤ max 1 K * ρ ^ δ := by
              gcongr
              exact le_max_left _ _

end OMA.P_mo_462839

open Set MeasureTheory ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_462839.main := by
  intro Ω g hΩ _ hI hg hd
  obtain ⟨K, hK⟩ := OMA.P_mo_462839.lip_part Ω g hΩ hI hg
  obtain ⟨C, δ, hC, hδ, hB⟩ := OMA.P_mo_462839.sublevel_part Ω g hΩ hI hg hd
  intro Γ
  refine ⟨((K : ℝ) + 1) * C, δ, by positivity, hδ, ?_⟩
  rintro z ⟨s, hs, rfl⟩ r ρ hr hρ
  set E := {t ∈ Icc (0:ℝ) 1 | g (t:ℂ) ∈ Metric.ball (g (s:ℂ)) (r + ρ) \
    Metric.ball (g (s:ℂ)) (r - ρ)}
  have hE : Γ ∩ (Metric.ball (g (s:ℂ)) (r + ρ) \ Metric.ball (g (s:ℂ)) (r - ρ)) =
      (fun t : ℝ => g (t:ℂ)) '' E := by
    ext w
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hw⟩
      exact ⟨t, ⟨ht, hw⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hw⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, hw⟩
  rw [hE]
  have h1 := (hK.mono (fun t (ht : t ∈ E) => ht.1)).hausdorffMeasure_image_le
    (d := 1) zero_le_one
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at h1
  refine h1.trans ?_
  have h2 := hB s hs r ρ hr hρ
  calc (K : ℝ≥0∞) * volume E ≤ (K : ℝ≥0∞) * ENNReal.ofReal (C * ρ ^ δ) := by gcongr
    _ ≤ ENNReal.ofReal ((K : ℝ) + 1) * ENNReal.ofReal (C * ρ ^ δ) := by
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (((K : ℝ) + 1) * C * ρ ^ δ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        ring_nf
