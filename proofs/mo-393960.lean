import OMAStatements.S_mo_393960
import Mathlib

open OMA.S_mo_393960

namespace MOSidonBump

open scoped BigOperators

def pairWave {A : Type*} [AddGroup A] (T : ℕ → A → A) (f : A) :
    ℕ → A × A
  | 0 => (f, f)
  | n + 1 =>
      let w := pairWave T f n
      (w.1 + T (2 ^ n) w.2, w.1 - T (2 ^ n) w.2)

noncomputable def rotate (t : Circle) (j : ℕ) (f : C(Circle, ℂ)) :
    C(Circle, ℂ) :=
  ⟨fun z => f (z * t ^ j), f.continuous.comp (continuous_id.mul continuous_const)⟩

noncomputable def phase (t : Circle) (k : ℤ) (j : ℕ) (c : ℂ) : ℂ :=
  character k (t ^ j) * c

lemma phase_norm (t : Circle) (k : ℤ) (j : ℕ) (c : ℂ) :
    ‖phase t k j c‖ = ‖c‖ := by
  rw [phase, norm_mul]
  change ‖(↑((t ^ j : Circle) ^ k) : ℂ)‖ * ‖c‖ = ‖c‖
  rw [Circle.norm_coe, one_mul]

lemma wave_energy (t : Circle) (k : ℤ) (c : ℂ) (n : ℕ) :
    ‖(pairWave (phase t k) c n).1‖ ^ 2 +
      ‖(pairWave (phase t k) c n).2‖ ^ 2 = 2 * (2 : ℝ) ^ n * ‖c‖ ^ 2 := by
  induction n with
  | zero => simp [pairWave]; ring
  | succ n ih =>
      simp only [pairWave]
      rw [parallelogram_law_with_norm ℂ, phase_norm, ih, pow_succ]
      ring

lemma wave_lower (t : Circle) (k : ℤ) (c : ℂ) (m : ℕ) :
    (2 : ℝ) ^ m * ‖c‖ ≤ ‖(pairWave (phase t k) c (m * 2)).1‖ +
      ‖(pairWave (phase t k) c (m * 2)).2‖ := by
  have h := wave_energy t k c (m * 2)
  rw [pow_mul] at h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have h₁ := mul_nonneg (norm_nonneg (pairWave (phase t k) c (m * 2)).1)
    (norm_nonneg (pairWave (phase t k) c (m * 2)).2)
  have h₂ := sq_nonneg ((2 : ℝ) ^ m * ‖c‖)
  nlinarith only [h, h₁, h₂]

lemma wave_pointwise (t : Circle) (f : C(Circle, ℂ)) (n : ℕ) (z : Circle) :
    ‖(pairWave (rotate t) f n).1 z‖ ≤
      ∑ i ∈ Finset.range (2 ^ n), ‖f (z * t ^ i)‖ ∧
    ‖(pairWave (rotate t) f n).2 z‖ ≤
      ∑ i ∈ Finset.range (2 ^ n), ‖f (z * t ^ i)‖ := by
  induction n generalizing z with
  | zero => simp [pairWave]
  | succ n ih =>
      have h := add_le_add (ih z).1 (ih (z * t ^ (2 ^ n))).2
      have hsum : (∑ i ∈ Finset.range (2 ^ n), ‖f (z * t ^ i)‖) +
          (∑ i ∈ Finset.range (2 ^ n), ‖f ((z * t ^ (2 ^ n)) * t ^ i)‖) =
          ∑ i ∈ Finset.range (2 ^ (n + 1)), ‖f (z * t ^ i)‖ := by
        rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
        simp only [pow_add, mul_assoc]
      rw [hsum] at h
      constructor
      · exact (norm_add_le _ _).trans h
      · exact (norm_sub_le _ _).trans h

noncomputable def series (s : Finset ℤ) (a : ℤ → ℂ) : C(Circle, ℂ) :=
  ∑ k ∈ s, a k • character k

lemma rotate_series (t : Circle) (j : ℕ) (s : Finset ℤ) (a : ℤ → ℂ) :
    rotate t j (series s a) = series s (fun k => phase t k j (a k)) := by
  ext z
  change series s a (z * t ^ j) = series s _ z
  simp only [series, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [phase, character, ContinuousMap.coe_mk, mul_zpow, Circle.coe_mul]
  ring

lemma wave_series (t : Circle) (s : Finset ℤ) (a : ℤ → ℂ) (n : ℕ) :
    (pairWave (rotate t) (series s a) n).1 =
      series s (fun k => (pairWave (phase t k) (a k) n).1) ∧
    (pairWave (rotate t) (series s a) n).2 =
      series s (fun k => (pairWave (phase t k) (a k) n).2) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      simp only [pairWave]
      rw [ih.1, ih.2, rotate_series]
      constructor
      · simp only [series, add_smul, Finset.sum_add_distrib]
      · simp only [series, sub_smul, Finset.sum_sub_distrib]

lemma separated_powers (N : ℕ) (hN : 0 < N) :
    ∃ t : Circle, ∃ d : ℝ, 0 < d ∧
      ∀ i j : ℕ, i < N → j < N → i ≠ j →
        d ≤ ‖(↑(t ^ i) : ℂ) - ↑(t ^ j)‖ := by
  classical
  let t := Circle.exp (2 * Real.pi / N)
  have ht : IsPrimitiveRoot (t : ℂ) N := by
    change IsPrimitiveRoot (↑(Circle.exp (2 * Real.pi / N)) : ℂ) N
    rw [Circle.coe_exp]
    push_cast
    rw [div_mul_eq_mul_div]
    exact Complex.isPrimitiveRoot_exp N (Nat.ne_of_gt hN)
  let s := Finset.range N ×ˢ Finset.range N
  let D : ℕ × ℕ → ℝ := fun q =>
    if q.1 = q.2 then 1 else ‖(↑(t ^ q.1) : ℂ) - ↑(t ^ q.2)‖
  have hpos : ∀ q ∈ s, 0 < D q := by
    intro ⟨i, j⟩ hq
    have hij := Finset.mem_product.mp hq
    change 0 < (if i = j then 1 else ‖(↑(t ^ i) : ℂ) - ↑(t ^ j)‖)
    split_ifs with h
    · norm_num
    · apply norm_pos_iff.mpr
      intro he
      apply h
      apply ht.pow_inj (Finset.mem_range.mp hij.1) (Finset.mem_range.mp hij.2)
      simpa only [Circle.coe_pow] using sub_eq_zero.mp he
  have hmem : (0, 0) ∈ s :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hN, Finset.mem_range.mpr hN⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image s D ⟨_, hmem⟩
  refine ⟨t, D q, hpos q hq, ?_⟩
  intro i j hi hj hij
  simpa only [D, if_neg hij] using
    hmin (i, j) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩)

lemma translate_bound (N : ℕ) (t : Circle) (d δ : ℝ)
    (hδ : 0 < δ) (hd : 2 * δ < d)
    (ht : ∀ i j : ℕ, i < N → j < N → i ≠ j →
      d ≤ ‖(↑(t ^ i) : ℂ) - ↑(t ^ j)‖)
    (g : C(Circle, ℂ))
    (hg : ∀ z, ‖g z‖ ≤ 1 + 2 * δ)
    (hsmall : ∀ z : Circle, δ < ‖(z : ℂ) - 1‖ → ‖g z‖ ≤ 2 * δ)
    (z : Circle) :
    (∑ i ∈ Finset.range N, ‖g (z * t ^ i)‖) ≤ 1 + 2 * δ + (N : ℝ) * (2 * δ) := by
  classical
  have uniqueNear : ∀ i j : ℕ, i < N → j < N →
      ‖(↑(z * t ^ i) : ℂ) - 1‖ ≤ δ →
      ‖(↑(z * t ^ j) : ℂ) - 1‖ ≤ δ → i = j := by
    intro i j hi hj hzi hzj
    by_contra hij
    have h := ht i j hi hj hij
    have he : ‖(↑(z * t ^ i) : ℂ) - ↑(z * t ^ j)‖ =
        ‖(↑(t ^ i) : ℂ) - ↑(t ^ j)‖ := by
      rw [Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
    have htri := norm_sub_le ((↑(z * t ^ i) : ℂ) - 1) ((↑(z * t ^ j) : ℂ) - 1)
    rw [sub_sub_sub_cancel_right, he] at htri
    linarith
  have sumSmall (s : Finset ℕ) (hs : s.card ≤ N)
      (hs' : ∀ i ∈ s, δ < ‖(↑(z * t ^ i) : ℂ) - 1‖) :
      ∑ i ∈ s, ‖g (z * t ^ i)‖ ≤ (N : ℝ) * (2 * δ) := by
    calc
      _ ≤ ∑ _i ∈ s, (2 * δ) := Finset.sum_le_sum fun i hi => hsmall _ (hs' i hi)
      _ = (s.card : ℝ) * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  by_cases h : ∃ i ∈ Finset.range N, ‖(↑(z * t ^ i) : ℂ) - 1‖ ≤ δ
  · obtain ⟨i, hi, hzi⟩ := h
    have hs : ((Finset.range N).erase i).card ≤ N := by
      simpa only [Finset.card_range] using
        (Finset.card_erase_le (s := Finset.range N) (a := i))
    have hb := sumSmall ((Finset.range N).erase i) hs (by
      intro j hj
      obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
      exact lt_of_not_ge fun hzj =>
        hji (uniqueNear j i (Finset.mem_range.mp hj) (Finset.mem_range.mp hi) hzj hzi))
    rw [← Finset.sum_erase_add _ _ hi]
    linarith [hg (z * t ^ i)]
  · have hb := sumSmall (Finset.range N) (by simp) (by
      intro i hi
      exact lt_of_not_ge fun hz => h ⟨i, hi, hz⟩)
    linarith

end MOSidonBump

open MOSidonBump

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393960.main) := by
  rintro ⟨E, ⟨C₀, hC, hSidon⟩, _, hBump⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (8 * C₀) (by norm_num : (1 : ℝ) < 2)
  let N : ℕ := 2 ^ (m * 2)
  obtain ⟨t, d, hd, ht⟩ := separated_powers N (by dsimp [N]; positivity)
  let ε : ℝ := min (d / 3) (1 / (4 * ((N : ℝ) + 1)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δ, hδε, f, hf, hδ, hf₁, hfNorm, hfSmall⟩ :=
    hBump 1 IsOfFinOrder.one ε hε
  have hdδ : 2 * δ < d := by
    have := hδε.trans_le (min_le_left (d / 3) (1 / (4 * ((N : ℝ) + 1))))
    linarith
  have hδN : δ * (4 * ((N : ℝ) + 1)) < 1 :=
    (lt_div_iff₀ (by positivity)).mp
      (hδε.trans_le (min_le_right (d / 3) (1 / (4 * ((N : ℝ) + 1)))))
  have hδHalf : δ < 1 / 2 := by
    have := mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) N)
    nlinarith
  change f ∈ (↑((Submodule.span ℂ (character '' E)).topologicalClosure) :
    Set C(Circle, ℂ)) at hf
  rw [Submodule.topologicalClosure_coe] at hf
  obtain ⟨g, hgSpan, hgDist⟩ := Metric.mem_closure_iff.mp hf δ hδ
  rw [dist_eq_norm] at hgDist
  change g ∈ Submodule.span ℂ (character '' E) at hgSpan
  have hgApprox (z : Circle) : ‖g z - f z‖ < δ := by
    rw [norm_sub_rev]
    exact (ContinuousMap.norm_coe_le_norm (f - g) z).trans_lt hgDist
  have hgTriangle (z : Circle) : ‖g z‖ ≤ ‖g z - f z‖ + ‖f z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (g z - f z) (f z)
  have hgAll (z : Circle) : ‖g z‖ ≤ 1 + 2 * δ := by
    linarith [hgTriangle z, hgApprox z, (ContinuousMap.norm_coe_le_norm f z).trans hfNorm]
  have hgSmall (z : Circle) (hz : δ < ‖(z : ℂ) - 1‖) : ‖g z‖ ≤ 2 * δ := by
    rw [← Circle.coe_one] at hz
    linarith [hgTriangle z, hgApprox z, hfSmall z hz]
  have hg₁ : 1 / 2 ≤ ‖g 1‖ := by
    have h := norm_add_le (f 1 - g 1) (g 1)
    rw [sub_add_cancel, hf₁, norm_one, norm_sub_rev] at h
    have ha₁ := hgApprox 1
    rw [hf₁] at ha₁
    linarith
  obtain ⟨s, hs, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp hgSpan
  let a : ℤ → ℂ := fun k => if h : k ∈ s then c ⟨k, h⟩ else 0
  have ha (k : s) : a k = c k := by simp [a, k.property]
  have hgSeries : series s a = g := by
    rw [← hc]
    simp only [series, ← Finset.sum_attach s]
    simp [ha]
  have hmass : 1 / 2 ≤ ∑ k ∈ s, ‖a k‖ := by
    have hsum : ‖g 1‖ ≤ ∑ k ∈ s, ‖a k‖ := by
      rw [← hgSeries, series, ContinuousMap.sum_apply]
      refine (norm_sum_le _ _).trans ?_
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro k _
      simp [ContinuousMap.smul_apply, character]
    exact hg₁.trans hsum
  have hTranslated (z : Circle) :
      ∑ i ∈ Finset.range N, ‖g (z * t ^ i)‖ ≤ 2 := by
    refine (translate_bound N t d δ hδ hdδ ht g hgAll hgSmall z).trans ?_
    have := mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) N)
    nlinarith
  have hleft : ‖(pairWave (rotate t) g (m * 2)).1‖ ≤ 2 :=
    (ContinuousMap.norm_le _ (by norm_num)).mpr fun z =>
      (wave_pointwise t g (m * 2) z).1.trans (hTranslated z)
  have hright : ‖(pairWave (rotate t) g (m * 2)).2‖ ≤ 2 :=
    (ContinuousMap.norm_le _ (by norm_num)).mpr fun z =>
      (wave_pointwise t g (m * 2) z).2.trans (hTranslated z)
  let b₁ : ℤ → ℂ := fun k => (pairWave (phase t k) (a k) (m * 2)).1
  let b₂ : ℤ → ℂ := fun k => (pairWave (phase t k) (a k) (m * 2)).2
  obtain ⟨he₁, he₂⟩ := wave_series t s a (m * 2)
  rw [hgSeries] at he₁ he₂
  change (pairWave (rotate t) g (m * 2)).1 = series s b₁ at he₁
  change (pairWave (rotate t) g (m * 2)).2 = series s b₂ at he₂
  rw [he₁] at hleft
  rw [he₂] at hright
  have hb₁ : ∑ k ∈ s, ‖b₁ k‖ ≤ C₀ * 2 :=
    (hSidon s hs b₁).trans (mul_le_mul_of_nonneg_left hleft hC.le)
  have hb₂ : ∑ k ∈ s, ‖b₂ k‖ ≤ C₀ * 2 :=
    (hSidon s hs b₂).trans (mul_le_mul_of_nonneg_left hright hC.le)
  have hUpper : (2 : ℝ) ^ m * (∑ k ∈ s, ‖a k‖) ≤ 4 * C₀ := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ k ∈ s, (‖b₁ k‖ + ‖b₂ k‖) :=
        Finset.sum_le_sum fun k _ => wave_lower t k (a k) m
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  have hLower := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (2 : ℝ) ^ m)
  linarith
