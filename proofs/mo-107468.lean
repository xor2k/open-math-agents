import OMAStatements.S_mo_107468

namespace OMA.S_mo_107468_Proof

open OMA.S_mo_107468
open scoped BigOperators

private lemma norm_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ stdNormSq v := by
  unfold stdNormSq stdMetric
  exact Finset.sum_nonneg fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma norm_zero_iff {n : ℕ} (v : Fin n → ℂ) :
    stdNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold stdNormSq stdMetric at h
    have hn (j : Fin n) : 0 ≤ (v j).re * (v j).re + (v j).im * (v j).im :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)] at h
    funext j
    have hj := h j (Finset.mem_univ j)
    apply Complex.ext <;> simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im] <;> nlinarith
  · rintro rfl
    simp [stdNormSq, stdMetric]

private lemma metric_comm {n : ℕ} (v w : Fin n → ℂ) :
    stdMetric v w = stdMetric w v := by
  unfold stdMetric
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma metric_add_left {n : ℕ} (v w b : Fin n → ℂ) :
    stdMetric (v + w) b = stdMetric v b + stdMetric w b := by
  unfold stdMetric
  simp only [Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma metric_add_right {n : ℕ} (a v w : Fin n → ℂ) :
    stdMetric a (v + w) = stdMetric a v + stdMetric a w := by
  rw [metric_comm, metric_add_left, metric_comm v, metric_comm w]

private lemma metric_smul_left {n : ℕ} (c : ℝ) (v w : Fin n → ℂ) :
    stdMetric (c • v) w = c * stdMetric v w := by
  unfold stdMetric
  simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma metric_smul_right {n : ℕ} (c : ℝ) (v w : Fin n → ℂ) :
    stdMetric v (c • w) = c * stdMetric v w := by
  rw [metric_comm, metric_smul_left, metric_comm w v]

private lemma metric_J {n : ℕ} (v w : Fin n → ℂ) :
    stdMetric v (stdJ w) = -stdSymp v w := by
  unfold stdMetric stdSymp stdJ
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re, Complex.mul_im]; ring

private lemma metric_J_self {n : ℕ} (v : Fin n → ℂ) : stdMetric v (stdJ v) = 0 := by
  unfold stdMetric stdJ
  exact Finset.sum_eq_zero fun j _ => by simp [Complex.mul_re, Complex.mul_im]; ring

private lemma norm_J {n : ℕ} (v : Fin n → ℂ) :
    stdNormSq (stdJ v) = stdNormSq v := by
  unfold stdNormSq stdMetric stdJ
  exact Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re, Complex.mul_im]; ring

private lemma J_J {n : ℕ} (v : Fin n → ℂ) : stdJ (stdJ v) = -v := by
  funext j
  simp [stdJ, ← mul_assoc, Complex.I_mul_I]

private lemma metric_symp_J {n : ℕ} (v w : Fin n → ℂ) :
    stdMetric v w = stdSymp v (stdJ w) := by
  unfold stdMetric stdSymp stdJ
  exact Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re, Complex.mul_im]

private lemma bessel {n : ℕ} (v w : Fin n → ℂ) :
    stdMetric v w ^ 2 + stdSymp v w ^ 2 ≤ stdNormSq v * stdNormSq w := by
  by_cases hz : stdNormSq w = 0
  · rw [(norm_zero_iff w).mp hz]
    simp [stdMetric, stdSymp, stdNormSq]
  have hw : 0 < stdNormSq w := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hz)
  let a := stdMetric v w
  let b := stdSymp v w
  let r := stdNormSq w
  have hc : stdNormSq (r • v + ((-a) • w + b • stdJ w)) =
      r * (stdNormSq v * r - a ^ 2 - b ^ 2) := by
    have h₁ : stdMetric w v = a := metric_comm w v
    have h₂ : stdMetric (stdJ w) v = -b := (metric_comm _ _).trans (metric_J v w)
    have h₃ : stdMetric (stdJ w) w = 0 := (metric_comm _ _).trans (metric_J_self w)
    have h₄ : stdMetric (stdJ w) (stdJ w) = r := norm_J w
    have h₅ : stdMetric v (stdJ w) = -b := metric_J v w
    unfold stdNormSq
    simp only [metric_add_left, metric_add_right, metric_smul_left, metric_smul_right,
      h₁, h₂, h₃, h₄, h₅, metric_J_self]
    change r * (r * stdMetric v v + (-a * a + b * -b)) +
      (-a * (r * a + (-a * r + b * 0)) +
        b * (r * -b + (-a * 0 + b * r))) = _
    ring
  have hn := norm_nonneg (r • v + ((-a) • w + b • stdJ w))
  rw [hc] at hn
  have := nonneg_of_mul_nonneg_right hn hw
  change a ^ 2 + b ^ 2 ≤ stdNormSq v * r
  linarith

private lemma part1 (n : ℕ) (v w : Fin n → ℂ) :
    stdMetric v w = stdSymp v (stdJ w) ∧
    stdJ (stdJ v) = -v ∧
    energyDensity v w = stdSymp v w + stdNormSq (v + stdJ w) / 2 ∧
    stdSymp v w ≤ areaDensity v w ∧
    areaDensity v w ≤ energyDensity v w ∧
    ((stdSymp v w = areaDensity v w ∧ areaDensity v w = energyDensity v w) ↔
      v + stdJ w = 0) := by
  have he : energyDensity v w = stdSymp v w + stdNormSq (v + stdJ w) / 2 := by
    have h₁ : stdMetric (stdJ w) v = -stdSymp v w :=
      (metric_comm _ _).trans (metric_J v w)
    have h₂ : stdMetric (stdJ w) (stdJ w) = stdMetric w w := norm_J w
    unfold energyDensity stdNormSq
    simp only [metric_add_left, metric_add_right]
    rw [metric_J, h₁, h₂]
    ring
  have hsa : stdSymp v w ≤ areaDensity v w := by
    calc
      stdSymp v w ≤ |stdSymp v w| := le_abs_self _
      _ = Real.sqrt (stdSymp v w ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ areaDensity v w := Real.sqrt_le_sqrt (by linarith [bessel v w])
  have hae : areaDensity v w ≤ energyDensity v w := by
    unfold areaDensity energyDensity
    rw [Real.sqrt_le_left (by have := norm_nonneg v; have := norm_nonneg w; positivity)]
    nlinarith [sq_nonneg (stdNormSq v - stdNormSq w), sq_nonneg (stdMetric v w)]
  refine ⟨metric_symp_J v w, J_J v, he, hsa, hae, ?_⟩
  rw [← norm_zero_iff (v + stdJ w)]
  constructor
  · rintro ⟨hs, ha⟩
    linarith
  · intro hz
    exact ⟨by linarith, by linarith⟩

private lemma calibrated {n : ℕ} {v w : Fin n → ℂ} (h : v + stdJ w = 0) :
    stdSymp v w = areaDensity v w ∧ areaDensity v w = energyDensity v w :=
  (part1 n v w).2.2.2.2.2.mpr h

private lemma part2 (n : ℕ) (ι : Type*) (s : Finset ι) (w : ι → ℝ) (pts : ι → ℝ × ℝ)
    (u v : ℝ × ℝ → Fin n → ℂ)
    (hu : IsJHolomorphic u Set.univ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i)) =
      ∑ i ∈ s, w i * stdSymp (partialS v (pts i)) (partialT v (pts i))) :
    (∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) =
      ∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i))) ∧
    (∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) ≤
      ∑ i ∈ s, w i * areaDensity (partialS v (pts i)) (partialT v (pts i))) := by
  have he : ∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) =
      ∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i)) := by
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (w i * ·) (calibrated (hu (pts i) (Set.mem_univ _))).1.symm
  refine ⟨he, ?_⟩
  rw [he, hs]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (part1 n (partialS v (pts i)) (partialT v (pts i))).2.2.2.1 (hw i hi)

private noncomputable def JCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) where
  toFun := stdJ
  map_add' v w := by funext j; simp [stdJ, mul_add]
  map_smul' c v := by funext j; simp [stdJ]; ring
  cont := continuous_pi fun j => continuous_const.mul (continuous_apply j)

private lemma cr {n : ℕ} {v w : Fin n → ℂ} (h : v + stdJ w = 0) : w = stdJ v := by
  have h' : v = -stdJ w := eq_neg_of_add_eq_zero_left h
  change w = JCLM n v
  rw [h', map_neg]
  change w = -stdJ (stdJ w)
  rw [J_J, neg_neg]

private lemma partial_hasFDerivAt {n : ℕ} {u : ℝ × ℝ → Fin n → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (e : ℝ × ℝ) :
    HasFDerivAt (fun q => fderiv ℝ u q e)
      ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) e).comp (fderiv ℝ (fderiv ℝ u) p)) p := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ u) p := hu.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ (Fin n → ℂ) e).hasFDerivAt.comp p
    (hfd.differentiableAt one_ne_zero).hasFDerivAt

private lemma harmonic {n : ℕ} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → Fin n → ℂ}
    {p : ℝ × ℝ} (hΩ : IsOpen Ω) (hu : ContDiffAt ℝ 2 u p)
    (hhol : IsJHolomorphic u Ω) (hp : p ∈ Ω) :
    laplacian u p = 0 := by
  have hs := partial_hasFDerivAt hu (1, 0)
  have ht := partial_hasFDerivAt hu (0, 1)
  have hev : partialT u =ᶠ[nhds p] (fun q => stdJ (partialS u q)) := by
    filter_upwards [hΩ.mem_nhds hp] with q hq
    exact cr (hhol q hq)
  have hT := ((JCLM n).hasFDerivAt.comp p hs).congr_of_eventuallyEq hev
  let D := fderiv ℝ (fderiv ℝ u) p
  have he (v : ℝ × ℝ) : D v (0, 1) = stdJ (D v (1, 0)) := by
    have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (Fin n → ℂ) => L v)
      (ht.fderiv.symm.trans hT.fderiv)
    exact hh
  have hsymm := (hu.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)
  unfold laplacian partialS partialT
  rw [hs.fderiv, ht.fderiv]
  change D (1, 0) (1, 0) + D (0, 1) (0, 1) = 0
  rw [he (0, 1), show D (0, 1) (1, 0) = D (1, 0) (0, 1) from hsymm,
    he (1, 0), J_J, add_neg_cancel]

private lemma decomp {n : ℕ} (L : (ℝ × ℝ) →L[ℝ] (Fin n → ℂ)) (v : ℝ × ℝ) :
    L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
  have hv : v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) = v := by
    apply Prod.ext <;> simp
  rw [← map_smul, ← map_smul, ← map_add, hv]

private lemma part3 (n : ℕ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → Fin n → ℂ)
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hhol : IsJHolomorphic u Ω) :
    ∀ p ∈ Ω,
      laplacian u p = 0 ∧
      stdNormSq (partialS u p) = stdNormSq (partialT u p) ∧
      stdMetric (partialS u p) (partialT u p) = 0 ∧
      (fderiv ℝ u p ≠ 0 →
        Function.Injective (fderiv ℝ u p) ∧ 0 < stdNormSq (partialS u p)) := by
  intro p hp
  have ht := cr (hhol p hp)
  have hn : stdNormSq (partialS u p) = stdNormSq (partialT u p) := by rw [ht, norm_J]
  have ho : stdMetric (partialS u p) (partialT u p) = 0 := by rw [ht, metric_J_self]
  refine ⟨harmonic hΩ (hu.contDiffAt (hΩ.mem_nhds hp)) hhol hp, hn, ho, ?_⟩
  intro hne
  let L := fderiv ℝ u p
  let a := partialS u p
  let b := partialT u p
  have hL (v : ℝ × ℝ) : L v = v.1 • a + v.2 • b := decomp L v
  have ha : a ≠ 0 := by
    intro haz
    have hbz : b = 0 := by
      have hb : b = JCLM n a := ht
      rw [hb]
      rw [haz, map_zero]
    apply hne
    apply ContinuousLinearMap.ext
    intro v
    change L v = 0
    simp [hL, haz, hbz]
  have hpos : 0 < stdNormSq a :=
    lt_of_le_of_ne (norm_nonneg a) (Ne.symm (fun h => ha ((norm_zero_iff a).mp h)))
  refine ⟨?_, hpos⟩
  intro v w hvw
  have hz : L (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  rw [hL] at hz
  have hba : stdMetric b a = 0 := (metric_comm b a).trans ho
  have hm (c : Fin n → ℂ) :
      (v - w).1 * stdMetric a c + (v - w).2 * stdMetric b c = 0 := by
    rw [← metric_smul_left, ← metric_smul_left, ← metric_add_left, hz]
    simp [stdMetric]
  have h₁ := hm a
  rw [hba, mul_zero, add_zero] at h₁
  have h₂ := hm b
  rw [ho, mul_zero, zero_add] at h₂
  have hposb : 0 < stdNormSq b := hn ▸ hpos
  exact Prod.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (ne_of_gt hpos)))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right (ne_of_gt hposb)))

private lemma calibrated_area {n : ℕ} {a b : Fin n → ℂ} (h : a + stdJ b = 0) :
    areaDensity a b = stdNormSq a := by
  have hn : stdNormSq b = stdNormSq a := (congrArg stdNormSq (cr h)).trans (norm_J a)
  rw [(calibrated h).2, energyDensity, hn]
  ring

private lemma metric_derivative {n : ℕ} {a b : ℝ × ℝ → Fin n → ℂ}
    {A B : (ℝ × ℝ) →L[ℝ] (Fin n → ℂ)} {p : ℝ × ℝ}
    (ha : HasFDerivAt a A p) (hb : HasFDerivAt b B p) :
    let F := fun q => stdMetric (a q) (b q)
    HasFDerivAt F (fderiv ℝ F p) p ∧
      ∀ e, fderiv ℝ F p e = stdMetric (A e) (b p) + stdMetric (a p) (B e) := by
  let R (j : Fin n) : (Fin n → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj j)
  let I (j : Fin n) : (Fin n → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj j)
  have h (j : Fin n) :=
    (((R j).hasFDerivAt.comp p ha).mul ((R j).hasFDerivAt.comp p hb)).add
      (((I j).hasFDerivAt.comp p ha).mul ((I j).hasFDerivAt.comp p hb))
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun j _ => h j)
  refine ⟨hsum.differentiableAt.hasFDerivAt, fun e => ?_⟩
  rw [show fderiv ℝ (fun q => stdMetric (a q) (b q)) p = _ from hsum.fderiv]
  unfold stdMetric
  rw [← Finset.sum_add_distrib]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [R, I, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma flux_derivative {n : ℕ} {u : ℝ × ℝ → Fin n → ℂ} {χ : ℝ → ℝ}
    {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) (hχ : ContDiff ℝ 1 χ) (e : ℝ × ℝ) :
    let a := fun q => fderiv ℝ u q e
    fderiv ℝ (fun q => χ (stdNormSq (u q)) * stdMetric (a q) (u q)) p e =
      χ (stdNormSq (u p)) * (stdMetric (fderiv ℝ a p e) (u p) + stdNormSq (a p)) +
      2 * deriv χ (stdNormSq (u p)) * stdMetric (a p) (u p) ^ 2 := by
  let a := fun q => fderiv ℝ u q e
  have hud := (hu.differentiableAt (by norm_num)).hasFDerivAt
  have had : HasFDerivAt a (fderiv ℝ a p) p :=
    (partial_hasFDerivAt hu e).differentiableAt.hasFDerivAt
  have hn := metric_derivative hud hud
  have hm := metric_derivative had hud
  have hχd : HasDerivAt χ (deriv χ (stdNormSq (u p))) (stdNormSq (u p)) :=
    (hχ.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
  have hcomp := hχd.comp_hasFDerivAt p hn.1
  change fderiv ℝ (fun q => χ (stdNormSq (u q)) * stdMetric (a q) (u q)) p e = _
  rw [show fderiv ℝ (fun q => χ (stdNormSq (u q)) * stdMetric (a q) (u q)) p = _ from
    (hcomp.mul hm.1).fderiv]
  simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
  rw [hm.2 e, hn.2 e, metric_comm (u p) (fderiv ℝ u p e)]
  change χ (stdNormSq (u p)) * (stdMetric (fderiv ℝ a p e) (u p) + stdNormSq (a p)) +
    stdMetric (a p) (u p) * (deriv χ (stdNormSq (u p)) *
      (stdMetric (a p) (u p) + stdMetric (a p) (u p))) = _
  ring

private lemma part4 (n : ℕ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → Fin n → ℂ) (χ : ℝ → ℝ)
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hhol : IsJHolomorphic u Ω)
    (hχ : ContDiff ℝ 1 χ) (hχ_nonpos : ∀ τ : ℝ, deriv χ τ ≤ 0) :
    let Fs : ℝ × ℝ → ℝ := fun q => χ (stdNormSq (u q)) * stdMetric (partialS u q) (u q)
    let Ft : ℝ × ℝ → ℝ := fun q => χ (stdNormSq (u q)) * stdMetric (partialT u q) (u q)
    ∀ p ∈ Ω,
      scalarPartialS Fs p + scalarPartialT Ft p =
        2 * χ (stdNormSq (u p)) * areaDensity (partialS u p) (partialT u p) +
        2 * deriv χ (stdNormSq (u p)) *
          ((stdMetric (partialS u p) (u p)) ^ 2 + (stdMetric (partialT u p) (u p)) ^ 2) ∧
      2 * (χ (stdNormSq (u p)) + stdNormSq (u p) * deriv χ (stdNormSq (u p))) *
          areaDensity (partialS u p) (partialT u p) ≤
        scalarPartialS Fs p + scalarPartialT Ft p := by
  intro Fs Ft p hp
  have hca := hu.contDiffAt (hΩ.mem_nhds hp)
  have hlap := harmonic hΩ hca hhol hp
  have hcr := hhol p hp
  have hT := cr hcr
  have harea := calibrated_area hcr
  have hn : stdNormSq (partialT u p) = stdNormSq (partialS u p) := by rw [hT, norm_J]
  have hm : stdMetric (partialS (partialS u) p) (u p) +
      stdMetric (partialT (partialT u) p) (u p) = 0 := by
    rw [← metric_add_left]
    change stdMetric (laplacian u p) (u p) = 0
    rw [hlap]
    simp [stdMetric]
  have hs : scalarPartialS Fs p =
      χ (stdNormSq (u p)) *
        (stdMetric (partialS (partialS u) p) (u p) + stdNormSq (partialS u p)) +
      2 * deriv χ (stdNormSq (u p)) * stdMetric (partialS u p) (u p) ^ 2 :=
    flux_derivative hca hχ (1, 0)
  have ht : scalarPartialT Ft p =
      χ (stdNormSq (u p)) *
        (stdMetric (partialT (partialT u) p) (u p) + stdNormSq (partialT u p)) +
      2 * deriv χ (stdNormSq (u p)) * stdMetric (partialT u p) (u p) ^ 2 :=
    flux_derivative hca hχ (0, 1)
  have hid : scalarPartialS Fs p + scalarPartialT Ft p =
      2 * χ (stdNormSq (u p)) * areaDensity (partialS u p) (partialT u p) +
      2 * deriv χ (stdNormSq (u p)) *
        (stdMetric (partialS u p) (u p) ^ 2 + stdMetric (partialT u p) (u p) ^ 2) := by
    rw [hs, ht, harea, hn]
    linear_combination χ (stdNormSq (u p)) * hm
  refine ⟨hid, ?_⟩
  rw [hid]
  have hb : stdMetric (partialS u p) (u p) ^ 2 + stdMetric (partialT u p) (u p) ^ 2 ≤
      stdNormSq (u p) * areaDensity (partialS u p) (partialT u p) := by
    rw [harea, metric_comm (partialS u p) (u p), metric_comm (partialT u p) (u p),
      hT, metric_J, neg_sq]
    exact bessel (u p) (partialS u p)
  have hmul := mul_le_mul_of_nonpos_left hb (hχ_nonpos (stdNormSq (u p)))
  linarith

private noncomputable def zCLM : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap

private lemma zCLM_apply (p : ℝ × ℝ) : zCLM p = (⟨p.1, p.2⟩ : ℂ) := rfl

private lemma zCLM_s : zCLM (1, 0) = 1 := rfl

private lemma zCLM_t : zCLM (0, 1) = Complex.I := rfl

private lemma zCLM_zero : zCLM (0, 0) = 0 := rfl

private lemma cuspCurve_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt cuspCurve
      (ContinuousLinearMap.pi fun j : Fin 2 =>
        if j = 0 then (2 * zCLM p) • zCLM else (3 * zCLM p ^ 2) • zCLM) p := by
  rw [hasFDerivAt_pi]
  intro j
  by_cases hj : j = 0
  · simpa [cuspCurve, hj, ← zCLM_apply] using
      (zCLM.hasFDerivAt (x := p)).pow 2
  · simpa [cuspCurve, hj, ← zCLM_apply] using
      (zCLM.hasFDerivAt (x := p)).pow 3

private lemma cusp_data :
    ContDiff ℝ 2 cuspCurve ∧
    IsJHolomorphic cuspCurve Set.univ ∧
    cuspCurve (0, 0) = 0 ∧
    fderiv ℝ cuspCurve (0, 0) = 0 ∧
    (∀ p : ℝ × ℝ,
      stdNormSq (partialS cuspCurve p) =
        4 * (p.1 ^ 2 + p.2 ^ 2) + 9 * (p.1 ^ 2 + p.2 ^ 2) ^ 2 ∧
      stdNormSq (cuspCurve p) = (p.1 ^ 2 + p.2 ^ 2) ^ 2 + (p.1 ^ 2 + p.2 ^ 2) ^ 3) := by
  have hcd : ContDiff ℝ 2 cuspCurve := by
    rw [contDiff_pi]
    intro j
    by_cases hj : j = 0
    · simpa [cuspCurve, hj, ← zCLM_apply] using
        (zCLM.contDiff.pow 2 : ContDiff ℝ 2 (fun p => zCLM p ^ 2))
    · simpa [cuspCurve, hj, ← zCLM_apply] using
        (zCLM.contDiff.pow 3 : ContDiff ℝ 2 (fun p => zCLM p ^ 3))
  have hpS (p : ℝ × ℝ) (j : Fin 2) : partialS cuspCurve p j =
      if j = 0 then 2 * zCLM p else 3 * zCLM p ^ 2 := by
    rw [partialS, (cuspCurve_hasFDerivAt p).fderiv]
    by_cases hj : j = 0 <;> simp [hj, zCLM_s]
  have hpT (p : ℝ × ℝ) (j : Fin 2) : partialT cuspCurve p j =
      partialS cuspCurve p j * Complex.I := by
    rw [hpS, partialT, (cuspCurve_hasFDerivAt p).fderiv]
    by_cases hj : j = 0 <;> simp [hj, zCLM_t, smul_eq_mul]
  have hhol : IsJHolomorphic cuspCurve Set.univ := by
    intro p _
    funext j
    change partialS cuspCurve p j + Complex.I * partialT cuspCurve p j = 0
    rw [hpT, mul_comm Complex.I, mul_assoc, Complex.I_mul_I, mul_neg_one, add_neg_cancel]
  have h0 : cuspCurve (0, 0) = 0 := by
    funext j
    change (if j = 0 then zCLM (0, 0) ^ 2 else zCLM (0, 0) ^ 3) = 0
    simp [zCLM_zero]
  have hfd0 : fderiv ℝ cuspCurve (0, 0) = 0 := by
    rw [(cuspCurve_hasFDerivAt (0, 0)).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    funext j
    by_cases hj : j = 0 <;> simp [hj, zCLM_zero]
  refine ⟨hcd, hhol, h0, hfd0, fun p => ⟨?_, ?_⟩⟩
  · change (∑ j : Fin 2, Complex.normSq (partialS cuspCurve p j)) = _
    simp [Fin.sum_univ_two, hpS, zCLM_apply, Complex.normSq_apply,
      pow_two, Complex.mul_re, Complex.mul_im]
    ring
  · change (∑ j : Fin 2, Complex.normSq (cuspCurve p j)) = _
    simp [Fin.sum_univ_two, cuspCurve, Complex.normSq_apply,
      pow_succ, Complex.mul_re, Complex.mul_im]
    ring

private lemma part5 :
    ContDiff ℝ 2 cuspCurve ∧
    IsJHolomorphic cuspCurve Set.univ ∧
    cuspCurve (0, 0) = 0 ∧
    fderiv ℝ cuspCurve (0, 0) = 0 ∧
    (∀ p : ℝ × ℝ,
      areaDensity (partialS cuspCurve p) (partialT cuspCurve p) =
        4 * (p.1 ^ 2 + p.2 ^ 2) + 9 * (p.1 ^ 2 + p.2 ^ 2) ^ 2 ∧
      stdNormSq (cuspCurve p) = (p.1 ^ 2 + p.2 ^ 2) ^ 2 + (p.1 ^ 2 + p.2 ^ 2) ^ 3) ∧
    (∃ A : ℝ → ℝ,
      A 0 = 0 ∧
      (∀ r : ℝ, HasDerivAt A (2 * r * (4 * r ^ 2 + 9 * r ^ 4)) r) ∧
      (∀ R : ℝ, 0 < R →
        A R = 2 * R ^ 4 + 3 * R ^ 6 ∧
        2 * (R ^ 4 + R ^ 6) ≤ A R ∧
        R ^ 4 + R ^ 6 < A R)) := by
  obtain ⟨hcd, hhol, hz, hdz, hnorm⟩ := cusp_data
  refine ⟨hcd, hhol, hz, hdz, fun p => ⟨?_, (hnorm p).2⟩, ?_⟩
  · exact (calibrated_area (hhol p (Set.mem_univ _))).trans (hnorm p).1
  · refine ⟨fun r => 2 * r ^ 4 + 3 * r ^ 6, by norm_num, ?_, ?_⟩
    · intro r
      have he : 2 * r * (4 * r ^ 2 + 9 * r ^ 4) =
          2 * (4 * r ^ 3) + 3 * (6 * r ^ 5) := by ring
      rw [he]
      simpa using! ((hasDerivAt_pow 4 r).const_mul 2).add ((hasDerivAt_pow 6 r).const_mul 3)
    · intro R hR
      refine ⟨rfl, ?_, ?_⟩
      · dsimp only
        nlinarith [pow_pos hR 6]
      · dsimp only
        nlinarith [pow_pos hR 4, pow_pos hR 6]

end OMA.S_mo_107468_Proof

theorem OMA.solution : type_of% @OMA.S_mo_107468.main :=
  ⟨OMA.S_mo_107468_Proof.part1,
   OMA.S_mo_107468_Proof.part2,
   OMA.S_mo_107468_Proof.part3,
   OMA.S_mo_107468_Proof.part4,
   OMA.S_mo_107468_Proof.part5⟩
