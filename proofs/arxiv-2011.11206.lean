import OMAStatements.S_arxiv_2011_11206
import Mathlib

open OMA.S_arxiv_2011_11206
open Filter Set
open scoped Topology

namespace OMA

lemma critical_dilate {f : ℂ × ℂ → ℂ} {p : ℕ × ℕ} {d : ℕ}
    (hf : Differentiable ℝ f)
    (hscale : ∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z)
    {t : ℝ} (ht : 0 < t) {z : ℂ × ℂ} (hz : Critical f z) :
    Critical f (dilate p t z) := by
  let L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    ((t ^ p.1) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      ((t ^ p.2) • ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hL (w : ℂ × ℂ) : L w = dilate p t w := rfl
  have hcomp : (fun w => f (L w)) = fun w => t ^ d • f w := by
    funext w
    rw [hL, hscale t ht]
  have h₁ := ((hf (L z)).hasFDerivAt).comp z L.hasFDerivAt
  have h₂ := (hf z).hasFDerivAt.const_smul (t ^ d)
  have heq : (fderiv ℝ f (dilate p t z)).comp L = (t ^ d) • fderiv ℝ f z := by
    rw [← hL z]
    rw [Function.comp_def, hcomp] at h₁
    exact h₁.unique h₂
  intro hs
  apply hz
  intro y
  obtain ⟨w, hw⟩ := hs (t ^ d • y)
  have ht1 : t ^ p.1 ≠ 0 := pow_ne_zero _ ht.ne'
  have ht2 : t ^ p.2 ≠ 0 := pow_ne_zero _ ht.ne'
  let v : ℂ × ℂ := ((t ^ p.1)⁻¹ • w.1, (t ^ p.2)⁻¹ • w.2)
  have hv : L v = w := by
    rw [hL]
    apply Prod.ext
    · change t ^ p.1 • ((t ^ p.1)⁻¹ • w.1) = w.1
      rw [smul_smul, mul_inv_cancel₀ ht1, one_smul]
    · change t ^ p.2 • ((t ^ p.2)⁻¹ • w.2) = w.2
      rw [smul_smul, mul_inv_cancel₀ ht2, one_smul]
  refine ⟨v, ?_⟩
  have hh := DFunLike.congr_fun heq v
  change fderiv ℝ f (dilate p t z) (L v) = t ^ d • fderiv ℝ f z v at hh
  rw [hv, hw] at hh
  have htd : t ^ d ≠ 0 := pow_ne_zero _ ht.ne'
  simpa only [smul_smul, inv_mul_cancel₀ htd, one_smul] using
    congrArg (fun x : ℂ => (t ^ d)⁻¹ • x) hh.symm

lemma no_critical_off_axes {f : ℂ × ℂ → ℂ} {p : ℕ × ℕ} {d : ℕ}
    (hf : Differentiable ℝ f) (hp₁ : 0 < p.1) (hp₂ : 0 < p.2)
    (hscale : ∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z)
    (hgood : GoodWeight f p) (z : ℂ × ℂ) (hz : Critical f z) :
    z.1 = 0 ∨ z.2 = 0 := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hγ : AnalyticAt ℝ (fun t => dilate p t z) 0 := by
    unfold dilate
    fun_prop
  have hγ₀ : dilate p 0 z = 0 := by
    simp [dilate, zero_pow hp₁.ne', zero_pow hp₂.ne']
  refine hgood (fun t => dilate p t z) z.1 z.2 hγ hγ₀
    (ht.mono fun t ht' => critical_dilate hf hscale ht' hz) ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht] with t ht'
    change z.1 = (t ^ p.1)⁻¹ • (t ^ p.1 • z.1)
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht'.ne'), one_smul]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht] with t ht'
    change z.2 = (t ^ p.2)⁻¹ • (t ^ p.2 • z.2)
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht'.ne'), one_smul]

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11206.main := by
  intro f p d hf hp₁ hp₂ hscale
  constructor
  · intro hgood q _ _ γ a b _ _ hcrit ha hb
    by_contra hn
    obtain ⟨ha₀, hb₀⟩ := not_or.mp hn
    have ha' : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t ^ q.1)⁻¹ • (γ t).1 ≠ 0 :=
      ha.eventually_ne ha₀
    have hb' : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t ^ q.2)⁻¹ • (γ t).2 ≠ 0 :=
      hb.eventually_ne hb₀
    have hfalse : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [hcrit, ha', hb'] with t ht hta htb
      rcases no_critical_off_axes hf hp₁ hp₂ hscale hgood (γ t) ht with h | h
      · exact hta (by rw [h, smul_zero])
      · exact htb (by rw [h, smul_zero])
    exact hfalse.exists.choose_spec
  · intro h
    exact h p hp₁ hp₂
