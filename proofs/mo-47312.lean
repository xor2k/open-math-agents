import OMAStatements.S_mo_47312
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart
import Mathlib.Tactic

open scoped TensorProduct Matrix
open OMA.S_mo_47312

namespace OMA
namespace Split47312

private lemma continuous_ratio {E : Type*} [TopologicalSpace E] {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf₀ : ∀ t, 0 ≤ f t)
    (hg₀ : ∀ t, 0 ≤ g t) :
    Continuous (fun t => f t / Real.sqrt (f t + g t)) := by
  have hc : Continuous (fun t => Real.sqrt (f t + g t)) :=
    Real.continuous_sqrt.comp (hf.add hg)
  have hb (t : E) : f t / Real.sqrt (f t + g t) ≤ Real.sqrt (f t + g t) := by
    by_cases h : Real.sqrt (f t + g t) = 0
    · simp [h]
    · apply (div_le_iff₀ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h))).2
      rw [Real.mul_self_sqrt (add_nonneg (hf₀ t) (hg₀ t))]
      exact le_add_of_nonneg_right (hg₀ t)
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases h : Real.sqrt (f t + g t) = 0
  · have hh : Filter.Tendsto (fun u => Real.sqrt (f u + g u)) (nhds t) (nhds 0) :=
      h ▸ hc.continuousAt
    simpa only [ContinuousAt, h, div_zero] using
      squeeze_zero' (Filter.Eventually.of_forall fun u => div_nonneg (hf₀ u) (Real.sqrt_nonneg _))
        (Filter.Eventually.of_forall hb) hh
  · exact hf.continuousAt.div hc.continuousAt h

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma cfc_real_nonneg (z : B) (_hz : IsStarNormal z) (f : ℂ → ℝ)
    (hf : Continuous f) (hf₀ : ∀ t, 0 ≤ f t) :
    0 ≤ cfc (fun t : ℂ => (f t : ℂ)) z := by
  let g : ℂ → ℂ := fun t => (Real.sqrt (f t) : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hf)
  have he : cfc (fun t : ℂ => (f t : ℂ)) z = star (cfc g z) * cfc g z := by
    have hg' : Continuous (fun t => star (g t)) := continuous_star.comp hg
    rw [← cfc_star, ← cfc_mul (fun t => star (g t)) g z hg'.continuousOn hg.continuousOn]
    apply cfc_congr
    intro t _
    simp [g, ← Complex.ofReal_mul, Real.mul_self_sqrt (hf₀ t)]
  rw [he]
  exact star_mul_self_nonneg _

omit [PartialOrder B] [StarOrderedRing B] in
private lemma normal_parts (p r : B) (hp : IsSelfAdjoint p) (hr : IsSelfAdjoint r)
    (hpr : Commute p r) :
    IsStarNormal (p + Complex.I • r) ∧
      (realPart (p + Complex.I • r) : B) = p ∧
      (imaginaryPart (p + Complex.I • r) : B) = r := by
  have hs : star (p + Complex.I • r) = p - Complex.I • r := by
    simp [hp.star_eq, hr.star_eq, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [isStarNormal_iff, hs]
    have hc : Commute p (Complex.I • r) := hpr.smul_right _
    exact ((Commute.refl p).add_right hc).sub_left (hc.symm.add_right (Commute.refl _))
  · rw [realPart_apply_coe, hs]
    rw [show p + Complex.I • r + (p - Complex.I • r) = (2 : ℝ) • p by
      rw [sub_eq_add_neg, two_smul ℝ]; abel]
    rw [smul_smul]
    norm_num
  · rw [imaginaryPart_apply_coe, hs]
    rw [show p + Complex.I • r - (p - Complex.I • r) = (2 : ℝ) • (Complex.I • r) by
      rw [sub_eq_add_neg, two_smul ℝ]; abel]
    rw [smul_smul]
    norm_num [smul_smul, Complex.I_mul_I]

private lemma split_sqrt (p r : B) (hp : 0 ≤ p) (hr : 0 ≤ r) (hpr : Commute p r) :
    ∃ u v : B, 0 ≤ u ∧ 0 ≤ v ∧ Commute u v ∧ u + v = CFC.sqrt (p + r) ∧
      u * (u + v) = p ∧ v * (u + v) = r := by
  let z : B := p + Complex.I • r
  obtain ⟨hz, hre, him⟩ := normal_parts p r hp.isSelfAdjoint hr.isSelfAdjoint hpr
  change IsStarNormal z at hz
  change (realPart z : B) = p at hre
  change (imaginaryPart z : B) = r at him
  let f : ℂ → ℝ := fun t => max t.re 0
  let g : ℂ → ℝ := fun t => max t.im 0
  let k : ℂ → ℝ := fun t => Real.sqrt (f t + g t)
  let a : ℂ → ℝ := fun t => f t / k t
  let b : ℂ → ℝ := fun t => g t / k t
  let F (φ : ℂ → ℝ) : B := cfc (fun t : ℂ => (φ t : ℂ)) z
  have hf : Continuous f := Complex.continuous_re.max continuous_const
  have hg : Continuous g := Complex.continuous_im.max continuous_const
  have hf₀ (t) : 0 ≤ f t := le_max_right _ _
  have hg₀ (t) : 0 ≤ g t := le_max_right _ _
  have hk : Continuous k := Real.continuous_sqrt.comp (hf.add hg)
  have hk₀ (t) : 0 ≤ k t := Real.sqrt_nonneg _
  have hks (t) : k t * k t = f t + g t := Real.mul_self_sqrt (add_nonneg (hf₀ t) (hg₀ t))
  have ha : Continuous a := continuous_ratio hf hg hf₀ hg₀
  have hb : Continuous b := by
    simpa only [a, b, k, add_comm] using continuous_ratio hg hf hg₀ hf₀
  have hFadd (φ ψ : ℂ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ) :
      F (fun t => φ t + ψ t) = F φ + F ψ := by
    simpa only [F, Complex.ofReal_add] using cfc_add z
      (fun t => (φ t : ℂ)) (fun t => (ψ t : ℂ))
      (Complex.continuous_ofReal.comp hφ).continuousOn
      (Complex.continuous_ofReal.comp hψ).continuousOn
  have hFmul (φ ψ : ℂ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ) :
      F (fun t => φ t * ψ t) = F φ * F ψ := by
    simpa only [F, Complex.ofReal_mul] using cfc_mul
      (fun t => (φ t : ℂ)) (fun t => (ψ t : ℂ)) z
      (Complex.continuous_ofReal.comp hφ).continuousOn
      (Complex.continuous_ofReal.comp hψ).continuousOn
  have hmax (w : B) (hw : 0 ≤ w) : cfc (fun x : ℝ => max x 0) w = w := by
    rw [← cfc_id' ℝ w hw.isSelfAdjoint]
    conv_lhs => arg 2; rw [cfc_id' ℝ w hw.isSelfAdjoint]
    exact cfc_congr fun t ht => max_eq_left (spectrum_nonneg_of_nonneg hw ht)
  have hcont : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
  have hFp : F f = p := by
    change cfc (fun t : ℂ => (max t.re 0 : ℝ)) z = p
    rw [cfc_comp_re _ z hcont.continuousOn hz, hre, hmax p hp]
  have hFr : F g = r := by
    change cfc (fun t : ℂ => (max t.im 0 : ℝ)) z = r
    rw [cfc_comp_im _ z hcont.continuousOn hz, him, hmax r hr]
  have hroot : CFC.sqrt (p + r) = F k := by
    apply (CFC.sqrt_eq_iff _ _ (add_nonneg hp hr) (cfc_real_nonneg z hz k hk hk₀)).2
    rw [← hFmul _ _ hk hk]
    simp_rw [hks]
    rw [hFadd _ _ hf hg, hFp, hFr]
  have hsum : F a + F b = F k := by
    rw [← hFadd _ _ ha hb]
    apply congrArg F
    funext t
    change f t / k t + g t / k t = k t
    rw [← add_div, ← hks t]
    by_cases h : k t = 0
    · simp [h]
    · exact mul_div_cancel_right₀ _ h
  have hcancel (t : ℂ) : a t * k t = f t ∧ b t * k t = g t := by
    change f t / k t * k t = f t ∧ g t / k t * k t = g t
    by_cases h : k t = 0
    · have hfg := hks t
      rw [h, zero_mul] at hfg
      have h₁ : f t = 0 := by linarith [hf₀ t, hg₀ t]
      have h₂ : g t = 0 := by linarith [hf₀ t, hg₀ t]
      simp [h₁, h₂]
    · exact ⟨div_mul_cancel₀ _ h, div_mul_cancel₀ _ h⟩
  refine ⟨F a, F b, cfc_real_nonneg z hz a ha (fun t => div_nonneg (hf₀ t) (hk₀ t)),
    cfc_real_nonneg z hz b hb (fun t => div_nonneg (hg₀ t) (hk₀ t)), ?_,
    hsum.trans hroot.symm, ?_, ?_⟩
  · show F a * F b = F b * F a
    rw [← hFmul _ _ ha hb, ← hFmul _ _ hb ha]
    simp_rw [mul_comm (a _) (b _)]
  · rw [hsum, ← hFmul _ _ ha hk]
    simp_rw [(hcancel _).1]
    exact hFp
  · rw [hsum, ← hFmul _ _ hb hk]
    simp_rw [(hcancel _).2]
    exact hFr

private lemma contraction_form (x a b : B) (hx : ‖x‖ ≤ 1) :
    0 ≤ star a * a + star b * b + (star a * x * b + star b * star x * a) := by
  have hx' : star x * x ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg x)).1
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg x]
  have h := add_nonneg (star_mul_self_nonneg (a + x * b))
    (star_left_conjugate_nonneg (sub_nonneg.mpr hx') b)
  convert h using 1
  simp only [star_add, star_mul]
  noncomm_ring

omit [PartialOrder B] [StarOrderedRing B] in
private lemma diagonal_form (p r u v a b : B)
    (hu : star u = u) (hv : star v = v) (huv : Commute u v)
    (hp : u * (u + v) = p) (hr : v * (u + v) = r) :
    star a * (p * a) + star b * (r * b) =
      star (u * a + v * b) * (u * a + v * b) + star (a - b) * (u * v) * (a - b) := by
  calc
    _ = star a * (u * (u + v) * a) + star b * ((u * v + v * v) * b) := by
      rw [← hp, ← hr, mul_add v, ← huv.eq]
    _ = star (u * a + v * b) * (u * a + v * b) +
        star (a - b) * (u * v) * (a - b) + star b * (u * v - v * u) * a := by
      simp only [star_add, star_sub, star_mul, hu, hv]
      noncomm_ring
    _ = _ := by rw [huv.eq, sub_self, mul_zero, zero_mul, add_zero]

private lemma positive_lift (p r q s x : B) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hs : 0 ≤ s) (hpr : Commute p r) (hqs : Commute q s)
    (hx : ‖x‖ ≤ 1) :
    ∃ y₀₀ y₀₁ y₁₀ y₁₁ : B,
      isPositive (liftMatrix p r q s y₀₀ y₀₁ y₁₀ y₁₁) ∧
      blockMatrix (p + r) (q + s) (CFC.sqrt (p + r) * x * CFC.sqrt (q + s)) =
        blockMatrix p q y₀₀ + blockMatrix p s y₀₁ +
          blockMatrix r q y₁₀ + blockMatrix r s y₁₁ - blockMatrix (p + r) (q + s) 0 := by
  obtain ⟨u, v, hu, hv, huv, htop, hup, hvr⟩ := split_sqrt p r hp hr hpr
  obtain ⟨w, z, hw, hz, hwz, hbot, hwq, hzs⟩ := split_sqrt q s hq hs hqs
  have hU := hu.isSelfAdjoint.star_eq
  have hV := hv.isSelfAdjoint.star_eq
  have hW := hw.isSelfAdjoint.star_eq
  have hZ := hz.isSelfAdjoint.star_eq
  refine ⟨u * x * w, u * x * z, v * x * w, v * x * z, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.IsHermitian]
    apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [liftMatrix, hp.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq,
        hq.isSelfAdjoint.star_eq, hs.isSelfAdjoint.star_eq]
  · intro t
    let a := u * t 0 + v * t 1
    let b := w * t 2 + z * t 3
    have h₁ := diagonal_form p r u v (t 0) (t 1) hU hV huv hup hvr
    have h₂ := diagonal_form q s w z (t 2) (t 3) hW hZ hwz hwq hzs
    have h₃ := contraction_form x a b hx
    have h₄ := star_left_conjugate_nonneg (huv.mul_nonneg hu hv) (t 0 - t 1)
    have h₅ := star_left_conjugate_nonneg (hwz.mul_nonneg hw hz) (t 2 - t 3)
    refine (add_nonneg (add_nonneg h₃ h₄) h₅).trans_eq ?_
    have he : star a * a + star b * b + (star a * x * b + star b * star x * a) +
        star (t 0 - t 1) * (u * v) * (t 0 - t 1) +
        star (t 2 - t 3) * (w * z) * (t 2 - t 3) =
        (star a * a + star (t 0 - t 1) * (u * v) * (t 0 - t 1)) +
        (star b * b + star (t 2 - t 3) * (w * z) * (t 2 - t 3)) +
        (star a * x * b + star b * star x * a) := by abel
    rw [he, ← h₁, ← h₂]
    simp [Fin.sum_univ_four, liftMatrix, a, b, star_mul, hU, hV, hW, hZ]
    noncomm_ring
  · rw [← htop, ← hbot]
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;>
      simp [blockMatrix] <;> noncomm_ring

private lemma tensor_left_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ι : (A ⊗[ℂ] A) →⋆ₐ[ℂ] B) {a : A} (ha : 0 ≤ a) :
    0 ≤ ι (a ⊗ₜ[ℂ] 1) := by
  let t := CFC.sqrt a
  have ht : star t = t := (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq
  have he : star (ι (t ⊗ₜ[ℂ] 1)) * ι (t ⊗ₜ[ℂ] 1) = ι (a ⊗ₜ[ℂ] 1) := by
    rw [← map_star, ← map_mul, TensorProduct.star_tmul, ht, star_one,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, CFC.sqrt_mul_sqrt_self a ha]
  rw [← he]
  exact star_mul_self_nonneg _

private lemma tensor_right_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ι : (A ⊗[ℂ] A) →⋆ₐ[ℂ] B) {a : A} (ha : 0 ≤ a) :
    0 ≤ ι (1 ⊗ₜ[ℂ] a) := by
  let t := CFC.sqrt a
  have ht : star t = t := (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq
  have he : star (ι (1 ⊗ₜ[ℂ] t)) * ι (1 ⊗ₜ[ℂ] t) = ι (1 ⊗ₜ[ℂ] a) := by
    rw [← map_star, ← map_mul, TensorProduct.star_tmul, ht, star_one,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, CFC.sqrt_mul_sqrt_self a ha]
  rw [← he]
  exact star_mul_self_nonneg _

omit [PartialOrder B] [StarOrderedRing B] in
private lemma tensor_commute {A : Type*} [CStarAlgebra A]
    (ι : (A ⊗[ℂ] A) →⋆ₐ[ℂ] B) (a c : A) :
    Commute (ι (a ⊗ₜ[ℂ] 1)) (ι (1 ⊗ₜ[ℂ] c)) := by
  show ι (a ⊗ₜ[ℂ] 1) * ι (1 ⊗ₜ[ℂ] c) = ι (1 ⊗ₜ[ℂ] c) * ι (a ⊗ₜ[ℂ] 1)
  simp only [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

end Split47312
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_47312.main := by
  intro A B _ _ _ _ _ _ ι a b c d x ha hb hc hd hx
  dsimp only
  intro _
  exact OMA.Split47312.positive_lift _ _ _ _ x
    (OMA.Split47312.tensor_left_nonneg ι ha) (OMA.Split47312.tensor_right_nonneg ι hc)
    (OMA.Split47312.tensor_left_nonneg ι hb) (OMA.Split47312.tensor_right_nonneg ι hd)
    (OMA.Split47312.tensor_commute ι a c) (OMA.Split47312.tensor_commute ι b d) hx
