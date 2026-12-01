import OMAStatements.S_mo_203584
import Mathlib

open scoped InnerProductSpace ComplexStarModule

namespace OMA.P203584

section Schur

variable {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Disjoint continuous functions of a self-adjoint intertwiner give invariant kernels. -/
private theorem selfAdjoint_scalar (U : G → E ≃ₗᵢ[ℂ] E)
    (hirr : ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ g x, x ∈ W → U g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hcomm : ∀ g, Commute A (U g : E →L[ℂ] E)) :
    ∃ r : ℝ, A = algebraMap ℝ (E →L[ℂ] E) r := by
  nontriviality (E →L[ℂ] E)
  have no_lt : ∀ a ∈ spectrum ℝ A, ∀ b ∈ spectrum ℝ A, ¬ a < b := by
    intro a ha b hb hab
    let m := (a + b) / 2
    let f : ℝ → ℝ := fun t => max 0 (t - m)
    let k : ℝ → ℝ := fun t => max 0 (m - t)
    have hf : Continuous f := continuous_const.max (continuous_id.sub continuous_const)
    have hk : Continuous k := continuous_const.max (continuous_const.sub continuous_id)
    have hne (q : ℝ → ℝ) (hq : Continuous q) (t : ℝ) (ht : t ∈ spectrum ℝ A)
        (hn : q t ≠ 0) : cfc q A ≠ 0 := by
      intro hz
      have hz' : cfc q A = cfc (fun _ : ℝ => 0) A := by simpa using hz
      exact hn (eqOn_of_cfc_eq_cfc hz' hq.continuousOn continuousOn_const hA ht)
    have hfne : cfc f A ≠ 0 := hne f hf b hb (by
      have : 0 < b - m := by dsimp [m]; linarith
      simp [f, max_eq_right this.le, this.ne'])
    have hkne : cfc k A ≠ 0 := hne k hk a ha (by
      have : 0 < m - a := by dsimp [m]; linarith
      simp [k, max_eq_right this.le, this.ne'])
    have hmul : cfc f A * cfc k A = 0 := by
      rw [← cfc_mul f k A hf.continuousOn hk.continuousOn, ← cfc_const_zero (R := ℝ) (a := A)]
      apply cfc_congr
      intro t _
      rcases le_total t m with h | h
      · simp [f, k, max_eq_left (sub_nonpos.mpr h)]
      · simp [f, k, max_eq_left (sub_nonpos.mpr h)]
    rcases hirr (cfc f A).ker (cfc f A).isClosed_ker (by
      intro g x hx
      change cfc f A x = 0 at hx
      change cfc f A (U g x) = 0
      have hc := congrArg (fun B : E →L[ℂ] E => B x) ((hcomm g).cfc_real f).eq
      change cfc f A (U g x) = U g (cfc f A x) at hc
      simpa [hx] using hc) with hker | hker
    · apply hkne
      ext x
      have hx : cfc k A x ∈ (cfc f A).ker := by
        change cfc f A (cfc k A x) = 0
        exact congrArg (fun B : E →L[ℂ] E => B x) hmul
      simpa [hker] using hx
    · apply hfne
      ext x
      have hx : x ∈ (cfc f A).ker := by simp [hker]
      exact hx
  obtain ⟨r, hr⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA
  refine ⟨r, CFC.eq_algebraMap_of_spectrum_subset_singleton A r ?_ hA⟩
  intro t ht
  exact Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp (no_lt r hr t ht))
    (not_lt.mp (no_lt t ht r hr)))

/-- The bounded complex intertwiners of an irreducible unitary family are scalars. -/
private theorem complex_schur (U : G → E ≃ₗᵢ[ℂ] E)
    (hirr : ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ g x, x ∈ W → U g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (A : E →L[ℂ] E) (hA : ∀ g, Commute A (U g : E →L[ℂ] E)) :
    ∃ c : ℂ, A = c • ContinuousLinearMap.id ℂ E := by
  have hstar (g : G) : Commute (star A) (U g : E →L[ℂ] E) := by
    let u : (E →L[ℂ] E)ˣ :=
      ⟨U g, (U g).symm,
        ContinuousLinearMap.ext (U g).apply_symm_apply,
        ContinuousLinearMap.ext (U g).symm_apply_apply⟩
    have hc : Commute A ↑u := hA g
    have hi : Commute A (star (U g : E →L[ℂ] E)) := by
      rw [LinearIsometryEquiv.star_eq_symm]
      exact hc.units_inv_right
    simpa only [star_star] using hi.star_star
  obtain ⟨r, hr⟩ := selfAdjoint_scalar U hirr (ℜ A) (ℜ A).property fun g => by
    rw [realPart_apply_coe]
    exact ((hA g).add_left (hstar g)).smul_left _
  obtain ⟨s, hs⟩ := selfAdjoint_scalar U hirr (ℑ A) (ℑ A).property fun g => by
    rw [imaginaryPart_apply_coe]
    exact (((hA g).sub_left (hstar g)).smul_left (2 : ℝ)⁻¹).smul_left _
  refine ⟨algebraMap ℝ ℂ r + Complex.I * algebraMap ℝ ℂ s, ?_⟩
  calc
    A = (ℜ A : E →L[ℂ] E) + Complex.I • (ℑ A : E →L[ℂ] E) :=
      (realPart_add_I_smul_imaginaryPart A).symm
    _ = _ := by
      rw [hr, hs]
      ext x
      simp only [add_apply, smul_apply, ContinuousLinearMap.algebraMap_apply,
        ContinuousLinearMap.id_apply, add_smul, mul_smul, algebraMap_smul]

end Schur

section Complexification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private abbrev Complexified (H : Type*) := WithLp 2 (H × H)

private theorem pair_ext {H : Type*} {p q : Complexified H}
    (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)

private def complexSmul (z : ℂ) (p : Complexified H) : Complexified H :=
  WithLp.toLp 2 (z.re • p.fst - z.im • p.snd, z.re • p.snd + z.im • p.fst)

private abbrev complexModule : Module ℂ (Complexified H) where
  smul := complexSmul
  one_smul p := by
    change complexSmul 1 p = p
    apply pair_ext <;> simp [complexSmul]
  mul_smul z w p := by
    change complexSmul (z * w) p = complexSmul z (complexSmul w p)
    apply pair_ext <;>
      simp only [complexSmul, WithLp.toLp_fst, WithLp.toLp_snd, Complex.mul_re, Complex.mul_im,
        smul_sub, smul_add, smul_smul, add_smul, sub_smul] <;> abel
  smul_zero z := by
    change complexSmul z (0 : Complexified H) = 0
    apply pair_ext <;> simp [complexSmul]
  smul_add z p q := by
    change complexSmul z (p + q) = complexSmul z p + complexSmul z q
    apply pair_ext <;>
      simp only [complexSmul, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.add_fst, WithLp.add_snd,
        smul_add] <;> abel
  add_smul z w p := by
    change complexSmul (z + w) p = complexSmul z p + complexSmul w p
    apply pair_ext <;>
      simp only [complexSmul, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.add_fst, WithLp.add_snd,
        Complex.add_re, Complex.add_im, add_smul] <;> abel
  zero_smul p := by
    change complexSmul 0 p = 0
    apply pair_ext <;> simp [complexSmul]

private def complexInner (p q : Complexified H) : ℂ :=
  ⟨⟪p.fst, q.fst⟫_ℝ + ⟪p.snd, q.snd⟫_ℝ, ⟪p.fst, q.snd⟫_ℝ - ⟪p.snd, q.fst⟫_ℝ⟩

private theorem complexInner_conj (p q : Complexified H) :
    star (complexInner q p) = complexInner p q := by
  apply Complex.ext
  · change ⟪q.fst, p.fst⟫_ℝ + ⟪q.snd, p.snd⟫_ℝ = _
    simp only [complexInner, real_inner_comm q.fst, real_inner_comm q.snd]
  · change -(⟪q.fst, p.snd⟫_ℝ - ⟪q.snd, p.fst⟫_ℝ) = _
    simp only [complexInner, real_inner_comm q.fst, real_inner_comm q.snd, neg_sub]

private theorem complexInner_add (p q r : Complexified H) :
    complexInner (p + q) r = complexInner p r + complexInner q r := by
  apply Complex.ext <;>
    simp only [complexInner, WithLp.add_fst, WithLp.add_snd, Complex.add_re, Complex.add_im,
      inner_add_left] <;> ring

private theorem complexInner_smul (z : ℂ) (p q : Complexified H) :
    complexInner (complexSmul z p) q = star z * complexInner p q := by
  apply Complex.ext <;>
    simp only [complexInner, complexSmul, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_sub_left, inner_add_left, real_inner_smul_left, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im] <;> ring

private theorem norm_sq_complexInner (p : Complexified H) :
    ‖p‖ ^ 2 = (complexInner p p).re := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [complexInner, real_inner_self_eq_norm_sq]

scoped instance : InnerProductSpace ℂ (Complexified H) where
  toModule := complexModule
  norm_smul_le z p := by
    change ‖complexSmul z p‖ ≤ ‖z‖ * ‖p‖
    apply le_of_eq
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      mul_pow, norm_sq_complexInner, norm_sq_complexInner, complexInner_smul,
      ← complexInner_conj p (complexSmul z p), complexInner_smul,
      star_mul, star_star, complexInner_conj p p, mul_comm (complexInner p p) z, ← mul_assoc,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.sq_norm, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  inner := complexInner
  norm_sq_eq_re_inner := norm_sq_complexInner
  conj_inner_symm := complexInner_conj
  add_left := complexInner_add
  smul_left p q z := complexInner_smul z p q

private theorem ofReal_smul (r : ℝ) (p : Complexified H) : (r : ℂ) • p = r • p := by
  change complexSmul (r : ℂ) p = _
  apply pair_ext <;> simp [complexSmul]

scoped instance : IsScalarTower ℝ ℂ (Complexified H) :=
  IsScalarTower.of_algebraMap_smul ofReal_smul

private theorem I_smul (p : Complexified H) :
    Complex.I • p = WithLp.toLp 2 (-p.snd, p.fst) := by
  change complexSmul Complex.I p = _
  apply pair_ext <;> simp [complexSmul]

private def complexifyLinear (T : H →ₗ[ℝ] H) : Complexified H →ₗ[ℂ] Complexified H where
  toFun p := WithLp.toLp 2 (T p.fst, T p.snd)
  map_add' p q := by apply pair_ext <;> simp
  map_smul' z p := by
    change WithLp.toLp 2 (T (complexSmul z p).fst, T (complexSmul z p).snd) =
      complexSmul z (WithLp.toLp 2 (T p.fst, T p.snd))
    apply pair_ext <;> simp [complexSmul]

private def complexifyCLM (T : H →L[ℝ] H) : Complexified H →L[ℂ] Complexified H where
  toLinearMap := complexifyLinear T.toLinearMap
  cont := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
    exact e.symm.continuous.comp (((T.continuous.comp continuous_fst).prodMk
      (T.continuous.comp continuous_snd)).comp e.continuous)

private def complexifyIsometry (u : H ≃ₗᵢ[ℝ] H) : Complexified H ≃ₗᵢ[ℂ] Complexified H where
  __ := complexifyLinear u.toLinearEquiv.toLinearMap
  invFun p := WithLp.toLp 2 (u.symm p.fst, u.symm p.snd)
  left_inv p := by apply pair_ext <;> simp [complexifyLinear]
  right_inv p := by apply pair_ext <;> simp [complexifyLinear]
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [complexifyLinear]

private theorem complexifyIsometry_apply (u : H ≃ₗᵢ[ℝ] H) (p : Complexified H) :
    complexifyIsometry u p = WithLp.toLp 2 (u p.fst, u p.snd) := rfl

private theorem complexifyIsometry_symm_apply (u : H ≃ₗᵢ[ℝ] H) (p : Complexified H) :
    (complexifyIsometry u).symm p = WithLp.toLp 2 (u.symm p.fst, u.symm p.snd) := rfl

private theorem complexifyCLM_apply (T : H →L[ℝ] H) (p : Complexified H) :
    complexifyCLM T p = WithLp.toLp 2 (T p.fst, T p.snd) := rfl

end Complexification

end OMA.P203584

open scoped OMA.P203584 in
open OMA.P203584 in
theorem OMA.solution : type_of% @OMA.S_mo_203584.main :=
  @fun G H instGroup instNorm instInner instComplete ρ _ => by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
    let U : G → Complexified H ≃ₗᵢ[ℂ] Complexified H := fun g => complexifyIsometry (ρ g)
    constructor
    · intro hirr T hT
      have hirr' (K : Submodule ℂ (Complexified H)) (hK : IsClosed (K : Set (Complexified H)))
          (hKU : ∀ g p, p ∈ K → U g p ∈ K) : K = ⊥ ∨ K = ⊤ := by
        let W := (K.restrictScalars ℝ).comap e.symm.toLinearEquiv.toLinearMap
        have hW (p : H × H) : p ∈ W ↔ e.symm p ∈ K := Iff.rfl
        rcases hirr W (hK.preimage e.symm.continuous)
          (fun p hp => (hW _).mpr (by
            change WithLp.toLp 2 (-p.2, p.1) ∈ K
            have hp' : WithLp.toLp 2 p ∈ K := (hW p).mp hp
            simpa only [I_smul, WithLp.toLp_fst, WithLp.toLp_snd] using K.smul_mem Complex.I hp'))
          (fun g p hp => (hW _).mpr (hKU g (e.symm p) ((hW p).mp hp))) with hbot | htop
        · left
          refine eq_bot_iff.mpr fun p hp => ?_
          rw [Submodule.mem_bot]
          have hw : e p ∈ W := (hW _).mpr (by simpa using hp)
          rw [hbot, Submodule.mem_bot] at hw
          exact e.injective (by simpa using hw)
        · right
          refine top_unique fun p _ => ?_
          have hw : e p ∈ W := by rw [htop]; exact Submodule.mem_top
          simpa using (hW _).mp hw
      obtain ⟨c, hA⟩ := complex_schur U hirr' (complexifyCLM T) fun g => by
        apply ContinuousLinearMap.ext
        intro p
        change complexifyCLM T (U g p) = U g (complexifyCLM T p)
        simp only [U, complexifyIsometry_apply, complexifyCLM_apply, WithLp.toLp_fst,
          WithLp.toLp_snd, hT g]
      refine ⟨c.re, ContinuousLinearMap.ext fun x => ?_⟩
      have hx := congrArg (fun A : Complexified H →L[ℂ] Complexified H =>
        (A (WithLp.toLp 2 (x, 0))).fst) hA
      change T x = (complexSmul c (WithLp.toLp 2 (x, (0 : H)))).fst at hx
      simpa [complexSmul] using hx
    · intro hscalar W hW hI hU
      let K : Submodule ℂ (Complexified H) :=
        { carrier := {p | e p ∈ W}
          zero_mem' := W.zero_mem
          add_mem' hp hq := W.add_mem hp hq
          smul_mem' z p hp := by
            change e p ∈ W at hp
            change e (complexSmul z p) ∈ W
            have h : e (complexSmul z p) = z.re • e p + z.im • (- (e p).2, (e p).1) := by
              apply Prod.ext <;> simp [e, complexSmul, sub_eq_add_neg, smul_neg]
            rw [h]
            exact W.add_mem (W.smul_mem z.re hp) (W.smul_mem z.im (hI (e p) hp)) }
      have hK : IsClosed (K : Set (Complexified H)) := hW.preimage e.continuous
      have : CompleteSpace K := hK.completeSpace_coe
      let P := K.starProjection
      have hKU (g : G) (p : Complexified H) (hp : p ∈ K) : U g p ∈ K :=
        hU g (e p) hp
      have hUsymm (g : G) (p : Complexified H) : (U g).symm p = U g⁻¹ p := by
        simp only [U, complexifyIsometry_apply, complexifyIsometry_symm_apply, map_inv,
          LinearIsometryEquiv.inv_def]
      have hP (g : G) (p : Complexified H) : P (U g p) = U g (P p) := by
        apply K.eq_starProjection_of_mem_of_inner_eq_zero (hKU g _ (K.starProjection_apply_mem p))
        intro q hq
        have hq' : (U g).symm q ∈ K := by rw [hUsymm]; exact hKU _ _ hq
        rw [← (U g).map_sub, ← (U g).apply_symm_apply q, (U g).inner_map_map]
        exact K.starProjection_inner_eq_zero p _ hq'
      let j : H →L[ℝ] Complexified H := e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ H H)
      let A : H →L[ℝ] H := (WithLp.fstL 2 ℝ H H).comp ((P.restrictScalars ℝ).comp j)
      let B : H →L[ℝ] H := (WithLp.sndL 2 ℝ H H).comp ((P.restrictScalars ℝ).comp j)
      have hj (g : G) (x : H) : j (ρ g x) = U g (j x) := by
        change WithLp.toLp 2 (ρ g x, (0 : H)) = WithLp.toLp 2 (ρ g x, ρ g 0)
        rw [map_zero]
      obtain ⟨a, ha⟩ := hscalar A fun g x => by
        change (P (j (ρ g x))).fst = ρ g (P (j x)).fst
        rw [hj, hP]
        rfl
      obtain ⟨b, hb⟩ := hscalar B fun g x => by
        change (P (j (ρ g x))).snd = ρ g (P (j x)).snd
        rw [hj, hP]
        rfl
      let α : ℂ := ⟨a, b⟩
      have horigin (x : H) : P (j x) = α • j x := by
        have hx := congrArg (fun T : H →L[ℝ] H => T x) ha
        have hy := congrArg (fun T : H →L[ℝ] H => T x) hb
        change (P (j x)).fst = a • x at hx
        change (P (j x)).snd = b • x at hy
        change P (j x) = complexSmul α (WithLp.toLp 2 (x, (0 : H)))
        apply pair_ext <;> simp [complexSmul, α, hx, hy]
      have hPscalar (p : Complexified H) : P p = α • p := by
        have hp : p = j p.fst + Complex.I • j p.snd := by
          rw [I_smul]
          apply pair_ext <;> simp [j, e]
        calc
          P p = P (j p.fst + Complex.I • j p.snd) := congrArg P hp
          _ = α • (j p.fst + Complex.I • j p.snd) := by
            simp only [map_add, map_smul, horigin, smul_add, smul_comm Complex.I α]
          _ = α • p := congrArg (α • ·) hp.symm
      by_cases hz : α = 0
      · left
        refine eq_bot_iff.mpr fun p hp => ?_
        rw [Submodule.mem_bot]
        have hp' : e.symm p ∈ K := by
          change e (e.symm p) ∈ W
          simpa using hp
        have heq : P (e.symm p) = e.symm p := K.starProjection_eq_self_iff.mpr hp'
        rw [hPscalar, hz, zero_smul] at heq
        exact e.symm.injective (by simpa using heq.symm)
      · right
        refine top_unique fun p _ => ?_
        have heq : P (α⁻¹ • e.symm p) = e.symm p := by
          rw [hPscalar, smul_smul, mul_inv_cancel₀ hz, one_smul]
        have hp : e.symm p ∈ K := heq ▸ K.starProjection_apply_mem _
        change e (e.symm p) ∈ W at hp
        simpa using hp
