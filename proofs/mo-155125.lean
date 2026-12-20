import OMAStatements.S_mo_155125
import Mathlib
open scoped InnerProductSpace ComplexConjugate
open OMA.S_mo_155125 ContinuousLinearMap

namespace OMA_Helpers
variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma denseAdj (J : V →L[ℂ] H) (hi : Function.Injective J) :
    DenseRange (adjoint J) := by
  change Dense (↑(adjoint J).range : Set V)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← J.orthogonal_ker,
    LinearMap.ker_eq_bot.mpr hi]
  simp

lemma bij (T : V →L[ℂ] V) (hs : adjoint T = T) (c : ℝ) (hc : 0 < c)
    (h : ∀ u, c * ‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re) : Function.Bijective T := by
  have ha : AntilipschitzWith ⟨c⁻¹, by positivity⟩ T := by
    apply T.antilipschitz_of_bound
    intro u
    change ‖u‖ ≤ c⁻¹ * ‖T u‖
    rw [le_inv_mul_iff₀ hc]
    by_cases hu : u = 0
    · simp [hu]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu)
    calc
      _ = c * ‖u‖ ^ 2 := by ring
      _ ≤ _ := h u
      _ ≤ ‖⟪u, T u⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ _ := norm_inner_le_norm _ _
  have hd := denseAdj T ha.injective
  rw [hs] at hd
  refine ⟨ha.injective, fun x => ?_⟩
  change x ∈ Set.range T
  rw [← (ha.isClosed_range T.uniformContinuous).closure_eq]
  exact hd x

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_155125.main := by
  intro V H _ _ _ _ _ _ J B a b hi hd hj hs ha ha' _ hb G
  have lower (u : V) :
      (1 - a) * (referenceForm J u u).re - b * ‖J u‖ ^ 2 ≤
        (perturbedForm J B u u).re := by
    rw [perturbedForm, Complex.add_re]
    linarith [hb u, (abs_le.mp (Complex.abs_re_le_norm ⟪u, B u⟫_ℂ)).1]
  have ref (u : V) : (referenceForm J u u).re = ‖u‖ ^ 2 - ‖J u‖ ^ 2 := by
    simp [referenceForm, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  let T : V →L[ℂ] V := 1 + B + (b : ℂ) • (adjoint J).comp J
  have ts : adjoint T = T := by
    ext u
    apply ext_inner_left ℂ
    intro v
    rw [adjoint_inner_right]
    simp [T, inner_add_left, inner_add_right, ← adjoint_inner_left B, hs.adjoint_eq]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, adjoint_inner_left, adjoint_inner_right]
  have tf (v u : V) : ⟪v, T u⟫_ℂ =
      perturbedForm J B v u + (↑(b + 1) : ℂ) * ⟪J v, J u⟫_ℂ := by
    simp [T, perturbedForm, referenceForm, adjoint_inner_right]
    ring
  have tb : Function.Bijective T := by
    apply bij T ts (1 - a) (by linarith)
    intro u
    rw [tf, Complex.add_re, Complex.mul_re]
    have l := lower u
    rw [ref] at l
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
    nlinarith [mul_nonneg ha (sq_nonneg ‖J u‖)]
  let E := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr tb.1)
    (LinearMap.range_eq_top.mpr tb.2)
  let R : H → H := J ∘ E.symm ∘ (adjoint J)
  have gr (w : H) : (R w, w - (↑(b + 1) : ℂ) • R w) ∈ G := by
    let u := E.symm (adjoint J w)
    have hu : T u = adjoint J w := E.apply_symm_apply _
    refine ⟨u, rfl, fun v => ?_⟩
    change perturbedForm J B v u = ⟪J v, w - (↑(b + 1) : ℂ) • J u⟫_ℂ
    rw [inner_sub_right, inner_smul_right, ← adjoint_inner_right, ← hu, tf]
    abel
  have symmG (x y : H) (h : (x,y) ∈ G) (p q : H) (k : (p,q) ∈ G) :
      ⟪x,q⟫_ℂ = ⟪y,p⟫_ℂ := by
    obtain ⟨u, hu, fu⟩ := h
    obtain ⟨v, hv, fv⟩ := k
    change J u = x at hu
    change J v = p at hv
    subst x p
    rw [← fv u, ← inner_conj_symm, ← fu v]
    simp [perturbedForm, referenceForm, inner_conj_symm,
      ← adjoint_inner_left B, hs.adjoint_eq]
  have dr : DenseRange R :=
    hd.comp (E.symm.surjective.denseRange.comp (denseAdj J hi) E.symm.continuous) J.continuous
  refine ⟨?_, ?_, fun x y => ⟨symmG x y, ?_⟩, ?_, ?_⟩
  · apply Dense.mono _ dr
    rintro _ ⟨w, rfl⟩
    exact ⟨_, gr w⟩
  · intro x y z hy hz
    apply ext_inner_left ℂ
    have e : (fun t : H => ⟪t,y⟫_ℂ) = (fun t : H => ⟪t,z⟫_ℂ) := by
      apply dr.equalizer (by fun_prop) (by fun_prop)
      funext w
      exact (symmG _ _ (gr w) _ _ hy).trans (symmG _ _ (gr w) _ _ hz).symm
    exact congrFun e
  · intro h
    let s : ℂ := ↑(b + 1)
    let w := y + s • x
    have aux (p q : H) (k : ∀ u v, (u,v) ∈ G → ⟪p,v⟫_ℂ = ⟪q,u⟫_ℂ)
        (t : H) : ⟪p,t⟫_ℂ = ⟪q + s • p,R t⟫_ℂ := by
      have l : ⟪p,t - s • R t⟫_ℂ = ⟪q,R t⟫_ℂ := k _ _ (gr t)
      rw [inner_sub_right, inner_smul_right] at l
      rw [inner_add_left, inner_smul_left, show conj s = s from Complex.conj_ofReal _]
      exact sub_eq_iff_eq_add.mp l
    have ex : R w = x := by
      apply ext_inner_right ℂ
      intro t
      rw [aux _ _ (symmG _ _ (gr w)), aux _ _ h]
      change ⟪w - s • R w + s • R w, R t⟫_ℂ = ⟪w,R t⟫_ℂ
      rw [sub_add_cancel]
    have g : (R w, w - s • R w) ∈ G := gr w
    rw [ex, show w - s • x = y by simp [w]] at g
    exact g
  · rintro x y ⟨u, hu, fu⟩
    change J u = x at hu
    subst x
    rw [← fu u]
    have j : ‖J u‖ ≤ ‖u‖ := (J.le_opNorm u).trans (by
      simpa using mul_le_mul_of_nonneg_right hj (norm_nonneg u))
    have r : 0 ≤ (referenceForm J u u).re := by
      rw [ref]
      nlinarith [norm_nonneg (J u)]
    linarith [lower u, mul_nonneg (sub_nonneg.mpr ha'.le) r]
  · rintro h x y ⟨u, hu, fu⟩
    change J u = x at hu
    subst x
    rw [inner_neg_right, ← fu u, Complex.neg_re]
    exact neg_nonpos.mpr (h u)
