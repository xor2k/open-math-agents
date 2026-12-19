import OMAStatements.S_mo_209604
import Mathlib

open scoped ContDiff

open OMA.S_mo_209604 in
theorem OMA.solution : type_of% @OMA.S_mo_209604.main := by
  intro n r gamma hC
  have hsm : ∀ f : Spacetime n → Spinor r, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (diracValue gamma f) := by
    intro f hf
    unfold diracValue
    apply ContDiff.sum
    intro i _
    have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
    have h2 : ContDiff ℝ ∞ (fun x => fderiv ℝ f x (axis i)) := h1.clm_apply contDiff_const
    exact ((gamma i).restrictScalars ℝ).contDiff.comp h2
  have hsf : ∀ f : smoothFields n r, ContDiff ℝ ∞ f.val := fun f => f.2
  let D : (smoothFields n r) →ₗ[ℂ] (smoothFields n r) :=
    { toFun := fun f => ⟨diracValue gamma f.val, hsm f.val f.2⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        funext x
        have hf : DifferentiableAt ℝ f.val x := ((hsf f).differentiable (by simp)) x
        have hg : DifferentiableAt ℝ g.val x := ((hsf g).differentiable (by simp)) x
        show diracValue gamma (f.val + g.val) x = diracValue gamma f.val x + diracValue gamma g.val x
        simp only [diracValue, fderiv_add hf hg, ContinuousLinearMap.add_apply, map_add,
          Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext x
        have hf : DifferentiableAt ℝ f.val x := ((hsf f).differentiable (by simp)) x
        show diracValue gamma (c • f.val) x = c • diracValue gamma f.val x
        simp only [diracValue, fderiv_const_smul hf c, ContinuousLinearMap.smul_apply, map_smul,
          Finset.smul_sum] }
  have hD : ∀ f x, (D f).val x = diracValue gamma f.val x := fun _ _ => rfl
  refine ⟨D, hD, ?_, ?_⟩
  · have key : ∀ (c : Spacetime n → ℝ) (c' : Spacetime n →L[ℝ] ℝ) (w : Spinor r) x,
        HasFDerivAt c c' x →
        diracValue gamma (fun y => c y • w) x = ∑ i, gamma i (c' (axis i) • w) := by
      intro c c' w x h
      unfold diracValue
      rw [(h.smul_const w).fderiv]
      simp
    have hax : ∀ i : Fin (n + 1), axis i 0 = if i = 0 then 1 else 0 := by
      intro i; simp [axis, eq_comm]
    let v : Spinor r := fun _ => 1
    let w : Spinor r := gamma 0 v + gamma 0 v
    have hw : gamma 0 w = v := by
      have := hC 0 0 v
      simp [metric] at this
      simpa [w] using this
    have hc0 : ContDiff ℝ ∞ (fun x : Spacetime n => x 0) := contDiff_apply ℝ ℝ 0
    let f0 : smoothFields n r := ⟨fun x => (x 0 * x 0) • v, by
      show ContDiff ℝ ∞ _
      exact (hc0.mul hc0).smul contDiff_const⟩
    have h1 : (D f0).val = fun x => (x 0) • w := by
      funext x
      rw [hD]
      have hd : HasFDerivAt (fun x : Spacetime n => x 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0) x :=
        hasFDerivAt_apply (𝕜 := ℝ) 0 x
      show diracValue gamma (fun y => (y 0 * y 0) • v) x = _
      rw [key (fun y => y 0 * y 0) _ v x (hd.mul hd)]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [hax, w, smul_add, add_smul]
      · intro b _ hb
        simp [hax, hb]
      · simp
    refine ⟨f0, fun h => ?_⟩
    have h2 := congrArg (fun g : smoothFields n r => g.val 0 0) h
    simp only [hD] at h2
    rw [h1] at h2
    have hd : HasFDerivAt (fun x : Spacetime n => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0) 0 :=
      hasFDerivAt_apply (𝕜 := ℝ) 0 0
    rw [key _ _ w 0 hd] at h2
    rw [Finset.sum_eq_single (0 : Fin (n + 1))] at h2
    · simp [hax, hw, v] at h2
    · intro b _ hb
      simp [hax, hb]
    · simp
  · have hmap : ∀ f ∈ LinearMap.ker (D.comp D), D f ∈ LinearMap.ker (D.comp D) := by
      intro f hf
      simp only [LinearMap.mem_ker, LinearMap.comp_apply] at hf ⊢
      rw [hf, map_zero]
    refine ⟨D.restrict hmap, fun f => rfl, ?_⟩
    rintro _ ⟨f, rfl⟩
    apply Subtype.ext
    have := f.2
    simp only [LinearMap.mem_ker, LinearMap.comp_apply] at this
    exact this
