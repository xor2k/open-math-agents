import OMAStatements.S_mo_371225

open OMA.S_mo_371225 Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Gradient InnerProductSpace

namespace TwoBalls

abbrev X := E 3

private lemma smooth (a b : X) (hab : 4 ≤ dist a b) :
    SmoothBoundary (ball a 1 ∪ ball b 1) := by
  intro x hx
  have aux (u v : X) (hu : x ∈ frontier (ball u 1)) (hd : 4 ≤ dist u v)
      (he : ball a 1 ∪ ball b 1 = ball u 1 ∪ ball v 1) :
      ∃ (U : Set X) (ρ : X → ℝ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧
        ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧ ∀ y ∈ U, y ∈ ball a 1 ∪ ball b 1 ↔ ρ y < 0 := by
    have h : dist x u = 1 := mem_sphere.mp (frontier_ball_subset_sphere hu)
    have hn : ‖x - u‖ = 1 := by rwa [← dist_eq_norm]
    refine ⟨ball u 2, fun y => ‖y - u‖ ^ 2 - 1, isOpen_ball,
      mem_ball.mpr (by linarith), by
        have hs : ContDiff ℝ ∞ (fun y : X => y - u) := contDiff_id.sub contDiff_const
        exact ((hs.norm_sq (𝕜 := ℝ)).sub contDiff_const).contDiffOn, by simp [hn], ?_, ?_⟩
    · have d := ((hasStrictFDerivAt_norm_sq (x - u)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const u)).sub_const (1 : ℝ)
      simp only [Function.comp_def, id_eq] at d
      rw [d.fderiv]
      intro e
      have z := DFunLike.congr_fun e (x - u)
      change (2 : ℕ) • ⟪x - u, x - u⟫_ℝ = 0 at z
      simp [real_inner_self_eq_norm_sq, hn] at z
    · intro y hy
      simp only [he, mem_union, mem_ball, ← dist_eq_norm]
      have ht := dist_triangle_left u v y
      have hy' := mem_ball.mp hy
      constructor
      · rintro (h₁ | h₂) <;> nlinarith [dist_nonneg (x := y) (y := u)]
      · intro h₁
        left
        nlinarith
  rcases frontier_union_subset _ _ hx with h | h
  · exact aux a b h.1 hab rfl
  · exact aux b a h.2 (by rwa [dist_comm]) (union_comm _ _)

private lemma pick {Ω : Set X} {P : X → Prop} (a : X)
    (hs : ball a 1 ⊆ Ω) (hp : ∀ᵐ x ∂dx Ω, P x) :
    ∃ x ∈ ball a 1, P x := by
  have ht := ae_restrict_of_ae_restrict_of_subset hs (μ := volume) hp
  by_contra! h
  have hz := ae_iff.mp ((ae_restrict_iff' measurableSet_ball).mp ht)
  exact (measure_ball_pos volume a (by norm_num : (0 : ℝ) < 1)).ne'
    (measure_mono_null (t := {x | ¬ (x ∈ ball a 1 → P x)})
      (fun x hx hp => h x hx (hp hx)) hz)

private lemma approx {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure X) [IsFiniteMeasure μ] (p : ℝ≥0∞) (v : F) :
    ∃ (D : X → X →L[ℝ] F)
      (T : X → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) F),
      MemLp (fun _ : X => v) p μ ∧ MemLp D p μ ∧ MemLp T p μ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : X → F, ContDiff ℝ ∞ B ∧
        eLpNorm (B - fun _ => v) p μ < ε ∧ eLpNorm (fderiv ℝ B - D) p μ < ε ∧
        eLpNorm (iteratedFDeriv ℝ 2 B - T) p μ < ε := by
  refine ⟨fun _ => 0, fun _ => 0, memLp_const v, memLp_const _, memLp_const _,
    fun ε he => ⟨fun _ => v, contDiff_const, ?_, ?_, ?_⟩⟩
  · rw [sub_self, eLpNorm_zero]
    exact he
  · have eq : fderiv ℝ (fun _ : X => v) = fun _ => 0 := by ext; simp
    rw [eq, sub_self]
    exact lt_of_eq_of_lt (eLpNorm_zero (ε := X →L[ℝ] F)) he
  · have eq : iteratedFDeriv ℝ 2 (fun _ : X => v) = fun _ => 0 := by
      exact iteratedFDeriv_const_of_ne two_ne_zero _
    rw [eq, sub_self, eLpNorm_zero]
    exact he

set_option maxHeartbeats 500000 in
private lemma counter (a b : X) (hab : 4 ≤ dist a b)
    (H : type_of% @OMA.S_mo_371225.main) : False := by
  let Ω := ball a 1 ∪ ball b 1
  have ho : IsOpen Ω := isOpen_ball.union isOpen_ball
  have hb : Bornology.IsBounded Ω := isBounded_ball.union isBounded_ball
  haveI : IsFiniteMeasure (dx Ω) := ⟨by
    rw [dx, Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  let A : X → Coeff 3 := fun _ => ContinuousLinearMap.id ℝ X
  have ha : SobolevTwo Ω (ENNReal.ofReal 2) A := by
    exact approx (dx Ω) _ (ContinuousLinearMap.id ℝ X)
  have hc : Coercive Ω A (fun _ => 1) (fun _ => 0) := by
    refine ⟨1, one_pos, fun u _ => ?_⟩
    simp [energy, A, real_inner_self_eq_norm_sq, sq]
  obtain ⟨G, rep, c, cp, lower⟩ := H 3 Ω 2 3 A (fun _ => 1) (fun _ => 0)
    le_rfl ho hb (smooth a b hab) (by norm_num) (by norm_num) ha
    (memLp_const _) MemLp.zero (fun _ _ _ _ => rfl)
    ⟨1, 1, one_pos, fun _ _ v => by simp [A, real_inner_self_eq_norm_sq]⟩ hc
  let f : ContDiffBump a := ⟨1, 2, one_pos, by norm_num⟩
  let h : X → ℝ := f
  have h1 (x : X) (hx : x ∈ ball a 1) : h x = 1 :=
    f.one_of_mem_closedBall (mem_closedBall.mpr (mem_ball.mp hx).le)
  have h0 (x : X) (hx : x ∈ ball b 1) : h x = 0 := by
    apply f.zero_of_le_dist
    change 2 ≤ dist x a
    linarith [dist_triangle_left a b x, mem_ball.mp hx]
  have hd : ContDiff ℝ ∞ h := f.contDiff
  have hm (p : ℝ≥0∞) : MemLp h p (dx Ω) := by
    apply MemLp.of_bound hd.continuous.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
    rcases hx with hx | hx
    · simp [h1 x hx]
    · simp [h0 x hx]
  have hg : ∇ h =ᵐ[dx Ω] (0 : X → X) := by
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
    rcases hx with hx | hx
    · have he : h =ᶠ[𝓝 x] fun _ => 1 := (isOpen_ball.eventually_mem hx).mono h1
      exact he.gradient_eq.trans (gradient_fun_const _ _)
    · have he : h =ᶠ[𝓝 x] fun _ => 0 := (isOpen_ball.eventually_mem hx).mono h0
      exact he.gradient_eq.trans (gradient_fun_const _ _)
  let u : State 3 := ⟨h, 0, h⟩
  have hw : WeakSolution Ω A (fun _ => 1) (fun _ => 0) h u := by
    refine ⟨⟨hm 2, MemLp.zero, fun ε he => ⟨h, hd, ?_, ?_, ?_⟩⟩, ?_⟩
    · simpa [u] using he
    · simpa [u, eLpNorm_congr_ae hg] using he
    · simpa [u] using he
    · intro v hv
      exact ⟨(hm 2).integrable_mul hv.1, by simp [energy, u]⟩
  obtain ⟨x, hx, hi, he⟩ := pick b (Ω := Ω) subset_union_right
    (rep 2 h u (by norm_num) (hm _) hw)
  change h x = _ at he
  rw [h0 x hx] at he
  have nn : 0 ≤ᵐ[dx Ω] fun y => G x y * h y := by
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with y hy
    change 0 ≤ G x y * h y
    rcases hy with hy | hy
    · have ne : x ≠ y := by
        rintro rfl
        linarith [h0 x hx, h1 x hy]
      rw [h1 y hy, mul_one]
      exact cp.le.trans (lower x (subset_closure (Or.inr hx)) y (subset_closure (Or.inl hy)) ne)
    · simp [h0 y hy]
  have hz := (integral_eq_zero_iff_of_nonneg_ae nn hi).mp he.symm
  obtain ⟨y, hy, hyz⟩ := pick a (Ω := Ω) subset_union_left hz
  change G x y * h y = 0 at hyz
  rw [h1 y hy, mul_one] at hyz
  have ne : x ≠ y := by
    rintro rfl
    linarith [h0 x hx, h1 x hy]
  exact (cp.trans_le (lower x (subset_closure (Or.inr hx)) y
    (subset_closure (Or.inl hy)) ne)).ne' hyz

end TwoBalls

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371225.main) := by
  obtain ⟨a, ha⟩ := exists_norm_eq (E := TwoBalls.X) (by norm_num : (0 : ℝ) ≤ 4)
  exact TwoBalls.counter a 0 (by rw [dist_zero_right, ha])
