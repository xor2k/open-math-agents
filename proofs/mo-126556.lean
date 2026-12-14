import OMAStatements.S_mo_126556

open OMA.S_mo_126556
open scoped Pointwise

namespace OMA.TransportProof

private lemma reaction_deriv_one : HasDerivAt reaction 1 1 := by
  have hd := (hasDerivAt_id (1 : ℝ)).mul (Real.hasDerivAt_log one_ne_zero)
  simp at hd
  exact hd

private lemma ode_unique {h : ℝ → ℝ} (hh : ∀ s, HasDerivAt h (h s) s) (t : ℝ) :
    h t = Real.exp t * h 0 := by
  let k : ℝ → ℝ := fun s => Real.exp (-s) * h s
  have hk : ∀ s, HasDerivAt k 0 s := by
    intro s
    have hd := (hasDerivAt_neg s).exp.mul (hh s)
    simp at hd
    exact hd
  have hc : k t = k 0 :=
    is_const_of_deriv_eq_zero (fun s => (hk s).differentiableAt) (fun s => (hk s).deriv) t 0
  simpa [k, ← mul_assoc, ← Real.exp_add] using congrArg (Real.exp t * ·) hc

private lemma along_line {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) (y s : ℝ) :
    HasDerivAt (fun r => u r (y + r))
      (fderiv ℝ (Function.uncurry u) (s, y + s) (1, 1)) s := by
  have hγ : HasDerivAt (fun r : ℝ => (r, y + r)) (1, 1) s :=
    (hasDerivAt_id s).prodMk ((hasDerivAt_id s).const_add y)
  exact (hu (s, y + s)).hasFDerivAt.comp_hasDerivAt s hγ

private lemma solves_iff (g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    SolvesTransport g u ↔ Differentiable ℝ (Function.uncurry u) ∧
      ∀ y s : ℝ, HasDerivAt (fun r => u r (y + r)) (g (u s (y + s))) s := by
  constructor
  · rintro ⟨hd, he⟩
    refine ⟨hd, fun y s => ?_⟩
    rw [← he]
    exact along_line hd y s
  · rintro ⟨hd, he⟩
    refine ⟨hd, fun t x => ?_⟩
    simpa only [sub_add_cancel] using
      (along_line hd (x - t) t).unique (he (x - t) t)

private lemma tangent_diff {v : ℝ → ℝ} (hv : Differentiable ℝ v) :
    Differentiable ℝ (Function.uncurry (tangentEvolution v)) := by
  change Differentiable ℝ (fun p : ℝ × ℝ => Real.exp p.1 * v (p.2 - p.1))
  exact differentiable_fst.exp.mul (hv.comp (differentiable_snd.sub differentiable_fst))

private lemma nonlinear {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hp : ∀ x, 0 < f x)
    (u : ℝ → ℝ → ℝ) :
    (SolvesTransport reaction u ∧ (∀ t x, 0 < u t x) ∧ u 0 = f) ↔
      u = evolution f := by
  rw [solves_iff]
  constructor
  · rintro ⟨⟨_, he⟩, hu, h0⟩
    funext t x
    let y := x - t
    let h : ℝ → ℝ := fun r => Real.log (u r (y + r))
    have hh : ∀ s, HasDerivAt h (h s) s := by
      intro s
      have hd := (he y s).log (hu s (y + s)).ne'
      rw [reaction, mul_div_cancel_left₀ _ (hu s (y + s)).ne'] at hd
      exact hd
    have hl : Real.log (u t x) = Real.exp t * Real.log (f (x - t)) := by
      simpa only [h, y, sub_add_cancel, add_zero, h0] using ode_unique hh t
    unfold evolution
    rw [← hl, Real.exp_log (hu t x)]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun t x => Real.exp_pos _, ?_⟩
    · exact (tangent_diff (hf.log (fun x => (hp x).ne'))).exp
    · intro y s
      simpa [evolution, reaction] using ((Real.hasDerivAt_exp s).mul_const (Real.log (f y))).exp
    · funext x
      simp [evolution, Real.exp_log (hp x)]

private lemma linear {v : ℝ → ℝ} (hv : Differentiable ℝ v) (w : ℝ → ℝ → ℝ) :
    (SolvesTransport (fun z => deriv reaction 1 * z) w ∧ w 0 = v) ↔
      w = tangentEvolution v := by
  simp only [solves_iff, reaction_deriv_one.deriv, one_mul]
  constructor
  · rintro ⟨⟨_, he⟩, h0⟩
    funext t x
    simpa only [sub_add_cancel, add_zero, h0, tangentEvolution] using
      ode_unique (h := fun r => w r (x - t + r)) (he (x - t)) t
  · rintro rfl
    refine ⟨⟨tangent_diff hv, fun y s => ?_⟩, ?_⟩
    · simpa [tangentEvolution] using (Real.hasDerivAt_exp s).mul_const (v y)
    · funext x
      simp [tangentEvolution]

private lemma range_abs_tangent (v : ℝ → ℝ) (t : ℝ) :
    Set.range (fun x => |tangentEvolution v t x|) =
      Real.exp t • Set.range (fun x => |v x|) := by
  ext y
  simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul, tangentEvolution, abs_mul,
    abs_of_pos (Real.exp_pos t)]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨|v (x - t)|, ⟨x - t, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    exact ⟨x + t, by simp⟩

end OMA.TransportProof

open OMA.TransportProof

theorem OMA.solution : type_of% @OMA.S_mo_126556.main := by
  refine ⟨?_, ?_, reaction_deriv_one, fun _ hf hp => nonlinear hf hp,
    fun _ hv => linear hv, ?_, ?_⟩
  · have hpos : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [reaction, Real.log_one, mul_zero, add_zero]
    exact (mul_pos (by norm_num) hpos).ne'
  · refine ⟨differentiable_const (1 : ℝ), fun t x => ?_⟩
    change fderiv ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) (t, x) (1, 1) = reaction 1
    simp [reaction]
  · intro v t x
    have hd := ((hasDerivAt_id (0 : ℝ)).mul_const (v (x - t))).const_mul (Real.exp t)
    simpa [evolution, tangentEvolution] using hd.exp
  · intro v _ hbdd hne
    have hsup_pos : 0 < supNorm v := by
      obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
        by_contra! h
        exact hne (funext h)
      exact lt_of_lt_of_le (abs_pos.mpr hx) (le_csSup hbdd ⟨x, rfl⟩)
    have hsup_eq : ∀ t, supNorm (tangentEvolution v t) = Real.exp t * supNorm v := by
      intro t
      rw [supNorm, range_abs_tangent v t, Real.sSup_smul_of_nonneg (Real.exp_pos t).le]
      rfl
    refine ⟨hsup_eq, fun t => ⟨?_, ?_⟩, ?_⟩
    · rw [BoundedProfile, range_abs_tangent v t]
      exact BddAbove.smul_of_nonneg hbdd (Real.exp_pos t).le
    · rw [hsup_eq t]
      exact mul_pos (Real.exp_pos t) hsup_pos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      rw [hsup_eq t, hsup_eq 0, Real.exp_zero, one_mul,
        mul_div_cancel_right₀ _ hsup_pos.ne', Real.log_exp, div_self ht.ne']
