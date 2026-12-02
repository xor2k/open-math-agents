import OMAStatements.S_mo_269970

open Set Metric

namespace OMA.S_mo_269970

/-- At arbitrarily small levels the radial distance has two solutions separated by a gap. -/
private lemma radialLevels (C : ℝ) (hC : 1 < C) :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ (∀ t, 0 ≤ ψ t) ∧ (∀ s t, |ψ s - ψ t| ≤ C * |s - t|) ∧
      ∀ r₀ : ℝ, 0 < r₀ →
        ∃ r s m : ℝ, 0 < r ∧ r < r₀ ∧ 0 ≤ s ∧ s < m ∧ m < r ∧
          ψ s = r ∧ r < ψ m ∧ ψ r ≤ r := by
  let q : ℝ := (C - 1) / (2 * (C + 1))
  let A : Set ℝ := insert 0 (range fun k : ℕ => q ^ k)
  let ψ : ℝ → ℝ := fun t => C * infDist t A
  have hCpos : 0 < C := by linarith
  have hzero : (0 : ℝ) ∈ A := mem_insert _ _
  refine ⟨ψ, by simp [ψ, infDist_zero_of_mem hzero],
    fun _ => mul_nonneg hCpos.le infDist_nonneg, ?_, ?_⟩
  · intro s t
    have h := (lipschitz_infDist_pt A).dist_le_mul s t
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    simpa [ψ, ← mul_sub, abs_mul, abs_of_pos hCpos] using
      (mul_le_mul_of_nonneg_left h hCpos.le)
  · intro r₀ hr₀
    have hC1 : 0 < C + 1 := by positivity
    have hqpos : 0 < q := div_pos (sub_pos.mpr hC) (by positivity)
    have hq : q < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr₀ hq
    let a : ℝ := q ^ (k + 1)
    let b : ℝ := q ^ k
    let m : ℝ := (a + b) / 2
    let r : ℝ := C * b / (C + 1)
    have ha : 0 < a := pow_pos hqpos _
    have hb : 0 < b := pow_pos hqpos _
    have hpow : StrictAnti fun j : ℕ => q ^ j := pow_right_strictAnti₀ hqpos hq
    have hab : a < b := hpow (by omega : k < k + 1)
    have ham : a < m := by dsimp [m]; linarith
    have hr : 0 < r := by positivity
    have hrb : r < b := by
      apply (div_lt_iff₀ hC1).2
      rw [mul_comm b (C + 1)]
      exact mul_lt_mul_of_pos_right (by linarith : C < C + 1) hb
    have hqC : q * (C + 1) = (C - 1) / 2 := by
      dsimp [q]
      field_simp
    have haC : a * (C + 1) = (C - 1) / 2 * b := by
      calc
        a * (C + 1) = q * (C + 1) * b := by dsimp [a, b]; rw [pow_succ]; ring
        _ = _ := by rw [hqC]
    have hmr : m < r := by
      apply (lt_div_iff₀ hC1).2
      calc
        m * (C + 1) = (a * (C + 1) + b * (C + 1)) / 2 := by dsimp [m]; ring
        _ < C * b := by rw [haC]; nlinarith [mul_pos (sub_pos.mpr hC) hb]
    have hrEq : C * (b - r) = r := by
      have h := (eq_div_iff hC1.ne').1 (show r = C * b / (C + 1) from rfl)
      linarith
    have hψr : ψ r ≤ r := by
      have hbA : b ∈ A := mem_insert_of_mem _ ⟨k, rfl⟩
      have h := infDist_le_dist_of_mem (x := r) hbA
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hrb.le)] at h
      dsimp [ψ]
      calc
        C * infDist r A ≤ C * (b - r) := mul_le_mul_of_nonneg_left (by linarith) hCpos.le
        _ = r := hrEq
    have hmDist : b - m ≤ infDist m A := by
      apply (le_infDist ⟨0, hzero⟩).2
      intro u hu
      rw [Real.dist_eq]
      have hsep : u ≤ a ∨ b ≤ u := by
        rcases mem_insert_iff.mp hu with rfl | ⟨j, rfl⟩
        · exact Or.inl ha.le
        · by_cases hj : j ≤ k
          · exact Or.inr (hpow.antitone hj)
          · exact Or.inl (hpow.antitone (by omega : k + 1 ≤ j))
      rcases hsep with hu | hu
      · exact (show b - m ≤ m - u by dsimp [m]; linarith).trans (le_abs_self _)
      · exact (show b - m ≤ -(m - u) by linarith).trans (neg_le_abs _)
    have hψm : r < ψ m := by
      calc
        r = C * (b - r) := hrEq.symm
        _ < C * (b - m) := mul_lt_mul_of_pos_left (sub_lt_sub_left hmr _) hCpos
        _ ≤ ψ m := mul_le_mul_of_nonneg_left hmDist hCpos.le
    have haA : a ∈ A := mem_insert_of_mem _ ⟨k + 1, rfl⟩
    have hψa : ψ a = 0 := by simp [ψ, infDist_zero_of_mem haA]
    have hcont : Continuous ψ := continuous_const.mul (continuous_infDist_pt A)
    obtain ⟨s, hs, hψs⟩ :=
      intermediate_value_Icc ham.le hcont.continuousOn
        (show r ∈ Icc (ψ a) (ψ m) from ⟨by rw [hψa]; exact hr.le, hψm.le⟩)
    exact ⟨r, s, m, hr, hrb.trans hk, ha.le.trans hs.1,
      lt_of_le_of_ne hs.2 (fun h => hψm.ne (h ▸ hψs).symm), hmr, hψs, hψm, hψr⟩

/-- A norm omitted between two points of a set obstructs an equivalence with a sphere. -/
private lemma noHomotopy {n : ℕ} (hn : 2 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} {m R : ℝ} (hR : 0 ≤ R)
    (x y : S) (hx : ‖x.1‖ < m) (hy : m < ‖y.1‖)
    (hgap : ∀ z : S, ‖z.1‖ ≠ m) :
    IsEmpty (ContinuousMap.HomotopyEquiv S (sphere (0 : EuclideanSpace ℝ (Fin n)) R)) := by
  -- adapted from `countable_D_of_one` in mo-473112.lean
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  let := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 hR)
  refine ⟨fun e => ?_⟩
  obtain ⟨H⟩ := e.left_inv
  have hxy : Joined (e x) (e y) := PathConnectedSpace.joined _ _
  have hxx : Joined (e.invFun (e x)) x := ⟨H.evalAt x⟩
  have hyy : Joined (e.invFun (e y)) y := ⟨H.evalAt y⟩
  obtain ⟨p⟩ := hxx.symm.trans ((hxy.map e.invFun.continuous).trans hyy)
  let f : S → ℝ := fun z => ‖z.1‖
  let g := p.map (show Continuous f from continuous_subtype_val.norm)
  have hmem : m ∈ range g :=
    (isPreconnected_range g.continuous).ordConnected.out
      g.source_mem_range g.target_mem_range ⟨hx.le, hy.le⟩
  obtain ⟨t, ht⟩ := hmem
  exact hgap (p t) ht

end OMA.S_mo_269970

open OMA.S_mo_269970 in
theorem OMA.solution : type_of% @OMA.S_mo_269970.main := by
  intro n hn ε hε
  let E := EuclideanSpace ℝ (Fin n)
  let C : ℝ := 1 + ε
  have hC : 1 < C := by dsimp [C]; linarith
  have hCpos : 0 < C := by linarith
  obtain ⟨ψ, hψzero, hψnonneg, hψlip, hlevels⟩ := radialLevels C hC
  let d : E → E → ℝ := fun x y => max ‖x - y‖ |ψ ‖x‖ - ψ ‖y‖|
  have hlower (x y : E) : ‖x - y‖ ≤ d x y := le_max_left _ _
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [d]
  · intro x y hxy
    have h := hlower x y
    rw [hxy] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  · intro x y
    simp only [d, norm_sub_rev y x, abs_sub_comm (ψ ‖y‖) (ψ ‖x‖)]
  · intro x y z
    apply max_le
    · have h := dist_triangle x y z
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
      exact h.trans (add_le_add (hlower x y) (hlower y z))
    · exact (abs_sub_le (ψ ‖x‖) (ψ ‖y‖) (ψ ‖z‖)).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _))
  · intro x y
    have hupper : d x y ≤ C * ‖x - y‖ :=
      max_le (le_mul_of_one_le_left (norm_nonneg _) hC.le)
        ((hψlip _ _).trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hCpos.le))
    have hnonneg : 0 ≤ d x y := (norm_nonneg _).trans (hlower x y)
    change C⁻¹ * d x y ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ C * d x y
    exact ⟨(inv_mul_le_iff₀ hCpos).2 hupper,
      (hlower x y).trans (le_mul_of_one_le_left hnonneg hC.le)⟩
  · intro r₀ hr₀
    obtain ⟨r, s, m, hr, hrr₀, hs, hsm, hmr, hψs, hψm, hψr⟩ := hlevels r₀ hr₀
    have hd0 (x : E) : d x 0 = max ‖x‖ (ψ ‖x‖) := by
      simp [d, hψzero, abs_of_nonneg (hψnonneg _)]
    let S : Set E := {x | d x 0 = r}
    let i : Fin n := ⟨0, by omega⟩
    let v : ℝ → E := EuclideanSpace.single i
    have hv (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ = t := by
      change ‖(PiLp.single 2 i t : E)‖ = t
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg ht]
    let x : S := ⟨v s, by
      change d (v s) 0 = r
      rw [hd0, hv s hs, hψs, max_eq_right (hsm.trans hmr).le]⟩
    let y : S := ⟨v r, by
      change d (v r) 0 = r
      rw [hd0, hv r hr.le, max_eq_left hψr]⟩
    have hx : ‖x.1‖ < m := by simpa only [x, hv s hs] using hsm
    have hy : m < ‖y.1‖ := by simpa only [y, hv r hr.le] using hmr
    have hgap (z : S) (hz : ‖z.1‖ = m) : False := by
      have hz' := z.property
      change d z.1 0 = r at hz'
      rw [hd0, hz] at hz'
      exact hψm.not_ge (hz' ▸ le_max_right m (ψ m))
    exact ⟨r, hr, hrr₀,
      noHomotopy hn (mul_nonneg hCpos.le hr.le) x y hx hy hgap,
      noHomotopy hn (mul_nonneg (inv_nonneg.mpr hCpos.le) hr.le) x y hx hy hgap⟩
