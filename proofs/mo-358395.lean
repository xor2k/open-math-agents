import OMAStatements.S_mo_358395

/-!
Prescribe the slope at the middle zero to be one. The endpoint data then give
two positive moments of the curvature factor on each side of the middle zero.
Nonnegative polynomials with localized mass give moment matrices arbitrarily
close to the identity.
-/

noncomputable section

namespace Mo358395

open Set Filter Function Polynomial Matrix MeasureTheory intervalIntegral
open scoped Topology BigOperators

private abbrev Idx := Bool × Fin 3

private def flip (s : Bool) (x : ℝ) : ℝ := if s then 1 - x else x

private theorem flip_add (s : Bool) (x : ℝ) : flip s x + flip (!s) x = 1 := by
  cases s <;> simp [flip]

private theorem flip_comp (s : Bool) (x : ℝ) : flip s (flip s x) = x := by
  cases s <;> simp [flip]

private theorem flip_other (s : Bool) (x : ℝ) : flip s (flip (!s) x) = 1 - x := by
  cases s <;> simp [flip]

private theorem flip_mem (s : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    flip s x ∈ Icc (0 : ℝ) 1 := by
  cases s <;> simp_all [flip]

private theorem flip_cont (s : Bool) : Continuous (flip s) := by
  cases s
  · exact continuous_id
  · exact continuous_const.sub continuous_id

private def W (d : ℝ) (k : Bool) (t : ℝ) : ℝ := (d - t) * (if k then t else d - t)

private theorem W_cont (d : ℝ) (k : Bool) : Continuous (W d k) := by
  cases k
  · exact (continuous_const.sub continuous_id).mul (continuous_const.sub continuous_id)
  · exact (continuous_const.sub continuous_id).mul continuous_id

private theorem W_nonneg {d t : ℝ} (k : Bool) (ht : t ∈ Icc 0 d) : 0 ≤ W d k t := by
  cases k <;> simp only [W, Bool.false_eq_true, if_false, if_true] <;>
    exact mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1, ht.2])

private theorem W_le_one {d t : ℝ} (hd : d ≤ 1) (k : Bool)
    (ht : t ∈ Icc 0 d) : W d k t ≤ 1 := by
  cases k <;> simp only [W, Bool.false_eq_true, if_false, if_true] <;>
    apply mul_le_one₀ <;> linarith [ht.1, ht.2]

private def J (d : ℝ) (k : Bool) (g : ℝ → ℝ) : ℝ :=
  ∫ t in 0..d, W d k t * g t

private def side (d : ℝ) (g : ℝ → ℝ) (k : Fin 3) : ℝ :=
  ![g 0, J d false g, J d true g] k

/-- Reflect the right interval so that both sides use the same moment weights. -/
private def M (p : ℝ) (g : ℝ → ℝ) (i : Idx) : ℝ :=
  side (flip i.1 p) (g ∘ flip i.1) i.2

private theorem J_nonneg {d : ℝ} (hd : 0 ≤ d) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc 0 d, 0 ≤ g t) (k : Bool) : 0 ≤ J d k g :=
  intervalIntegral.integral_nonneg hd fun t ht => mul_nonneg (W_nonneg k ht) (hg t ht)

private theorem J_eq_zero {d : ℝ} (hd : 0 ≤ d) {g : ℝ → ℝ}
    (hg : EqOn g 0 (Icc 0 d)) (k : Bool) : J d k g = 0 := by
  calc
    J d k g = ∫ t in (0 : ℝ)..d, (0 : ℝ) := by
      apply integral_congr
      rw [uIcc_of_le hd]
      intro t ht
      simp [hg ht]
    _ = 0 := by simp

private theorem J_scale (d c : ℝ) (k : Bool) (g : ℝ → ℝ) :
    J d k (fun t => c * g t) = c * J d k g := by
  simp only [J, mul_left_comm (W d k _) c, intervalIntegral.integral_const_mul]

private theorem J_close {d ε : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (hε : 0 ≤ ε)
    {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hclose : ∀ t ∈ Icc 0 d, |g t - h t| ≤ ε) (k : Bool) :
    |J d k g - J d k h| ≤ ε := by
  change |(∫ t in 0..d, (W d k * g) t) - (∫ t in 0..d, (W d k * h) t)| ≤ ε
  rw [← integral_sub ((W_cont d k).mul hg |>.intervalIntegrable 0 d)
    ((W_cont d k).mul hh |>.intervalIntegrable 0 d)]
  calc
    _ ≤ ε * |d - 0| := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [uIoc_of_le hd]
      intro t ht
      change ‖W d k t * g t - W d k t * h t‖ ≤ ε
      have ht := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (W_nonneg k ht)]
      exact (mul_le_mul_of_nonneg_left (hclose t ht) (W_nonneg k ht))
        |>.trans (mul_le_of_le_one_left hε (W_le_one hd' k ht))
    _ ≤ ε := by rw [sub_zero, abs_of_nonneg hd]; nlinarith

private theorem M_close {p ε : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hc : ∀ t ∈ Icc 0 1, |g t - h t| ≤ ε) (i : Idx) :
    |M p g i - M p h i| ≤ ε := by
  obtain ⟨s, k⟩ := i
  have hp' := flip_mem s hp
  have hc' : ∀ t ∈ Icc 0 (flip s p),
      |(g ∘ flip s) t - (h ∘ flip s) t| ≤ ε :=
    fun t ht => hc _ (flip_mem s ⟨ht.1, ht.2.trans hp'.2⟩)
  fin_cases k
  · exact hc' 0 ⟨le_rfl, hp'.1⟩
  · exact J_close hp'.1 hp'.2 hε (hg.comp (flip_cont s)) (hh.comp (flip_cont s)) hc' false
  · exact J_close hp'.1 hp'.2 hε (hg.comp (flip_cont s)) (hh.comp (flip_cont s)) hc' true

private theorem moment_cont (g : ℝ[X]) (i : Idx) : Continuous fun p => M p g.eval i := by
  obtain ⟨s, k⟩ := i
  have hg := g.continuous.comp (flip_cont s)
  have hc (b : Bool) :
      Continuous (Function.uncurry fun (p t : ℝ) => W (flip s p) b t * (g.eval ∘ flip s) t) := by
    cases b <;> simp only [W, Bool.false_eq_true, if_false, if_true] <;>
      have := flip_cont s <;> fun_prop
  fin_cases k
  · exact continuous_const
  · exact continuous_parametric_intervalIntegral_of_continuous (hc false) (flip_cont s)
  · exact continuous_parametric_intervalIntegral_of_continuous (hc true) (flip_cont s)

private def tent (a b t : ℝ) : ℝ := max 0 (min (t - a) (b - t))

private theorem tent_cont (a b : ℝ) : Continuous (tent a b) := by
  unfold tent
  fun_prop

private theorem tent_nonneg (a b t : ℝ) : 0 ≤ tent a b t := le_max_left _ _

private theorem tent_eq_zero {a b t : ℝ} (h : t ≤ a ∨ b ≤ t) : tent a b t = 0 := by
  apply max_eq_left
  rcases h with h | h
  · exact (min_le_left _ _).trans (sub_nonpos.mpr h)
  · exact (min_le_right _ _).trans (sub_nonpos.mpr h)

private theorem tent_pos {a b t : ℝ} (ha : a < t) (hb : t < b) : 0 < tent a b t :=
  lt_of_lt_of_le (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) (le_max_right _ _)

private theorem J_tent_pos {d a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ d)
    (k : Bool) : 0 < J d k (tent a b) := by
  apply intervalIntegral.integral_pos (show 0 < d by linarith) ((W_cont d k).mul
    (tent_cont a b)).continuousOn
  · exact fun t ht => mul_nonneg (W_nonneg k (Ioc_subset_Icc_self ht)) (tent_nonneg _ _ _)
  · let t := (a + b) / 2
    have hl : a < t := by dsimp [t]; linarith
    have hr : t < b := by dsimp [t]; linarith
    refine ⟨t, ⟨(ha.trans_lt hl).le, hr.le.trans hb⟩, mul_pos ?_ (tent_pos hl hr)⟩
    cases k <;> simp only [W, Bool.false_eq_true, if_false, if_true] <;>
      apply mul_pos <;> linarith

private theorem J_le_of_W_le {d c : ℝ} (hd : 0 ≤ d) {g : ℝ → ℝ} (hg : Continuous g)
    (k l : Bool) (h : ∀ t ∈ Icc 0 d, W d k t * g t ≤ c * (W d l t * g t)) :
    J d k g ≤ c * J d l g := by
  rw [J, J, ← intervalIntegral.integral_const_mul]
  exact integral_mono_on hd ((W_cont d k).mul hg |>.intervalIntegrable 0 d)
    (continuous_const.mul ((W_cont d l).mul hg) |>.intervalIntegrable 0 d) h

/-- A ramp at zero approximates the endpoint coordinate. Tents near the two
ends of the interval approximate the two moment coordinates. -/
private theorem side_approx {d ε : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hε : 0 < ε)
    (j : Fin 3) : ∃ h : ℝ → ℝ, Continuous h ∧ (∀ t, 0 ≤ h t) ∧
      (∀ t, d ≤ t → h t = 0) ∧
      ∀ k : Fin 3, |side d h k - (if k = j then 1 else 0)| ≤ ε := by
  let r := min (d / 2) (ε * d / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr₁ : r ≤ d / 2 := min_le_left _ _
  have hr₂ : r ≤ ε * d / 2 := min_le_right _ _
  have hrd : r ≤ d := by linarith
  have hrε : r ≤ ε := by nlinarith
  fin_cases j
  · let h : ℝ → ℝ := fun t => max 0 (1 - t / r)
    have hc : Continuous h := by dsimp [h]; fun_prop
    have hn (t : ℝ) : 0 ≤ h t := le_max_left _ _
    have hz (t : ℝ) (ht : r ≤ t) : h t = 0 := by
      apply max_eq_left
      rw [sub_nonpos, le_div_iff₀ hr, one_mul]
      exact ht
    have hJ (k : Bool) : |J d k h| ≤ ε := by
      let F : ℝ → ℝ := fun t => W d k t * h t
      have hF : Continuous F := (W_cont d k).mul hc
      have hzero : (∫ t in r..d, F t) = 0 := by
        calc
          _ = ∫ t in r..d, (0 : ℝ) := by
            apply integral_congr
            rw [uIcc_of_le hrd]
            intro t ht
            simp [F, hz t ht.1]
          _ = 0 := by simp
      change |∫ t in 0..d, F t| ≤ ε
      rw [← integral_add_adjacent_intervals (hF.intervalIntegrable 0 r)
        (hF.intervalIntegrable r d), hzero, add_zero, ← Real.norm_eq_abs]
      calc
        _ ≤ 1 * |r - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          rw [uIoc_of_le hr.le]
          intro t ht
          have ht' : t ∈ Icc 0 d := ⟨ht.1.le, ht.2.trans hrd⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (W_nonneg k ht') (hn t))]
          apply mul_le_one₀ (W_le_one hd' k ht') (hn t)
          exact max_le zero_le_one (by linarith [div_nonneg ht.1.le hr.le])
        _ ≤ ε := by simpa [abs_of_pos hr] using hrε
    refine ⟨h, hc, hn, fun t ht => hz t (hrd.trans ht), ?_⟩
    intro k
    fin_cases k
    · simpa [side, h] using hε.le
    · simpa [side] using hJ false
    · simpa [side] using hJ true
  · let g := tent 0 r
    let m := J d false g
    have hm : 0 < m := J_tent_pos le_rfl hr hrd false
    have hJ : J d true g ≤ ε * m := by
      apply J_le_of_W_le hd.le (tent_cont 0 r) true false
      intro t ht
      by_cases htr : r ≤ t
      · simp [tent_eq_zero (Or.inr htr)]
      · have ht' : t ≤ ε * (d - t) := by
          have htd : t ≤ d / 2 := (le_of_not_ge htr).trans hr₁
          calc
            t ≤ ε * d / 2 := (le_of_not_ge htr).trans hr₂
            _ ≤ ε * (d - t) := by nlinarith
        change (d - t) * t * g t ≤ ε * ((d - t) * (d - t) * g t)
        calc
          _ ≤ (d - t) * (ε * (d - t)) * g t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr ht.2)) (tent_nonneg _ _ _)
          _ = _ := by ring
    let h : ℝ → ℝ := fun t => m⁻¹ * g t
    have hleft : J d false h = 1 := by rw [J_scale, ← show m = J d false g from rfl, inv_mul_cancel₀ hm.ne']
    have hright : |J d true h| ≤ ε := by
      rw [J_scale, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hm.le)
        (J_nonneg hd.le (fun t _ => tent_nonneg _ _ _) true))]
      calc
        _ ≤ m⁻¹ * (ε * m) := mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr hm.le)
        _ = ε := by rw [mul_left_comm, inv_mul_cancel₀ hm.ne', mul_one]
    refine ⟨h, continuous_const.mul (tent_cont 0 r),
      fun t => mul_nonneg (inv_nonneg.mpr hm.le) (tent_nonneg _ _ _),
      fun t ht => by simp [h, g, tent_eq_zero (Or.inr (hrd.trans ht))], ?_⟩
    intro k
    fin_cases k
    · simpa [side, h, g, tent_eq_zero (Or.inl (le_refl (0 : ℝ)))] using hε.le
    · simpa [side, hleft] using hε.le
    · simpa [side] using hright
  · let g := tent (d - r) d
    let m := J d true g
    have hm : 0 < m := J_tent_pos (sub_nonneg.mpr hrd) (by linarith) le_rfl true
    have hJ : J d false g ≤ ε * m := by
      apply J_le_of_W_le hd.le (tent_cont (d - r) d) false true
      intro t ht
      by_cases htr : t ≤ d - r
      · simp [tent_eq_zero (Or.inl htr)]
      · have ht' : d - t ≤ ε * t := by
          have htd : d / 2 ≤ t := by linarith [lt_of_not_ge htr]
          calc
            d - t ≤ ε * d / 2 := by linarith [lt_of_not_ge htr]
            _ ≤ ε * t := by nlinarith
        change (d - t) * (d - t) * g t ≤ ε * ((d - t) * t * g t)
        calc
          _ ≤ (d - t) * (ε * t) * g t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr ht.2)) (tent_nonneg _ _ _)
          _ = _ := by ring
    let h : ℝ → ℝ := fun t => m⁻¹ * g t
    have hright : J d true h = 1 := by rw [J_scale, ← show m = J d true g from rfl, inv_mul_cancel₀ hm.ne']
    have hleft : |J d false h| ≤ ε := by
      rw [J_scale, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hm.le)
        (J_nonneg hd.le (fun t _ => tent_nonneg _ _ _) false))]
      calc
        _ ≤ m⁻¹ * (ε * m) := mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr hm.le)
        _ = ε := by rw [mul_left_comm, inv_mul_cancel₀ hm.ne', mul_one]
    refine ⟨h, continuous_const.mul (tent_cont (d - r) d),
      fun t => mul_nonneg (inv_nonneg.mpr hm.le) (tent_nonneg _ _ _),
      fun t ht => by simp [h, g, tent_eq_zero (Or.inr ht)], ?_⟩
    intro k
    fin_cases k
    · simpa [side, h, g, tent_eq_zero (Or.inl (sub_nonneg.mpr hrd))] using hε.le
    · simpa [side] using hleft
    · simpa [side, hright] using hε.le

private theorem M_lift_same (p : ℝ) (s : Bool) (k : Fin 3) (g : ℝ → ℝ) :
    M p (g ∘ flip s) (s, k) = side (flip s p) g k := by
  unfold M
  congr 1
  funext t
  exact congrArg g (flip_comp s t)

private theorem M_lift_other {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (s : Bool)
    (k : Fin 3) {g : ℝ → ℝ} (hg : ∀ t, flip s p ≤ t → g t = 0) :
    M p (g ∘ flip s) (!s, k) = 0 := by
  have hd := (flip_mem (!s) hp).1
  have hz : EqOn ((g ∘ flip s) ∘ flip (!s)) 0 (Icc 0 (flip (!s) p)) := by
    intro t ht
    change g (flip s (flip (!s) t)) = 0
    rw [flip_other]
    apply hg
    linarith [ht.2, flip_add s p]
  change side (flip (!s) p) ((g ∘ flip s) ∘ flip (!s)) k = 0
  fin_cases k
  · exact hz ⟨le_rfl, hd⟩
  · exact J_eq_zero hd hz false
  · exact J_eq_zero hd hz true

/-- Uniform approximation, followed by a small upward shift, preserves
nonnegativity and approximates a column of the identity matrix. -/
private theorem poly_column {p ε : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (j : Idx) : ∃ P : ℝ[X], (∀ t ∈ Icc 0 1, 0 ≤ P.eval t) ∧
      ∀ i : Idx, |M p P.eval i - (1 : Matrix Idx Idx ℝ) i j| < ε := by
  obtain ⟨s, j⟩ := j
  have hp' : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp
  have hd : 0 < flip s p := by cases s <;> simp [flip, hp.1, sub_pos.mpr hp.2]
  have hsmall : 0 < ε / 4 := by positivity
  obtain ⟨g, hgc, hgn, hgz, hgj⟩ := side_approx hd (flip_mem s hp').2 hsmall j
  let h := g ∘ flip s
  have hc : Continuous h := hgc.comp (flip_cont s)
  have hn (t : ℝ) : 0 ≤ h t := hgn _
  have hcol (i : Idx) : |M p h i - (1 : Matrix Idx Idx ℝ) i (s, j)| ≤ ε / 4 := by
    obtain ⟨u, k⟩ := i
    by_cases hus : u = s
    · subst u
      rw [M_lift_same]
      simpa [Matrix.one_apply] using hgj k
    · have hnot : u = !s := by cases u <;> cases s <;> simp_all
      subst u
      rw [M_lift_other hp' s k hgz, Matrix.one_apply, if_neg]
      · simpa using hsmall.le
      · exact fun h => hus (congrArg Prod.fst h)
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 h hc.continuousOn
    (ε / 4) hsmall
  let P := Q + C (ε / 4)
  have hPc (t : ℝ) (ht : t ∈ Icc 0 1) : |P.eval t - h t| ≤ ε / 2 := by
    have := abs_lt.mp (hQ t ht)
    simp only [P, eval_add, eval_C]
    exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  refine ⟨P, fun t ht => ?_, fun i => ?_⟩
  · have := (abs_lt.mp (hQ t ht)).1
    simp only [P, eval_add, eval_C]
    linarith [hn t]
  · have hdiff := M_close hp' (show 0 ≤ ε / 2 by positivity) P.continuous hc hPc i
    calc
      _ ≤ |M p P.eval i - M p h i| + |M p h i - (1 : Matrix Idx Idx ℝ) i (s, j)| := by
        have hle := abs_add_le (M p P.eval i - M p h i)
          (M p h i - (1 : Matrix Idx Idx ℝ) i (s, j))
        rwa [sub_add_sub_cancel] at hle
      _ < ε := by linarith [hcol i]

private def mat (P : Idx → ℝ[X]) (p : ℝ) : Matrix Idx Idx ℝ :=
  Matrix.of fun i j => M p (P j).eval i

private theorem mat_cont (P : Idx → ℝ[X]) : Continuous (mat P) :=
  continuous_matrix fun i j => moment_cont (P j) i

private theorem exists_mat {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {v : Idx → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ P : Idx → ℝ[X], (∀ j t, t ∈ Icc 0 1 → 0 ≤ (P j).eval t) ∧
      0 < (mat P p).det ∧ ∀ i, 0 < (mat P p).cramer v i := by
  let S : Set (Matrix Idx Idx ℝ) := {A | 0 < A.det} ∩ ⋂ i : Idx, {A | 0 < A.cramer v i}
  have hS : IsOpen S := by
    apply IsOpen.inter (isOpen_lt continuous_const continuous_id.matrix_det)
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((continuous_apply i).comp (continuous_id.matrix_cramer continuous_const))
  have h1 : (1 : Matrix Idx Idx ℝ) ∈ S := by
    simpa [S, Matrix.cramer_one] using hv
  let e : Idx → Idx → ℝ := (1 : Matrix Idx Idx ℝ)
  let S' : Set (Idx → Idx → ℝ) := Matrix.of ⁻¹' S
  have hS' : IsOpen S' :=
    hS.preimage (continuous_matrixOf.mpr continuous_id)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS' e (show e ∈ S' from h1)
  choose P hP hcols using fun j => poly_column hp hε j
  let A (i j : Idx) : ℝ := mat P p i j
  have hA : A ∈ Metric.ball e ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq]
    exact hcols j i
  exact ⟨P, hP, (hball hA).1, mem_iInter.mp (hball hA).2⟩

private def moment (p : ℝ) : ℝ[X] →ₗ[ℝ] (Idx → ℝ) where
  toFun P := M p P.eval
  map_add' P Q := by
    ext ⟨s, k⟩
    let d := flip s p
    have hP := P.continuous.comp (flip_cont s)
    have hQ := Q.continuous.comp (flip_cont s)
    have hj (b : Bool) : J d b ((P + Q).eval ∘ flip s) =
        J d b (P.eval ∘ flip s) + J d b (Q.eval ∘ flip s) := by
      simpa only [J, Function.comp_def, Pi.mul_apply, eval_add, mul_add] using
        (intervalIntegral.integral_add ((W_cont d b).mul hP |>.intervalIntegrable 0 d)
          ((W_cont d b).mul hQ |>.intervalIntegrable 0 d))
    fin_cases k
    · exact eval_add
    · exact hj false
    · exact hj true
  map_smul' c P := by
    ext ⟨s, k⟩
    fin_cases k
    · exact eval_smul c P _
    · change J (flip s p) false ((c • P).eval ∘ flip s) =
        c * J (flip s p) false (P.eval ∘ flip s)
      simpa only [Function.comp_def, eval_smul, smul_eq_mul] using
        J_scale (flip s p) c false (P.eval ∘ flip s)
    · change J (flip s p) true ((c • P).eval ∘ flip s) =
        c * J (flip s p) true (P.eval ∘ flip s)
      simpa only [Function.comp_def, eval_smul, smul_eq_mul] using
        J_scale (flip s p) c true (P.eval ∘ flip s)

private abbrev Dom := {q : ℝ × (Idx → ℝ) | q.1 ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, 0 < q.2 i}

private def chart (P : Idx → ℝ[X]) (c : ℝ) (q : Dom) : ℝ[X] :=
  ∑ j : Idx, ((max c (mat P q.1.1).det)⁻¹ * (mat P q.1.1).cramer q.1.2 j) • P j

private theorem chart_eval_cont (P : Idx → ℝ[X]) {c : ℝ} (hc : 0 < c) :
    Continuous fun z : Dom × ℝ => (chart P c z.1).eval z.2 := by
  have hA : Continuous fun z : Dom × ℝ => mat P z.1.1.1 :=
    (mat_cont P).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
  have hv : Continuous fun z : Dom × ℝ => z.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have hi : Continuous fun z : Dom × ℝ => (max c (mat P z.1.1.1).det)⁻¹ :=
    (continuous_const.max hA.matrix_det).inv₀ (fun z => (hc.trans_le (le_max_left _ _)).ne')
  simp only [chart, eval_finsetSum, eval_smul, smul_eq_mul]
  apply continuous_finsetSum _ fun j _ => ?_
  exact (hi.mul ((continuous_apply j).comp (hA.matrix_cramer hv))).mul
    ((P j).continuous.comp continuous_snd)

private theorem chart_moment (P : Idx → ℝ[X]) {c : ℝ} (hc : 0 < c) (q : Dom)
    (hq : c < (mat P q.1.1).det) : moment q.1.1 (chart P c q) = q.1.2 := by
  let A := mat P q.1.1
  let v := q.1.2
  have ha : A.det ≠ 0 := (hc.trans hq).ne'
  have he : A *ᵥ (A.det⁻¹ • A.cramer v) = v := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ ha, one_smul]
  ext i
  rw [chart, max_eq_right hq.le, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  change (∑ j, (A.det⁻¹ * A.cramer v j) * A i j) = v i
  rw [← congrFun he i, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  change (A.det⁻¹ * A.cramer v j) * A i j = A i j * (A.det⁻¹ * A.cramer v j)
  exact mul_comm _ _

private theorem chart_nonneg (P : Idx → ℝ[X]) {c : ℝ} (hc : 0 < c) (q : Dom)
    (hP : ∀ j t, t ∈ Icc 0 1 → 0 ≤ (P j).eval t)
    (hq : ∀ j, 0 < (mat P q.1.1).cramer q.1.2 j)
    (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ (chart P c q).eval t := by
  simp only [chart, eval_finsetSum, eval_smul, smul_eq_mul]
  exact Finset.sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (hc.le.trans (le_max_left _ _))) (hq j).le) (hP j t ht)

/-- A locally finite partition of unity combines the local Cramer solutions
while preserving both the moment equalities and nonnegativity. -/
private theorem select_polys :
    ∃ G : Dom → ℝ[X], Continuous (fun z : Dom × ℝ => (G z.1).eval z.2) ∧
      (∀ q t, t ∈ Icc 0 1 → 0 ≤ (G q).eval t) ∧ ∀ q, moment q.1.1 (G q) = q.1.2 := by
  classical
  choose P hP hd hv using fun q : Dom => exists_mat q.2.1 q.2.2
  let c (i : Dom) : ℝ := (mat (P i) i.1.1).det / 2
  have hc (i : Dom) : 0 < c i := half_pos (hd i)
  let U (i : Dom) : Set Dom := {q | c i < (mat (P i) q.1.1).det} ∩
    ⋂ j : Idx, {q : Dom | 0 < (mat (P i) q.1.1).cramer q.1.2 j}
  have ho (i : Dom) : IsOpen (U i) := by
    have hA := (mat_cont (P i)).comp (continuous_fst.comp
      (continuous_subtype_val : Continuous ((↑) : Dom → ℝ × (Idx → ℝ))))
    have hv' := continuous_snd.comp
      (continuous_subtype_val : Continuous ((↑) : Dom → ℝ × (Idx → ℝ)))
    exact (isOpen_lt continuous_const hA.matrix_det).inter
      (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
        ((continuous_apply j).comp (hA.matrix_cramer hv')))
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho (by
    intro q _
    apply mem_iUnion.mpr
    exact ⟨q, half_lt_self (hd q), mem_iInter.mpr (hv q)⟩)
  have hU {i q : Dom} (hi : i ∈ ρ.finsupport q) : q ∈ U i :=
    hρ i (subset_closure ((ρ.mem_finsupport q).mp hi))
  let G (q : Dom) : ℝ[X] := ∑ i ∈ ρ.finsupport q, ρ i q • chart (P i) (c i) q
  refine ⟨G, ?_, ?_, ?_⟩
  · let F (i : Dom) (z : Dom × ℝ) : ℝ :=
      ρ i z.1 * (chart (P i) (c i) z.1).eval z.2
    have hsub (i : Dom) : support (F i) ⊆ Prod.fst ⁻¹' support (ρ i) := by
      intro z hz
      exact fun he => hz (by simp [F, show ρ i z.1 = 0 from he])
    have hF : Continuous fun z => ∑ᶠ i, F i z :=
      continuous_finsum (fun i => ((ρ i).continuous.comp continuous_fst).mul
        (chart_eval_cont (P i) (hc i)))
        ((ρ.locallyFinite.preimage_continuous continuous_fst).subset hsub)
    convert hF using 1
    funext z
    rw [finsum_eq_sum_of_support_subset (s := ρ.finsupport z.1)]
    · simp [G, F, eval_finsetSum, eval_smul]
    · intro i hi
      exact (ρ.mem_finsupport z.1).mpr (hsub i hi)
  · intro q t ht
    simp only [G, eval_finsetSum, eval_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (ρ.nonneg i q)
      (chart_nonneg (P i) (hc i) q (hP i) (mem_iInter.mp (hU hi).2) t ht)
  · intro q
    change moment q.1.1 (∑ i ∈ ρ.finsupport q, ρ i q • chart (P i) (c i) q) = q.1.2
    rw [map_sum]
    calc
      _ = ∑ i ∈ ρ.finsupport q, ρ i q • q.1.2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_smul, chart_moment (P i) (hc i) q (hU hi).1]
      _ = _ := by
        rw [← Finset.sum_smul, ρ.sum_finsupport (mem_univ q), one_smul]

private def K (p : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := (p - t) * g t

private theorem K_cont (p : ℝ) {g : ℝ → ℝ} (hg : Continuous g) : Continuous (K p g) :=
  (continuous_const.sub continuous_id).mul hg

/-- Integrate the curvature twice with value zero and slope one at `p`. -/
private def curve (p : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - p + (x * (∫ t in p..x, K p g t) - ∫ t in p..x, t * K p g t)

private theorem curve_integral (p x : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    curve p g x = x - p + ∫ t in p..x, (x - t) * K p g t := by
  have hK := K_cont p hg
  have hsub : (∫ t in p..x, x * K p g t - t * K p g t) =
      (∫ t in p..x, x * K p g t) - ∫ t in p..x, t * K p g t :=
    intervalIntegral.integral_sub ((continuous_const.mul hK).intervalIntegrable p x)
      ((continuous_id.mul hK).intervalIntegrable p x)
  rw [curve, ← intervalIntegral.integral_const_mul, ← hsub]
  congr 1
  apply integral_congr
  intro t _
  exact (sub_mul x t _).symm

private theorem curve_hasDeriv (p x : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (curve p g) (1 + ∫ t in p..x, K p g t) x := by
  have hK := K_cont p hg
  have h₁ := (hK.integral_hasStrictDerivAt p x).hasDerivAt
  have h₂ := ((continuous_id.mul hK).integral_hasStrictDerivAt p x).hasDerivAt
  convert ((hasDerivAt_id x).sub_const p).add (((hasDerivAt_id x).mul h₁).sub h₂)
    using 1 <;> first | rfl | simp [Pi.mul_apply]

private theorem deriv_curve_eq (p : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (curve p g) = fun x => 1 + ∫ t in p..x, K p g t :=
  funext fun x => (curve_hasDeriv p x hg).deriv

private theorem curve_hasDeriv2 (p x : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (deriv (curve p g)) (K p g x) x := by
  rw [deriv_curve_eq p hg]
  exact ((K_cont p hg).integral_hasStrictDerivAt p x).hasDerivAt.const_add 1

private theorem antideriv_poly (P : ℝ[X]) : ∃ Q : ℝ[X], Q.derivative = P := by
  let Q : ℝ[X] := ∑ n ∈ P.support,
    monomial (n + 1) (P.coeff n / ((n : ℝ) + 1))
  refine ⟨Q, ?_⟩
  have hn (n : ℕ) : (n : ℝ) + 1 ≠ 0 := by positivity
  calc
    Q.derivative = ∑ n ∈ P.support, monomial n (P.coeff n) := by
      simp only [Q, Polynomial.derivative_sum, Polynomial.derivative_monomial_succ,
        div_mul_cancel₀ _ (hn _)]
    _ = P := P.as_sum_support.symm

private theorem analytic_poly_integral (P : ℝ[X]) (a : ℝ) :
    AnalyticOnNhd ℝ (fun x => ∫ t in a..x, P.eval t) univ := by
  obtain ⟨Q, hQ⟩ := antideriv_poly P
  have h (x : ℝ) : (∫ t in a..x, P.eval t) = Q.eval x - Q.eval a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Q.eval) (fun t _ => ?_)
      (P.continuous.intervalIntegrable a x)
    simpa only [hQ] using Q.hasDerivAt t
  simp_rw [h]
  exact (AnalyticOnNhd.eval_polynomial Q).sub analyticOnNhd_const

private theorem curve_analytic (p : ℝ) (P : ℝ[X]) :
    AnalyticOnNhd ℝ (curve p P.eval) univ := by
  let Q := (C p - X) * P
  have hQ (t : ℝ) : K p P.eval t = Q.eval t := by simp [K, Q]
  have hX (t : ℝ) : t * K p P.eval t = (X * Q).eval t := by rw [hQ]; simp
  unfold curve
  simp_rw [hX, hQ]
  exact (analyticOnNhd_id.sub analyticOnNhd_const).add
    ((analyticOnNhd_id.mul (analytic_poly_integral Q p)).sub
      (analytic_poly_integral (X * Q) p))

private theorem moving_integral_cont {X : Type*} [TopologicalSpace X]
    {F : X → ℝ → ℝ} (hF : Continuous F.uncurry) {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun z => ∫ t in a z..b z, F z t := by
  have h (z : X) := (hF.comp (continuous_const.prodMk continuous_id) : Continuous (F z))
  have hi (z : X) := integral_interval_sub_left (μ := volume)
    ((h z).intervalIntegrable 0 (b z)) ((h z).intervalIntegrable 0 (a z))
  have he : (fun z => ∫ t in a z..b z, F z t) = fun z =>
      (∫ t in 0..b z, F z t) - ∫ t in 0..a z, F z t :=
    funext fun z => (hi z).symm
  rw [he]
  exact (continuous_parametric_intervalIntegral_of_continuous hF hb).sub
    (continuous_parametric_intervalIntegral_of_continuous hF ha)

private theorem curve_cont {G : Dom → ℝ[X]}
    (hG : Continuous fun z : Dom × ℝ => (G z.1).eval z.2) :
    Continuous fun z : Dom × ℝ => curve z.1.1.1 (G z.1).eval z.2 := by
  let a (z : Dom × ℝ) : ℝ := z.1.1.1
  have ha : Continuous a := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hK : Continuous (Function.uncurry fun (z : Dom × ℝ) t => K (a z) (G z.1).eval t) :=
    ((ha.comp continuous_fst).sub continuous_snd).mul
      (hG.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hTK : Continuous (Function.uncurry fun (z : Dom × ℝ) t =>
      t * K (a z) (G z.1).eval t) := continuous_snd.mul hK
  exact (continuous_snd.sub ha).add
    ((continuous_snd.mul (moving_integral_cont hK ha continuous_snd)).sub
      (moving_integral_cont hTK ha continuous_snd))

private theorem J_add_mass (d : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    J d false g + J d true g = d * ∫ t in 0..d, (d - t) * g t := by
  have hadd : (∫ t in 0..d, W d false t * g t + W d true t * g t) =
      J d false g + J d true g :=
    intervalIntegral.integral_add ((W_cont d false).mul hg |>.intervalIntegrable 0 d)
      ((W_cont d true).mul hg |>.intervalIntegrable 0 d)
  rw [← intervalIntegral.integral_const_mul, ← hadd]
  apply integral_congr
  intro t _
  change W d false t * g t + W d true t * g t = d * ((d - t) * g t)
  simp only [W, Bool.false_eq_true, if_false, if_true]
  ring

private theorem reflect_integral (p : ℝ) (F : ℝ → ℝ) :
    (∫ t in 0..1-p, F (1-t)) = ∫ t in p..1, F t := by
  simpa only [sub_sub_cancel, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 - p) F 1)

private theorem right_mass (p : ℝ) (g : ℝ → ℝ) :
    (∫ t in 0..1-p, ((1-p) - t) * (g ∘ flip true) t) = -∫ t in p..1, K p g t := by
  rw [← intervalIntegral.integral_neg, ← reflect_integral]
  apply integral_congr
  intro t _
  change (1 - p - t) * g (1 - t) = -((p - (1 - t)) * g (1 - t))
  ring

private theorem right_value (p : ℝ) (g : ℝ → ℝ) :
    J (1-p) true (g ∘ flip true) = -∫ t in p..1, (1 - t) * K p g t := by
  rw [J, ← intervalIntegral.integral_neg, ← reflect_integral]
  apply integral_congr
  intro t _
  change (1 - p - t) * t * g (1 - t) = -((1 - (1 - t)) * ((p - (1 - t)) * g (1 - t)))
  ring

private theorem left_value (p : ℝ) (g : ℝ → ℝ) :
    (∫ t in p..0, (0 - t) * K p g t) = J p true g := by
  rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg, J]
  apply integral_congr
  intro t _
  change -((0 - t) * ((p - t) * g t)) = (p - t) * t * g t
  ring

private def targets (p a₀ a₁ b₀ b₁ : ℝ) (i : Idx) : ℝ :=
  if i.1 then ![b₁ / (1 - p), (1 - p) * a₁, 1 - p] i.2
  else ![b₀ / p, p * a₀, p] i.2

private theorem targets_pos {p a₀ a₁ b₀ b₁ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) :
    ∀ i, 0 < targets p a₀ a₁ b₀ b₁ i := by
  rintro ⟨s, k⟩
  have hp₀ := hp.1
  have hp₁ := sub_pos.mpr hp.2
  cases s <;> fin_cases k
  · exact div_pos hb₀ hp₀
  · exact mul_pos hp₀ ha₀
  · exact hp₀
  · exact div_pos hb₁ hp₁
  · exact mul_pos hp₁ ha₁
  · exact hp₁

private theorem targets_cont {Y : Type*} [TopologicalSpace Y] {p a₀ a₁ b₀ b₁ : Y → ℝ}
    (hp : Continuous p) (hp₀ : ∀ y, p y ≠ 0) (hp₁ : ∀ y, 1 - p y ≠ 0)
    (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (hb₀ : Continuous b₀) (hb₁ : Continuous b₁) :
    Continuous (fun y => targets (p y) (a₀ y) (a₁ y) (b₀ y) (b₁ y)) := by
  apply continuous_pi
  rintro ⟨s, k⟩
  have hp' := continuous_const (y := (1 : ℝ)) |>.sub hp
  cases s <;> fin_cases k
  · exact hb₀.div hp hp₀
  · exact hp.mul ha₀
  · exact hp
  · exact hb₁.div hp' hp₁
  · exact hp'.mul ha₁
  · exact hp'

private theorem curve_properties {p a₀ a₁ b₀ b₁ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (P : ℝ[X]) (hP : ∀ x ∈ Icc 0 1, 0 ≤ P.eval x)
    (hm : moment p P = targets p a₀ a₁ b₀ b₁) :
    let f := curve p P.eval
    AnalyticOnNhd ℝ f univ ∧ f 0 = 0 ∧ f p = 0 ∧ f 1 = 0 ∧
    ConvexOn ℝ (Icc 0 p) f ∧ ConcaveOn ℝ (Icc p 1) f ∧
    deriv f 0 = -a₀ ∧ deriv f 1 = -a₁ ∧
    deriv (deriv f) 0 = b₀ ∧ deriv (deriv f) 1 = -b₁ := by
  let g := P.eval
  have hgc : Continuous g := P.continuous
  have h₀ : 0 < p := hp.1
  have h₁ : 0 < 1 - p := sub_pos.mpr hp.2
  have hL₀ : g 0 = b₀ / p := congrFun hm (false, 0)
  have hL₁ : J p false g = p * a₀ := congrFun hm (false, 1)
  have hL₂ : J p true g = p := congrFun hm (false, 2)
  have hR₀ : g 1 = b₁ / (1 - p) := by
    have h : g (1 - 0) = b₁ / (1 - p) := congrFun hm (true, 0)
    simpa only [sub_zero] using h
  have hR₁ : J (1 - p) false (g ∘ flip true) = (1 - p) * a₁ := congrFun hm (true, 1)
  have hR₂ : J (1 - p) true (g ∘ flip true) = 1 - p := congrFun hm (true, 2)
  have hML : (∫ t in 0..p, K p g t) = a₀ + 1 := by
    have h := J_add_mass p hgc
    rw [hL₁, hL₂] at h
    apply mul_left_cancel₀ h₀.ne'
    change p * (∫ t in 0..p, (p - t) * g t) = p * (a₀ + 1)
    rw [← h]
    ring
  have hMR : (∫ t in p..1, K p g t) = -(a₁ + 1) := by
    have h := J_add_mass (1 - p) (hgc.comp (flip_cont true))
    rw [hR₁, hR₂, right_mass] at h
    have he : -(∫ t in p..1, K p g t) = a₁ + 1 := by
      apply mul_left_cancel₀ h₁.ne'
      rw [← h]
      ring
    linarith
  have hd : Differentiable ℝ (curve p g) := fun x => (curve_hasDeriv p x hgc).differentiableAt
  have hd₂ : Differentiable ℝ (deriv (curve p g)) :=
    fun x => (curve_hasDeriv2 p x hgc).differentiableAt
  refine ⟨curve_analytic p P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [curve_integral p 0 hgc, left_value, hL₂]
    ring
  · simp [curve]
  · rw [curve_integral p 1 hgc]
    have h := right_value p g
    rw [hR₂] at h
    linarith
  · apply convexOn_of_deriv2_nonneg' (convex_Icc 0 p) hd.differentiableOn hd₂.differentiableOn
    intro x hx
    change 0 ≤ deriv (deriv (curve p g)) x
    rw [(curve_hasDeriv2 p x hgc).deriv]
    exact mul_nonneg (sub_nonneg.mpr hx.2) (hP x ⟨hx.1, hx.2.trans hp.2.le⟩)
  · apply concaveOn_of_deriv2_nonpos' (convex_Icc p 1) hd.differentiableOn hd₂.differentiableOn
    intro x hx
    change deriv (deriv (curve p g)) x ≤ 0
    rw [(curve_hasDeriv2 p x hgc).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.1) (hP x ⟨h₀.le.trans hx.1, hx.2⟩)
  · rw [(curve_hasDeriv p 0 hgc).deriv, intervalIntegral.integral_symm, hML]
    ring
  · rw [(curve_hasDeriv p 1 hgc).deriv, hMR]
    ring
  · rw [(curve_hasDeriv2 p 0 hgc).deriv]
    change (p - 0) * g 0 = b₀
    rw [hL₀, sub_zero, mul_comm, div_mul_cancel₀ _ h₀.ne']
  · rw [(curve_hasDeriv2 p 1 hgc).deriv]
    change (p - 1) * g 1 = -b₁
    rw [hR₀, show p - 1 = -(1 - p) by ring, neg_mul, mul_comm, div_mul_cancel₀ _ h₁.ne']

private def family (G : Dom → ℝ[X]) (p a₀ a₁ b₀ b₁ x : ℝ) : ℝ :=
  if h : p ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, 0 < targets p a₀ a₁ b₀ b₁ i then
    curve p (G ⟨(p, targets p a₀ a₁ b₀ b₁), h⟩).eval x
  else 0

private abbrev Inputs := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

private def admissible : Set Inputs :=
  Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ×ˢ univ

private theorem family_cont {G : Dom → ℝ[X]}
    (hG : Continuous fun z : Dom × ℝ => (G z.1).eval z.2) :
    ContinuousOn (fun q : Inputs =>
      family G q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) admissible := by
  rw [continuousOn_iff_continuous_domRestrict]
  let p (z : admissible) : ℝ := z.1.1
  let a₀ (z : admissible) : ℝ := z.1.2.1
  let a₁ (z : admissible) : ℝ := z.1.2.2.1
  let b₀ (z : admissible) : ℝ := z.1.2.2.2.1
  let b₁ (z : admissible) : ℝ := z.1.2.2.2.2.1
  let x (z : admissible) : ℝ := z.1.2.2.2.2.2
  have hp (z : admissible) : p z ∈ Ioo (0 : ℝ) 1 := z.2.1
  have hv (z : admissible) : ∀ i, 0 < targets (p z) (a₀ z) (a₁ z) (b₀ z) (b₁ z) i :=
    targets_pos (hp z) z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1
  have hpC : Continuous p := by unfold p; fun_prop
  have hvC : Continuous (fun z => targets (p z) (a₀ z) (a₁ z) (b₀ z) (b₁ z)) := by
    apply targets_cont hpC (fun z => (hp z).1.ne') (fun z => (sub_pos.mpr (hp z).2).ne')
    all_goals dsimp [a₀, a₁, b₀, b₁]; fun_prop
  let lift (z : admissible) : Dom :=
    ⟨(p z, targets (p z) (a₀ z) (a₁ z) (b₀ z) (b₁ z)), hp z, hv z⟩
  have hl : Continuous lift := (hpC.prodMk hvC).subtype_mk _
  have hx : Continuous x := by unfold x; fun_prop
  have he (z : admissible) :
      family G (p z) (a₀ z) (a₁ z) (b₀ z) (b₁ z) (x z) =
        curve (lift z).1.1 (G (lift z)).eval (x z) := dif_pos ⟨hp z, hv z⟩
  change Continuous (fun z : admissible => family G (p z) (a₀ z) (a₁ z) (b₀ z) (b₁ z) (x z))
  simp_rw [he]
  exact (curve_cont hG).comp (hl.prodMk hx)

private theorem result : type_of% @OMA.S_mo_358395.main := by
  obtain ⟨G, hG, hgn, hgm⟩ := select_polys
  refine ⟨family G, ?_, family_cont hG⟩
  intro p a₀ a₁ b₀ b₁ hp₀ hp₁ ha₀ ha₁ hb₀ hb₁
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp₀, hp₁⟩
  have hv := targets_pos hp ha₀ ha₁ hb₀ hb₁
  let q : Dom := ⟨(p, targets p a₀ a₁ b₀ b₁), hp, hv⟩
  have he : family G p a₀ a₁ b₀ b₁ = curve p (G q).eval := by
    funext x
    exact dif_pos ⟨hp, hv⟩
  rw [he]
  exact curve_properties hp (G q) (hgn q) (hgm q)

end Mo358395

theorem OMA.solution : type_of% @OMA.S_mo_358395.main := Mo358395.result
