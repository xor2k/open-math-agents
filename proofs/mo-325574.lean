import OMAStatements.S_mo_325574

open OMA.S_mo_325574
open Filter
open scoped Topology

lemma mo325574_small_iff (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    Tendsto f atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n < ε := by
  simp only [Metric.tendsto_nhds, Real.dist_eq, sub_zero, abs_of_nonneg (hf _)]

lemma mo325574_int_pointwise (G : ℕ → Type) [∀ n, AddGroup (G n)]
    [∀ n, MetricSpace (G n)]
    (hl : ∀ n (a x y : G n), dist (a + x) (a + y) = dist x y)
    (hr : ∀ n (a x y : G n), dist (x + a) (y + a) = dist x y)
    (φ : ∀ n, ℤ → G n)
    (hφ : ∀ x y, Tendsto (fun n => dist (φ n (x + y)) (φ n x + φ n y)) atTop (𝓝 0)) :
    ∃ ψ : ∀ n, ℤ →+ G n, ∀ x,
      Tendsto (fun n => dist (ψ n x) (φ n x)) atTop (𝓝 0) := by
  let ψ : ∀ n, ℤ →+ G n := fun n =>
    AddMonoidHom.mk' (fun z : ℤ => z • φ n 1) (fun x y => add_zsmul (φ n 1) x y)
  have hψ : ∀ n, ψ n 1 = φ n 1 := by
    intro n
    change (1 : ℤ) • φ n 1 = φ n 1
    exact one_zsmul _
  let P (x : ℤ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, dist (ψ n x) (φ n x) < ε
  have he (x y : ℤ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, dist (φ n (x + y)) (φ n x + φ n y) < ε :=
    (mo325574_small_iff _ (fun _ => dist_nonneg)).mp (hφ x y) ε hε
  have hzero : P 0 := by
    intro ε hε
    filter_upwards [he 0 0 ε hε] with n hn
    rw [map_zero, ← hl n (φ n 0), add_zero]
    simpa using hn
  have hone : P 1 := by
    intro ε hε
    exact Eventually.of_forall (fun n => by simpa [hψ] using hε)
  have hnegone : P (-1) := by
    intro ε hε
    filter_upwards [hzero (ε / 2) (by linarith), he (-1) 1 (ε / 2) (by linarith)]
      with n h₀ h₁
    have hh : ψ n (-1) + φ n 1 = ψ n 0 := by
      rw [← hψ, ← map_add]
      congr 1
    have ht := dist_triangle (ψ n 0) (φ n 0) (φ n (-1) + φ n 1)
    have h₁' : dist (φ n 0) (φ n (-1) + φ n 1) < ε / 2 := by
      convert h₁ using 2
      norm_num
    rw [← hr n (φ n 1), hh]
    linarith
  have hadd (x y : ℤ) (hx : P x) (hy : P y) : P (x + y) := by
    intro ε hε
    filter_upwards [hx (ε / 3) (by linarith), hy (ε / 3) (by linarith),
      he x y (ε / 3) (by linarith)] with n hx' hy' he'
    have h₄ := dist_triangle (ψ n x + ψ n y) (φ n x + ψ n y) (φ n x + φ n y)
    rw [hr, hl] at h₄
    have h₅ := dist_triangle (ψ n x + ψ n y) (φ n x + φ n y) (φ n (x + y))
    rw [dist_comm (φ n x + φ n y)] at h₅
    rw [map_add]
    linarith
  refine ⟨ψ, fun x => (mo325574_small_iff _ (fun _ => dist_nonneg)).mpr ?_⟩
  change P x
  induction x using Int.induction_on with
  | zero => exact hzero
  | succ x ih => exact hadd _ 1 ih hone
  | pred x ih => simpa [sub_eq_add_neg] using hadd _ (-1) ih hnegone

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325574.main) := by
  intro h
  let scale_int (n : ℕ) (z : ℤ) : ℝ := (z : ℝ) / ((n : ℝ) + 1)
  have scale_int_add (n : ℕ) (x y : ℤ) :
      scale_int n (x + y) = scale_int n x + scale_int n y := by
    simp [scale_int, add_div]
  let scaled_int_metric (n : ℕ) : MetricSpace ℤ :=
    MetricSpace.induced (scale_int n) (by
      intro x y hxy
      have hd : (n : ℝ) + 1 ≠ 0 := by positivity
      have hh : (x : ℝ) = (y : ℝ) := (div_left_inj' hd).mp hxy
      exact_mod_cast hh) inferInstance
  have scaled_left (n : ℕ) (a x y : ℤ) :
      @dist ℤ (scaled_int_metric n).toDist (a + x) (a + y) =
        @dist ℤ (scaled_int_metric n).toDist x y := by
    change dist (scale_int n (a + x)) (scale_int n (a + y)) =
      dist (scale_int n x) (scale_int n y)
    simp only [scale_int_add, Real.dist_eq, add_sub_add_left_eq_sub]
  have scaled_right (n : ℕ) (a x y : ℤ) :
      @dist ℤ (scaled_int_metric n).toDist (x + a) (y + a) =
        @dist ℤ (scaled_int_metric n).toDist x y := by
    rw [add_comm x a, add_comm y a]
    exact scaled_left n a x y
  have hu := @h ℤ (fun _ => ℤ) inferInstance (fun _ => inferInstance)
    scaled_int_metric scaled_left scaled_right
    (@mo325574_int_pointwise (fun _ => ℤ) (fun _ => inferInstance)
      scaled_int_metric scaled_left scaled_right)
    (fun _ x => x / 2)
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdef (n : ℕ) (x y : ℤ) :
      dist (scale_int n ((x + y) / 2)) (scale_int n (x / 2 + y / 2)) ≤
        1 / ((n : ℝ) + 1) := by
    have hh : (x + y) / 2 - (x / 2 + y / 2) = 0 ∨
        (x + y) / 2 - (x / 2 + y / 2) = 1 := by omega
    dsimp only [scale_int]
    rw [Real.dist_eq, ← sub_div, ← Int.cast_sub, abs_div]
    rcases hh with hh | hh
    · simp [hh]
      positivity
    · rw [hh]
      simp [abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
  obtain ⟨ψ, hψ⟩ := hu (by
    intro ε hε
    filter_upwards [(mo325574_small_iff _ (fun _ => by positivity)).mp hsmall ε hε] with n hn x y
    exact lt_of_le_of_lt (hdef n x y) hn)
  have hev := hψ 1 zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let k : ℤ := (N : ℤ) + 1
  have hk : (0 : ℝ) < (k : ℝ) := by dsimp [k]; positivity
  have hh := hN N le_rfl (2 * k)
  change dist (scale_int N (ψ N (2 * k))) (scale_int N ((2 * k) / 2)) < 1 at hh
  have hm : ψ N (2 * k) = (2 * k) * ψ N 1 := by
    simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using (map_zsmul (ψ N) (2 * k) (1 : ℤ))
  have hd : (2 * k) / 2 = k := by omega
  rw [hm, hd] at hh
  dsimp only [scale_int] at hh
  rw [Real.dist_eq, ← sub_div, ← Int.cast_sub] at hh
  have hfactor : 2 * k * ψ N 1 - k = k * (2 * ψ N 1 - 1) := by ring
  rw [hfactor, Int.cast_mul, abs_div, abs_mul, abs_of_pos hk] at hh
  have hscale : (k : ℝ) = (N : ℝ) + 1 := by simp [k]
  rw [← hscale, abs_of_pos hk, mul_comm, mul_div_assoc, div_self hk.ne', mul_one] at hh
  have ha : (1 : ℤ) ≤ |2 * ψ N 1 - 1| := by
    by_cases hp : 0 ≤ 2 * ψ N 1 - 1
    · rw [abs_of_nonneg hp]
      omega
    · rw [abs_of_neg (by omega)]
      omega
  have ha' : (1 : ℝ) ≤ |((2 * ψ N 1 - 1 : ℤ) : ℝ)| := by exact_mod_cast ha
  exact (not_lt_of_ge ha') hh
