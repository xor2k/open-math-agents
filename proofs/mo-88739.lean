import OMAStatements.S_mo_88739

/-!
This version of Kaufman's construction places sixty-four disjoint cubes inside the source
cube and associates them with the tiles of an eight-by-eight subdivision of the target
square. Each cutoff is constant on a neighborhood of its smaller cube. Because the
construction repeats inside those cubes, at most one scale contributes to the derivative
at any point.
-/

open Set Metric Filter
open scoped BigOperators Topology

namespace OMA.Mo88739

noncomputable section

private abbrev E := Fin 3 → ℝ
private abbrev F := Fin 2 → ℝ
private abbrev Index := Fin 3 → Fin 4

private def center (i : Index) : E := fun j => (i j).val / 2 - 3 / 4

private def cube : Set E := closedBall 0 1
private def inner (i : Index) : Set E := closedBall (center i) (1 / 6)
private def outer (i : Index) : Set E := closedBall (center i) (1 / 5)

private def into (i : Index) (x : E) : E := center i + (1 / 6 : ℝ) • x
private def back (i : Index) (x : E) : E := (6 : ℝ) • (x - center i)

private def digitIndex : Index ≃ (Fin 2 → Fin 8) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_pi])

private def digit (i : Index) : F := fun j => (digitIndex i j).val / 8

private def cutoff (i : Index) (x : E) : ℝ :=
  ∏ j : Fin 3, Real.smoothTransition (200 * ((1 / 5 : ℝ)^2 - (x j - center i j)^2))

private def base (x : E) : F := ∑ i : Index, cutoff i x • digit i
private def step (g : E → F) (x : E) : F := ∑ i : Index, (1 / 8 : ℝ) • g (back i x)

private def level : ℕ → E → F
  | 0 => base
  | n + 1 => step (level n)

private def map (x : E) : F := ∑' n, level n x

private lemma norm_center (i : Index) : ‖center i‖ ≤ 3 / 4 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
  have hi : ((i j).val : ℝ) ≤ 3 := by exact_mod_cast (Nat.le_of_lt_succ (i j).isLt)
  rw [Real.norm_eq_abs, abs_le]
  dsimp [center]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (i j).val]

private lemma inner_subset_outer (i : Index) : inner i ⊆ outer i :=
  closedBall_subset_closedBall (by norm_num)

private lemma outer_subset_cube (i : Index) : outer i ⊆ cube := by
  intro x hx
  have hx' : ‖x - center i‖ ≤ 1 / 5 := mem_closedBall.1 hx
  rw [cube, mem_closedBall, dist_zero_right]
  calc
    ‖x‖ = ‖(x - center i) + center i‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - center i‖ + ‖center i‖ := norm_add_le _ _
    _ ≤ 1 := by linarith [norm_center i]

private lemma outer_unique {i k : Index} {x : E}
    (hi : x ∈ outer i) (hk : x ∈ outer k) : i = k := by
  funext j
  apply Fin.ext
  have h₁ := norm_le_pi_norm (x - center i) j |>.trans
    (show ‖x - center i‖ ≤ 1 / 5 by rw [← dist_eq_norm]; exact mem_closedBall.1 hi)
  have h₂ := norm_le_pi_norm (x - center k) j |>.trans
    (show ‖x - center k‖ ≤ 1 / 5 by rw [← dist_eq_norm]; exact mem_closedBall.1 hk)
  change |x j - ((i j).val / 2 - 3 / 4)| ≤ 1 / 5 at h₁
  change |x j - ((k j).val / 2 - 3 / 4)| ≤ 1 / 5 at h₂
  rw [abs_le] at h₁ h₂
  apply le_antisymm
  · by_contra! h
    have hh : ((k j).val : ℝ) + 1 ≤ (i j).val := by exact_mod_cast h
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · by_contra! h
    have hh : ((i j).val : ℝ) + 1 ≤ (k j).val := by exact_mod_cast h
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private lemma back_mem_cube (i : Index) (x : E) : back i x ∈ cube ↔ x ∈ inner i := by
  change dist (back i x) 0 ≤ 1 ↔ dist x (center i) ≤ 1 / 6
  rw [dist_zero_right, dist_eq_norm, back, norm_smul]
  norm_num [Real.norm_eq_abs]
  constructor <;> intro h <;> linarith

private lemma back_into (i : Index) (x : E) : back i (into i x) = x := by
  funext j
  change 6 * (center i j + 1 / 6 * x j - center i j) = x j
  ring

private lemma cutoff_zero {i : Index} {x : E} (hx : x ∉ outer i) : cutoff i x = 0 := by
  have hn : ¬ ‖x - center i‖ ≤ 1 / 5 := hx
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)] at hn
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  change 1 / 5 < |x j - center i j| at hj
  have hsq : (1 / 5 : ℝ)^2 ≤ (x j - center i j)^2 := by
    rw [← sq_abs (x j - center i j)]
    exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).2 hj.le
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma cutoff_one {i : Index} {x : E} (hx : x ∈ ball (center i) (9 / 50)) :
    cutoff i x = 1 := by
  apply Finset.prod_eq_one
  intro j _
  apply Real.smoothTransition.one_of_one_le
  have h := (norm_le_pi_norm (x - center i) j).trans
    (mem_ball.1 hx : ‖x - center i‖ < 9 / 50).le
  change |x j - center i j| ≤ 9 / 50 at h
  have hsq : (x j - center i j)^2 ≤ (9 / 50 : ℝ)^2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (x j - center i j)]
  linarith

private lemma cutoff_smooth (i : Index) : ContDiff ℝ 1 (cutoff i) := by
  unfold cutoff
  apply contDiff_prod
  intro j _
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma base_smooth : ContDiff ℝ 1 base := by
  unfold base
  apply ContDiff.sum
  intro i _
  exact (cutoff_smooth i).smul contDiff_const

private lemma back_smooth (i : Index) : ContDiff ℝ 1 (back i) := by
  unfold back
  fun_prop

private lemma level_smooth (n : ℕ) : ContDiff ℝ 1 (level n) := by
  induction n with
  | zero => exact base_smooth
  | succ n ih =>
    change ContDiff ℝ 1 (step (level n))
    unfold step
    apply ContDiff.sum
    intro i _
    exact (ih.comp (back_smooth i)).const_smul _

/-- A finite family with disjoint closed supports reduces locally to its unique possible
nonzero term. -/
private lemma sum_locally {A : Index → Set E} {g : Index → E → F} {x : E}
    (hclosed : ∀ i, IsClosed (A i)) (hzero : ∀ i y, y ∉ A i → g i y = 0)
    (i : Index) (hi : ∀ j, j ≠ i → x ∉ A j) :
    (fun y => ∑ j : Index, g j y) =ᶠ[𝓝 x] g i := by
  have h : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → y ∉ A j := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j = i
    · simp [hj]
    · filter_upwards [(hclosed j).isOpen_compl.mem_nhds (hi j hj)] with y hy
      exact fun _ => hy
  filter_upwards [h] with y hy
  exact Finset.sum_eq_single i (fun j _ hj => hzero j y (hy j hj)) (by simp)

private lemma sum_locally_zero {A : Index → Set E} {g : Index → E → F} {x : E}
    (hclosed : ∀ i, IsClosed (A i)) (hzero : ∀ i y, y ∉ A i → g i y = 0)
    (hx : ∀ i, x ∉ A i) :
    (fun y => ∑ j : Index, g j y) =ᶠ[𝓝 x] (fun _ => 0) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ j, y ∉ A j := by
    rw [Filter.eventually_all]
    exact fun j => (hclosed j).isOpen_compl.mem_nhds (hx j)
  filter_upwards [h] with y hy
  exact Finset.sum_eq_zero (fun j _ => hzero j y (hy j))

private lemma base_local {i : Index} {x : E} (hi : x ∈ outer i) :
    base =ᶠ[𝓝 x] (fun y => cutoff i y • digit i) :=
  sum_locally (A := outer) (fun _ => isClosed_closedBall)
    (fun j y hy => by rw [cutoff_zero hy, zero_smul]) i
    (fun j hji hj => hji (outer_unique hj hi))

private lemma base_local_zero {x : E} (hx : ∀ i, x ∉ outer i) :
    base =ᶠ[𝓝 x] (fun _ => 0) :=
  sum_locally_zero (A := outer) (fun _ => isClosed_closedBall)
    (fun j y hy => by rw [cutoff_zero hy, zero_smul]) hx

private lemma base_local_digit {i : Index} {x : E} (hi : x ∈ inner i) :
    base =ᶠ[𝓝 x] (fun _ => digit i) := by
  have hx : x ∈ ball (center i) (9 / 50) :=
    mem_ball.2 ((mem_closedBall.1 hi).trans_lt (by norm_num))
  filter_upwards [base_local (inner_subset_outer i hi), isOpen_ball.mem_nhds hx] with y hy hy'
  simpa [cutoff_one hy'] using hy

private lemma step_local {g : E → F} (hg : ∀ x ∉ cube, g x = 0)
    {i : Index} {x : E} (hx : x ∈ inner i) :
    step g =ᶠ[𝓝 x] (fun y => (1 / 8 : ℝ) • g (back i y)) :=
  sum_locally (A := inner) (fun _ => isClosed_closedBall)
    (fun j y hy => by rw [hg _ (fun h => hy ((back_mem_cube j y).1 h)), smul_zero]) i
    (fun j hji hj => hji (outer_unique (inner_subset_outer j hj) (inner_subset_outer i hx)))

private lemma step_local_zero {g : E → F} (hg : ∀ x ∉ cube, g x = 0)
    {x : E} (hx : ∀ i, x ∉ inner i) :
    step g =ᶠ[𝓝 x] (fun _ => 0) :=
  sum_locally_zero (A := inner) (fun _ => isClosed_closedBall)
    (fun j y hy => by rw [hg _ (fun h => hy ((back_mem_cube j y).1 h)), smul_zero]) hx

private lemma level_zero (n : ℕ) : ∀ x ∉ cube, level n x = 0 := by
  induction n with
  | zero =>
    intro x hx
    exact (base_local_zero (fun i hi => hx (outer_subset_cube i hi))).eq_of_nhds
  | succ n ih =>
    intro x hx
    exact (step_local_zero ih (fun i hi => hx (outer_subset_cube i (inner_subset_outer i hi)))).eq_of_nhds

private lemma deriv_locally_const {g : E → F} {x : E} {b : F}
    (h : g =ᶠ[𝓝 x] fun _ => b) : fderiv ℝ g x = 0 := by
  rw [h.fderiv_eq, fderiv_const_apply]

private lemma level_deriv_zero (n : ℕ) {x : E} (hx : x ∉ cube) :
    fderiv ℝ (level n) x = 0 := by
  apply deriv_locally_const (b := 0)
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
  exact level_zero n y hy

private lemma level_succ_deriv {n : ℕ} {i : Index} {x : E} (hx : x ∈ inner i) :
    fderiv ℝ (level (n + 1)) x = (3 / 4 : ℝ) • fderiv ℝ (level n) (back i x) := by
  have hb : HasFDerivAt (back i) ((6 : ℝ) • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).sub_const (center i)).const_smul (6 : ℝ)
  have hg := (level_smooth n).differentiable (by norm_num) (back i x)
  have h := ((hg.hasFDerivAt.comp x hb).const_smul (1 / 8 : ℝ)).congr_of_eventuallyEq
    (step_local (level_zero n) hx)
  change fderiv ℝ (step (level n)) x = _
  rw [h.fderiv]
  ext1 v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul]
  norm_num

private lemma level_succ_deriv_zero {n : ℕ} {x : E} (hx : ∀ i, x ∉ inner i) :
    fderiv ℝ (level (n + 1)) x = 0 :=
  deriv_locally_const (step_local_zero (level_zero n) hx)

private lemma exists_norm_bound {G : Type*} [NormedAddCommGroup G] {g : E → G}
    (hc : Continuous g) (hz : ∀ x ∉ cube, g x = 0) : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := by
  have hk : IsCompact cube := isCompact_closedBall _ _
  have hne : cube.Nonempty := ⟨0, by norm_num [cube]⟩
  obtain ⟨z, _, hzmax⟩ := hk.exists_isMaxOn hne hc.norm.continuousOn
  refine ⟨‖g z‖, fun x => ?_⟩
  by_cases hx : x ∈ cube
  · exact hzmax hx
  · simp [hz x hx]

private lemma level_bound (C : ℝ) (hC : ∀ x, ‖base x‖ ≤ C) (n : ℕ) (x : E) :
    ‖level n x‖ ≤ C * (1 / 8 : ℝ)^n := by
  induction n generalizing x with
  | zero => simpa [level] using hC x
  | succ n ih =>
    by_cases h : ∃ i, x ∈ inner i
    · obtain ⟨i, hi⟩ := h
      change ‖step (level n) x‖ ≤ _
      rw [(step_local (level_zero n) hi).eq_of_nhds, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), pow_succ, ← mul_assoc,
        mul_comm _ (1 / 8 : ℝ)]
      exact mul_le_mul_of_nonneg_left (ih (back i x)) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    · push Not at h
      change ‖step (level n) x‖ ≤ _
      rw [(step_local_zero (level_zero n) h).eq_of_nhds, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hC 0)) (by positivity)

private lemma level_deriv_bound (C : ℝ) (hC : ∀ x, ‖fderiv ℝ base x‖ ≤ C)
    (n : ℕ) (x : E) : ‖fderiv ℝ (level n) x‖ ≤ C * (3 / 4 : ℝ)^n := by
  induction n generalizing x with
  | zero => simpa [level] using hC x
  | succ n ih =>
    by_cases h : ∃ i, x ∈ inner i
    · obtain ⟨i, hi⟩ := h
      rw [level_succ_deriv hi, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4), pow_succ, ← mul_assoc,
        mul_comm _ (3 / 4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (ih (back i x)) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    · push Not at h
      rw [level_succ_deriv_zero h, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hC 0)) (by positivity)

private lemma level_summable (x : E) : Summable (fun n => level n x) := by
  obtain ⟨C, hC⟩ := exists_norm_bound base_smooth.continuous (level_zero 0)
  have hs := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 8 : ℝ)‖ < 1)).mul_left C
  exact hs.of_norm_bounded (fun n => level_bound C hC n x)

private lemma map_derivative :
    (∀ x, HasFDerivAt map (∑' n, fderiv ℝ (level n) x) x) ∧
      Continuous (fun x => ∑' n, fderiv ℝ (level n) x) := by
  obtain ⟨C, hC⟩ := exists_norm_bound (base_smooth.continuous_fderiv (by norm_num))
    (fun _ hx => level_deriv_zero 0 hx)
  have hs := (summable_geometric_of_norm_lt_one (by norm_num : ‖(3 / 4 : ℝ)‖ < 1)).mul_left C
  have hd (n : ℕ) (x : E) := ((level_smooth n).differentiable (by norm_num) x).hasFDerivAt
  exact ⟨fun x => hasFDerivAt_tsum hs hd (level_deriv_bound C hC) (level_summable 0) x,
    continuous_tsum (fun n => (level_smooth n).continuous_fderiv (by norm_num)) hs
      (level_deriv_bound C hC)⟩

private lemma map_smooth : ContDiff ℝ 1 map := by
  refine contDiff_one_iff_fderiv.2 ⟨fun x => (map_derivative.1 x).differentiableAt, ?_⟩
  have he : fderiv ℝ map = fun x => ∑' n, fderiv ℝ (level n) x :=
    funext fun x => (map_derivative.1 x).fderiv
  rw [he]
  exact map_derivative.2

/-- At each point, at most one scale contributes a nonzero derivative. -/
private lemma level_deriv_exclusive (n m : ℕ) (hnm : n < m) (x : E) :
    fderiv ℝ (level n) x = 0 ∨ fderiv ℝ (level m) x = 0 := by
  induction n generalizing m x with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnm)
    by_cases h : ∃ i, x ∈ inner i
    · obtain ⟨i, hi⟩ := h
      exact Or.inl (deriv_locally_const (base_local_digit hi))
    · push Not at h
      exact Or.inr (level_succ_deriv_zero h)
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hnm))
    by_cases h : ∃ i, x ∈ inner i
    · obtain ⟨i, hi⟩ := h
      rw [level_succ_deriv hi, level_succ_deriv hi]
      rcases ih m (Nat.lt_of_succ_lt_succ hnm) (back i x) with h | h <;> simp [h]
    · push Not at h
      exact Or.inl (level_succ_deriv_zero h)

private lemma level_deriv_line (n : ℕ) (x : E) :
    ∃ d : F, ∀ v : E, ∃ t : ℝ, t • d = fderiv ℝ (level n) x v := by
  induction n generalizing x with
  | zero =>
    by_cases h : ∃ i, x ∈ outer i
    · obtain ⟨i, hi⟩ := h
      have hd := ((cutoff_smooth i).differentiable (by norm_num) x).hasFDerivAt
      have he := ((hd.smul_const (digit i)).congr_of_eventuallyEq (base_local hi)).fderiv
      refine ⟨digit i, fun v => ⟨fderiv ℝ (cutoff i) x v, ?_⟩⟩
      change _ = fderiv ℝ base x v
      rw [he, ContinuousLinearMap.smulRight_apply]
    · push Not at h
      exact ⟨0, fun v => ⟨0, by rw [level, deriv_locally_const (base_local_zero h)]; simp⟩⟩
  | succ n ih =>
    by_cases h : ∃ i, x ∈ inner i
    · obtain ⟨i, hi⟩ := h
      obtain ⟨d, hd⟩ := ih (back i x)
      refine ⟨d, fun v => ?_⟩
      obtain ⟨t, ht⟩ := hd v
      exact ⟨(3 / 4 : ℝ) * t, by rw [level_succ_deriv hi, smul_apply,
        ← ht, smul_smul]⟩
    · push Not at h
      exact ⟨0, fun v => ⟨0, by simp [level_succ_deriv_zero h]⟩⟩

private lemma map_deriv_line (x : E) :
    ∃ d : F, ∀ v : E, ∃ t : ℝ, t • d = fderiv ℝ map x v := by
  rw [(map_derivative.1 x).fderiv]
  by_cases! h : ∃ n, fderiv ℝ (level n) x ≠ 0
  · obtain ⟨n, hn⟩ := h
    have hz (m : ℕ) (hm : m ≠ n) : fderiv ℝ (level m) x = 0 := by
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · exact (level_deriv_exclusive m n hlt x).resolve_right hn
      · exact (level_deriv_exclusive n m hgt x).resolve_left hn
    rw [tsum_eq_single n hz]
    exact level_deriv_line n x
  · simp only [h, tsum_zero]
    exact ⟨0, fun _ => ⟨0, by simp⟩⟩

private lemma map_deriv_not_surjective (x : E) : ¬ Function.Surjective (fderiv ℝ map x) := by
  intro hs
  obtain ⟨d, hd⟩ := map_deriv_line x
  have hdim : Module.finrank ℝ F ≤ 1 :=
    finrank_le_one d (fun w => by
      obtain ⟨v, rfl⟩ := hs w
      exact hd v)
  norm_num [F, Module.finrank_pi] at hdim

private lemma map_into (i : Index) {x : E} (hx : x ∈ cube) :
    map (into i x) = digit i + (1 / 8 : ℝ) • map x := by
  have hi : into i x ∈ inner i :=
    (back_mem_cube i _).1 (by rwa [back_into])
  have hbase : level 0 (into i x) = digit i := (base_local_digit hi).eq_of_nhds
  have hs (n : ℕ) : level (n + 1) (into i x) = (1 / 8 : ℝ) • level n x := by
    change step (level n) (into i x) = _
    rw [(step_local (level_zero n) hi).eq_of_nhds, back_into]
  unfold map
  rw [(level_summable (into i x)).tsum_eq_zero_add, hbase]
  simp_rw [hs]
  rw [(level_summable x).tsum_const_smul]

private lemma exists_digit (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ k : Fin 8, (k.val : ℝ) / 8 ≤ t ∧ t ≤ (k.val + 1 : ℝ) / 8 := by
  by_cases ht₁ : t = 1
  · subst t
    exact ⟨7, by norm_num⟩
  have ht₀ : 0 ≤ 8 * t := mul_nonneg (by norm_num) ht.1
  have hlt : ⌊8 * t⌋₊ < 8 := (Nat.floor_lt ht₀).2 (by
    norm_num
    linarith [lt_of_le_of_ne ht.2 ht₁])
  refine ⟨⟨⌊8 * t⌋₊, hlt⟩, ?_⟩
  exact ⟨by linarith [Nat.floor_le ht₀], by linarith [Nat.lt_floor_add_one (8 * t)]⟩

private lemma split_target {y : F} (hy : ∀ j, y j ∈ Icc 0 1) :
    ∃ i : Index, ∃ z : F, (∀ j, z j ∈ Icc 0 1) ∧ y = digit i + (1 / 8 : ℝ) • z := by
  choose k hk₀ hk₁ using fun j => exists_digit (y j) (hy j)
  let i := digitIndex.symm k
  have hi (j) : digit i j = (k j).val / 8 := by simp [digit, i]
  let z : F := fun j => 8 * (y j - digit i j)
  refine ⟨i, z, fun j => ?_, ?_⟩
  · change 0 ≤ 8 * (y j - digit i j) ∧ 8 * (y j - digit i j) ≤ 1
    rw [hi]
    constructor <;> linarith [hk₀ j, hk₁ j]
  · funext j
    change y j = digit i j + 1 / 8 * (8 * (y j - digit i j))
    ring

private lemma map_approx (n : ℕ) {y : F} (hy : ∀ j, y j ∈ Icc 0 1) :
    ∃ x ∈ cube, ‖map x - y‖ ≤ (‖map 0‖ + 1) * (1 / 8 : ℝ)^n := by
  induction n generalizing y with
  | zero =>
    have hy' : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hy j).1]
      exact (hy j).2
    refine ⟨0, by norm_num [cube], ?_⟩
    simpa using (norm_sub_le (map 0) y).trans (add_le_add_right hy' _)
  | succ n ih =>
    obtain ⟨i, z, hz, rfl⟩ := split_target hy
    obtain ⟨x, hx, hdist⟩ := ih hz
    refine ⟨into i x, outer_subset_cube i (inner_subset_outer i
      ((back_mem_cube i _).1 (by rwa [back_into]))), ?_⟩
    rw [map_into i hx, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8),
      pow_succ, ← mul_assoc, mul_comm _ (1 / 8 : ℝ)]
    exact mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 1 / 8)

private lemma map_covers {y : F} (hy : ∀ j, y j ∈ Icc 0 1) : y ∈ map '' cube := by
  have hc : IsClosed (map '' cube) :=
    ((isCompact_closedBall _ _ : IsCompact cube).image map_smooth.continuous).isClosed
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (‖map 0‖ + 1) * (1 / 8 : ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)).const_mul (‖map 0‖ + 1)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  obtain ⟨x, hx, hdist⟩ := map_approx n hy
  exact ⟨map x, ⟨x, hx, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact hdist.trans_lt hn⟩

private lemma counterexample : ¬ (type_of% @OMA.S_mo_88739.main) := by
  intro h
  let e (n : ℕ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    (e 2).symm ∘ map ∘ e 3
  have hg : ContDiff ℝ 1 g := (e 2).symm.contDiff.comp (map_smooth.comp (e 3).contDiff)
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    e 2 ⁻¹' (Set.pi univ (fun _ => Ioo (0 : ℝ) 1))
  let U := g ⁻¹' V
  have hV : IsOpen V :=
    (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)).preimage (e 2).continuous
  have hU : IsOpen U := hV.preimage hg.continuous
  have honto : g '' U = V := by
    refine subset_antisymm (fun y ⟨x, hx, hxy⟩ => hxy ▸ hx) (fun y hy => ?_)
    have hy' (j : Fin 2) : (e 2 y) j ∈ Ioo (0 : ℝ) 1 := hy j (mem_univ j)
    obtain ⟨x, _, hx⟩ := map_covers (fun j => ⟨(hy' j).1.le, (hy' j).2.le⟩)
    have he : g ((e 3).symm x) = y := by simp [g, hx]
    exact ⟨(e 3).symm x, show g ((e 3).symm x) ∈ V by rwa [he], he⟩
  have hVne : V.Nonempty := by
    refine ⟨(e 2).symm (fun _ => 1 / 2), ?_⟩
    change (e 2) ((e 2).symm _) ∈ Set.pi univ _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact fun _ _ => ⟨by norm_num, by norm_num⟩
  have hUne : U.Nonempty := by
    obtain ⟨y, hy⟩ := hVne
    obtain ⟨x, hx, _⟩ := honto.symm ▸ hy
    exact ⟨x, hx⟩
  obtain ⟨x, _, hx⟩ := h U V g hU hV hUne hg.contDiffOn honto
  have hd := ((e 2).symm.toContinuousLinearMap.hasFDerivAt).comp x
    (((map_smooth.differentiable (by norm_num) (e 3 x)).hasFDerivAt).comp x
      (e 3).toContinuousLinearMap.hasFDerivAt)
  have he : fderiv ℝ g x = _ := hd.fderiv
  apply map_deriv_not_surjective (e 3 x)
  intro w
  obtain ⟨v, hv⟩ := hx ((e 2).symm w)
  rw [he] at hv
  exact ⟨e 3 v, (e 2).symm.injective hv⟩

end
end OMA.Mo88739

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88739.main) :=
  OMA.Mo88739.counterexample
