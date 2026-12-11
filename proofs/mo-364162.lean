import OMAStatements.S_mo_364162
open scoped ENNReal
open Set Filter Topology

namespace OMA.Approximation

open S_mo_364162

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]

private theorem radius_bound {f : X → E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, dist (f x) 0 ≤ r) :
    (⨆ x, localRadius f x) ≤ ENNReal.ofReal r := by
  refine iSup_le fun x => ?_
  unfold localRadius
  refine (iInf_le _ univ).trans ((iInf_le _ isOpen_univ).trans
    ((iInf_le _ (mem_univ x)).trans ((iInf_le _ (0 : E)).trans ?_)))
  exact iSup_le fun y => (edist_le_ofReal hr).2 (h y)

private theorem local_centers {f : X → E} {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (hf : (⨆ x, localRadius f x) ≤ ENNReal.ofReal R) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ c : E, ∀ y ∈ U, dist (f y) c ≤ R + δ := by
  have h : localRadius f x < ENNReal.ofReal (R + δ) :=
    ((le_iSup (localRadius f) x).trans hf).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  unfold localRadius at h
  obtain ⟨U, h⟩ := iInf_lt_iff.mp h
  obtain ⟨ho, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hx, h⟩ := iInf_lt_iff.mp h
  obtain ⟨c, h⟩ := iInf_lt_iff.mp h
  exact ⟨U, ho, hx, c, fun y hy =>
    (edist_le_ofReal (by positivity)).1 ((le_iSup (fun z : U => edist (f z) c) ⟨y, hy⟩).trans h.le)⟩

private def boundedFrom {f : X → E} {B r : ℝ} (g : C(X, E))
    (hf : ∀ x, ‖f x‖ ≤ B) (hg : ∀ x, dist (g x) (f x) ≤ r) :
    BoundedContinuousFunction X E :=
  BoundedContinuousFunction.mkOfBound g (2 * (r + B)) (by
    have H (x : X) : ‖g x‖ ≤ r + B := by
      have h := dist_triangle (g x) (f x) 0
      rw [dist_zero_right, dist_zero_right] at h
      exact h.trans (add_le_add (hg x) (hf x))
    intro x y
    linarith [dist_le_norm_add_norm (g x) (g y), H x, H y])

private theorem lower_bound {f : X → E} (g : BoundedContinuousFunction X E) :
    (⨆ x, localRadius f x) ≤ uniformError f g := by
  refine iSup_le fun x => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : 0 < (ε : ℝ) := hε
  let U := (g : X → E) ⁻¹' Metric.ball (g x) (ε : ℝ)
  have ho : IsOpen U := Metric.isOpen_ball.preimage g.continuous
  have hx : x ∈ U := Metric.mem_ball_self hε'
  unfold localRadius
  refine (iInf_le _ U).trans ((iInf_le _ ho).trans
    ((iInf_le _ hx).trans ((iInf_le _ (g x)).trans ?_)))
  refine iSup_le fun y => (edist_triangle (f y) (g y) (g x)).trans (add_le_add ?_ ?_)
  · exact le_iSup (fun z => edist (f z) (g z)) y
  · have hy : dist (g y) (g x) < (ε : ℝ) := y.property
    rw [edist_dist]
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hy.le

variable [T2Space X] [ParacompactSpace X] [NormedSpace ℝ E]

private theorem approximate {f : X → E} {B R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (hf : ∀ x, ‖f x‖ ≤ B) (h : (⨆ x, localRadius f x) ≤ ENNReal.ofReal R) :
    ∃ g : BoundedContinuousFunction X E, ∀ x, dist (g x) (f x) ≤ R + δ := by
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local
    (fun x => convex_closedBall (f x) (R + δ)) (by
      intro x
      obtain ⟨U, ho, hx, c, hc⟩ := local_centers hR hδ h x
      refine ⟨U, ho.mem_nhds hx, fun _ => c, continuousOn_const, fun y hy => ?_⟩
      exact Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hc y hy))
  exact ⟨boundedFrom g hf hg, hg⟩

private theorem blend [UniformConvexSpace E] {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ η t : ℝ, 0 < η ∧ 0 < t ∧
      ∀ u v : E, ‖u‖ ≤ R + η → ‖v‖ ≤ R + η → ε / 2 ≤ ‖v - u‖ →
        ‖u + (t / 2) • (v - u)‖ ≤ R ∧ ‖(t / 2) • (v - u)‖ ≤ ε := by
  let M := R + 1
  have hM : 0 < M := by dsimp [M]; linarith
  obtain ⟨d, hd, huconv⟩ :=
    exists_forall_closed_ball_dist_add_le_two_mul_sub E
      (show 0 < ε / (2 * M) by positivity) 1
  let t := min 1 (ε / M)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htM : t * M ≤ ε := (le_div_iff₀ hM).1 (min_le_right _ _)
  let η := min 1 (t * (ε / 4) * d / 2)
  have hη : 0 < η := by dsimp [η]; positivity
  let q := R + η
  have hq : 0 < q := by dsimp [q]; positivity
  have hqM : q ≤ M := add_le_add_right (min_le_left _ _) R
  refine ⟨η, t, hη, ht, fun u v hu hv huv => ?_⟩
  change ‖u‖ ≤ q at hu
  change ‖v‖ ≤ q at hv
  have hvu : ‖v - u‖ ≤ 2 * q := by linarith [norm_sub_le v u]
  have hqε : ε / 4 ≤ q := by linarith
  have hn (w : E) : ‖q⁻¹ • w‖ = ‖w‖ / q := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hq.le), div_eq_inv_mul]
  have hsep : ε / (2 * M) ≤ ‖q⁻¹ • v - q⁻¹ • u‖ := by
    rw [← smul_sub, hn]
    rw [← div_div]
    exact ((div_le_div_iff_of_pos_left (by positivity : 0 < ε / 2) hM hq).2 hqM).trans
      (div_le_div_of_nonneg_right huv hq.le)
  have hadd := huconv
    (show ‖q⁻¹ • v‖ ≤ 1 by rw [hn, div_le_iff₀ hq]; simpa using hv)
    (show ‖q⁻¹ • u‖ ≤ 1 by rw [hn, div_le_iff₀ hq]; simpa using hu) hsep
  rw [← smul_add, hn, div_le_iff₀ hq] at hadd
  have hmid : ‖(1 / 2 : ℝ) • (v + u)‖ ≤ q - (ε / 4) * d / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_right hqε hd.le]
  have heq : u + (t / 2) • (v - u) =
      (1 - t) • u + t • ((1 / 2 : ℝ) • (v + u)) := by module
  constructor
  · rw [heq]
    calc
      _ ≤ ‖(1 - t) • u‖ + ‖t • ((1 / 2 : ℝ) • (v + u))‖ := norm_add_le _ _
      _ ≤ (1 - t) * q + t * (q - (ε / 4) * d / 2) := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁),
          abs_of_nonneg ht.le] using
          add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht₁))
            (mul_le_mul_of_nonneg_left hmid ht.le)
      _ = R + η - t * (ε / 4) * d / 2 := by dsimp only [q]; ring
      _ ≤ R := by linarith [min_le_right (1 : ℝ) (t * (ε / 4) * d / 2)]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t / 2)]
    calc
      _ ≤ (t / 2) * (2 * q) := mul_le_mul_of_nonneg_left hvu (by positivity)
      _ = t * q := by ring
      _ ≤ t * M := mul_le_mul_of_nonneg_left hqM ht.le
      _ ≤ ε := htM

private theorem improve [UniformConvexSpace E] {f : X → E} {B R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hf : ∀ x, ‖f x‖ ≤ B)
    (h : (⨆ x, localRadius f x) ≤ ENNReal.ofReal R) :
    ∃ η : ℝ, 0 < η ∧ ∀ (g : BoundedContinuousFunction X E),
      (∀ x, dist (g x) (f x) ≤ R + η) → ∀ δ : ℝ, 0 < δ →
      ∃ k : BoundedContinuousFunction X E,
        (∀ x, dist (k x) (f x) ≤ R + δ) ∧ dist g k ≤ ε := by
  obtain ⟨η, t, hη, _, hblend⟩ := blend (E := E) hR hε
  refine ⟨η, hη, fun g hg δ hδ => ?_⟩
  let S (x : X) := Metric.closedBall (f x) (R + δ) ∩ Metric.closedBall (g x) ε
  have hS (x : X) : Convex ℝ (S x) := (convex_closedBall _ _).inter (convex_closedBall _ _)
  obtain ⟨k, hk⟩ := exists_continuous_forall_mem_convex_of_local hS (by
    intro x
    obtain ⟨U, ho, hx, c, hc⟩ := local_centers hR (show 0 < min η δ by positivity) h x
    have hcη (y : X) (hy : y ∈ U) : dist c (f y) ≤ R + η :=
      (dist_comm _ _).le.trans ((hc y hy).trans (by gcongr; exact min_le_left _ _))
    have hcδ (y : X) (hy : y ∈ U) : dist c (f y) ≤ R + δ :=
      (dist_comm _ _).le.trans ((hc y hy).trans (by gcongr; exact min_le_right _ _))
    have hcont : Continuous fun y => dist (g y) c := g.continuous.dist continuous_const
    by_cases hnear : dist (g x) c < ε
    · let V := {y : X | dist (g y) c < ε}
      have hV : V ∈ 𝓝 x := (isOpen_lt hcont continuous_const).mem_nhds hnear
      refine ⟨U ∩ V, inter_mem (ho.mem_nhds hx) hV, fun _ => c, continuousOn_const, ?_⟩
      intro y hy
      exact ⟨hcδ y hy.1, (dist_comm _ _).le.trans (show dist (g y) c < ε from hy.2).le⟩
    · let V := {y : X | ε / 2 < dist (g y) c}
      have hV : V ∈ 𝓝 x := (isOpen_lt continuous_const hcont).mem_nhds
        (show ε / 2 < dist (g x) c by linarith [le_of_not_gt hnear])
      let p (y : X) := g y + (t / 2) • (c - g y)
      have hp : Continuous p :=
        g.continuous.add (continuous_const.smul (continuous_const.sub g.continuous))
      refine ⟨U ∩ V, inter_mem (ho.mem_nhds hx) hV, p, hp.continuousOn, ?_⟩
      intro y hy
      have hy' : ε / 2 < dist (g y) c := hy.2
      have eq₁ : (c - f y) - (g y - f y) = c - g y := by abel
      have hsep : ε / 2 ≤ ‖(c - f y) - (g y - f y)‖ := by
        rw [eq₁, ← dist_eq_norm, dist_comm]
        exact hy'.le
      obtain ⟨h₁, h₂⟩ := hblend (g y - f y) (c - f y)
        (by rw [← dist_eq_norm]; exact hg y) (by rw [← dist_eq_norm]; exact hcη y hy.1) hsep
      rw [eq₁] at h₁ h₂
      refine ⟨?_, ?_⟩
      · change dist (p y) (f y) ≤ R + δ
        rw [dist_eq_norm, show p y - f y = g y - f y + (t / 2) • (c - g y) by dsimp [p]; abel]
        exact h₁.trans (by linarith)
      · change dist (p y) (g y) ≤ ε
        rw [dist_eq_norm, show p y - g y = (t / 2) • (c - g y) by dsimp [p]; abel]
        exact h₂)
  let k' := boundedFrom k hf (fun x => (hk x).1)
  exact ⟨k', fun x => (hk x).1,
    (BoundedContinuousFunction.dist_le hε.le).2 fun x => (dist_comm _ _).le.trans (hk x).2⟩

private theorem attain [CompleteSpace E] [UniformConvexSpace E] {f : X → E} {B R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ B)
    (h : (⨆ x, localRadius f x) ≤ ENNReal.ofReal R) :
    ∃ g : BoundedContinuousFunction X E, ∀ x, dist (g x) (f x) ≤ R := by
  classical
  let e (n : ℕ) : ℝ := (1 / 2) ^ n
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  choose η hη hstep using fun n => improve hR (he n) hf h
  let δ (n : ℕ) := min (η n) (e n)
  have hδ (n : ℕ) : 0 < δ n := lt_min (hη n) (he n)
  let S (n : ℕ) := {g : BoundedContinuousFunction X E // ∀ x, dist (g x) (f x) ≤ R + δ n}
  obtain ⟨g₀, hg₀⟩ := approximate hR (hδ 0) hf h
  have step (n : ℕ) (g : S n) : ∃ k : S (n + 1), dist g.val k.val ≤ e n := by
    obtain ⟨k, hk, hdist⟩ := hstep n g.val
      (fun x => (g.property x).trans (add_le_add_right (min_le_left _ _) R))
      (δ (n + 1)) (hδ (n + 1))
    exact ⟨⟨k, hk⟩, hdist⟩
  let G : (n : ℕ) → S n := Nat.rec ⟨g₀, hg₀⟩ fun n g => (step n g).choose
  let F (n : ℕ) := (G n).val
  have hdist (n : ℕ) : dist (F n) (F (n + 1)) ≤ 1 * (1 / 2 : ℝ) ^ n := by
    rw [one_mul]
    exact (step n (G n)).choose_spec
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) hdist)
  refine ⟨g, fun x => ?_⟩
  have hpt : Tendsto (fun n => F n x) atTop (𝓝 (g x)) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg ε hε
    exact ⟨N, fun n hn => (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN n hn)⟩
  have helim : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n => R + e n) atTop (𝓝 R) := by
    simpa only [add_zero] using tendsto_const_nhds.add helim (a := R)
  exact le_of_tendsto_of_tendsto (hpt.dist tendsto_const_nhds) hlim
    (Eventually.of_forall fun n => ((G n).property x).trans
      (add_le_add_right (min_le_right _ _) R))

end OMA.Approximation

open OMA.S_mo_364162 OMA.Approximation

theorem OMA.solution : type_of% @OMA.S_mo_364162.main := by
  intro X E _ _ _ _ _ _ _ f hf
  obtain ⟨B, hB⟩ := hf.exists_norm_le
  have hb (x : X) : ‖f x‖ ≤ max B 0 := (hB _ ⟨x, rfl⟩).trans (le_max_left _ _)
  let L := ⨆ x, localRadius f x
  have hL : L < ∞ :=
    (radius_bound (le_max_right B 0) (fun x => by simpa only [dist_zero_right] using hb x)).trans_lt
      ENNReal.ofReal_lt_top
  let R := L.toReal
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hRL : ENNReal.ofReal R = L := ENNReal.ofReal_toReal hL.ne
  obtain ⟨g, hg⟩ := attain hR hb hRL.ge
  have hu : uniformError f g ≤ L := by
    rw [← hRL]
    exact iSup_le fun x => (edist_le_ofReal hR).2 ((dist_comm _ _).le.trans (hg x))
  refine ⟨g, le_antisymm hu (lower_bound g), fun h => ?_⟩
  exact hu.trans (lower_bound h)
