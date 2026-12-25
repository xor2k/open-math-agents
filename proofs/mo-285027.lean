import OMAStatements.S_mo_285027
import Mathlib

open OMA.S_mo_285027 Topology

namespace Aux285027

section algebra
variable {K : Type} [Field K] {HX HB HZ HE : ℕ → Type} [∀ k, AddCommGroup (HX k)] [∀ k, Module K (HX k)]
    [∀ k, AddCommGroup (HB k)] [∀ k, Module K (HB k)] [∀ k, AddCommGroup (HZ k)] [∀ k, Module K (HZ k)]
    [∀ k, AddCommGroup (HE k)] [∀ k, Module K (HE k)] (Q : Square K HX HB HZ HE)

lemma split (hδ : ∀ k, Q.δ k = 0) (k : ℕ) : Nonempty ((HX k × HE k) ≃ₗ[K] (HB k × HZ k)) := by
  let q : (HB k × HZ k) →ₗ[K] HE k := (Q.j k).comp (LinearMap.fst _ _ _) - (Q.p k).comp (LinearMap.snd _ _ _)
  have hq : LinearMap.range q = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨b, z, h⟩ := (Q.exact_E k w).1 (by rw [hδ]; rfl)
    exact ⟨(b, z), h⟩
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective hq
  have hs' : ∀ w, q (s w) = w := fun w => LinearMap.congr_fun hs w
  let u : HX k →ₗ[K] (HB k × HZ k) := (Q.f k).prod (Q.i k)
  have hu : ∀ x, u x = 0 → x = 0 := by
    intro x hx
    have h1 : Q.f k x = 0 := congrArg Prod.fst hx
    have h2 : Q.i k x = 0 := congrArg Prod.snd hx
    cases k with
    | zero => exact Q.exact_zero x h1 h2
    | succ k =>
      obtain ⟨w, rfl⟩ := (Q.exact_X k x).1 ⟨h1, h2⟩
      rw [hδ]; rfl
  have hqu : ∀ x, q (u x) = 0 := by
    intro x
    exact sub_eq_zero.2 ((Q.exact_BZ k _ _).2 ⟨x, rfl, rfl⟩)
  refine ⟨LinearEquiv.ofBijective (u.coprod s) ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, w⟩ h
    have h : u x + s w = 0 := h
    have hw : w = 0 := by
      have := congrArg q h
      rwa [map_add, hqu, hs', zero_add, map_zero] at this
    rw [hw, map_zero, add_zero] at h
    rw [hu x h, hw]; rfl
  · intro y
    have h0 : q (y - s (q y)) = 0 := by rw [map_sub, hs', sub_self]
    obtain ⟨x, h1, h2⟩ := (Q.exact_BZ k _ _).1 (sub_eq_zero.1 h0)
    refine ⟨(x, q y), ?_⟩
    have : u x = y - s (q y) := Prod.ext h1 h2
    change u x + s (q y) = y
    rw [this, sub_add_cancel]

lemma delta_zero (r : ℕ) (gys : ∀ k, HE k →ₗ[K] HB (k + r)) (h : ∀ k, HE k →ₗ[K] HE (k + r))
    (h1 : ∀ k w, Q.j (k + r) (gys k w) = h k w) (h2 : ∀ k < r, ∀ w : HE k, ∃ z, w = Q.p k z)
    (h3 : ∀ k (w : HE (k + r)), ∃ z w', w = Q.p (k + r) z + h k w') (k : ℕ) : Q.δ k = 0 := by
  ext w
  rw [LinearMap.zero_apply, Q.exact_E]
  by_cases hk : k < r
  · obtain ⟨z, hz⟩ := h2 k hk w
    exact ⟨0, -z, by rw [hz, map_zero, map_neg, zero_sub, neg_neg]⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hk)
    obtain ⟨z, w', hz⟩ := h3 m w
    exact ⟨gys m w', -z, by rw [hz, h1, map_neg, sub_neg_eq_add]; exact add_comm _ _⟩

lemma odd (hp : ∀ k, Function.Bijective (Q.p k)) (k : ℕ) : Function.Bijective (Q.f k) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : Q.i k x = 0 := by
      apply (hp k).1
      rw [← (Q.exact_BZ k _ _).2 ⟨x, rfl, rfl⟩, hx, map_zero, map_zero]
    cases k with
    | zero => exact Q.exact_zero x hx h1
    | succ k =>
      obtain ⟨w, rfl⟩ := (Q.exact_X k x).1 ⟨hx, h1⟩
      obtain ⟨z, hz⟩ := (hp k).2 w
      exact (Q.exact_E k w).2 ⟨0, -z, by rw [← hz, map_zero, map_neg, zero_sub, neg_neg]⟩
  · intro b
    obtain ⟨z, hz⟩ := (hp k).2 (Q.j k b)
    obtain ⟨x, hx, _⟩ := (Q.exact_BZ k b z).1 hz.symm
    exact ⟨x, hx⟩

end algebra

/-- a map to the circle with a logarithm is null-homotopic -/
lemma null_of_lift {T : Type} [TopologicalSpace T] (f : C(T, Circle)) (F : C(T, ℝ)) (h : ∀ t, Circle.exp (F t) = f t) :
    f.Homotopic (ContinuousMap.const T 1) := by
  refine ⟨⟨⟨fun x => Circle.exp ((1 - (x.1 : ℝ)) * F x.2), by fun_prop⟩, fun t => ?_, fun t => ?_⟩⟩
  · simp [h]
  · simp

lemma lift_of_null {T : Type} [TopologicalSpace T] (f : C(T, Circle)) (h : f.Homotopic (ContinuousMap.const T 1)) :
    ∃ F : C(T, ℝ), ∀ t, Circle.exp (F t) = f t := by
  obtain ⟨H⟩ := h.symm
  have h0 : ∀ a, H.toContinuousMap (0, a) = Circle.exp ((ContinuousMap.const T (0 : ℝ)) a) := by
    intro a
    have : H (0, a) = 1 := H.apply_zero a
    simpa using this
  let G := Circle.isCoveringMap_exp.liftHomotopy H.toContinuousMap (ContinuousMap.const T 0) h0
  have hG := Circle.isCoveringMap_exp.liftHomotopy_lifts H.toContinuousMap (ContinuousMap.const T 0) h0
  refine ⟨G.comp ((ContinuousMap.const T 1).prodMk (ContinuousMap.id T)), fun t => ?_⟩
  have h1 := congrFun hG (1, t)
  exact h1.trans (H.apply_one t)

lemma circle_not_null : ¬ (ContinuousMap.id Circle).Homotopic (ContinuousMap.const Circle 1) := by
  intro h
  obtain ⟨F, hF⟩ := lift_of_null _ h
  have hc : PreconnectedSpace Circle := by
    constructor
    have : Set.range Circle.exp = Set.univ := Circle.exp_surjective.range_eq
    rw [← this]; exact isPreconnected_range Circle.exp.continuous
  let D : Circle → ℝ := fun z => F (-z) - F z
  have hD : Continuous D := by fun_prop
  obtain ⟨z, hz⟩ : (0 : ℝ) ∈ Set.range D := by
    have h1 : D (-1) = - D 1 := by simp [D]
    rcases le_total (D 1) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hD ⟨1, h⟩ ⟨-1, by rw [h1]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hD ⟨-1, by rw [h1]; linarith⟩ ⟨1, h⟩
  have h1 : F (-z) = F z := sub_eq_zero.1 hz
  have h2 := hF (-z)
  rw [h1, hF z] at h2
  have h3 : (z : ℂ) = -(z : ℂ) := congrArg (fun w : Circle => (w : ℂ)) h2
  exact Circle.coe_ne_zero z (self_eq_neg.1 h3)

abbrev E2 := EuclideanSpace ℝ (Fin 2)

lemma n2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
lemma n3 (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
lemma mem_X (v : E3) : v ∈ X ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [X, mem_sphere_zero_iff_norm, ← n3]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma preconn {n : ℕ} (hn : 1 < n) : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  refine isPreconnected_sphere ?_ 0 1
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  exact_mod_cast hn

/-- collapse of the boundary of the disk, defined on the plane through the radial retraction -/
noncomputable def rad (v : E2) : E2 := (max 1 ‖v‖)⁻¹ • v

lemma rad_cont : Continuous rad := by
  unfold rad
  have h : Continuous fun v : E2 => max 1 ‖v‖ := continuous_const.max continuous_norm
  refine Continuous.smul (h.inv₀ fun v => ?_) continuous_id
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

lemma rad_le (v : E2) : ‖rad v‖ ≤ 1 := by
  have h : 0 < max 1 ‖v‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [rad, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

lemma rad_eq {v : E2} (h : ‖v‖ ≤ 1) : rad v = v := by rw [rad, max_eq_left h, inv_one, one_smul]

noncomputable def q (v : E2) : E3 := !₂[2 * √(1 - ‖v‖ ^ 2) * v 0, 2 * √(1 - ‖v‖ ^ 2) * v 1, 2 * ‖v‖ ^ 2 - 1]

lemma q_cont : Continuous q := by
  unfold q
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma q_mem {v : E2} (h : ‖v‖ ≤ 1) : q v ∈ X := by
  rw [mem_X]
  have h1 : √(1 - ‖v‖ ^ 2) ^ 2 = 1 - ‖v‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg v])
  simp only [q, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val]
  have h2 := n2 v
  calc _ = 4 * √(1 - ‖v‖ ^ 2) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) + (2 * ‖v‖ ^ 2 - 1) ^ 2 := by ring
    _ = 1 := by rw [h1, ← h2]; ring

abbrev Disk := Metric.closedBall (0 : E2) 1

noncomputable def qD : Disk → X := fun v => ⟨q v.1, q_mem (mem_closedBall_zero_iff.1 v.2)⟩

lemma qD_quot : IsQuotientMap qD := by
  have hc : Continuous qD := Continuous.subtype_mk (q_cont.comp continuous_subtype_val) _
  have : CompactSpace Disk := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine hc.isClosedMap.isQuotientMap hc ?_
  rintro ⟨x, hx⟩
  have hx' := (mem_X x).1 hx
  have hx2 : x 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx3 : -1 ≤ x 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  rcases eq_or_lt_of_le hx2 with h1 | h1
  · let v : E2 := !₂[1, 0]
    have hv : ‖v‖ ^ 2 = 1 := by rw [n2]; simp [v]
    have hv' : ‖v‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hv
    refine ⟨⟨v, by simp [hv']⟩, Subtype.ext ?_⟩
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h0' : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> simp [qD, q, hv, h0, h0', h1] <;> try norm_num
  · have hs : 0 < √((1 - x 2) / 2) := Real.sqrt_pos.2 (by linarith)
    have hs2 : √((1 - x 2) / 2) ^ 2 = (1 - x 2) / 2 := Real.sq_sqrt (by linarith)
    set s := √((1 - x 2) / 2) with hsdef
    let v : E2 := !₂[x 0 / (2 * s), x 1 / (2 * s)]
    have hv : ‖v‖ ^ 2 = (1 + x 2) / 2 := by
      have e0 : x 0 ^ 2 + x 1 ^ 2 = (1 - x 2) * (1 + x 2) := by linear_combination hx'
      rw [n2]
      simp only [v, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val]
      rw [div_pow, div_pow, ← add_div, e0, mul_pow, hs2]
      have : 1 - x 2 ≠ 0 := by linarith
      field_simp
    have hle : ‖v‖ ≤ 1 := by
      have : ‖v‖ ^ 2 ≤ 1 := by rw [hv]; linarith
      nlinarith [norm_nonneg v]
    refine ⟨⟨v, by simpa using hle⟩, Subtype.ext ?_⟩
    have h5 : √(1 - ‖v‖ ^ 2) = s := by rw [hv, hsdef]; congr 1; ring
    ext i
    fin_cases i
    · simp [qD, q, h5]; simp [v]; field_simp
    · simp [qD, q, h5]; simp [v]; field_simp
    · simp [qD, q, hv]; ring

lemma descend {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {q : A → B} (hq : IsQuotientMap q) (g : A → ℝ)
    (hg : Continuous g) (h : ∀ a b, q a = q b → g a = g b) : ∃ F : C(B, ℝ), ∀ a, F (q a) = g a := by
  have h1 : ∀ a, g (Function.surjInv hq.surjective (q a)) = g a := fun a => h _ _ (Function.surjInv_eq hq.surjective _)
  refine ⟨⟨fun b => g (Function.surjInv hq.surjective b), ?_⟩, h1⟩
  rw [hq.continuous_iff]
  exact hg.congr fun a => (h1 a).symm

lemma sphere_lift (f : C(X, Circle)) : ∃ F : C(X, ℝ), ∀ t, Circle.exp (F t) = f t := by
  let k : C(E2, Circle) := ⟨fun v => f ⟨q (rad v), q_mem (rad_le v)⟩,
    f.continuous.comp (Continuous.subtype_mk (q_cont.comp rad_cont) _)⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (k 0)
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts k 0 a ha
  have hG' : ∀ v : E2, ‖v‖ ≤ 1 → ∀ h, Circle.exp (G v) = f ⟨q v, h⟩ := by
    intro v hv h
    have := congrFun hG v
    simp only [k, Function.comp, ContinuousMap.coe_mk, rad_eq hv] at this
    exact this
  have hN : ∀ v : E2, ‖v‖ = 1 → q v = N := by
    intro v hv
    ext i; fin_cases i <;> simp [q, hv, N] ; norm_num
  have hconst : ∀ v w : E2, ‖v‖ = 1 → ‖w‖ = 1 → G v = G w := by
    intro v w hv hw
    have : PreconnectedSpace (Metric.sphere (0 : E2) 1) := isPreconnected_iff_preconnectedSpace.1 (preconn one_lt_two)
    refine Circle.isCoveringMap_exp.const_of_comp (g := fun u : Metric.sphere (0 : E2) 1 => G u.1)
      (G.continuous.comp continuous_subtype_val) ?_ ⟨v, by simpa using hv⟩ ⟨w, by simpa using hw⟩
    intro u u'
    have hu : ‖u.1‖ = 1 := by simpa using u.2
    have hu' : ‖u'.1‖ = 1 := by simpa using u'.2
    rw [hG' u.1 hu.le (q_mem hu.le), hG' u'.1 hu'.le (q_mem hu'.le)]
    congr 2
    rw [hN _ hu, hN _ hu']
  have hfac : Function.FactorsThrough (fun v : Disk => G v.1) qD := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ h
    have hv' : ‖v‖ ≤ 1 := by simpa using hv
    have hw' : ‖w‖ ≤ 1 := by simpa using hw
    have h' : q v = q w := congrArg Subtype.val h
    have e2 : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
      have h2 := congrArg (fun x : E3 => x 2) h'
      have h3 : ∀ v : E2, (q v) 2 = 2 * ‖v‖ ^ 2 - 1 := fun v => by simp [q]
      simp only [h3] at h2
      linarith
    have e2' : ‖v‖ = ‖w‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e2
    rcases eq_or_lt_of_le hv' with h1 | h1
    · exact hconst v w h1 (e2' ▸ h1)
    · have hs : √(1 - ‖v‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])).ne'
      have e0 := congrArg (fun x : E3 => x 0) h'
      have e1 := congrArg (fun x : E3 => x 1) h'
      simp only [q, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val, ← e2] at e0 e1
      have : v = w := by
        ext i; fin_cases i
        · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) e0
        · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) e1
      subst this; rfl
  obtain ⟨F, hF⟩ := descend qD_quot (fun v : Disk => G v.1) (G.continuous.comp continuous_subtype_val) fun a b h => hfac h
  refine ⟨F, fun t => ?_⟩
  obtain ⟨v, rfl⟩ := qD_quot.surjective t
  rw [hF]
  exact hG' v.1 (mem_closedBall_zero_iff.1 v.2) _

/-- the map from the sphere of directions onto the blow-up -/
noncomputable def pr (u : E3) : E3 × Matrix (Fin 3) (Fin 3) ℝ := (N - (2 * u 2) • u, Matrix.of fun i j => u i * u j)

lemma pr_cont : Continuous pr := by
  unfold pr
  refine Continuous.prodMk (by fun_prop) (continuous_matrix fun i j => ?_)
  simp only [Matrix.of_apply]; fun_prop

lemma N_coord : N 0 = 0 ∧ N 1 = 0 ∧ N 2 = 1 := by simp [N]

lemma pr_graph {u : E3} (hu : u ∈ X) (h2 : u 2 ≠ 0) : pr u ∈ {y | y.1 ∈ X ∧ y.1 ≠ N ∧ y.2 = line (y.1 - N)} := by
  have hu' := (mem_X u).1 hu
  obtain ⟨n0, n1, n2'⟩ := N_coord
  have hn : ‖u‖ = 1 := by simpa [X] using hu
  have h3 : (pr u).1 - N = (-(2 * u 2)) • u := by simp [pr]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_X]
    simp only [pr, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, n0, n1, n2']
    linear_combination (4 * u 2 ^ 2) * hu'
  · intro h
    rw [h, sub_self] at h3
    rcases smul_eq_zero.1 h3.symm with h4 | h4
    · exact h2 (by linarith)
    · rw [h4] at h2; exact h2 rfl
  · rw [h3]
    ext i j
    have h5 : ‖(-(2 * u 2)) • u‖ ^ 2 = (2 * u 2) ^ 2 := by rw [norm_smul, hn, mul_one, norm_neg, Real.norm_eq_abs, sq_abs]
    simp only [pr, line, Matrix.of_apply, h5, PiLp.smul_apply, smul_eq_mul]
    field_simp

lemma pr_mem {u : E3} (hu : u ∈ X) : pr u ∈ Bl := by
  by_cases h2 : u 2 = 0
  · have hu' := (mem_X u).1 hu
    obtain ⟨n0, n1, n2'⟩ := N_coord
    let γ : ℝ → E3 := fun t => (√(1 + t ^ 2))⁻¹ • (u + t • N)
    have hpos : ∀ t : ℝ, 0 < √(1 + t ^ 2) := fun t => Real.sqrt_pos.2 (by positivity)
    have hγ : Continuous γ := by
      refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun t => (hpos t).ne') (by fun_prop)
    have h0 : γ 0 = u := by simp [γ]
    have hlim : Filter.Tendsto (fun t => pr (γ t)) (𝓝[≠] 0) (𝓝 (pr u)) := by
      have := (pr_cont.comp hγ).tendsto 0
      simp only [Function.comp, h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine pr_graph ?_ ?_
    · rw [mem_X]
      simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n0, n1, n2', h2]
      have hs : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      have hne := (hpos t).ne'
      field_simp
      rw [hs]; rw [h2] at hu'; linear_combination hu'
    · simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n2', h2, zero_add, mul_one]
      exact mul_ne_zero (inv_ne_zero (hpos t).ne') ht
  · exact subset_closure (pr_graph hu h2)

noncomputable def prB : X → Bl := fun u => ⟨pr u.1, pr_mem u.2⟩

lemma pr_surj {y : E3 × Matrix (Fin 3) (Fin 3) ℝ} (hy : y ∈ Bl) : ∃ u ∈ X, pr u = y := by
  have hc : IsClosed (pr '' X) := ((isCompact_sphere _ _).image pr_cont).isClosed
  refine closure_minimal ?_ hc hy
  rintro ⟨x, M⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  have h1' := (mem_X x).1 h1
  obtain ⟨n0, n1, n2'⟩ := N_coord
  have hne : ‖x - N‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h2)
  have hn : ‖x - N‖ ^ 2 = 2 - 2 * x 2 := by
    rw [n3]; simp only [PiLp.sub_apply, n0, n1, n2']; linear_combination h1'
  refine ⟨‖x - N‖⁻¹ • (x - N), ?_, ?_⟩
  · rw [X, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
  · rw [h3]
    refine Prod.ext ?_ ?_
    · have h4 : (2 * (‖x - N‖⁻¹ • (x - N)) 2) • (‖x - N‖⁻¹ • (x - N)) = (-1 : ℝ) • (x - N) := by
        rw [smul_smul]
        congr 1
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, n2']
        have : 2 * (‖x - N‖⁻¹ * (x 2 - 1)) * ‖x - N‖⁻¹ = (2 * x 2 - 2) / ‖x - N‖ ^ 2 := by field_simp
        rw [this, hn]
        have h5 : 2 - 2 * x 2 ≠ 0 := by rw [← hn]; exact pow_ne_zero 2 hne
        rw [div_eq_iff h5]; ring
      change N - (2 * (‖x - N‖⁻¹ • (x - N)) 2) • (‖x - N‖⁻¹ • (x - N)) = x
      rw [h4]; simp
    · ext i j
      simp only [pr, line, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp

lemma prB_quot : IsQuotientMap prB := by
  have hc : Continuous prB := Continuous.subtype_mk (pr_cont.comp continuous_subtype_val) _
  have : CompactSpace X := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  refine hc.isClosedMap.isQuotientMap hc ?_
  rintro ⟨y, hy⟩
  obtain ⟨u, hu, rfl⟩ := pr_surj hy
  exact ⟨⟨u, hu⟩, rfl⟩

lemma pr_fibre {u v : E3} (hu : u ∈ X) (hv : v ∈ X) (h : pr u = pr v) : v = u ∨ v = -u := by
  have hu' := (mem_X u).1 hu
  have hv' := (mem_X v).1 hv
  have hM : ∀ i j, u i * u j = v i * v j := fun i j => congrFun (congrFun (congrArg Prod.snd h) i) j
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := ⟨_, rfl⟩
  have hc : c ^ 2 = 1 := by
    have : c ^ 2 = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 2 := by
      rw [hcd]
      linear_combination (v 0 * v 0) * hM 0 0 + 2 * (v 0 * v 1) * hM 0 1 + 2 * (v 0 * v 2) * hM 0 2 +
        (v 1 * v 1) * hM 1 1 + 2 * (v 1 * v 2) * hM 1 2 + (v 2 * v 2) * hM 2 2
    rw [this, hv']; norm_num
  rcases (mul_self_eq_one_iff.1 ((pow_two c).symm.trans hc)) with h1 | h1
  · left
    have : ‖v - u‖ ^ 2 = 0 := by
      rw [n3]; simp only [PiLp.sub_apply]; rw [hcd] at h1; linear_combination hu' + hv' - 2 * h1
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  · right
    have : ‖v + u‖ ^ 2 = 0 := by
      rw [n3]; simp only [PiLp.add_apply]; rw [hcd] at h1; linear_combination hu' + hv' + 2 * h1
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

lemma neg_mem {u : E3} (hu : u ∈ X) : -u ∈ X := by simpa [X] using hu

lemma pr_neg (u : E3) : pr (-u) = pr u := by
  refine Prod.ext ?_ ?_
  · simp [pr]
  · ext i j; simp [pr]

lemma bl_lift (f : C(Bl, Circle)) : ∃ F : C(Bl, ℝ), ∀ t, Circle.exp (F t) = f t := by
  have hc : Continuous prB := prB_quot.continuous
  obtain ⟨G, hG⟩ := sphere_lift (f.comp ⟨prB, hc⟩)
  have hG' : ∀ u, Circle.exp (G u) = f (prB u) := hG
  let ν : X → X := fun u => ⟨-u.1, neg_mem u.2⟩
  have hν : Continuous ν := Continuous.subtype_mk continuous_subtype_val.neg _
  have hνν : ∀ u, ν (ν u) = u := fun u => Subtype.ext (neg_neg _)
  have hpν : ∀ u, prB (ν u) = prB u := fun u => Subtype.ext (pr_neg _)
  have : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.1 (preconn (by norm_num))
  have key : ∀ u, G (ν u) = G u := by
    have hN : N ∈ X := by obtain ⟨n0, n1, n2'⟩ := N_coord; rw [mem_X, n0, n1, n2']; norm_num
    let u0 : X := ⟨N, hN⟩
    let c := G (ν u0) - G u0
    have hexp : Circle.exp c = 1 := by
      rw [Circle.exp_sub, hG', hG', hpν, div_self']
    have h1 := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun u => G (ν u)) (g₂ := fun u => G u + c)
      (G.continuous.comp hν) (G.continuous.add continuous_const) (by
        funext u
        simp only [Function.comp, Circle.exp_add, hexp, mul_one, hG', hpν]) u0 (by simp [c])
    have h2 : ∀ u, G (ν u) = G u + c := fun u => congrFun h1 u
    have h3 := h2 (ν u0)
    rw [hνν, h2 u0] at h3
    have hc0 : c = 0 := by linarith
    intro u; rw [h2, hc0, add_zero]
  obtain ⟨F, hF⟩ := descend prB_quot G G.continuous (by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    rcases pr_fibre hu hv (congrArg Subtype.val h) with rfl | rfl
    · rfl
    · exact (key ⟨u, hu⟩).symm)
  refine ⟨F, fun t => ?_⟩
  obtain ⟨u, rfl⟩ := prB_quot.surjective t
  rw [hF, hG']

/-- the exceptional divisor is a circle -/
noncomputable def cF (M : Matrix (Fin 3) (Fin 3) ℝ) : ℂ := ((M 0 0 - M 1 1 : ℝ) : ℂ) + ((2 * M 0 1 : ℝ) : ℂ) * Complex.I

lemma cF_pr (u : E3) : cF (pr u).2 = ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) ^ 2 := by
  simp only [cF, pr, Matrix.of_apply]
  push_cast
  linear_combination (-(u 1 : ℂ) ^ 2) * Complex.I_sq

lemma cF_unit {y : E3 × Matrix (Fin 3) (Fin 3) ℝ} (hy : y ∈ Exc) : ‖cF y.2‖ = 1 := by
  obtain ⟨u, hu, rfl⟩ := pr_surj hy.1
  have hu' := (mem_X u).1 hu
  obtain ⟨n0, n1, n2'⟩ := N_coord
  have h2 : u 2 = 0 := by
    have h3 : (pr u).1 2 = N 2 := by rw [hy.2]
    simp only [pr, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h3
    have h4 : u 2 * u 2 = 0 := by linarith
    exact mul_self_eq_zero.1 h4
  rw [h2] at hu'
  rw [cF_pr, norm_pow, Complex.sq_norm, Complex.normSq_add_mul_I]
  linarith

noncomputable def hc : C(Exc, Circle) := ⟨fun y => ⟨cF y.1.2, mem_sphere_zero_iff_norm.2 (cF_unit y.2)⟩, by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun y : Exc => y.1.2 := continuous_snd.comp continuous_subtype_val
  have h2 : ∀ i j, Continuous fun y : Exc => y.1.2 i j := fun i j => h1.matrix_elem i j
  unfold cF
  exact (Complex.continuous_ofReal.comp ((h2 0 0).sub (h2 1 1))).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul (h2 0 1))).mul continuous_const)⟩

noncomputable def sM (z : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 + z.re) / 2, z.im / 2, 0; z.im / 2, (1 - z.re) / 2, 0; 0, 0, 0]

lemma sM_mem (z : Circle) : (N, sM z) ∈ Exc := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨n0, n1, n2'⟩ := N_coord
  let u : E3 := !₂[Real.cos (t / 2), Real.sin (t / 2), 0]
  have hu : u ∈ X := by rw [mem_X]; simp [u]
  have h1 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  have h2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  have h3 := Real.sin_sq_add_cos_sq (t / 2)
  have h : (N, sM (Circle.exp t)) = pr u := by
    refine Prod.ext ?_ ?_
    · simp [pr, u]
    · ext i j
      have e1 : (Circle.exp t : ℂ).re = Real.cos t := by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have e2 : (Circle.exp t : ℂ).im = Real.sin t := by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      simp only [sM, e1, e2, h1, h2, pr, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> simp [u] <;> first | ring1 | linear_combination -h3 | linear_combination h3 | linear_combination h3 / 2
  refine ⟨?_, rfl⟩
  rw [h]; exact pr_mem hu

noncomputable def sig : C(Circle, Exc) := ⟨fun z => ⟨(N, sM z), sM_mem z⟩, by
  refine Continuous.subtype_mk (continuous_const.prodMk (continuous_matrix fun i j => ?_)) _
  fin_cases i <;> fin_cases j <;> simp [sM] <;> fun_prop⟩

lemma hc_sig : hc.comp sig = ContinuousMap.id Circle := by
  ext z
  change cF (sM z) = z
  apply Complex.ext <;> simp [cF, sM] <;> ring

lemma exc_not_null : ¬ hc.Homotopic (ContinuousMap.const Exc 1) := by
  intro h
  have := h.comp (ContinuousMap.Homotopic.refl sig)
  rw [hc_sig] at this
  exact circle_not_null this

lemma quot_eq {T : Type} [TopologicalSpace T] {f g : C(T, Circle)}
    (h : (Quot.mk _ f : H1 T) = Quot.mk _ g) : f.Homotopic g :=
  ContinuousMap.Homotopic.equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h)

lemma sub_of_lift {T : Type} [TopologicalSpace T] (h : ∀ f : C(T, Circle), ∃ F : C(T, ℝ), ∀ t, Circle.exp (F t) = f t) :
    ∀ a b : H1 T, a = b := by
  have h1 : ∀ a : H1 T, a = Quot.mk _ (ContinuousMap.const T 1) := by
    rintro ⟨f⟩
    obtain ⟨F, hF⟩ := h f
    exact Quot.sound (null_of_lift f F hF)
  intro a b; rw [h1 a, h1 b]

lemma part1 : ¬ Nonempty (H1 X × H1 Exc ≃ H1 Bl × H1 ({N} : Set E3)) := by
  rintro ⟨e⟩
  have h1 := sub_of_lift bl_lift
  have h2 : ∀ a b : H1 ({N} : Set E3), a = b := by
    refine sub_of_lift fun f => ?_
    obtain ⟨a, ha⟩ := Circle.exp_surjective (f ⟨N, rfl⟩)
    refine ⟨ContinuousMap.const _ a, ?_⟩
    rintro ⟨t, rfl⟩
    exact ha
  let c : H1 X := Quot.mk _ (ContinuousMap.const X 1)
  have h3 : ((c, Quot.mk _ hc) : H1 X × H1 Exc) = (c, Quot.mk _ (ContinuousMap.const Exc 1)) :=
    e.injective (Prod.ext (h1 _ _) (h2 _ _))
  exact exc_not_null (quot_eq (congrArg Prod.snd h3))

end Aux285027

theorem OMA.solution : type_of% @OMA.S_mo_285027.main := by
  refine ⟨Aux285027.part1, ?_⟩
  intro K _ HX HB HZ HE _ _ _ _ _ _ _ _ Q
  refine ⟨fun r gys h h1 h2 h3 k => ?_, fun hp k => Aux285027.odd Q hp k⟩
  have hd := Aux285027.delta_zero Q r gys h h1 h2 h3
  exact ⟨hd k, Aux285027.split Q hd k⟩
