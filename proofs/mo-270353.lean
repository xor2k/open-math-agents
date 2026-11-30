import OMAStatements.S_mo_270353
import Mathlib

namespace OMA.P270353

/-- Small perturbation principle (abstract form). If `G ∘ J = id` and `‖K ∘ G‖ < 1`, then
`S = 1 + K ∘ G` is invertible, `Z = range (S ∘ J)` is isomorphic to `L`, complemented by
`S J G S⁻¹`, and `S J a = J a + K a`. -/
theorem pert {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (Y : Submodule ℝ X) (J : L →L[ℝ] X)
    (G : X →L[ℝ] L) (K : L →L[ℝ] X) (hGJ : ∀ a, G (J a) = a) (hK : ‖K.comp G‖ < 1)
    (hY : ∀ a, J a + K a ∈ Y) :
    ∃ Z : Submodule ℝ X, Z ≤ Y ∧ Nonempty (L ≃L[ℝ] Z) ∧
      ∃ P : X →L[ℝ] X, (∀ x, P x ∈ Z) ∧ ∀ z ∈ Z, P z = z := by
  have hK' : ‖-(K.comp G)‖ < 1 := by rwa [norm_neg]
  set u := Units.oneSub (-(K.comp G)) hK' with hu
  have hS : ∀ x, (u : X →L[ℝ] X) x = x + K (G x) := by
    intro x
    simp [hu, Units.oneSub]
  have hSi : ∀ x, (u : X →L[ℝ] X) ((↑u⁻¹ : X →L[ℝ] X) x) = x := by
    intro x
    change ((u : X →L[ℝ] X) * ↑u⁻¹) x = x
    rw [u.mul_inv]; rfl
  have hiS : ∀ x, (↑u⁻¹ : X →L[ℝ] X) ((u : X →L[ℝ] X) x) = x := by
    intro x
    change ((↑u⁻¹ : X →L[ℝ] X) * u) x = x
    rw [u.inv_mul]; rfl
  set M : L →L[ℝ] X := (u : X →L[ℝ] X).comp J with hM
  set N : X →L[ℝ] L := G.comp (↑u⁻¹ : X →L[ℝ] X) with hN
  have hNM : ∀ a, N (M a) = a := by
    intro a; simp [hM, hN, hiS, hGJ]
  refine ⟨LinearMap.range (M : L →ₗ[ℝ] X), ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    have : M a = J a + K a := by simp [hM, hS, hGJ]
    simpa [this] using hY a
  · refine ⟨
      { toFun := fun a => ⟨M a, a, rfl⟩
        invFun := fun z => N z
        map_add' := fun a b => by ext; simp
        map_smul' := fun c a => by ext; simp
        left_inv := fun a => by simp [hNM]
        right_inv := fun z => by
          obtain ⟨_, a, rfl⟩ := z
          ext; simp [hNM]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }⟩
  · refine ⟨M.comp N, fun x => ⟨N x, rfl⟩, ?_⟩
    rintro _ ⟨a, rfl⟩
    simp [hNM]

open scoped ENNReal
open OMA.S_mo_270353

/-- Lemma 1a (disjoint supports). For block-supported unit vectors and a finite set
`s`, `‖∑ k ∈ s, c k • v k‖ ^ r = ∑ k ∈ s, |c k| ^ r` with `r = p.toReal`: coordinatewise at
most one summand is nonzero (blocks are disjoint), then `lp.norm_rpow_eq_tsum`, swap the finite
sum with the tsum, and `‖v k‖ = 1`. -/
theorem disjNorm (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤)
    (N : ℕ → ℕ) (hN : StrictMono N) (v : ℕ → Sum p q)
    (hsupp : ∀ k n, (n < N k ∨ N (k + 1) ≤ n) → v k n = 0) (hv : ∀ k, ‖v k‖ = 1)
    (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ k ∈ s, c k • v k‖ ^ p.toReal = ∑ k ∈ s, |c k| ^ p.toReal := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  have huniq : ∀ k0 k n, k ≠ k0 → v k0 n ≠ 0 → v k n = 0 := by
    intro k0 k n hk h0
    have h1 : N k0 ≤ n := by
      by_contra hc; exact h0 (hsupp k0 n (Or.inl (by omega)))
    have h2 : n < N (k0 + 1) := by
      by_contra hc; exact h0 (hsupp k0 n (Or.inr (by omega)))
    rcases lt_or_gt_of_ne hk with hlt | hlt
    · exact hsupp k n (Or.inr (le_trans (hN.monotone (by omega)) h1))
    · exact hsupp k n (Or.inl (lt_of_lt_of_le h2 (hN.monotone (by omega))))
  have hpt : ∀ n, ‖(∑ k ∈ s, c k • v k) n‖ ^ p.toReal =
      ∑ k ∈ s, ‖(c k • v k) n‖ ^ p.toReal := by
    intro n
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
    by_cases hex : ∃ k0 ∈ s, v k0 n ≠ 0
    · obtain ⟨k0, hk0, h0⟩ := hex
      rw [Finset.sum_eq_single k0 (fun k _ hk => by rw [huniq k0 k n hk h0, smul_zero]) (by
          intro h; exact absurd hk0 h),
        Finset.sum_eq_single k0 (fun k _ hk => by
          rw [huniq k0 k n hk h0, smul_zero, norm_zero, Real.zero_rpow hr.ne']) (by
          intro h; exact absurd hk0 h)]
    · push Not at hex
      rw [Finset.sum_eq_zero (fun k hk => by rw [hex k hk, smul_zero]),
        Finset.sum_eq_zero (fun k hk => by
          rw [hex k hk, smul_zero, norm_zero, Real.zero_rpow hr.ne']),
        norm_zero, Real.zero_rpow hr.ne']
  rw [lp.norm_rpow_eq_tsum hr]
  simp_rw [hpt]
  rw [Summable.tsum_finsetSum (fun k _ => (lp.hasSum_norm hr (c k • v k)).summable)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← lp.norm_rpow_eq_tsum hr, norm_smul, hv, mul_one, Real.norm_eq_abs]

/-- Lemma 1b (coefficient functionals). There is `G` with `‖G‖ ≤ 1` and
`G (v j) = e_j`: take `f k` from `exists_dual_vector` for `v k` (norm one, `f k (v k) = 1`),
`R k` the restriction to the block `[N k, N (k+1))`, `G x k = f k (R k x)`; then
`|G x k| ≤ ‖R k x‖` and `∑ k ∈ s, ‖R k x‖ ^ r ≤ ‖x‖ ^ r` by disjointness of blocks
(`lp.sum_rpow_le_norm_rpow`), so `memℓp_gen'` and `lp.norm_le_of_forall_sum_le` apply. -/
theorem coeffG (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤)
    (N : ℕ → ℕ) (hN : StrictMono N) (v : ℕ → Sum p q)
    (hsupp : ∀ k n, (n < N k ∨ N (k + 1) ≤ n) → v k n = 0) (hv : ∀ k, ‖v k‖ = 1) :
    ∃ G : Sum p q →L[ℝ] lp (fun _ : ℕ => ℝ) p, ‖G‖ ≤ 1 ∧
      ∀ j, G (v j) = lp.single p j (1 : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  let E := fun n : ℕ => PiLp q (fun _ : Fin (n + 1) => ℝ)
  let B : ℕ → Finset ℕ := fun k => Finset.Ico (N k) (N (k + 1))
  let R : ℕ → (Sum p q →L[ℝ] Sum p q) := fun k =>
    ∑ i ∈ B k, (lp.singleContinuousLinearMap ℝ E p i).comp (lp.evalCLM ℝ E p i)
  have hRapp : ∀ k x n, R k x n = if n ∈ B k then x n else 0 := by
    intro k x n
    simp only [R, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      lp.singleContinuousLinearMap_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single,
      Finset.sum_pi_single]
    rfl
  have hRv : ∀ k j, R k (v j) = if j = k then v k else 0 := by
    intro k j
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      apply lp.ext; funext n
      rw [hRapp]
      split_ifs with hn
      · rfl
      · simp only [B, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
        exact (hsupp j n hn).symm
    · rw [if_neg hjk]
      apply lp.ext; funext n
      rw [hRapp, lp.coeFn_zero, Pi.zero_apply]
      split_ifs with hn
      · simp only [B, Finset.mem_Ico] at hn
        rcases lt_or_gt_of_ne hjk with hlt | hlt
        · exact hsupp j n (Or.inr (le_trans (hN.monotone (by omega)) hn.1))
        · exact hsupp j n (Or.inl (lt_of_lt_of_le hn.2 (hN.monotone (by omega))))
      · rfl
  have hRn : ∀ k x, ‖R k x‖ ^ p.toReal = ∑ i ∈ B k, ‖x i‖ ^ p.toReal := by
    intro k x
    rw [lp.norm_rpow_eq_tsum hr, tsum_eq_sum (s := B k)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [hRapp, if_pos hi]
    · intro i hi
      rw [hRapp, if_neg hi, norm_zero, Real.zero_rpow hr.ne']
  have hdisj : ∀ t : Finset ℕ, (t : Set ℕ).PairwiseDisjoint B := by
    intro t k _ j _ hkj
    simp only [Function.onFun, B]
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [Finset.mem_Ico] at hn hn'
    rcases lt_or_gt_of_ne hkj with hlt | hlt
    · have := hN.monotone (show k + 1 ≤ j by omega); omega
    · have := hN.monotone (show j + 1 ≤ k by omega); omega
  have hsumR : ∀ (t : Finset ℕ) x, ∑ k ∈ t, ‖R k x‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
    intro t x
    simp_rw [hRn]
    rw [← Finset.sum_biUnion (hdisj t)]
    exact lp.sum_rpow_le_norm_rpow hr x _
  have hf : ∀ k, ∃ g : StrongDual ℝ (Sum p q), ‖g‖ = 1 ∧ g (v k) = ‖v k‖ := fun k =>
    exists_dual_vector ℝ (v k) (by rw [hv]; norm_num)
  choose f hf1 hfv using hf
  have hgle : ∀ k x, ‖f k (R k x)‖ ^ p.toReal ≤ ‖R k x‖ ^ p.toReal := by
    intro k x
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hr.le
    calc ‖f k (R k x)‖ ≤ ‖f k‖ * ‖R k x‖ := (f k).le_opNorm _
      _ = ‖R k x‖ := by rw [hf1, one_mul]
  have hmem : ∀ x : Sum p q, Memℓp (fun k => f k (R k x)) p := by
    intro x
    refine memℓp_gen' (C := ‖x‖ ^ p.toReal) fun t => ?_
    exact (Finset.sum_le_sum fun k _ => hgle k x).trans (hsumR t x)
  let Gl : Sum p q →ₗ[ℝ] lp (fun _ : ℕ => ℝ) p :=
    { toFun := fun x => ⟨fun k => f k (R k x), hmem x⟩
      map_add' := fun x y => by
        ext k
        change f k (R k (x + y)) = f k (R k x) + f k (R k y)
        simp
      map_smul' := fun c x => by
        ext k
        change f k (R k (c • x)) = c • f k (R k x)
        simp }
  have hb : ∀ x, ‖Gl x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    refine lp.norm_le_of_forall_sum_le hr (norm_nonneg x) fun t => ?_
    exact (Finset.sum_le_sum fun k _ => hgle k x).trans (hsumR t x)
  refine ⟨Gl.mkContinuous 1 hb, LinearMap.mkContinuous_norm_le _ zero_le_one hb, fun j => ?_⟩
  ext k
  rw [show (Gl.mkContinuous 1 hb) (v j) k = f k (R k (v j)) from rfl, hRv, lp.single_apply]
  by_cases hjk : j = k
  · subst hjk; simp [hfv, hv]
  · simp [hjk, Ne.symm hjk]

/-- Block basis: disjointly block-supported unit vectors span a 1-complemented copy of `ℓ_p`. -/
theorem blockBasis (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤)
    (N : ℕ → ℕ) (hN : StrictMono N) (v : ℕ → Sum p q)
    (hsupp : ∀ k n, (n < N k ∨ N (k + 1) ≤ n) → v k n = 0) (hv : ∀ k, ‖v k‖ = 1) :
    ∃ (J : lp (fun _ : ℕ => ℝ) p →L[ℝ] Sum p q) (G : Sum p q →L[ℝ] lp (fun _ : ℕ => ℝ) p),
      (∀ a, G (J a) = a) ∧ ‖G‖ ≤ 1 ∧ ∀ a, HasSum (fun k => a k • v k) (J a) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  have hD := disjNorm p q hp N hN v hsupp hv
  have hS : ∀ a : lp (fun _ : ℕ => ℝ) p, Summable fun k => a k • v k := by
    intro a
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have ha := (lp.hasSum_norm hr a).summable
    rw [summable_iff_vanishing_norm] at ha
    obtain ⟨t, ht⟩ := ha (ε ^ p.toReal) (Real.rpow_pos_of_pos hε _)
    refine ⟨t, fun u hu => ?_⟩
    have h1 := ht u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => by positivity)] at h1
    have h2 : ‖∑ k ∈ u, a k • v k‖ ^ p.toReal < ε ^ p.toReal := by
      rw [hD]; simpa [Real.norm_eq_abs] using h1
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hr).mp h2
  have hpart : ∀ (a : lp (fun _ : ℕ => ℝ) p) (u : Finset ℕ), ‖∑ k ∈ u, a k • v k‖ ≤ ‖a‖ := by
    intro a u
    have h1 := lp.sum_rpow_le_norm_rpow hr a u
    have h2 : ‖∑ k ∈ u, a k • v k‖ ^ p.toReal ≤ ‖a‖ ^ p.toReal := by
      rw [hD]; simpa [Real.norm_eq_abs] using h1
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hr).mp h2
  let Jl : lp (fun _ : ℕ => ℝ) p →ₗ[ℝ] Sum p q :=
    { toFun := fun a => ∑' k, a k • v k
      map_add' := fun a b => by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hS a).tsum_add (hS b)
      map_smul' := fun c a => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hS a).tsum_const_smul c }
  have hb : ∀ a, ‖Jl a‖ ≤ 1 * ‖a‖ := by
    intro a
    rw [one_mul]
    exact le_of_tendsto' (hS a).hasSum.norm fun u => hpart a u
  obtain ⟨G, hG, hGv⟩ := coeffG p q hp N hN v hsupp hv
  refine ⟨Jl.mkContinuous 1 hb, G, fun a => ?_, hG, fun a => (hS a).hasSum⟩
  have h1 : HasSum (fun k => G (a k • v k)) (G (Jl.mkContinuous 1 hb a)) :=
    (hS a).hasSum.mapL G
  have h2 : (fun k => G (a k • v k)) = fun k => lp.single p k (a k) := by
    funext k
    rw [map_smul, hGv, ← lp.single_smul]
    simp
  rw [h2] at h1
  exact h1.unique (lp.hasSum_single hp a)

/-- Lemma 2 (series operator). An absolutely summable sequence `d` defines a bounded
operator `a ↦ ∑ a k • d k` on `ℓ_p` with norm at most `∑ ‖d k‖` (since `|a k| ≤ ‖a‖`). -/
theorem seriesOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (_hp : p ≠ ⊤)
    (d : ℕ → Sum p q) (hd : Summable fun k => ‖d k‖) :
    ∃ K : lp (fun _ : ℕ => ℝ) p →L[ℝ] Sum p q, ‖K‖ ≤ ∑' k, ‖d k‖ ∧
      ∀ a, HasSum (fun k => a k • d k) (K a) := by
  have hp0 : p ≠ 0 := by
    have : (1 : ℝ≥0∞) ≤ p := Fact.out
    intro h; rw [h] at this; simp at this
  have hle : ∀ (a : lp (fun _ : ℕ => ℝ) p) k, ‖a k • d k‖ ≤ ‖a‖ * ‖d k‖ := by
    intro a k
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm hp0 a k) (norm_nonneg _)
  have hSn : ∀ a : lp (fun _ : ℕ => ℝ) p, Summable fun k => ‖a k • d k‖ := fun a =>
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (hle a) (hd.mul_left _)
  have hS : ∀ a : lp (fun _ : ℕ => ℝ) p, Summable fun k => a k • d k := fun a =>
    Summable.of_norm_bounded (hd.mul_left ‖a‖) (hle a)
  let Kl : lp (fun _ : ℕ => ℝ) p →ₗ[ℝ] Sum p q :=
    { toFun := fun a => ∑' k, a k • d k
      map_add' := fun a b => by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hS a).tsum_add (hS b)
      map_smul' := fun c a => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hS a).tsum_const_smul c }
  have hb : ∀ a, ‖Kl a‖ ≤ (∑' k, ‖d k‖) * ‖a‖ := by
    intro a
    change ‖∑' k, a k • d k‖ ≤ _
    calc ‖∑' k, a k • d k‖ ≤ ∑' k, ‖a k • d k‖ :=
          norm_tsum_le_tsum_norm (hSn a)
      _ ≤ ∑' k, ‖a‖ * ‖d k‖ := (hSn a).tsum_le_tsum (hle a) (hd.mul_left _)
      _ = (∑' k, ‖d k‖) * ‖a‖ := by rw [tsum_mul_left, mul_comm]
  refine ⟨Kl.mkContinuous _ hb, ?_, fun a => (hS a).hasSum⟩
  exact LinearMap.mkContinuous_norm_le _ (tsum_nonneg fun k => norm_nonneg _) hb

/-- A closed infinite-dimensional `Y` has a nonzero vector vanishing on the first `N`
coordinates. -/
theorem headZero (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (Y : Submodule ℝ (Sum p q)) (hinf : ¬ FiniteDimensional ℝ Y) (N : ℕ) :
    ∃ y ∈ Y, y ≠ 0 ∧ ∀ n < N, y n = 0 := by
  by_contra h
  push Not at h
  let f : Y →ₗ[ℝ] ((n : Fin N) → PiLp q (fun _ : Fin (n.1 + 1) => ℝ)) :=
    LinearMap.pi fun n =>
      (lp.evalₗ (𝕜 := ℝ) (fun n : ℕ => PiLp q (fun _ : Fin (n + 1) => ℝ)) p n.1).comp
        Y.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    by_contra hne
    have hne' : (y : Sum p q) ≠ 0 := fun h0 => hne (Subtype.ext h0)
    obtain ⟨n, hn, hyn⟩ := h y y.2 hne'
    apply hyn
    have := congrFun (LinearMap.mem_ker.mp hy) ⟨n, hn⟩
    simpa [f] using this
  exact hinf (Module.Finite.of_injective f hf)

/-- Lemma 3 (one gliding hump step). Given a start index `N` and `ε > 0`, find `M > N`,
a unit vector `v` supported in `[N, M)` and `w ∈ Y` with `‖w - v‖ ≤ ε`. Route: the restriction
map from `Y` to the finitely many coordinates `n < N` (a finite-dimensional space) has nonzero
kernel since `Y` is infinite-dimensional, giving a unit `y ∈ Y` vanishing below `N`; by
`lp.hasSum_single` the truncations `t M = ∑ i in range M, lp.single p i (y i)` tend to `y`;
take `M` with `‖y - t M‖ ≤ δ` (`δ = min (1/2) (ε/2)`), `v = t M / ‖t M‖`, `w = y / ‖t M‖`. -/
theorem humpStep (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤)
    (Y : Submodule ℝ (Sum p q)) (hinf : ¬ FiniteDimensional ℝ Y) (N : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ M, N < M ∧ ∃ v w : Sum p q, (∀ n, (n < N ∨ M ≤ n) → v n = 0) ∧ ‖v‖ = 1 ∧
      w ∈ Y ∧ ‖w - v‖ ≤ ε := by
  obtain ⟨y, hyY, hy0, hyN⟩ := headZero p q Y hinf N
  have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set δ : ℝ := min (1 / 2) (ε / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / 2 := min_le_right _ _
  let t : ℕ → Sum p q := fun M => ∑ i ∈ Finset.range M, lp.single p i (y i)
  have ht : Filter.Tendsto t Filter.atTop (nhds y) := (lp.hasSum_single hp y).tendsto_sum_nat
  obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp ht) (δ * ‖y‖) (by positivity)
  set M := max M0 (N + 1) with hM
  have hyt : ‖y - t M‖ < δ * ‖y‖ := by
    have := hM0 M (le_max_left _ _)
    rwa [dist_comm, dist_eq_norm] at this
  have htn : ‖y‖ / 2 ≤ ‖t M‖ := by
    have := norm_sub_norm_le y (y - t M)
    simp only [sub_sub_cancel] at this
    nlinarith
  have htp : 0 < ‖t M‖ := by linarith
  have htapp : ∀ n, t M n = if n ∈ Finset.range M then y n else 0 := by
    intro n
    simp only [t, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
  refine ⟨M, by omega, ‖t M‖⁻¹ • t M, ‖t M‖⁻¹ • y, ?_, ?_, Y.smul_mem _ hyY, ?_⟩
  · intro n hn
    rw [lp.coeFn_smul, Pi.smul_apply, htapp]
    rcases hn with hn | hn
    · simp [hyN n hn]
    · have : n ∉ Finset.range M := by simp; omega
      simp [this]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ htp.ne']
  · rw [← smul_sub, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_le_iff₀ htp]
    nlinarith

/-- Gliding hump: iterate `humpStep`. -/
theorem glidingHump (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤)
    (Y : Submodule ℝ (Sum p q)) (hinf : ¬ FiniteDimensional ℝ Y) (ε : ℕ → ℝ)
    (hε : ∀ k, 0 < ε k) :
    ∃ (N : ℕ → ℕ) (v w : ℕ → Sum p q), StrictMono N ∧
      (∀ k n, (n < N k ∨ N (k + 1) ≤ n) → v k n = 0) ∧ (∀ k, ‖v k‖ = 1) ∧
      (∀ k, w k ∈ Y) ∧ ∀ k, ‖w k - v k‖ ≤ ε k := by
  have step : ∀ N k, ∃ M, N < M ∧ ∃ v w : Sum p q, (∀ n, (n < N ∨ M ≤ n) → v n = 0) ∧
      ‖v‖ = 1 ∧ w ∈ Y ∧ ‖w - v‖ ≤ ε k := fun N k => humpStep p q hp Y hinf N (ε k) (hε k)
  choose M hM v w hsupp hv hw hwv using step
  let Ns : ℕ → ℕ := fun k => Nat.rec 0 (fun k Nk => M Nk k) k
  have hNs : ∀ k, Ns (k + 1) = M (Ns k) k := fun k => rfl
  refine ⟨Ns, fun k => v (Ns k) k, fun k => w (Ns k) k, ?_, ?_, fun k => hv _ _,
    fun k => hw _ _, fun k => hwv _ _⟩
  · exact strictMono_nat_of_lt_succ fun k => by rw [hNs]; exact hM _ _
  · intro k n hn
    rw [hNs] at hn
    exact hsupp _ _ n hn

end OMA.P270353

open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_270353.main := by
  intro p q _ _ hp Y hY hinf
  obtain ⟨N, v, w, hN, hsupp, hv, hwY, hwv⟩ :=
    OMA.P270353.glidingHump p q hp Y hinf (fun k => (1 / 4 : ℝ) * (1 / 2) ^ k)
      (fun k => by positivity)
  obtain ⟨J, G, hGJ, hG, hJ⟩ := OMA.P270353.blockBasis p q hp N hN v hsupp hv
  have hgeo : Summable fun k : ℕ => (1 / 4 : ℝ) * (1 / 2) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hd : Summable fun k => ‖w k - v k‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hwv hgeo
  obtain ⟨K, hK, hKa⟩ := OMA.P270353.seriesOp p q hp (fun k => w k - v k) hd
  have hsum : ∑' k, ‖w k - v k‖ ≤ 1 / 2 := by
    calc ∑' k, ‖w k - v k‖ ≤ ∑' k : ℕ, (1 / 4 : ℝ) * (1 / 2) ^ k :=
          hd.tsum_le_tsum hwv hgeo
      _ = 1 / 2 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hKG : ‖K.comp G‖ < 1 := by
    calc ‖K.comp G‖ ≤ ‖K‖ * ‖G‖ := K.opNorm_comp_le G
      _ ≤ 1 / 2 * 1 := by
          gcongr
          exact hK.trans hsum
      _ < 1 := by norm_num
  refine OMA.P270353.pert Y J G K hGJ hKG ?_
  intro a
  have h1 : HasSum (fun k => a k • w k) (J a + K a) := by
    have := (hJ a).add (hKa a)
    simpa [← smul_add] using this
  refine hY.mem_of_tendsto h1 (Filter.Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun k _ => Y.smul_mem _ (hwY k)
