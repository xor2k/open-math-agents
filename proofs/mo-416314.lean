import OMAStatements.S_mo_416314

namespace OMA.S_mo_416314.Helper

open scoped BigOperators Topology
open OMA.S_mo_416314

lemma sphereParameter_zero (p : ProjectiveLine) : sphereParameter p 0 = p := by
  induction p using OnePoint.rec with
  | infty => simp [sphereParameter]
  | coe a => simp [sphereParameter]

lemma continuous_sphereParameter (p : ProjectiveLine) : Continuous (sphereParameter p) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [ContinuousAt, sphereParameter_zero]
      rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro K ⟨_, hKk⟩
      obtain ⟨R, hR⟩ := hKk.isBounded.subset_closedBall 0
      have hRpos : (0:ℝ) < |R| + 1 := by positivity
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) (inv_pos.mpr hRpos)] with w hw
      by_cases hw0 : w = 0
      · right
        simp [sphereParameter, hw0]
      · left
        refine ⟨w⁻¹, ?_, by simp [sphereParameter, hw0]⟩
        intro hK
        have h1 := hR hK
        rw [Metric.mem_closedBall, dist_zero_right, norm_inv] at h1
        rw [Metric.mem_ball, dist_zero_right] at hw
        have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have : |R| + 1 < ‖w‖⁻¹ := by rw [lt_inv_comm₀ hRpos hwpos]; exact hw
        linarith [le_abs_self R]
    · have h_ev : (fun w => sphereParameter OnePoint.infty w) =ᶠ[𝓝 z]
          (fun w : ℂ => ((w⁻¹ : ℂ) : ProjectiveLine)) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        simp [sphereParameter, hw]
      refine ContinuousAt.congr ?_ h_ev.symm
      exact OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
  | coe a =>
    have hfun : sphereParameter (OnePoint.some a) = fun z : ℂ => ((a + z : ℂ) : ProjectiveLine) := by
      ext z
      simp [sphereParameter]
    rw [hfun]
    exact OnePoint.continuous_coe.comp (continuous_const_add a)

lemma sphereParameter_image_mem_nhds (p : ProjectiveLine) {s : Set ℂ} (hs : s ∈ 𝓝 (0 : ℂ)) :
    sphereParameter p '' s ∈ 𝓝 p := by
  induction p using OnePoint.rec with
  | infty =>
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
    have hK : IsCompact (Metric.closedBall (0 : ℂ) r⁻¹) := isCompact_closedBall 0 r⁻¹
    have hc : IsClosed (Metric.closedBall (0 : ℂ) r⁻¹) := Metric.isClosed_closedBall
    have hmem : ((↑) '' (Metric.closedBall (0 : ℂ) r⁻¹)ᶜ) ∪ {OnePoint.infty} ∈ 𝓝 (OnePoint.infty : ProjectiveLine) := by
      rw [OnePoint.hasBasis_nhds_infty.mem_iff]
      exact ⟨Metric.closedBall 0 r⁻¹, ⟨hc, hK⟩, subset_refl _⟩
    refine Filter.mem_of_superset hmem ?_
    intro q hq
    rcases hq with ⟨w, hw, rfl⟩ | hq
    · have hnorm : r⁻¹ < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hw0 : w ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm
        linarith [inv_nonneg.mpr hr.le]
      refine ⟨w⁻¹, hrs ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_inv]
        exact inv_lt_of_inv_lt₀ hr hnorm
      · simp [sphereParameter, inv_ne_zero hw0]
    · rw [Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨0, hrs (Metric.mem_ball_self hr), sphereParameter_zero _⟩
  | coe a =>
    have hopen : IsOpenMap (sphereParameter (OnePoint.some a)) := by
      have hfun : sphereParameter (OnePoint.some a) = ((↑) : ℂ → ProjectiveLine) ∘ (Homeomorph.addLeft a) := by
        ext z
        simp [sphereParameter]
      rw [hfun]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap.comp (Homeomorph.addLeft a).isOpenMap
    obtain ⟨U, hUs, hUopen, h0U⟩ := mem_nhds_iff.mp hs
    refine mem_nhds_iff.mpr ⟨sphereParameter (OnePoint.some a) '' U, Set.image_mono hUs,
      hopen U hUopen, ⟨0, h0U, sphereParameter_zero _⟩⟩

lemma character_ne_zero {n : ℕ} (w : Fin n → ℤ) (t : Torus n) :
    character w t ≠ 0 := by
  unfold character
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact Units.ne_zero _

lemma character_expTorus_single {n : ℕ} (w : Fin n → ℤ) (j : Fin n) (z : ℂ) :
    character w (expTorus (Pi.single j z)) = Complex.exp ((w j : ℂ) * z) := by
  unfold character expTorus
  have hterm : ∀ k : Fin n,
      (((Units.mk0 (Complex.exp ((Pi.single j z : Coordinates n) k)) (Complex.exp_ne_zero _)) ^ w k : ℂˣ) : ℂ) =
      if k = j then Complex.exp ((w j : ℂ) * z) else 1 := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul]
      simp
    · simp [hkj]
  simp_rw [hterm]
  simp

lemma deriv_coords_expTorus {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Torus n) X]
    (C : ToricChart n X) {x : X} (hx : x ∈ C.coords.source) (i j : Fin n) :
    deriv (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) 0 =
      (C.weights i j : ℂ) * C.coords x i := by
  have hfun : (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) =
      fun z : ℂ => Complex.exp ((C.weights i j : ℂ) * z) * C.coords x i := by
    ext z
    rw [C.equivariant _ hx i, character_expTorus_single]
  rw [hfun]
  have h1 : HasDerivAt (fun z : ℂ => (C.weights i j : ℂ) * z) (C.weights i j : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (C.weights i j : ℂ)
  have hd := (h1.cexp).mul_const (C.coords x i)
  rw [hd.deriv]
  simp

lemma tangentDeterminant_eq {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Torus n) X]
    (C : ToricChart n X) {x : X} (hx : x ∈ C.coords.source) :
    tangentDeterminant C x = ((C.weights.det : ℤ) : ℂ) * ∏ i : Fin n, C.coords x i := by
  unfold tangentDeterminant
  have hM : (Matrix.of fun i j : Fin n =>
      deriv (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) 0) =
      Matrix.diagonal (fun i => C.coords x i) * C.weights.map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp [deriv_coords_expTorus C hx i j, mul_comm]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal]
  have hdet : (C.weights.map (Int.cast : ℤ → ℂ)).det = ((C.weights.det : ℤ) : ℂ) := by
    simpa using ((Int.castRingHom ℂ).map_det C.weights).symm
  rw [hdet, mul_comm]

lemma prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G] (s : Finset ι) (x : G) (f : ι → ℤ) :
    ∏ j ∈ s, x ^ f j = x ^ ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, zpow_add]

lemma mem_orbit_iff_coords_ne_zero {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Torus n) X]
    (V : SmoothToricVariety n X) (k : Fin V.chartCount) {x : X}
    (hx : x ∈ (V.charts k).coords.source) :
    x ∈ orbit (n := n) V.identityPoint ↔ ∀ i : Fin n, (V.charts k).coords x i ≠ 0 := by
  constructor
  · rintro ⟨t, rfl⟩ i
    rw [(V.charts k).equivariant t (V.identity_mem k) i, V.identity_coords k, mul_one]
    exact character_ne_zero _ _
  · intro hne
    obtain ⟨M, hMul⟩ : ∃ M : Matrix (Fin n) (Fin n) ℤ, (V.charts k).weights * M = 1 :=
      ⟨_, Matrix.mul_nonsing_inv _ (V.charts k).unimodular⟩
    obtain ⟨w, hw⟩ : ∃ w : Torus n, ∀ i, (w i : ℂ) = (V.charts k).coords x i :=
      ⟨fun i => Units.mk0 ((V.charts k).coords x i) (hne i), fun i => rfl⟩
    refine ⟨fun j => ∏ m : Fin n, (w m) ^ (M j m), ?_⟩
    have hcoords : (V.charts k).coords ((fun j => ∏ m : Fin n, (w m) ^ (M j m) : Torus n) • V.identityPoint)
        = (V.charts k).coords x := by
      ext i
      rw [(V.charts k).equivariant _ (V.identity_mem k) i, V.identity_coords k, mul_one, ← hw i]
      have hprod : (∏ j : Fin n, ((∏ m : Fin n, (w m) ^ (M j m)) ^ (V.charts k).weights i j : ℂˣ)) = w i := by
        calc
          (∏ j : Fin n, ((∏ m : Fin n, (w m) ^ (M j m)) ^ (V.charts k).weights i j : ℂˣ))
              = ∏ j : Fin n, ∏ m : Fin n, (w m) ^ (M j m * (V.charts k).weights i j) := by
                refine Finset.prod_congr rfl fun j _ => ?_
                rw [← Finset.prod_zpow]
                refine Finset.prod_congr rfl fun m _ => ?_
                rw [← zpow_mul]
          _ = ∏ m : Fin n, ∏ j : Fin n, (w m) ^ ((V.charts k).weights i j * M j m) := by
                rw [Finset.prod_comm]
                refine Finset.prod_congr rfl fun m _ => Finset.prod_congr rfl fun j _ => ?_
                rw [mul_comm]
          _ = ∏ m : Fin n, (w m) ^ (∑ j : Fin n, (V.charts k).weights i j * M j m) := by
                refine Finset.prod_congr rfl fun m _ => ?_
                exact prod_zpow_eq_zpow_sum Finset.univ (w m) (fun j => (V.charts k).weights i j * M j m)
          _ = ∏ m : Fin n, (w m) ^ (((V.charts k).weights * M) i m) := by
                simp [Matrix.mul_apply]
          _ = ∏ m : Fin n, (w m) ^ ((1 : Matrix (Fin n) (Fin n) ℤ) i m) := by
                rw [hMul]
          _ = w i := by
                simp [Matrix.one_apply]
      unfold character
      rw [← hprod]
      push_cast
      rfl
    have htmem := (V.charts k).invariant (fun j => ∏ m : Fin n, (w m) ^ (M j m) : Torus n) (V.identity_mem k)
    exact (V.charts k).coords.injOn htmem hx hcoords

lemma analyticAt_coord_comp {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Torus n) X]
    (V : SmoothToricVariety n X) (u : ProjectiveLine → X) (hu : IsHolomorphicCurve V u)
    (p : ProjectiveLine) (k : Fin V.chartCount) (hk : u p ∈ (V.charts k).coords.source)
    (i : Fin n) :
    AnalyticAt ℂ (fun z => (V.charts k).coords (u (sphereParameter p z)) i) 0 :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).comp (hu.2 p k hk)

lemma eventually_mem_source {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Torus n) X]
    (V : SmoothToricVariety n X) (u : ProjectiveLine → X) (hu : IsHolomorphicCurve V u)
    (p : ProjectiveLine) (k : Fin V.chartCount) (hk : u p ∈ (V.charts k).coords.source) :
    ∀ᶠ z in 𝓝 (0 : ℂ), u (sphereParameter p z) ∈ (V.charts k).coords.source := by
  have hcont : ContinuousAt (fun z => u (sphereParameter p z)) 0 :=
    hu.1.continuousAt.comp (continuous_sphereParameter p).continuousAt
  exact hcont.eventually ((V.charts k).coords.open_source.mem_nhds
    (by simpa [sphereParameter_zero] using hk))

lemma finite_not_in_orbit {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Torus n) X]
    (V : SmoothToricVariety n X) (u : ProjectiveLine → X) (hu : IsHolomorphicCurve V u)
    (h_orbit : ∃ p, u p ∈ orbit (n := n) V.identityPoint) :
    Set.Finite {p : ProjectiveLine | u p ∉ orbit (n := n) V.identityPoint} ∧
    ∀ (p : ProjectiveLine) (i : Fin n),
      analyticOrderAt (fun z => (chartAt V (u p)).coords (u (sphereParameter p z)) i) 0 ≠ ⊤ := by
  let S : Set ProjectiveLine := {p | u p ∈ orbit (n := n) V.identityPoint}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    let k := Classical.choose (V.cover (u p))
    have hk : u p ∈ (V.charts k).coords.source := Classical.choose_spec (V.cover (u p))
    let O : Set (Coordinates n) := {z | ∀ i : Fin n, z i ≠ 0}
    have hO_open : IsOpen O := by
      have : O = ⋂ i : Fin n, {z : Coordinates n | z i ≠ 0} := by ext z; simp [O]
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_ne.preimage (continuous_apply i)
    have hUX_open : IsOpen ((V.charts k).coords.source ∩ (V.charts k).coords ⁻¹' O) :=
      (V.charts k).coords.continuousOn.isOpen_inter_preimage (V.charts k).coords.open_source hO_open
    refine mem_nhds_iff.mpr ⟨u ⁻¹' ((V.charts k).coords.source ∩ (V.charts k).coords ⁻¹' O), ?_,
      hUX_open.preimage hu.1, ?_⟩
    · rintro q ⟨hq1, hq2⟩
      exact (mem_orbit_iff_coords_ne_zero V k hq1).mpr hq2
    · exact ⟨hk, (mem_orbit_iff_coords_ne_zero V k hk).mp hp⟩
  have hcl_open : IsOpen (closure S) := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    let k := Classical.choose (V.cover (u p))
    have hk : u p ∈ (V.charts k).coords.source := Classical.choose_spec (V.cover (u p))
    let f : Fin n → ℂ → ℂ := fun i z => (V.charts k).coords (u (sphereParameter p z)) i
    have hf : ∀ i, AnalyticAt ℂ (f i) 0 := fun i => analyticAt_coord_comp V u hu p k hk i
    let g : ℂ → ℂ := fun z => ∏ i : Fin n, f i z
    have hg : AnalyticAt ℂ g 0 := Finset.analyticAt_fun_prod Finset.univ fun i _ => hf i
    have hmem := eventually_mem_source V u hu p k hk
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with hg0 | hgne
    · exfalso
      have hU : {z : ℂ | u (sphereParameter p z) ∈ (V.charts k).coords.source ∧ g z = 0} ∈ 𝓝 (0 : ℂ) :=
        hmem.and hg0
      have hW : sphereParameter p '' {z : ℂ | u (sphereParameter p z) ∈ (V.charts k).coords.source ∧ g z = 0} ∈ 𝓝 p :=
        sphereParameter_image_mem_nhds p hU
      rw [mem_closure_iff_nhds] at hp
      obtain ⟨q, hqW, hqS⟩ := hp _ hW
      rcases hqW with ⟨z, ⟨hz1, hz2⟩, rfl⟩
      have hne := (mem_orbit_iff_coords_ne_zero V k hz1).mp hqS
      exact (Finset.prod_ne_zero_iff.mpr fun i _ => hne i) hz2
    · have hU : {z : ℂ | u (sphereParameter p z) ∈ (V.charts k).coords.source ∧ (z ≠ 0 → g z ≠ 0)} ∈ 𝓝 (0 : ℂ) := by
        filter_upwards [hmem, eventually_nhdsWithin_iff.mp hgne] with z hz1 hz2
        exact ⟨hz1, hz2⟩
      refine Filter.mem_of_superset (sphereParameter_image_mem_nhds p hU) ?_
      rintro q ⟨z, ⟨hz1, hz2⟩, rfl⟩
      by_cases hz0 : z = 0
      · subst hz0
        rw [sphereParameter_zero]
        exact hp
      · exact subset_closure ((mem_orbit_iff_coords_ne_zero V k hz1).mpr
          (Finset.prod_ne_zero_iff.mp (hz2 hz0) · (Finset.mem_univ _)))
  have hcl_univ : closure S = Set.univ := by
    apply IsClopen.eq_univ ⟨isClosed_closure, hcl_open⟩
    obtain ⟨p₀, hp₀⟩ := h_orbit
    exact ⟨p₀, subset_closure hp₀⟩
  have h_local : ∀ p : ProjectiveLine,
      (∀ i : Fin n, analyticOrderAt (fun z => (chartAt V (u p)).coords (u (sphereParameter p z)) i) 0 ≠ ⊤) ∧
      ∃ W ∈ 𝓝 p, W ∩ Sᶜ ⊆ {p} := by
    intro p
    let k := Classical.choose (V.cover (u p))
    have hk : u p ∈ (V.charts k).coords.source := Classical.choose_spec (V.cover (u p))
    let f : Fin n → ℂ → ℂ := fun i z => (V.charts k).coords (u (sphereParameter p z)) i
    have hf : ∀ i, AnalyticAt ℂ (f i) 0 := fun i => analyticAt_coord_comp V u hu p k hk i
    let g : ℂ → ℂ := fun z => ∏ i : Fin n, f i z
    have hg : AnalyticAt ℂ g 0 := Finset.analyticAt_fun_prod Finset.univ fun i _ => hf i
    have hmem := eventually_mem_source V u hu p k hk
    have hp_cl : p ∈ closure S := hcl_univ.symm ▸ Set.mem_univ p
    have hgne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ≠ 0 := by
      rcases hg.eventually_eq_zero_or_eventually_ne_zero with hg0 | hgne
      · exfalso
        have hU : {z : ℂ | u (sphereParameter p z) ∈ (V.charts k).coords.source ∧ g z = 0} ∈ 𝓝 (0 : ℂ) :=
          hmem.and hg0
        have hW := sphereParameter_image_mem_nhds p hU
        rw [mem_closure_iff_nhds] at hp_cl
        obtain ⟨q, ⟨z, ⟨hz1, hz2⟩, rfl⟩, hqS⟩ := hp_cl _ hW
        have hne := (mem_orbit_iff_coords_ne_zero V k hz1).mp hqS
        exact (Finset.prod_ne_zero_iff.mpr fun i _ => hne i) hz2
      · exact hgne
    refine ⟨?_, ?_⟩
    · intro i
      show analyticOrderAt (f i) 0 ≠ ⊤
      rw [Ne, analyticOrderAt_eq_top]
      intro hfi0
      have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f i z = 0 :=
        (hfi0.filter_mono nhdsWithin_le_nhds).frequently
      have hg0 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 :=
        hfreq.mono fun z hz => Finset.prod_eq_zero (Finset.mem_univ i) hz
      exact hg0 hgne
    · have hU : {z : ℂ | u (sphereParameter p z) ∈ (V.charts k).coords.source ∧ (z ≠ 0 → g z ≠ 0)} ∈ 𝓝 (0 : ℂ) := by
        filter_upwards [hmem, eventually_nhdsWithin_iff.mp hgne] with z hz1 hz2
        exact ⟨hz1, hz2⟩
      refine ⟨sphereParameter p '' {z : ℂ | u (sphereParameter p z) ∈ (V.charts k).coords.source ∧ (z ≠ 0 → g z ≠ 0)},
        sphereParameter_image_mem_nhds p hU, ?_⟩
      rintro q ⟨⟨z, ⟨hz1, hz2⟩, rfl⟩, hqSc⟩
      by_cases hz0 : z = 0
      · subst hz0
        simp [sphereParameter_zero]
      · exfalso
        apply hqSc
        exact (mem_orbit_iff_coords_ne_zero V k hz1).mpr
          (fun i => Finset.prod_ne_zero_iff.mp (hz2 hz0) i (Finset.mem_univ i))
  have hSc_comp : IsCompact Sᶜ := hS_open.isClosed_compl.isCompact
  have hSc_disc : IsDiscrete Sᶜ := by
    rw [isDiscrete_iff_nhdsWithin]
    intro p hp
    obtain ⟨W, hWp, hWsub⟩ := (h_local p).2
    refine le_antisymm ?_ (pure_le_nhdsWithin hp)
    rw [Filter.le_pure_iff]
    refine Filter.mem_of_superset (inter_mem_nhdsWithin Sᶜ hWp) ?_
    intro q ⟨hqSc, hqW⟩
    exact hWsub ⟨hqW, hqSc⟩
  exact ⟨hSc_comp.finite hSc_disc, fun p i => (h_local p).1 i⟩

lemma analyticOrderNatAt_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) (hne : ∀ i ∈ s, analyticOrderAt (f i) z₀ ≠ ⊤) :
    analyticOrderAt (fun z => ∏ i ∈ s, f i z) z₀ ≠ ⊤ ∧
      analyticOrderNatAt (fun z => ∏ i ∈ s, f i z) z₀ = ∑ i ∈ s, analyticOrderNatAt (f i) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : analyticOrderAt (fun _ : ℂ => (1:ℂ)) z₀ = 0 :=
      analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
    simp [analyticOrderNatAt, h]
  | insert a s ha ih =>
    have hfa : AnalyticAt ℂ (f a) z₀ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hnea : analyticOrderAt (f a) z₀ ≠ ⊤ := hne a (Finset.mem_insert_self a s)
    have hnes : ∀ i ∈ s, analyticOrderAt (f i) z₀ ≠ ⊤ := fun i hi => hne i (Finset.mem_insert_of_mem hi)
    obtain ⟨hprod_ne, hprod_nat⟩ := ih hfs hnes
    have hprodf : AnalyticAt ℂ (fun z => ∏ i ∈ s, f i z) z₀ := Finset.analyticAt_fun_prod s hfs
    have hfun : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
      ext z
      exact Finset.prod_insert ha
    rw [hfun]
    have hmul : analyticOrderAt (fun z => f a z * ∏ i ∈ s, f i z) z₀ =
        analyticOrderAt (f a) z₀ + analyticOrderAt (fun z => ∏ i ∈ s, f i z) z₀ :=
      analyticOrderAt_mul hfa hprodf
    refine ⟨?_, ?_⟩
    · rw [hmul]
      exact WithTop.add_ne_top.mpr ⟨hnea, hprod_ne⟩
    · rw [Finset.sum_insert ha, ← hprod_nat]
      simp only [analyticOrderNatAt, hmul, ENat.toNat_add hnea hprod_ne]

lemma finite_boundaryDivisors {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Torus n) X]
    (V : SmoothToricVariety n X) :
    (boundaryDivisors V).Finite := by
  have hsub : boundaryDivisors V ⊆
      Set.range (fun p : Fin V.chartCount × Fin n => coordinateDivisor (V.charts p.1) p.2) := by
    rintro D ⟨k, i, _, rfl⟩
    exact ⟨⟨k, i⟩, rfl⟩
  exact (Set.finite_range _).subset hsub

lemma pointwise_order_eq {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Torus n) X]
    (V : SmoothToricVariety n X) (u : ProjectiveLine → X) (hu : IsHolomorphicCurve V u)
    (p : ProjectiveLine)
    (hne : ∀ i : Fin n,
      analyticOrderAt (fun z => (chartAt V (u p)).coords (u (sphereParameter p z)) i) 0 ≠ ⊤) :
    (analyticOrderNatAt
      (fun z => tangentDeterminant (chartAt V (u p)) (u (sphereParameter p z))) 0 : ℤ) =
      ∑ D ∈ (finite_boundaryDivisors V).toFinset,
        localIntersection (chartAt V (u p)) u p D := by
  classical
  let k := Classical.choose (V.cover (u p))
  have hk : u p ∈ (V.charts k).coords.source := Classical.choose_spec (V.cover (u p))
  let C := V.charts k
  have hC : chartAt V (u p) = C := rfl
  let f : Fin n → ℂ → ℂ := fun i z => C.coords (u (sphereParameter p z)) i
  have hf : ∀ i, AnalyticAt ℂ (f i) 0 := fun i => analyticAt_coord_comp V u hu p k hk i
  have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), u (sphereParameter p z) ∈ C.coords.source :=
    eventually_mem_source V u hu p k hk
  have hev : (fun z => tangentDeterminant C (u (sphereParameter p z))) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => ((C.weights.det : ℤ) : ℂ) * ∏ i : Fin n, f i z) := by
    filter_upwards [hmem] with z hz
    exact tangentDeterminant_eq C hz
  have hc_ne : ((C.weights.det : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr C.unimodular.ne_zero
  have hprodf : AnalyticAt ℂ (fun z => ∏ i : Fin n, f i z) 0 :=
    Finset.analyticAt_fun_prod Finset.univ fun i _ => hf i
  have hord_det : analyticOrderNatAt
      (fun z => tangentDeterminant C (u (sphereParameter p z))) 0 =
      ∑ i : Fin n, analyticOrderNatAt (f i) 0 := by
    have h1 : analyticOrderAt (fun z => tangentDeterminant C (u (sphereParameter p z))) 0 =
        analyticOrderAt (fun z => ((C.weights.det : ℤ) : ℂ) * ∏ i : Fin n, f i z) 0 :=
      analyticOrderAt_congr hev
    have h2 : analyticOrderAt (fun z => ((C.weights.det : ℤ) : ℂ) * ∏ i : Fin n, f i z) 0 =
        analyticOrderAt (fun z => ∏ i : Fin n, f i z) 0 := by
      have hmul : analyticOrderAt (fun z => ((C.weights.det : ℤ) : ℂ) * ∏ i : Fin n, f i z) 0 =
          analyticOrderAt (fun _ : ℂ => ((C.weights.det : ℤ) : ℂ)) 0 +
            analyticOrderAt (fun z => ∏ i : Fin n, f i z) 0 :=
        analyticOrderAt_mul analyticAt_const hprodf
      rw [hmul]
      have hc0 : analyticOrderAt (fun _ : ℂ => ((C.weights.det : ℤ) : ℂ)) 0 = 0 :=
        analyticAt_const.analyticOrderAt_eq_zero.mpr hc_ne
      rw [hc0, zero_add]
    have h3 := (analyticOrderNatAt_prod Finset.univ f 0 (fun i _ => hf i) (fun i _ => hne i)).2
    simp only [analyticOrderNatAt, h1, h2]
    exact h3
  have hinv_zero : ∀ i ∈ C.invertibleCoords, analyticOrderNatAt (f i) 0 = 0 := by
    intro i hi
    have htarget : C.coords (u p) ∈ C.coords.target := C.coords.map_source hk
    rw [C.target_eq] at htarget
    have hfi0 : f i 0 ≠ 0 := by
      simpa [f, sphereParameter_zero] using htarget i hi
    have hord0 : analyticOrderAt (f i) 0 = 0 := (hf i).analyticOrderAt_eq_zero.mpr hfi0
    simp [analyticOrderNatAt, hord0]
  have hsum_filter : (∑ i : Fin n, (analyticOrderNatAt (f i) 0 : ℤ)) =
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ C.invertibleCoords),
        (analyticOrderNatAt (f i) 0 : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∉ C.invertibleCoords)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∉ C.invertibleCoords),
        (analyticOrderNatAt (f i) 0 : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hinv_zero i hi]
    rw [hzero, add_zero]
  rw [hC, hord_det]
  push_cast
  rw [hsum_filter]
  have hfib : ∑ D ∈ (finite_boundaryDivisors V).toFinset, localIntersection C u p D =
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ C.invertibleCoords),
        (analyticOrderNatAt (f i) 0 : ℤ) := by
    have hcongr : ∀ D ∈ (finite_boundaryDivisors V).toFinset, localIntersection C u p D =
        ∑ i ∈ (Finset.univ.filter (fun i => i ∉ C.invertibleCoords)).filter
          (fun i => coordinateDivisor C i = D), (analyticOrderNatAt (f i) 0 : ℤ) := by
      intro D _
      unfold localIntersection
      congr 1
      ext i
      simp
    rw [Finset.sum_congr rfl hcongr]
    have hmaps : ∀ i ∈ Finset.univ.filter (fun i => i ∉ C.invertibleCoords),
        coordinateDivisor C i ∈ (finite_boundaryDivisors V).toFinset := by
      intro i hi
      rw [Set.Finite.mem_toFinset]
      exact ⟨k, i, (Finset.mem_filter.mp hi).2, rfl⟩
    exact Finset.sum_fiberwise_of_maps_to hmaps (fun i => (analyticOrderNatAt (f i) 0 : ℤ))
  exact hfib.symm

lemma orbit_vanish_zero {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Torus n) X]
    (V : SmoothToricVariety n X) (u : ProjectiveLine → X) (hu : IsHolomorphicCurve V u)
    {p : ProjectiveLine} (hp : u p ∈ orbit (n := n) V.identityPoint) :
    (analyticOrderNatAt
      (fun z => tangentDeterminant (chartAt V (u p)) (u (sphereParameter p z))) 0 : ℤ) = 0 ∧
    ∀ D : Set X, localIntersection (chartAt V (u p)) u p D = 0 := by
  classical
  let k := Classical.choose (V.cover (u p))
  have hk : u p ∈ (V.charts k).coords.source := Classical.choose_spec (V.cover (u p))
  let C := V.charts k
  have hC : chartAt V (u p) = C := rfl
  have hne : ∀ i : Fin n, C.coords (u p) i ≠ 0 :=
    (mem_orbit_iff_coords_ne_zero V k hk).mp hp
  have hord_i : ∀ i : Fin n,
      analyticOrderNatAt (fun z => C.coords (u (sphereParameter p z)) i) 0 = 0 := by
    intro i
    have hfa : AnalyticAt ℂ (fun z => C.coords (u (sphereParameter p z)) i) 0 :=
      analyticAt_coord_comp V u hu p k hk i
    have hf0 : C.coords (u (sphereParameter p 0)) i ≠ 0 := by
      simpa [sphereParameter_zero] using hne i
    simp [analyticOrderNatAt, hfa.analyticOrderAt_eq_zero.mpr hf0]
  refine ⟨?_, ?_⟩
  · have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), u (sphereParameter p z) ∈ C.coords.source :=
      eventually_mem_source V u hu p k hk
    have hev : (fun z => tangentDeterminant C (u (sphereParameter p z))) =ᶠ[𝓝 (0 : ℂ)]
        (fun z => ((C.weights.det : ℤ) : ℂ) * ∏ i : Fin n, C.coords (u (sphereParameter p z)) i) := by
      filter_upwards [hmem] with z hz
      exact tangentDeterminant_eq C hz
    have hc_ne : ((C.weights.det : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr C.unimodular.ne_zero
    have hprod_ne : ((C.weights.det : ℤ) : ℂ) * (∏ i : Fin n, C.coords (u (sphereParameter p 0)) i) ≠ 0 := by
      rw [sphereParameter_zero]
      exact mul_ne_zero hc_ne (Finset.prod_ne_zero_iff.mpr fun i _ => hne i)
    have hprod_an : AnalyticAt ℂ
        (fun z => ((C.weights.det : ℤ) : ℂ) * ∏ i : Fin n, C.coords (u (sphereParameter p z)) i) 0 :=
      analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ =>
        analyticAt_coord_comp V u hu p k hk i)
    have hord0 : analyticOrderAt (fun z => tangentDeterminant C (u (sphereParameter p z))) 0 = 0 := by
      rw [analyticOrderAt_congr hev]
      exact hprod_an.analyticOrderAt_eq_zero.mpr hprod_ne
    rw [hC]
    simp [analyticOrderNatAt, hord0]
  · intro D
    rw [hC]
    unfold localIntersection
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [hord_i i]

end OMA.S_mo_416314.Helper

theorem OMA.solution : type_of% @OMA.S_mo_416314.main := by
  intro n X _ _ _ V u hu h_orbit
  classical
  obtain ⟨hSc_fin, hne_top⟩ := OMA.S_mo_416314.Helper.finite_not_in_orbit V u hu h_orbit
  let F : Finset OMA.S_mo_416314.ProjectiveLine := hSc_fin.toFinset
  let B : Finset (Set X) := (OMA.S_mo_416314.Helper.finite_boundaryDivisors V).toFinset
  have hLHS : OMA.S_mo_416314.firstChernNumber V u =
      ∑ p ∈ F, (analyticOrderNatAt
        (fun z => OMA.S_mo_416314.tangentDeterminant
          (OMA.S_mo_416314.chartAt V (u p)) (u (OMA.S_mo_416314.sphereParameter p z))) 0 : ℤ) := by
    unfold OMA.S_mo_416314.firstChernNumber
    refine finsum_eq_sum_of_support_subset _ ?_
    intro p hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro horb
    apply hp
    exact (OMA.S_mo_416314.Helper.orbit_vanish_zero V u hu horb).1
  have hRHS_inner : ∀ D : Set X,
      OMA.S_mo_416314.intersectionNumber V u D =
      ∑ p ∈ F, OMA.S_mo_416314.localIntersection
        (OMA.S_mo_416314.chartAt V (u p)) u p D := by
    intro D
    unfold OMA.S_mo_416314.intersectionNumber
    refine finsum_eq_sum_of_support_subset _ ?_
    intro p hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro horb
    apply hp
    exact (OMA.S_mo_416314.Helper.orbit_vanish_zero V u hu horb).2 D
  have hRHS : (∑ᶠ D : OMA.S_mo_416314.boundaryDivisors V,
      OMA.S_mo_416314.intersectionNumber V u D.val) =
      ∑ D ∈ B, OMA.S_mo_416314.intersectionNumber V u D := by
    rw [finsum_set_coe_eq_finsum_mem (OMA.S_mo_416314.boundaryDivisors V)]
    exact finsum_mem_eq_finite_toFinset_sum _ _
  rw [hLHS, hRHS]
  simp_rw [hRHS_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact OMA.S_mo_416314.Helper.pointwise_order_eq V u hu p (hne_top p)
