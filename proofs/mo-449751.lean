import OMAStatements.S_mo_449751

open OMA.S_mo_449751
open Set Filter Topology
open scoped Manifold
namespace NormRep

open NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [IsScalarTower ℚ ℝ A] [CompleteSpace A]

lemma smoothExp : ContDiff ℝ ⊤ (exp : A → A) := by
  apply AnalyticOnNhd.contDiff
  intro x hx
  apply analyticAt_exp_of_mem_ball
  rw [expSeries_radius_eq_top]
  simp

noncomputable def expChart : OpenPartialHomeomorph A A :=
  (smoothExp (A := A)).contDiffAt.toOpenPartialHomeomorph exp
    (f' := ContinuousLinearEquiv.refl ℝ A) hasFDerivAt_exp_zero (by simp)

lemma expChart_apply (x : A) : expChart x = exp x := rfl

lemma zero_source : (0 : A) ∈ (expChart (A := A)).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

lemma one_target : (1 : A) ∈ (expChart (A := A)).target := by
  simpa [expChart_apply] using expChart.map_source (zero_source (A := A))

lemma log_one : (expChart (A := A)).symm 1 = 0 := by
  simpa [expChart_apply] using expChart.left_inv (zero_source (A := A))

lemma log_deriv : HasFDerivAt (expChart (A := A)).symm (1 : A →L[ℝ] A) 1 := by
  have h : HasStrictFDerivAt (exp : A → A)
      (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  have hh := h.to_localInverse.hasFDerivAt
  rw [exp_zero] at hh
  change HasFDerivAt (expChart (A := A)).symm (1 : A →L[ℝ] A) 1 at hh
  exact hh

structure LocalData (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [IsScalarTower ℚ ℝ A] [CompleteSpace A] where
  S : Set A
  compact : IsCompact S
  one_mem : (1 : A) ∈ S
  r : ℝ
  pos : 0 < r
  source : Metric.ball (0 : A) r ⊆ expChart.source
  target : closure (exp '' Metric.ball (0 : A) r) ⊆ expChart.target
  step : ∀ {x y : A}, ‖x‖ < r → ‖y‖ < r → exp x ∈ S → exp y ∈ S → exp x * exp y ∈ S
  neg_mem : ∀ {x : A}, exp x ∈ S → exp (-x) ∈ S

namespace LocalData

variable (D : LocalData A)

lemma power_mem {x : A} {n : ℕ} (h : ‖(n : ℝ) • x‖ < D.r) (hx : exp x ∈ D.S) :
    exp ((n : ℝ) • x) ∈ D.S := by
  induction n with
  | zero => simpa using D.one_mem
  | succ n ih =>
    have hn : ‖(n : ℝ) • x‖ < D.r := by
      simp only [norm_smul, Real.norm_eq_abs, Nat.abs_cast] at h ⊢
      exact lt_of_le_of_lt (by gcongr; exact_mod_cast n.le_succ) h
    have h₁ : ‖x‖ < D.r := by
      simp only [norm_smul, Real.norm_eq_abs, Nat.abs_cast] at h
      exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos n)) h
    rw [Nat.cast_succ, add_smul, one_smul, exp_add_of_commute ((Commute.refl x).smul_left (n : ℝ))]
    exact D.step hn h₁ (ih hn) hx

def tangent : Set A := {x | ∀ t : ℝ, ‖t • x‖ < D.r → exp (t • x) ∈ D.S}

lemma floor_limit {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    (hs : Tendsto s l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < s i) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => (⌊t / s i⌋₊ : ℝ) * s i) l (𝓝 t) := by
  have hh : Tendsto (fun i => t - (⌊t / s i⌋₊ : ℝ) * s i) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hs
    · filter_upwards [hp] with i hi
      have h := Nat.floor_le (div_nonneg ht hi.le)
      have := (le_div_iff₀ hi).mp h
      linarith
    · filter_upwards [hp] with i hi
      have h := (div_lt_iff₀ hi).mp (Nat.lt_floor_add_one (t / s i))
      linarith
  have h := (tendsto_const_nhds (x := t)).sub hh
  simp only [sub_zero] at h
  convert h using 1
  ext i
  ring

lemma tangent_limit {ι : Type*} {l : Filter ι} [l.NeBot] {s : ι → ℝ} {v : ι → A} {a : A}
    (hs : Tendsto s l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < s i) (hv : Tendsto v l (𝓝 a))
    (hm : ∀ᶠ i in l, exp (s i • v i) ∈ D.S) : a ∈ D.tangent := by
  have H (t : ℝ) (ht : 0 ≤ t) (hn : ‖t • a‖ < D.r) : exp (t • a) ∈ D.S := by
    have hl := (floor_limit hs hp ht).smul hv
    refine D.compact.isClosed.mem_of_tendsto
      (smoothExp.continuous.continuousAt.tendsto.comp hl) ?_
    have hb : ∀ᶠ i in l, ‖((⌊t / s i⌋₊ : ℝ) * s i) • v i‖ < D.r :=
      hl.norm.eventually_lt_const hn
    filter_upwards [hm, hb] with i hi hb
    simpa only [Function.comp_apply, smul_smul] using D.power_mem (by simpa only [smul_smul] using hb) hi
  intro t ht
  by_cases hp : 0 ≤ t
  · exact H t hp ht
  · have hh := H (-t) (by linarith) (by simpa using ht)
    simpa using D.neg_mem hh

lemma tangent_closed : IsClosed D.tangent := by
  rw [isClosed_iff_frequently]
  intro x hx t ht
  by_contra hn
  have h₁ : ∀ᶠ z : A in 𝓝 x, ‖t • z‖ < D.r :=
    (continuous_const.smul continuous_id).norm.continuousAt.tendsto.eventually_lt_const ht
  have h₂ : ∀ᶠ z : A in 𝓝 x, exp (t • z) ∉ D.S :=
    ((smoothExp.continuous.comp (continuous_const.smul continuous_id)).continuousAt
       (x := x)) (D.compact.isClosed.isOpen_compl.mem_nhds hn)
  exact (hx.and_eventually (h₁.and h₂))
    (Eventually.of_forall fun z ⟨hz, hlt, hnot⟩ => hnot (hz t hlt))

lemma tangent_add {a b : A} (ha : a ∈ D.tangent) (hb : b ∈ D.tangent) :
    a + b ∈ D.tangent := by
  let f : ℝ → A := fun s => exp (s • a) * exp (s • b)
  let g : ℝ → A := expChart.symm ∘ f
  have f0 : f 0 = 1 := by simp [f]
  have g0 : g 0 = 0 := by simp [g, f0, log_one]
  have fd : HasDerivAt f (a + b) 0 := by
    have h := (hasStrictDerivAt_exp_smul_const (𝕂 := ℝ) a 0).hasDerivAt.mul
      (hasStrictDerivAt_exp_smul_const (𝕂 := ℝ) b 0).hasDerivAt
    change HasDerivAt f _ 0 at h
    simpa only [zero_smul, exp_zero, one_mul, mul_one] using h
  have gd : HasDerivAt g (a + b) 0 := by
    have hh := (f0 ▸ log_deriv (A := A) : HasFDerivAt _ (1 : A →L[ℝ] A) (f 0))
    simpa [g] using hh.comp_hasDerivAt 0 fd
  let l := 𝓝[Set.Ioi (0 : ℝ)] 0
  have hp : ∀ᶠ s in l, 0 < s := self_mem_nhdsWithin
  have hs : Tendsto (fun s : ℝ => s) l (𝓝 0) := nhdsWithin_le_nhds
  have hne : ∀ᶠ s in l, s ≠ 0 := hp.mono fun s h => ne_of_gt h
  have hv : Tendsto (fun s => s⁻¹ • g s) l (𝓝 (a + b)) := by
    have hh := gd.tendsto_slope.mono_left
      (tendsto_nhdsWithin_iff.mpr ⟨hs, hne⟩)
    rw [show (fun s : ℝ => s) = id from rfl, Filter.map_id] at hh
    convert hh using 1
    ext s
    simp [slope_def_module, g0]
  apply D.tangent_limit hs hp hv
  have hf : ∀ᶠ s in l, f s ∈ (expChart (A := A)).target :=
    (fd.continuousAt.tendsto.comp hs) (f0 ▸ expChart.open_target.mem_nhds one_target)
  have hn (z : A) : ∀ᶠ s in l, ‖s • z‖ < D.r :=
    ((hs.smul tendsto_const_nhds).norm).eventually_lt_const (by simpa using D.pos)
  filter_upwards [hf, hn a, hn b, hne] with s hfs hsa hsb hns
  have H : exp (g s) = f s := expChart.right_inv hfs
  simpa only [smul_smul, mul_inv_cancel₀ hns, one_smul, H] using
    (D.step hsa hsb (ha s hsa) (hb s hsb))

def tangentSpace : Submodule ℝ A where
  carrier := D.tangent
  zero_mem' := fun t _ => by simpa using D.one_mem
  add_mem' := D.tangent_add
  smul_mem' c x hx t ht := by
    change ‖t • c • x‖ < D.r at ht
    change exp (t • c • x) ∈ D.S
    rw [smul_smul] at ht ⊢
    exact hx (t * c) ht

def logCompact : Set A :=
  expChart.symm '' (D.S ∩ closure (exp '' Metric.ball (0 : A) D.r))

lemma logCompact_compact : IsCompact D.logCompact :=
  (D.compact.inter_right isClosed_closure).image_of_continuousOn
    (expChart.symm.continuousOn.mono fun _ h => D.target h.2)

lemma mem_logCompact {x : A} (h : ‖x‖ < D.r) (hx : exp x ∈ D.S) : x ∈ D.logCompact := by
  have hb : x ∈ Metric.ball (0 : A) D.r := by simpa [Metric.mem_ball, dist_zero_right]
  exact ⟨exp x, ⟨hx, subset_closure ⟨x, hb, rfl⟩⟩, expChart.left_inv (D.source hb)⟩

lemma finite : FiniteDimensional ℝ D.tangentSpace := by
  apply FiniteDimensional.of_isCompact_closedBall ℝ (half_pos D.pos) (c := (0 : D.tangentSpace))
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  apply D.logCompact_compact.of_isClosed_subset
  · have H : Subtype.val '' Metric.closedBall (0 : D.tangentSpace) (D.r / 2) =
        D.tangent ∩ Metric.closedBall (0 : A) (D.r / 2) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hx, hy⟩
        exact ⟨⟨x, hx⟩, hy, rfl⟩
    rw [H]
    exact D.tangent_closed.inter Metric.isClosed_closedBall
  · rintro _ ⟨x, hx, rfl⟩
    have hh : ‖(x : A)‖ < D.r :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) (half_lt_self D.pos)
    exact D.mem_logCompact hh (by simpa using x.property 1 (by simpa using hh))

lemma transverse {Q : Submodule ℝ A} (hQ : IsClosed (Q : Set A))
    (hcompl : Disjoint D.tangentSpace Q) :
    ∀ᶠ x : A in 𝓝 0, x ∈ Q → exp x ∈ D.S → x = 0 := by
  by_contra hn
  let B : Set A := {x | x ∈ Q ∧ exp x ∈ D.S ∧ x ≠ 0}
  let l := 𝓝[B] (0 : A)
  haveI : l.NeBot := by
    apply Filter.inf_neBot_iff.mpr
    intro s hs u hu
    have hf : ∃ᶠ x in 𝓝 (0 : A), x ∈ B := by
      exact fun he => hn (he.mono fun x hx hq hm => by
        by_contra hn
        exact hx ⟨hq, hm, hn⟩)
    obtain ⟨x, hxb, hxs⟩ := (hf.and_eventually hs).exists
    exact ⟨x, hxs, hu hxb⟩
  have hb : ∀ᶠ x in l, x ∈ B := self_mem_nhdsWithin
  have hs : Tendsto (fun x : A => ‖x‖) l (𝓝 0) := by
    simpa using continuous_norm.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := B) (a := (0 : A)))
  have hp : ∀ᶠ x in l, 0 < ‖x‖ := hb.mono fun x hx => norm_pos_iff.mpr hx.2.2
  let t := D.r / 2
  have ht : 0 < t := half_pos D.pos
  let k := fun x : A => (⌊t / ‖x‖⌋₊ : ℝ)
  let v := fun x : A => k x • x
  have hvn : Tendsto (fun x => ‖v x‖) l (𝓝 t) := by
    simpa [v, k, norm_smul, Real.norm_eq_abs] using floor_limit hs hp ht.le
  have hvc : ∀ᶠ x in l, v x ∈ D.logCompact := by
    filter_upwards [hb, hvn.eventually_lt_const (half_lt_self D.pos)] with x hx hnorm
    exact D.mem_logCompact hnorm (D.power_mem hnorm hx.2.1)
  obtain ⟨z, hz, hc⟩ := D.logCompact_compact.exists_clusterPt
    (f := Filter.map v l) (Filter.le_principal_iff.mpr hvc)
  let L := l ⊓ Filter.comap v (𝓝 z)
  haveI : L.NeBot := by
    apply Filter.inf_neBot_iff.mpr
    intro s hsl u hu
    obtain ⟨w, hw, hwu⟩ := Filter.mem_comap.mp hu
    have hfreq := (clusterPt_iff_frequently.mp hc w hw)
    change ∃ᶠ x in l, v x ∈ w at hfreq
    obtain ⟨x, hxw, hxs⟩ := (hfreq.and_eventually hsl).exists
    exact ⟨x, hxs, hwu hxw⟩
  have hv : Tendsto v L (𝓝 z) := Filter.tendsto_iff_comap.mpr inf_le_right
  have hzl : ‖z‖ = t := tendsto_nhds_unique hv.norm (hvn.mono_left inf_le_left)
  have hk : ∀ᶠ x in l, 0 < k x := by
    filter_upwards [hvn (Ioi_mem_nhds ht)] with x hx
    by_contra hn
    have hk0 : k x = 0 := le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg _)
    simp [v, hk0] at hx
  let s := fun x : A => ‖x‖ / ‖v x‖
  have hst : Tendsto s L (𝓝 0) := by
    convert (hs.mono_left (show L ≤ l from inf_le_left)).div
      (hvn.mono_left inf_le_left) ht.ne' using 1 <;> simp [s, Pi.div_def]
  have hsp : ∀ᶠ x in l, 0 < s x := by
    filter_upwards [hp, hvn (Ioi_mem_nhds ht)] with x h₁ h₂
    exact div_pos h₁ h₂
  have hsm : ∀ᶠ x in l, exp (s x • v x) ∈ D.S := by
    filter_upwards [hb, hp, hk] with x hx hxp hkx
    have he : s x * k x = 1 := by
      simp only [s, v, norm_smul, Real.norm_eq_abs, abs_of_pos hkx]
      field_simp
    simpa only [v, smul_smul, he, one_smul] using hx.2.1
  have hzT := D.tangent_limit hst (hsp.filter_mono inf_le_left) hv (hsm.filter_mono inf_le_left)
  have hzQ : z ∈ Q := hQ.mem_of_tendsto hv
    ((hb.mono fun x hx => Q.smul_mem (k x) hx.1).filter_mono inf_le_left)
  have hz0 : z = 0 := (Submodule.disjoint_def.mp hcompl) z hzT hzQ
  exact ht.ne' (by simpa [hz0] using hzl.symm)

end LocalData

section

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [WeaklyLocallyCompactSpace H]
variable (f : H →* A) (hf : Continuous f) (hi : Function.Injective f)

lemma localData_exists (hf : Continuous f) (hi : Function.Injective f) : ∃ (K : Set H) (D : LocalData A),
    IsCompact K ∧ K ∈ 𝓝 (1 : H) ∧ D.S = f '' K := by
  obtain ⟨K₀, hc₀, hn₀⟩ := exists_compact_mem_nhds (1 : H)
  let K := K₀ ∩ Inv.inv ⁻¹' K₀
  have hc : IsCompact K := hc₀.inter_right (hc₀.isClosed.preimage continuous_inv)
  have hn : K ∈ 𝓝 (1 : H) := inter_mem hn₀ (continuous_inv.continuousAt (by simpa using hn₀))
  have hk : (1 : H) ∈ K := mem_of_mem_nhds hn
  have hv : {p : H × H | p.1 * p.2 ∈ K} ∈ 𝓝 ((1 : H), (1 : H)) :=
    continuous_mul.continuousAt (by simpa using hn)
  rw [nhds_prod_eq] at hv
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hv
  obtain ⟨W, hW, ho, hw⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  have hwK : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ K :=
    fun x hx y hy => hUV (show (x, y) ∈ U ×ˢ V from ⟨(hW hx).1, (hW hy).2⟩)
  let C := f '' (K \ W)
  have hC : IsClosed C := ((hc.diff ho).image hf).isClosed
  have h1 : (1 : A) ∉ C := by
    rintro ⟨g, hg, he⟩
    exact hg.2 ((hi (he.trans f.map_one.symm)).symm ▸ hw)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (expChart.open_target.mem_nhds (one_target (A := A))) (hC.isOpen_compl.mem_nhds h1))
  have hnb : exp ⁻¹' Metric.ball (1 : A) (ε / 2) ∈ 𝓝 (0 : A) :=
    smoothExp.continuous.continuousAt (by simpa using Metric.ball_mem_nhds (1 : A) (half_pos hε))
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ((expChart (A := A)).open_source.mem_nhds zero_source) hnb)
  have hu {x : A} (hx : ‖x‖ < r) : exp x ∈ Metric.ball (1 : A) (ε / 2) :=
    (hrs (by simpa [Metric.mem_ball, dist_zero_right] using hx)).2
  have hav {x : A} {g : H} (hx : ‖x‖ < r) (hg : g ∈ K) (he : f g = exp x) : g ∈ W := by
    by_contra ng
    exact (hεs (Metric.ball_subset_ball (half_le_self hε.le) (hu hx))).2 ⟨g, ⟨hg, ng⟩, he⟩
  refine ⟨K, ⟨f '' K, hc.image hf, ⟨1, hk, f.map_one⟩, r, hr,
    fun x hx => (hrs hx).1, ?_, ?_, ?_⟩, hc, hn, rfl⟩
  · intro y hy
    have Hc : closure (exp '' Metric.ball (0 : A) r) ⊆ Metric.closedBall 1 (ε / 2) :=
      closure_minimal (fun y ⟨x, hx, he⟩ => he ▸ Metric.ball_subset_closedBall (hu (by simpa [Metric.mem_ball, dist_zero_right] using hx)))
        Metric.isClosed_closedBall
    exact (hεs (Metric.closedBall_subset_ball (half_lt_self hε) (Hc hy))).1
  · rintro x y hx hy ⟨g, hg, eg⟩ ⟨h, hh, eh⟩
    exact ⟨g * h, hwK g (hav hx hg eg) h (hav hy hh eh), by rw [map_mul, eg, eh]⟩
  · rintro x ⟨g, hg, he⟩
    refine ⟨g⁻¹, ⟨hg.2, by simpa using hg.1⟩, ?_⟩
    have h₁ : f g⁻¹ * exp x = 1 := by rw [← he, ← map_mul, inv_mul_cancel, map_one]
    have h₂ : exp x * exp (-x) = 1 := by
      rw [← exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]
    calc
      f g⁻¹ = f g⁻¹ * (exp x * exp (-x)) := by rw [h₂, mul_one]
      _ = exp (-x) := by rw [← mul_assoc, h₁, one_mul]

end

lemma log_smoothAt : ContDiffAt ℝ ⊤ (expChart (A := A)).symm 1 := by
  have hh := ContDiffAt.to_localInverse ((smoothExp (A := A)).contDiffAt (x := 0))
    (f' := ContinuousLinearEquiv.refl ℝ A) hasFDerivAt_exp_zero (by simp)
  rw [exp_zero] at hh
  exact hh

section

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [WeaklyLocallyCompactSpace H]
variable (f : H →* A) (hf : Continuous f) (hi : Function.Injective f)

lemma split_exp (D : LocalData A) {Q : Submodule ℝ A} (hQ : IsClosed (Q : Set A))
    (hcompl : Disjoint D.tangentSpace Q)
    (L : (D.tangentSpace × Q) ≃L[ℝ] A)
    (hL : ∀ x, L x = (x.1 : A) + (x.2 : A)) :
    ∀ᶠ y : A in 𝓝 1, y ∈ D.S → ∃ x : D.tangentSpace, y = exp (x : A) ∧ ‖(x : A)‖ < D.r := by
  letI : CompleteSpace D.tangentSpace := D.tangent_closed.completeSpace_coe
  letI : CompleteSpace Q := hQ.completeSpace_coe
  let F : D.tangentSpace × Q → A := fun x => exp (x.1 : A) * exp (x.2 : A)
  have f0 : F 0 = 1 := by simp [F]
  have hF : ContDiff ℝ ⊤ F :=
    (smoothExp.comp (D.tangentSpace.subtypeL.contDiff.comp contDiff_fst)).mul
      (smoothExp.comp (Q.subtypeL.contDiff.comp contDiff_snd))
  have hd : HasFDerivAt F (L : _ →L[ℝ] A) 0 := by
    have d₁ := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).comp
      (0 : D.tangentSpace × Q) (D.tangentSpace.subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt
    have d₂ := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).comp
      (0 : D.tangentSpace × Q) (Q.subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt
    change HasFDerivAt (fun x : D.tangentSpace × Q => exp (x.1 : A)) _ 0 at d₁
    change HasFDerivAt (fun x : D.tangentSpace × Q => exp (x.2 : A)) _ 0 at d₂
    have hh := HasFDerivAt.mul' (𝕜 := ℝ) d₁ d₂
    change HasFDerivAt F _ 0 at hh
    convert hh using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro x
    simp [hL, add_comm]
  let e := hF.contDiffAt.toOpenPartialHomeomorph F hd (by simp)
  have e0 : (0 : D.tangentSpace × Q) ∈ e.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have ea : ∀ x, e x = F x := fun x => rfl
  have e1 : (1 : A) ∈ e.target := f0 ▸ e.map_source e0
  have es : e.symm 1 = 0 := f0 ▸ e.left_inv e0
  have hce := (e.continuousAt_symm e1).tendsto
  rw [es] at hce
  have h₁ : ∀ᶠ y in 𝓝 (1 : A), ‖((e.symm y).1 : A)‖ < D.r :=
    ((D.tangentSpace.subtypeL.continuous.comp continuous_fst).continuousAt.tendsto.comp hce).norm.eventually_lt_const
      (by simpa using D.pos)
  have h₂ : ∀ᶠ y in 𝓝 (1 : A), ((e.symm y).2 : A) ∈ Q →
      exp ((e.symm y).2 : A) ∈ D.S → ((e.symm y).2 : A) = 0 :=
    by
      have hh := (Q.subtypeL.continuous.comp continuous_snd).continuousAt.tendsto.comp hce
      have hv : Tendsto (fun y => ((e.symm y).2 : A)) (𝓝 (1 : A)) (𝓝 0) := by
        simpa [Function.comp_def] using hh
      exact (D.transverse hQ hcompl).filter_mono hv
  have h₃ : ∀ᶠ y in 𝓝 (1 : A), ‖(expChart (A := A)).symm y‖ < D.r := by
    have h := (expChart.continuousAt_symm (one_target (A := A))).tendsto.norm
    rw [log_one, norm_zero] at h
    exact h.eventually_lt_const D.pos
  filter_upwards [h₁, h₂, h₃, e.open_target.mem_nhds e1,
    expChart.open_target.mem_nhds (one_target (A := A))] with y hy₁ hy₂ hy₃ he hlog hy
  let x := (e.symm y).1
  let z := (e.symm y).2
  have hyf : exp (x : A) * exp (z : A) = y := e.right_inv he
  have hylog : exp (expChart.symm y) = y := expChart.right_inv hlog
  have hneg : exp (-(x : A)) ∈ D.S := by
    simpa using x.property (-1) (by simpa using hy₁)
  have hz : exp (z : A) ∈ D.S := by
    have hh := D.step (x := -(x : A)) (y := expChart.symm y) (by simpa using hy₁)
      hy₃ hneg (by rw [hylog]; exact hy)
    rw [hylog, ← hyf, ← mul_assoc, ← exp_add_of_commute (Commute.refl (x : A)).neg_left,
      neg_add_cancel, exp_zero, one_mul] at hh
    exact hh
  have hz0 : (z : A) = 0 := hy₂ z.property hz
  rw [hz0, exp_zero, mul_one] at hyf
  exact ⟨x, hyf.symm, hy₁⟩

end

section

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [WeaklyLocallyCompactSpace H]

lemma chart_exists (f : H →* A) (hf : Continuous f) (hi : Function.Injective f) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n)))
      (j : EuclideanSpace ℝ (Fin n) →L[ℝ] A)
      (ψ : A → EuclideanSpace ℝ (Fin n)),
      (1 : H) ∈ e.source ∧
      (∀ g ∈ e.source, e g = ψ (f g) ∧ ContDiffAt ℝ ⊤ ψ (f g)) ∧
      (∀ x ∈ e.target, f (e.symm x) = exp (j x)) := by
  classical
  obtain ⟨K, D, hK, hKn, hS⟩ := localData_exists f hf hi
  letI := D.finite
  obtain ⟨Q, hQ⟩ := (Submodule.ClosedComplemented.of_finiteDimensional D.tangentSpace).exists_isTopCompl
  let L := D.tangentSpace.prodEquivOfIsTopCompl Q hQ
  let n := Module.finrank ℝ D.tangentSpace
  let E := EuclideanSpace ℝ (Fin n)
  let c : D.tangentSpace ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E, n, finrank_euclideanSpace])
  let j : E →L[ℝ] A := D.tangentSpace.subtypeL.comp (c.symm : E →L[ℝ] D.tangentSpace)
  let p : A →L[ℝ] E := (c : D.tangentSpace →L[ℝ] E).comp
    ((ContinuousLinearMap.fst ℝ D.tangentSpace Q).comp (L.symm : A →L[ℝ] _))
  have p_sub (x : D.tangentSpace) : p (x : A) = c x := by
    have H : L (x, 0) = (x : A) := by simp [L, Submodule.prodEquivOfIsTopCompl_apply]
    have H' : L.symm (x : A) = (x, 0) := by rw [← H, L.symm_apply_apply]
    change c (L.symm (x : A)).1 = c x
    rw [H']
  let ψ : A → E := p ∘ expChart.symm
  have ψ_exp (x : D.tangentSpace) (hx : ‖(x : A)‖ < D.r) : ψ (exp (x : A)) = c x := by
    have H := expChart.left_inv (D.source (a := (x : A)) (by simpa [Metric.mem_ball, dist_zero_right]))
    change expChart.symm (exp (x : A)) = (x : A) at H
    exact (congrArg p H).trans (p_sub x)
  obtain ⟨N, hN, hψ⟩ := (p.contDiff.contDiffAt.comp (1 : A) log_smoothAt :
    ContDiffAt ℝ ⊤ ψ 1).contDiffOn le_rfl (by simp)
  obtain ⟨O, hON, hOo, hO⟩ := mem_nhds_iff.mp hN
  have hψO : ∀ y ∈ O, ContDiffAt ℝ ⊤ ψ y :=
    fun y hy => (hψ.mono hON).contDiffAt (hOo.mem_nhds hy)
  have hevent := split_exp D hQ.symm.isClosed hQ.isCompl.disjoint L
    (Submodule.prodEquivOfIsTopCompl_apply hQ)
  have hfn : Tendsto f (𝓝 (1 : H)) (𝓝 (1 : A)) := by simpa using (hf.continuousAt (x := (1 : H))).tendsto
  have hUevent : {g : H | f g ∈ O ∧ f g = exp (j (ψ (f g)))} ∈ 𝓝 (1 : H) := by
    filter_upwards [hKn, hfn (hOo.mem_nhds hO), hevent.filter_mono hfn] with g hg hgo hh
    obtain ⟨x, hx, hr⟩ := hh (hS.symm ▸ (show f g ∈ f '' K from ⟨g, hg, rfl⟩))
    refine ⟨hgo, ?_⟩
    rw [hx, ψ_exp x hr]
    change exp (x : A) = exp (↑(c.symm (c x)) : A)
    rw [c.symm_apply_apply]
  obtain ⟨U, hU, hUo, hU1⟩ := mem_nhds_iff.mp hUevent
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K → A := fun x => f x
  have hF : Continuous F := hf.comp continuous_subtype_val
  have hFi : Function.Injective F := fun _ _ h => Subtype.ext (hi h)
  let h := (hF.isClosedEmbedding hFi).isEmbedding.toHomeomorph
  have hrange : Set.range F = D.S := by
    rw [hS]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let J : A → H := fun y => if hy : y ∈ Set.range F then (h.symm ⟨y, hy⟩ : H) else 1
  have hJ : ∀ y ∈ D.S, f (J y) = y := by
    intro y hy
    have hy' : y ∈ Set.range F := hrange.symm ▸ hy
    dsimp [J]
    rw [dif_pos hy']
    exact congrArg Subtype.val (h.apply_symm_apply ⟨y, hy'⟩)
  have hJc : ContinuousOn J D.S := by
    rw [← hrange, continuousOn_iff_continuous_restrict]
    have hc : Continuous (fun x : Set.range F => (h.symm x : H)) :=
      continuous_subtype_val.comp h.symm.continuous
    convert hc using 1
    ext x
    change J x = _
    exact dif_pos x.property
  let B : Set E := {x | ‖j x‖ < D.r}
  let G : E → H := J ∘ exp ∘ j
  have Bopen : IsOpen B := isOpen_lt j.continuous.norm continuous_const
  have B0 : (0 : E) ∈ B := by simpa [B] using D.pos
  have hm (x : E) (hx : x ∈ B) : exp (j x) ∈ D.S := by
    have hh := (c.symm x).property 1 (by change ‖j x‖ < D.r at hx; simpa [j] using hx)
    simpa [j] using hh
  have hGc : ContinuousOn G B :=
    hJc.comp (smoothExp.continuous.comp j.continuous).continuousOn hm
  let V := B ∩ G ⁻¹' U
  have hVo : IsOpen V := hGc.isOpen_inter_preimage Bopen hUo
  have hG0 : G 0 = 1 := hi (by simpa [G, map_one] using hJ (exp (j 0)) (hm 0 B0))
  have hV0 : (0 : E) ∈ V := ⟨B0, by simpa using hG0.symm ▸ hU1⟩
  let P : H → E := ψ ∘ f
  have hPc : ContinuousOn P U :=
    (hψ.mono hON).continuousOn.comp hf.continuousOn (fun g hg => (hU hg).1)
  have hp0 : P 1 = 0 := by simp [P, ψ, log_one]
  let W := U ∩ P ⁻¹' V
  have hWo : IsOpen W := hPc.isOpen_inter_preimage hUo hVo
  have hPG (x : E) (hx : x ∈ B) : P (G x) = x := by
    have H : f (G x) = exp (j x) := hJ _ (hm x hx)
    unfold P
    rw [Function.comp_apply, H]
    change ψ (exp (↑(c.symm x) : A)) = x
    exact (ψ_exp (c.symm x) (show ‖j x‖ < D.r from hx)).trans (c.apply_symm_apply x)
  let e : OpenPartialHomeomorph H E :=
    { toFun := P
      invFun := G
      source := W
      target := V
      map_source' := fun _ hx => hx.2
      map_target' := fun _ hx => ⟨hx.2, by rw [mem_preimage, hPG _ hx.1]; exact hx⟩
      left_inv' := fun _ hx => hi ((hJ _ (hm _ hx.2.1)).trans (hU hx.1).2.symm)
      right_inv' := fun _ hx => hPG _ hx.1
      continuousOn_toFun := hPc.mono inter_subset_left
      continuousOn_invFun := hGc.mono inter_subset_left
      open_source := hWo
      open_target := hVo }
  exact ⟨n, e, j, ψ, ⟨hU1, by simpa [hp0] using hV0⟩,
    fun g hg => ⟨rfl, hψO _ (hU hg.1).1⟩, fun x hx => hJ _ (hm _ hx.1)⟩

end

section

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [WeaklyLocallyCompactSpace H]

lemma map_inv_exp (f : H →* A) {x : H} {a : A} (h : f x = exp a) :
    f x⁻¹ = exp (-a) := by
  have h₁ : f x⁻¹ * exp a = 1 := by rw [← h, ← map_mul, inv_mul_cancel, map_one]
  have h₂ : exp a * exp (-a) = 1 := by
    rw [← exp_add_of_commute (Commute.refl a).neg_right, add_neg_cancel, exp_zero]
  calc
    f x⁻¹ = f x⁻¹ * (exp a * exp (-a)) := by rw [h₂, mul_one]
    _ = exp (-a) := by rw [← mul_assoc, h₁, one_mul]

lemma lie_exists (f : H →* A) (hf : Continuous f) (hi : Function.Injective f) :
    ∃ (n : ℕ) (atlas : ChartedSpace (EuclideanSpace ℝ (Fin n)) H),
      letI := atlas
      LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ⊤ H := by
  obtain ⟨n, e, j, ψ, h1, he, hj⟩ := chart_exists f hf hi
  let E := EuclideanSpace ℝ (Fin n)
  let c : H → OpenPartialHomeomorph H E := fun g =>
    (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans e
  have ca (g x : H) : c g x = e (g⁻¹ * x) := rfl
  have cs (g : H) (x : E) : (c g).symm x = g * e.symm x := by
    change ((Homeomorph.mulLeft g⁻¹).symm) (e.symm x) = _
    rw [Homeomorph.mulLeft_symm, inv_inv]
    rfl
  have csource (g x : H) : x ∈ (c g).source ↔ g⁻¹ * x ∈ e.source := by
    change x ∈ (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.source ∩ _ ↔ _
    simp
  have ctarget (g : H) (x : E) : x ∈ (c g).target ↔ x ∈ e.target := by
    change x ∈ e.target ∩ _ ↔ _
    simp
  let atlas : ChartedSpace E H :=
    ⟨Set.range c, c, fun g => (csource g g).2 (by simpa using h1), fun g => ⟨g, rfl⟩⟩
  letI := atlas
  let I := modelWithCornersSelf ℝ E
  have extc (g : H) : extChartAt I g = (c g).toPartialEquiv := by
    apply PartialEquiv.ext
    · intro x
      rfl
    · intro x
      rfl
    · simp [extChartAt, I, atlas] <;> rfl
  have esmooth (g x : H) (hx : x ∈ (c g).source) :
      c g x = ψ (f g⁻¹ * f x) ∧ ContDiffAt ℝ ⊤ ψ (f g⁻¹ * f x) := by
    simpa only [ca, map_mul] using he _ ((csource g x).mp hx)
  have epow (g : H) (x : E) (hx : x ∈ (c g).target) :
      f ((c g).symm x) = f g * exp (j x) := by
    rw [cs, map_mul, hj _ ((ctarget g x).mp hx)]
  have hs : ContDiff ℝ ⊤ (fun x : E => exp (j x)) := smoothExp.comp j.contDiff
  have hn : ContDiff ℝ ⊤ (fun x : E => exp (-j x)) := smoothExp.comp j.contDiff.neg
  haveI : IsManifold I ⊤ H := by
    apply isManifold_of_contDiffOn
    intro a b ha hb
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    let V := (c x).target ∩ (c x).symm ⁻¹' (c y).source
    change ContDiffOn ℝ ⊤ (fun z => c y ((c x).symm z)) (V ∩ range (id : E → E))
    simp only [Set.range_id, inter_univ]
    let R : E → A := fun z => f y⁻¹ * (f x * exp (j z))
    have hr : ContDiff ℝ ⊤ R := contDiff_const.mul (contDiff_const.mul hs)
    have hR (z : E) (hz : z ∈ V) : f y⁻¹ * f ((c x).symm z) = R z := by
      rw [epow _ _ hz.1]
    have hcomp (z : E) (hz : z ∈ V) := esmooth y ((c x).symm z) hz.2
    have hc : ContDiffOn ℝ ⊤ (ψ ∘ R) V := by
      intro z hz
      have hh := (hcomp z hz).2
      rw [hR z hz] at hh
      exact (hh.comp z hr.contDiffAt).contDiffWithinAt
    exact hc.congr (fun z hz => (hcomp z hz).1.trans (congrArg ψ (hR z hz)))
  letI : ContMDiffMul I ⊤ H := by
    constructor
    apply contMDiff_iff.mpr
    refine ⟨continuous_mul, ?_⟩
    intro x y
    rw [extChartAt_prod, extc, extc, extc]
    let V : Set (E × E) := ((c x.1).target ×ˢ (c x.2).target) ∩
      {z | (c x.1).symm z.1 * (c x.2).symm z.2 ∈ (c y).source}
    change ContDiffOn ℝ ⊤
      (fun z : E × E => c y ((c x.1).symm z.1 * (c x.2).symm z.2)) V
    let R : E × E → A := fun z => f y⁻¹ * ((f x.1 * exp (j z.1)) * (f x.2 * exp (j z.2)))
    have hr : ContDiff ℝ ⊤ R := contDiff_const.mul
      ((contDiff_const.mul (hs.comp contDiff_fst)).mul (contDiff_const.mul (hs.comp contDiff_snd)))
    have hR (z : E × E) (hz : z ∈ V) :
        f y⁻¹ * f ((c x.1).symm z.1 * (c x.2).symm z.2) = R z := by
      rw [map_mul, epow _ _ hz.1.1, epow _ _ hz.1.2]
    have hcomp (z : E × E) (hz : z ∈ V) := esmooth y _ hz.2
    have hc : ContDiffOn ℝ ⊤ (ψ ∘ R) V := by
      intro z hz
      have hh := (hcomp z hz).2
      rw [hR z hz] at hh
      exact (hh.comp z hr.contDiffAt).contDiffWithinAt
    exact hc.congr (fun z hz => (hcomp z hz).1.trans (congrArg ψ (hR z hz)))
  refine ⟨n, atlas, ⟨?_⟩⟩
  apply contMDiff_iff.mpr
  refine ⟨continuous_inv, ?_⟩
  intro x y
  rw [extc, extc]
  let V : Set E := (c x).target ∩ {z | ((c x).symm z)⁻¹ ∈ (c y).source}
  change ContDiffOn ℝ ⊤ (fun z => c y (((c x).symm z)⁻¹)) V
  let R : E → A := fun z => f y⁻¹ * (exp (-j z) * f x⁻¹)
  have hr : ContDiff ℝ ⊤ R := contDiff_const.mul (hn.mul contDiff_const)
  have hR (z : E) (hz : z ∈ V) : f y⁻¹ * f (((c x).symm z)⁻¹) = R z := by
    rw [cs, mul_inv_rev, map_mul, map_inv_exp f (hj _ ((ctarget x z).mp hz.1))]
  have hcomp (z : E) (hz : z ∈ V) := esmooth y _ hz.2
  have hc : ContDiffOn ℝ ⊤ (ψ ∘ R) V := by
    intro z hz
    have hh := (hcomp z hz).2
    rw [hR z hz] at hh
    exact (hh.comp z hr.contDiffAt).contDiffWithinAt
  exact hc.congr (fun z hz => (hcomp z hz).1.trans (congrArg ψ (hR z hz)))

end

end NormRep

theorem OMA.solution : type_of% @OMA.S_mo_449751.main := by
  intro G _ _ _ _ _ X _ _ _ φ hφ
  let A := X →L[ℂ] X
  letI : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let H := G ⧸ φ.ker
  let f : H →* A := (Submonoid.subtype (unitary A)).comp (QuotientGroup.kerLift φ)
  have hi : Function.Injective f :=
    Subtype.val_injective.comp (QuotientGroup.kerLift_injective φ)
  have hq : IsOpenQuotientMap (QuotientGroup.mk : G → H) := QuotientGroup.isOpenQuotientMap_mk
  have hf : Continuous f := by
    apply hq.isQuotientMap.continuous_iff.mpr
    exact hφ
  letI : T2Space H := T2Space.of_injective_continuous hi hf
  letI : LocallyCompactSpace H := hq.locallyCompactSpace
  refine ⟨inferInstance, ?_⟩
  obtain ⟨n, atlas, h⟩ := NormRep.lie_exists f hf hi
  letI := atlas
  letI := h
  exact ⟨n, atlas, LieGroup.of_le le_top⟩
