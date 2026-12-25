import OMAStatements.S_mo_396212
import Mathlib

open OMA.S_mo_396212 InnerProductSpace Metric
open scoped Laplacian

namespace Aux396212

/-! ### The cokernel -/

lemma summ_of_le {a b : ℕ → ℕ → ℂ} {C : ℝ} (hb : IsLocalClass b)
    (h : ∀ i j, ‖a i j‖ ≤ C * ‖b i j‖) : IsLocalClass a := fun r hr => by
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) ((hb r hr).mul_left C)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h p.1 p.2) (by positivity)

lemma solve {m : ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hm : ∀ i j, δ ≤ ‖1 - m i j‖) {b : ℕ → ℕ → ℂ}
    (hb : IsLocalClass b) : ∃! a, IsLocalClass a ∧ ∀ i j, a i j - m i j * a i j = b i j := by
  have hne : ∀ i j, 1 - m i j ≠ 0 := fun i j h => by
    have := hm i j
    rw [h, norm_zero] at this
    linarith
  refine ⟨fun i j => (1 - m i j)⁻¹ * b i j, ⟨summ_of_le (C := δ⁻¹) hb fun i j => ?_, fun i j => ?_⟩,
    fun a ha => ?_⟩
  · rw [norm_mul, norm_inv]
    gcongr
    exact hm i j
  · have := hne i j
    field_simp
  · funext i j
    have := hne i j
    have h2 := ha.2 i j
    field_simp
    linear_combination h2

lemma pow_big {c : ℂ} (hc : 1 < ‖c‖) (n : ℕ) : ‖c‖ ≤ ‖c ^ (n + 3)‖ := by
  rw [norm_pow]
  calc ‖c‖ = ‖c‖ ^ 1 := (pow_one _).symm
    _ ≤ ‖c‖ ^ (n + 3) := pow_le_pow_right₀ hc.le (by omega)

/-! ### Failure of the lemma -/

lemma rho_smul {c : ℂ} (hc : c ≠ 0) {p : ℂ × ℂ} (hp : p ≠ 0) :
    rho (c • p) = Real.log (‖c‖ ^ 2) + rho p := by
  have h1 : 0 < ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    by_contra h
    have h2 : ‖p.1‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    have h3 : ‖p.2‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    exact hp (Prod.ext (norm_eq_zero.1 h2) (norm_eq_zero.1 h3))
  have h2 : ‖c‖ ^ 2 ≠ 0 := by positivity
  rw [rho, rho, ← Real.log_mul h2 h1.ne']
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul]
  ring

lemma drho_inv {c : ℂ} (hc : c ≠ 0) {p : ℂ × ℂ} (hp : p ≠ 0) (v : ℂ × ℂ) :
    fderiv ℝ rho (c • p) (c • v) = fderiv ℝ rho p v := by
  let e : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have he : ∀ q, e q = c • q := fun q => rfl
  have h1 : fderiv ℝ (rho ∘ e) p = (fderiv ℝ rho (e p)).comp (e : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) :=
    e.comp_right_fderiv
  have h2 : rho ∘ e =ᶠ[nhds p] fun q => Real.log (‖c‖ ^ 2) + rho q := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show p ∈ ({0}ᶜ : Set (ℂ × ℂ)) from hp)] with q hq
    exact rho_smul hc hq
  rw [h2.fderiv_eq, fderiv_const_add] at h1
  rw [h1]
  rfl

lemma bounded {c : ℂ} (hc : 1 < ‖c‖) {u : ℂ × ℂ → ℂ} (hu : ContinuousOn u {0}ᶜ)
    (hinv : ∀ p, p ≠ 0 → u (c • p) = u p) : ∃ C : ℝ, ∀ p, p ≠ 0 → ‖u p‖ ≤ C := by
  have hc0 : c ≠ 0 := by rintro rfl; rw [norm_zero] at hc; linarith
  have hK : IsCompact (closedBall (0 : ℂ × ℂ) ‖c‖ \ ball 0 1) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hu.mono fun p hp h0 => hp.2 (by
    rw [Set.mem_singleton_iff] at h0
    rw [h0]
    exact mem_ball_self one_pos))
  have hz : ∀ (k : ℕ) p, p ≠ 0 → u (c ^ k • p) = u p := by
    intro k
    induction k with
    | zero => intro p _; simp
    | succ k ih =>
      intro p hp
      rw [pow_succ', mul_smul, hinv _ (smul_ne_zero (pow_ne_zero k hc0) hp), ih p hp]
  refine ⟨C, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 hp) hc
  have hcn : 0 < ‖c‖ := by linarith
  have key : ∃ q : ℂ × ℂ, q ≠ 0 ∧ u q = u p ∧ 1 ≤ ‖q‖ ∧ ‖q‖ ≤ ‖c‖ := by
    have hq : ∀ m : ℤ, ‖c ^ m • p‖ = ‖c‖ ^ m * ‖p‖ := fun m => by rw [norm_smul, norm_zpow]
    refine ⟨c ^ (-n) • p, smul_ne_zero (zpow_ne_zero _ hc0) hp, ?_, ?_, ?_⟩
    · rcases Int.eq_nat_or_neg n with ⟨k, hk | hk⟩
      · rw [← hz k _ (smul_ne_zero (zpow_ne_zero _ hc0) hp), smul_smul, ← zpow_natCast, ← hk,
          ← zpow_add₀ hc0, add_neg_cancel, zpow_zero, one_smul]
      · rw [hk, neg_neg, zpow_natCast, hz k p hp]
    · rw [hq, zpow_neg, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
      exact hn.1
    · rw [hq, zpow_neg, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
      have := hn.2
      rw [zpow_add_one₀ hcn.ne'] at this
      linarith
  obtain ⟨q, hq0, hq1, hq2, hq3⟩ := key
  rw [← hq1]
  refine hC q ⟨by simpa using hq3, by simpa using hq2⟩

lemma lap_translate (f : ℂ → ℝ) (a : ℂ) : Δ (fun ζ => f (a + ζ)) 0 = Δ f a := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_comp_add_left, add_zero]

lemma no_potential {c : ℂ} (hc : 1 < ‖c‖) : ¬ ∃ u : ℂ × ℂ → ℂ, ContDiffOn ℝ 2 u {0}ᶜ ∧
    (∀ p, p ≠ 0 → u (c • p) = u p) ∧
    ∀ p, p ≠ 0 → ∀ v, levi u p v = levi (fun q => (rho q : ℂ)) p v := by
  rintro ⟨u, hu, hinv, hlevi⟩
  obtain ⟨C, hC⟩ := bounded hc hu.continuousOn hinv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ((1 : ℂ), (0 : ℂ)) (by simp))
  -- the restriction to the line `w = ε`
  have key : ∀ ε : ℝ, 0 < ε → -C - Real.log (ε ^ 2) ≤ C := by
    intro ε hε
    have hne : ∀ ζ : ℂ, ((ζ, (ε : ℂ)) : ℂ × ℂ) ≠ 0 := fun ζ h => by
      have : (ε : ℂ) = 0 := congrArg Prod.snd h
      exact hε.ne' (by exact_mod_cast this)
    let f : ℂ → ℂ := fun ζ => u (ζ, (ε : ℂ))
    let r : ℂ → ℝ := fun ζ => rho (ζ, (ε : ℂ))
    have hline : ContDiff ℝ 2 fun ζ : ℂ => ((ζ, (ε : ℂ)) : ℂ × ℂ) := contDiff_id.prodMk contDiff_const
    have hf : ContDiff ℝ 2 f := by
      rw [← contDiffOn_univ]
      exact hu.comp hline.contDiffOn fun ζ _ => hne ζ
    have hr : ContDiff ℝ 2 r := by
      have h1 : ContDiff ℝ 2 fun ζ : ℂ => ‖ζ‖ ^ 2 + ‖(ε : ℂ)‖ ^ 2 :=
        (contDiff_norm_sq ℝ).add contDiff_const
      refine h1.log fun ζ => ?_
      have : 0 < ‖(ε : ℂ)‖ := norm_pos_iff.2 (by exact_mod_cast hε.ne')
      positivity
    have hlap : ∀ ζ, Δ (fun ζ => (f ζ).re) ζ = Δ r ζ := by
      intro a
      have h1 := hlevi (a, (ε : ℂ)) (hne a) ((1 : ℂ), (0 : ℂ))
      have h2 : ∀ ζ : ℂ, ((a, (ε : ℂ)) : ℂ × ℂ) + ζ • ((1 : ℂ), (0 : ℂ)) = (a + ζ, (ε : ℂ)) := by
        intro ζ; simp
      simp only [levi, h2] at h1
      have h3 : Δ (fun ζ => f (a + ζ)) 0 = Δ (fun ζ => ((r (a + ζ) : ℝ) : ℂ)) 0 := h1
      have hshift : ContDiff ℝ 2 fun ζ : ℂ => a + ζ := contDiff_const.add contDiff_id
      have h4 : Δ (Complex.reCLM ∘ fun ζ => f (a + ζ)) 0 = _ :=
        (hf.comp hshift).contDiffAt.laplacian_CLM_comp_left (l := Complex.reCLM)
      have h5 : Δ (Complex.reCLM ∘ fun ζ => ((r (a + ζ) : ℝ) : ℂ)) 0 = _ :=
        (Complex.ofRealCLM.contDiff.comp (hr.comp hshift)).contDiffAt.laplacian_CLM_comp_left
          (l := Complex.reCLM)
      rw [← lap_translate (fun ζ => (f ζ).re) a, ← lap_translate r a]
      have h6 : (Complex.reCLM ∘ fun ζ => f (a + ζ)) = fun ζ => (f (a + ζ)).re := rfl
      have h7 : (Complex.reCLM ∘ fun ζ => ((r (a + ζ) : ℝ) : ℂ)) = fun ζ => r (a + ζ) := by
        funext ζ; simp
      rw [h6] at h4
      rw [h7] at h5
      rw [h4, h5]
      simp only [Function.comp]
      exact congrArg _ h3
    let g : ℂ → ℝ := (fun ζ => (f ζ).re) - r
    have hre : ContDiff ℝ 2 fun ζ => (f ζ).re := Complex.reCLM.contDiff.comp hf
    have hg : ContDiff ℝ 2 g := hre.sub hr
    have hharm : HarmonicOnNhd g (closedBall 0 |1|) := fun ζ _ => by
      refine ⟨hg.contDiffAt, Filter.Eventually.of_forall fun z => ?_⟩
      change Δ g z = 0
      rw [show g = (fun ζ => (f ζ).re) - r from rfl, hre.contDiffAt.laplacian_sub hr.contDiffAt,
        hlap, sub_self]
    have hmean := hharm.circleAverage_eq
    have hle : Real.circleAverage g 0 1 ≤ C := by
      refine Real.circleAverage_mono_on_of_le_circle hg.continuous.continuousOn.circleIntegrable'
        fun ζ hζ => ?_
      have h1 : ‖ζ‖ = 1 := by simpa using hζ
      have h2 : (f ζ).re ≤ C := (Complex.re_le_norm _).trans (hC _ (hne ζ))
      have h3 : 0 ≤ r ζ := by
        refine Real.log_nonneg ?_
        simp only [h1]
        nlinarith [sq_nonneg ‖(ε : ℂ)‖]
      change (f ζ).re - r ζ ≤ C
      linarith
    rw [hmean] at hle
    have h1 : -C ≤ (f 0).re := by
      have := (Complex.abs_re_le_norm (f 0)).trans (hC _ (hne 0))
      linarith [(abs_le.1 this).1]
    have h2 : r 0 = Real.log (ε ^ 2) := by
      simp [r, rho, abs_of_pos hε]
    have h3 : (f 0).re - r 0 ≤ C := hle
    rw [h2] at h3
    linarith
  have h1 := key (Real.exp (-(C + 1))) (Real.exp_pos _)
  rw [Real.log_pow, Real.log_exp] at h1
  push_cast at h1
  linarith

/-! ### Nilpotent Lie algebras -/

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- The bracket as an alternating map. -/
noncomputable def brAlt : V [⋀^Fin 2]→ₗ[ℂ] Free2 V :=
  (LinearMap.inr ℂ V (⋀[ℂ]^2 V)).compAlternatingMap (exteriorPower.ιMulti ℂ 2)

lemma brAlt_apply (x y : Free2 V) : brAlt ![x.1, y.1] = Free2.br x y := rfl

lemma br_congr {x x' y y' : Free2 V} (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    Free2.br x y = Free2.br x' y' := by
  rw [Free2.br, Free2.br, hx, hy]

lemma br_smul (t : ℂ) (x y : Free2 V) : Free2.br (t • x) (t • y) = t ^ 2 • Free2.br x y := by
  rw [← brAlt_apply, ← brAlt_apply]
  have h1 : ![(t • x).1, (t • y).1] = fun i => (fun _ : Fin 2 => t) i • ![x.1, y.1] i := by
    funext i; fin_cases i <;> rfl
  rw [h1, AlternatingMap.map_smul_univ]
  simp

lemma br_self (x : Free2 V) : Free2.br x x = 0 := by
  rw [← brAlt_apply]
  exact AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)

lemma br_br (x y z : Free2 V) : Free2.br (Free2.br x y) z = 0 := by
  rw [← brAlt_apply]
  exact AlternatingMap.map_coord_zero _ (i := 0) rfl

lemma unobstructed (ψ : Free2 V' →ₗ[ℂ] Free2 V) (hψ : ∀ x y, ψ (Free2.br x y) = 0) :
    ∃ χ : Free2 V' →ₗ[ℂ] Free2 V, ∀ t : ℂ, MaurerCartan (t • ψ + t ^ 2 • χ) := by
  let p : Free2 V →ₗ[ℂ] V := LinearMap.fst ℂ V (⋀[ℂ]^2 V)
  let ψ0 : V' →ₗ[ℂ] V := p ∘ₗ ψ ∘ₗ LinearMap.inl ℂ V' (⋀[ℂ]^2 V')
  let F : V' [⋀^Fin 2]→ₗ[ℂ] Free2 V := brAlt.compLinearMap ψ0
  let G : ⋀[ℂ]^2 V' →ₗ[ℂ] Free2 V := exteriorPower.alternatingMapLinearEquiv F
  let χ : Free2 V' →ₗ[ℂ] Free2 V := G ∘ₗ LinearMap.snd ℂ V' (⋀[ℂ]^2 V')
  have hψ2 : ∀ a : ⋀[ℂ]^2 V', ψ ((0 : V'), a) = 0 := by
    have : ψ ∘ₗ LinearMap.inr ℂ V' (⋀[ℂ]^2 V') = 0 := by
      refine exteriorPower.linearMap_ext ?_
      ext v
      have h1 := hψ (v 0, 0) (v 1, 0)
      have h2 : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
      have h3 : ψ ((0 : V'), exteriorPower.ιMulti ℂ 2 ![v 0, v 1]) = 0 := h1
      rw [h2] at h3
      exact h3
    exact fun a => LinearMap.congr_fun this a
  have hψ1 : ∀ x : Free2 V', (ψ x).1 = ψ0 x.1 := by
    intro x
    have h1 : x = ((x.1, 0) : Free2 V') + ((0, x.2) : Free2 V') :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    have h2 : ψ x = ψ ((x.1, 0) : Free2 V') := by
      refine (congrArg ψ h1).trans ((map_add ψ ((x.1, 0) : Free2 V') ((0, x.2) : Free2 V')).trans ?_)
      exact (congrArg (ψ ((x.1, 0) : Free2 V') + ·) (hψ2 x.2)).trans (add_zero _)
    rw [h2]
    rfl
  have hχ : ∀ x y : Free2 V', χ (Free2.br x y) = Free2.br (ψ x) (ψ y) := by
    intro x y
    change G (exteriorPower.ιMulti ℂ 2 ![x.1, y.1]) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, ← brAlt_apply, hψ1, hψ1]
    change brAlt (fun i => ψ0 (![x.1, y.1] i)) = _
    congr 1
    funext i; fin_cases i <;> rfl
  have hχ1 : ∀ x : Free2 V', (χ x).1 = 0 := by
    have : p ∘ₗ G = 0 := by
      refine exteriorPower.linearMap_ext ?_
      ext v
      change p (G (exteriorPower.ιMulti ℂ 2 v)) = 0
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      rfl
    exact fun x => LinearMap.congr_fun this x.2
  refine ⟨χ, fun t x y => ?_⟩
  have h1 : ∀ x : Free2 V', ((t • ψ + t ^ 2 • χ) x).1 = (t • ψ x).1 := by
    intro x
    change t • (ψ x).1 + t ^ 2 • (χ x).1 = t • (ψ x).1
    rw [hχ1, smul_zero, add_zero]
  rw [br_congr (h1 x) (h1 y), br_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hψ, hχ, smul_zero, zero_add]

lemma not_closed (h : (2 : Cardinal) ≤ Module.rank ℂ V) :
    ∃ (ω : Free2 V →ₗ[ℂ] ℂ) (x y : Free2 V), ω (Free2.br x y) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 2 → V, LinearIndependent ℂ v :=
    (le_rank_iff_exists_linearIndependent_finset (n := 2)).1 (by exact_mod_cast h) |>.elim
      fun s hs => ⟨fun i => (s.equivFin.trans (finCongr hs.1)).symm i,
        hs.2.comp _ (s.equivFin.trans (finCongr hs.1)).symm.injective⟩
  obtain ⟨T, hT⟩ : ∃ T : V →ₗ[ℂ] (Fin 2 → ℂ), ∀ i, T (v i) = Pi.single i 1 := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ v)
      (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hv))
    refine ⟨g, fun i => ?_⟩
    have h1 := LinearMap.congr_fun hg (Pi.single i 1)
    simpa [Fintype.linearCombination_apply_single] using h1
  let D : V [⋀^Fin 2]→ₗ[ℂ] ℂ := (Matrix.detRowAlternating (n := Fin 2) (R := ℂ)).compLinearMap T
  refine ⟨exteriorPower.alternatingMapLinearEquiv D ∘ₗ LinearMap.snd ℂ V (⋀[ℂ]^2 V),
    (v 0, 0), (v 1, 0), ?_⟩
  change exteriorPower.alternatingMapLinearEquiv D (exteriorPower.ιMulti ℂ 2 ![v 0, v 1]) ≠ 0
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  have h1 : D ![v 0, v 1] = Matrix.det (Matrix.of fun i => T (![v 0, v 1] i)) := rfl
  rw [h1, Matrix.det_fin_two]
  simp [hT]

end Aux396212

theorem OMA.solution : type_of% @OMA.S_mo_396212.main := by
  refine ⟨fun c hc => ⟨fun b hb => ⟨?_, ?_⟩, fun p hp v => ?_, Aux396212.no_potential hc⟩,
    fun V V' _ _ _ _ => ⟨⟨Aux396212.br_self, Aux396212.br_br⟩, Aux396212.unobstructed,
      Aux396212.not_closed⟩⟩
  · refine Aux396212.solve (δ := ‖c‖ - 1) (by linarith) (fun i j => ?_) hb
    have h1 := Aux396212.pow_big hc (i + j)
    have h2 := norm_sub_norm_le (c ^ (i + j + 3)) 1
    rw [norm_one, norm_sub_rev] at h2
    linarith
  · refine Aux396212.solve (m := fun i j => (c ^ (i + j + 3))⁻¹) (δ := 1 - ‖c‖⁻¹)
      (by have := inv_lt_one_of_one_lt₀ hc; linarith) (fun i j => ?_) hb
    have h1 := Aux396212.pow_big hc (i + j)
    have h2 := norm_sub_norm_le 1 (c ^ (i + j + 3))⁻¹
    have h3 : ‖(c ^ (i + j + 3))⁻¹‖ ≤ ‖c‖⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ (by linarith) h1
    rw [norm_one] at h2
    linarith
  · exact Aux396212.drho_inv (by rintro rfl; rw [norm_zero] at hc; linarith) hp v
