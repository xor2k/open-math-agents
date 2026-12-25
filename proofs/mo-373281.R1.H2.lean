import OMAReductions.R_mo_373281_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
# Proof of mo-373281.R1.H2: No simply connected compact complex 1-manifold is Calabi-Yau

We prove `OMA.R_mo_373281_R1.H2`: for every `X : ClosedComplexManifold.{0} 1`, `¬ IsCalabiYau X`.
Given a nowhere-vanishing holomorphic 1-form `vol` on a simply connected compact complex 1-manifold:
1. On every chart disk, Morera's theorem (`DifferentiableOn.isExactOn_ball`) yields a local
   holomorphic primitive of `vol`.
2. Any two local primitives differ by a constant on every connected subset of their overlap.
3. Integrating `vol` along any path via a Lebesgue-number subdivision gives a path increment
   independent of subdivision (via clamping and `Finset.sum_range_sub`) and invariant under
   path homotopy (via a 2D square-grid telescoping sum on `I × I`).
4. Since `X` is simply connected, this defines a global holomorphic primitive `F : X → ℂ`
   whose chart derivatives match `vol`.
5. Compactness gives a global maximum of `‖F‖` at some `p₀ ∈ X`; by the Maximum Modulus
   Principle (`Complex.eqOn_of_isPreconnected_of_isMaxOn_norm`), `F` is locally constant near `p₀`,
   forcing `vol` to vanish at `p₀`, a contradiction.
-/

namespace OMA.P_mo_373281_R1_H2

open scoped ContDiff Manifold unitInterval
open OMA.S_mo_373281

noncomputable section

private def ofCLM : ℂ →L[ℂ] ComplexCoordinates 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

private def toCLM : ComplexCoordinates 1 →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (0 : Fin 1)

private def e1 : ComplexCoordinates 1 := ofCLM 1

private lemma toCLM_ofCLM (w : ℂ) : toCLM (ofCLM w) = w := rfl

private lemma ofCLM_toCLM (z : ComplexCoordinates 1) : ofCLM (toCLM z) = z := by
  ext i
  fin_cases i
  rfl

private lemma eq_smul_e1 (v : ComplexCoordinates 1) : v = toCLM v • e1 := by
  ext i
  fin_cases i
  simp [toCLM, e1, ofCLM]

private def evalE1 : (ComplexCoordinates 1 [⋀^Fin 1]→L[ℂ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L => L ![e1]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun L => by
      have h1 : ‖L ![e1]‖ ≤ ‖L‖ * ∏ i : Fin 1, ‖(![e1] : Fin 1 → ComplexCoordinates 1) i‖ :=
        L.le_opNorm ![e1]
      have he1 : ‖e1‖ = 1 := by
        rw [Pi.norm_def]
        simp [e1, ofCLM]
      simpa [he1] using h1)

private def coef {X : ClosedComplexManifold.{0} 1} (vol : HolomorphicForm X 1)
    (e : ComplexChart X) (w : ℂ) : ℂ :=
  vol.form e (ofCLM w) ![e1]

private lemma coef_ne_zero {X : ClosedComplexManifold.{0} 1} (vol : HolomorphicForm X 1)
    (e : ComplexChart X) (w : ℂ) (hne : vol.form e (ofCLM w) ≠ 0) :
    coef vol e w ≠ 0 := by
  intro hzero
  apply hne
  ext v
  have hv : v = Function.update ![e1] 0 (toCLM (v 0) • e1) := by
    funext i
    fin_cases i
    simpa using eq_smul_e1 (v 0)
  rw [hv, ContinuousAlternatingMap.map_update_smul]
  have hupd : Function.update (![e1] : Fin 1 → ComplexCoordinates 1) 0 e1 = ![e1] := by
    ext i
    fin_cases i
    rfl
  rw [hupd]
  change toCLM (v 0) * coef vol e w = 0
  rw [hzero, mul_zero]

private lemma coef_differentiableOn {X : ClosedComplexManifold.{0} 1} (vol : HolomorphicForm X 1)
    (e : ComplexChart X) :
    DifferentiableOn ℂ (coef vol e) (ofCLM ⁻¹' e.val.target) := by
  have h1 : DifferentiableOn ℂ (vol.form e) e.val.target := (vol.holomorphic e).differentiableOn
  have h2 : DifferentiableOn ℂ (fun w : ℂ => vol.form e (ofCLM w)) (ofCLM ⁻¹' e.val.target) :=
    h1.comp ofCLM.differentiable.differentiableOn (fun _ hw => hw)
  exact evalE1.differentiable.differentiableOn.comp h2 (fun _ _ => Set.mem_univ _)

private lemma coef_comp_transition {X : ClosedComplexManifold.{0} 1} (vol : HolomorphicForm X 1)
    (e e' : ComplexChart X) (w : ℂ)
    (hw : ofCLM w ∈ e.val.target) (hw' : e.val.symm (ofCLM w) ∈ e'.val.source) :
    let τ : ℂ → ℂ := fun z => toCLM (e'.val (e.val.symm (ofCLM z)))
    DifferentiableAt ℂ τ w ∧ coef vol e' (τ w) * deriv τ w = coef vol e w := by
  intro τ
  let transition : ComplexCoordinates 1 → ComplexCoordinates 1 := e'.val ∘ e.val.symm
  have hcomp := X.analytic.compatible e.2 e'.2
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hcomp
  dsimp only at hcomp
  have hcd : ContDiffOn ℂ ω transition (e.val.symm.trans e'.val).source := by
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, transition] using
      hcomp.1
  have hmem : ofCLM w ∈ (e.val.symm.trans e'.val).source := ⟨hw, hw'⟩
  have hdiff_tr : DifferentiableAt ℂ transition (ofCLM w) :=
    (hcd.differentiableOn (by simp)).differentiableAt
      ((e.val.symm.trans e'.val).open_source.mem_nhds hmem)
  let L := fderiv ℂ transition (ofCLM w)
  have hL : HasFDerivAt transition L (ofCLM w) := hdiff_tr.hasFDerivAt
  have hτf : HasFDerivAt τ (toCLM.comp (L.comp ofCLM)) w :=
    (toCLM.hasFDerivAt.comp (ofCLM w) hL).comp w ofCLM.hasFDerivAt
  have hτd : HasDerivAt τ (toCLM (L e1)) w := by
    simpa [e1] using hτf.hasDerivAt
  refine ⟨hτd.differentiableAt, ?_⟩
  rw [hτd.deriv]
  have hcompat := vol.compatible e e' (ofCLM w) hw hw'
  have heval := congrArg (fun M => M ![e1]) hcompat
  dsimp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at heval
  have harg : (L ∘ ![e1]) = Function.update ![e1] 0 (toCLM (L e1) • e1) := by
    funext i
    fin_cases i
    simpa [Function.comp_apply] using eq_smul_e1 (L e1)
  have hupd : Function.update (![e1] : Fin 1 → ComplexCoordinates 1) 0 e1 = ![e1] := by
    ext i
    fin_cases i
    rfl
  change (vol.form e' (transition (ofCLM w))) (L ∘ ![e1]) = vol.form e (ofCLM w) ![e1] at heval
  rw [harg, ContinuousAlternatingMap.map_update_smul, hupd] at heval
  have htr_eq : transition (ofCLM w) = ofCLM (τ w) := (ofCLM_toCLM (transition (ofCLM w))).symm
  rw [htr_eq] at heval
  change toCLM (L e1) * coef vol e' (τ w) = coef vol e w at heval
  rw [mul_comm]
  exact heval

private def IsPrimOn {X : ClosedComplexManifold.{0} 1} (vol : HolomorphicForm X 1)
    (U : Set X.carrier) (f : X.carrier → ℂ) : Prop :=
  ∀ (e : ComplexChart X) (w : ℂ),
    ofCLM w ∈ e.val.target → e.val.symm (ofCLM w) ∈ U →
      HasDerivAt (fun z => f (e.val.symm (ofCLM z))) (coef vol e w) w

private lemma exists_local_prim {X : ClosedComplexManifold.{0} 1} (vol : HolomorphicForm X 1)
    (p : X.carrier) :
    ∃ (U : Set X.carrier) (f : X.carrier → ℂ),
      IsOpen U ∧ p ∈ U ∧ IsPathConnected U ∧ IsPrimOn vol U f := by
  let e : ComplexChart X := ⟨chartAt (ComplexCoordinates 1) p, chart_mem_atlas _ p⟩
  let w₀ : ℂ := toCLM (e.val p)
  have hw₀ : w₀ ∈ ofCLM ⁻¹' e.val.target := by
    change ofCLM (toCLM (e.val p)) ∈ e.val.target
    rw [ofCLM_toCLM]
    exact e.val.map_source (mem_chart_source _ p)
  have hopen_pre : IsOpen (ofCLM ⁻¹' e.val.target) := e.val.open_target.preimage ofCLM.continuous
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hopen_pre w₀ hw₀
  obtain ⟨g, hg⟩ := ((coef_differentiableOn vol e).mono hrsub).isExactOn_ball
  let U : Set X.carrier := e.val.source ∩ (fun x => toCLM (e.val x)) ⁻¹' Metric.ball w₀ r
  let f : X.carrier → ℂ := fun x => g (toCLM (e.val x))
  have hUopen : IsOpen U :=
    e.val.isOpen_inter_preimage (Metric.isOpen_ball.preimage toCLM.continuous)
  have hpU : p ∈ U := ⟨mem_chart_source _ p, Metric.mem_ball_self hrpos⟩
  have hUeq : U = (fun w => e.val.symm (ofCLM w)) '' Metric.ball w₀ r := by
    ext x
    constructor
    · rintro ⟨hxs, hxb⟩
      refine ⟨toCLM (e.val x), hxb, ?_⟩
      dsimp only
      rw [ofCLM_toCLM, e.val.left_inv hxs]
    · rintro ⟨w, hwb, rfl⟩
      have hwt : ofCLM w ∈ e.val.target := hrsub hwb
      refine ⟨e.val.map_target hwt, ?_⟩
      simpa [e.val.right_inv hwt, toCLM_ofCLM] using hwb
  have hUpath : IsPathConnected U := by
    rw [hUeq]
    have hball_pc : IsPathConnected (Metric.ball w₀ r) :=
      (convex_ball w₀ r).isPathConnected ⟨w₀, Metric.mem_ball_self hrpos⟩
    have hcont : ContinuousOn (fun w => e.val.symm (ofCLM w)) (Metric.ball w₀ r) :=
      e.val.continuousOn_symm.comp ofCLM.continuous.continuousOn (fun w hw => hrsub hw)
    exact hball_pc.image' hcont
  refine ⟨U, f, hUopen, hpU, hUpath, ?_⟩
  intro e' w hw hwU
  have hw_src : e'.val.symm (ofCLM w) ∈ e.val.source := hwU.1
  let τ : ℂ → ℂ := fun z => toCLM (e.val (e'.val.symm (ofCLM z)))
  have hcomp := coef_comp_transition vol e' e w hw hw_src
  have hτw : τ w ∈ Metric.ball w₀ r := hwU.2
  have hg_at : HasDerivAt g (coef vol e (τ w)) (τ w) := hg (τ w) hτw
  have hτ_at : HasDerivAt τ (deriv τ w) w := hcomp.1.hasDerivAt
  have hchain : HasDerivAt (g ∘ τ) (coef vol e (τ w) * deriv τ w) w := hg_at.comp w hτ_at
  rw [hcomp.2] at hchain
  exact hchain

private lemma prim_diff_const_on_preconnected {X : ClosedComplexManifold.{0} 1}
    (vol : HolomorphicForm X 1) {U₁ U₂ S : Set X.carrier} {f₁ f₂ : X.carrier → ℂ}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hf₁ : IsPrimOn vol U₁ f₁) (hf₂ : IsPrimOn vol U₂ f₂)
    (hS : IsPreconnected S) (hSU : S ⊆ U₁ ∩ U₂)
    {x y : X.carrier} (hx : x ∈ S) (hy : y ∈ S) :
    f₁ y - f₁ x = f₂ y - f₂ x := by
  let d : X.carrier → ℂ := fun p => f₁ p - f₂ p
  have hloc : ∀ p ∈ U₁ ∩ U₂, ∃ V : Set X.carrier, IsOpen V ∧ p ∈ V ∧ V ⊆ U₁ ∩ U₂ ∧
      ∀ q ∈ V, d q = d p := by
    intro p hp
    let e : ComplexChart X := ⟨chartAt (ComplexCoordinates 1) p, chart_mem_atlas _ p⟩
    let w₀ : ℂ := toCLM (e.val p)
    let W : Set ℂ := ofCLM ⁻¹' (e.val.target ∩ e.val.symm ⁻¹' (U₁ ∩ U₂))
    have hWopen : IsOpen W :=
      (e.val.isOpen_inter_preimage_symm (hU₁.inter hU₂)).preimage ofCLM.continuous
    have hw₀ : w₀ ∈ W := by
      refine ⟨?_, ?_⟩
      · change ofCLM (toCLM (e.val p)) ∈ e.val.target
        rw [ofCLM_toCLM]
        exact e.val.map_source (mem_chart_source _ p)
      · change e.val.symm (ofCLM (toCLM (e.val p))) ∈ U₁ ∩ U₂
        rw [ofCLM_toCLM, e.val.left_inv (mem_chart_source _ p)]
        exact hp
    obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hWopen w₀ hw₀
    let h : ℂ → ℂ := fun z => d (e.val.symm (ofCLM z))
    have hh_deriv : ∀ z ∈ Metric.ball w₀ r, HasDerivAt h 0 z := by
      intro z hz
      have hzw : z ∈ W := hrsub hz
      have h1 := hf₁ e z hzw.1 hzw.2.1
      have h2 := hf₂ e z hzw.1 hzw.2.2
      have hsub := h1.sub h2
      rw [sub_self] at hsub
      exact hsub
    have hh_const : ∀ z ∈ Metric.ball w₀ r, h z = h w₀ := by
      intro z hz
      exact Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball w₀ r).isPreconnected
        (fun u hu => (hh_deriv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => (hh_deriv u hu).deriv)
        hz (Metric.mem_ball_self hrpos)
    let V : Set X.carrier := e.val.source ∩ (fun q => toCLM (e.val q)) ⁻¹' Metric.ball w₀ r
    refine ⟨V, e.val.isOpen_inter_preimage (Metric.isOpen_ball.preimage toCLM.continuous),
      ⟨mem_chart_source _ p, Metric.mem_ball_self hrpos⟩, ?_, ?_⟩
    · intro q ⟨hqs, hqb⟩
      have hqw := hrsub hqb
      have hqeq : e.val.symm (ofCLM (toCLM (e.val q))) = q := by
        rw [ofCLM_toCLM, e.val.left_inv hqs]
      simpa [hqeq] using hqw.2
    · intro q ⟨hqs, hqb⟩
      have hc := hh_const (toCLM (e.val q)) hqb
      have hqeq : e.val.symm (ofCLM (toCLM (e.val q))) = q := by
        rw [ofCLM_toCLM, e.val.left_inv hqs]
      have hpeq : e.val.symm (ofCLM w₀) = p := by
        rw [show w₀ = toCLM (e.val p) from rfl, ofCLM_toCLM, e.val.left_inv (mem_chart_source _ p)]
      simpa [h, hqeq, hpeq] using hc
  let A : Set X.carrier := {q ∈ U₁ ∩ U₂ | d q = d x}
  let B : Set X.carrier := {q ∈ U₁ ∩ U₂ | d q ≠ d x}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro q ⟨hqU, hqd⟩
    obtain ⟨V, hVo, hqV, hVU, hVc⟩ := hloc q hqU
    exact ⟨V, fun z hz => ⟨hVU hz, (hVc z hz).trans hqd⟩, hVo, hqV⟩
  have hBopen : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    intro q ⟨hqU, hqd⟩
    obtain ⟨V, hVo, hqV, hVU, hVc⟩ := hloc q hqU
    exact ⟨V, fun z hz => ⟨hVU hz, fun heq => hqd ((hVc z hz).symm.trans heq)⟩, hVo, hqV⟩
  have hcov : S ⊆ A ∪ B := by
    intro q hq
    by_cases heq : d q = d x
    · exact Or.inl ⟨hSU hq, heq⟩
    · exact Or.inr ⟨hSU hq, heq⟩
  have hnotB : y ∉ B := by
    intro hyB
    obtain ⟨z, _, hzA, hzB⟩ := hS A B hAopen hBopen hcov ⟨x, hx, hSU hx, rfl⟩ ⟨y, hy, hyB⟩
    exact hzB.2 hzA.2
  have hdy : d y = d x := by
    by_contra hne
    exact hnotB ⟨hSU hy, hne⟩
  dsimp only [d] at hdy
  linear_combination hdy

private lemma clamp_sub_eq {a b x y : I} (hab : a ≤ b) (hxy : x ≤ y) (g : I → ℂ) :
    (if max a x ≤ min b y then g (min b y) - g (max a x) else 0) =
      g (max a (min b y)) - g (max a (min b x)) := by
  by_cases h : max a x ≤ min b y
  · rw [if_pos h]
    have h1 : max a (min b y) = min b y := max_eq_right (le_trans (le_max_left a x) h)
    have h2 : max a (min b x) = max a x := by
      have hxb : x ≤ b := le_trans (le_max_right a x) (le_trans h (min_le_left b y))
      rw [min_eq_right hxb]
    rw [h1, h2]
  · rw [if_neg h]
    have hlt : min b y < max a x := lt_of_not_ge h
    have hcases : y < a ∨ b < x := by
      rcases lt_max_iff.mp hlt with hya | hbx
      · rcases min_lt_iff.mp hya with hba | hya'
        · exact absurd hab (not_le_of_gt hba)
        · exact Or.inl hya'
      · rcases min_lt_iff.mp hbx with hbx' | hyx
        · exact Or.inr hbx'
        · exact absurd hxy (not_le_of_gt hyx)
    rcases hcases with hya | hbx
    · have h1 : max a (min b y) = a := max_eq_left (le_trans (min_le_right b y) hya.le)
      have h2 : max a (min b x) = a := max_eq_left (le_trans (min_le_right b x) (le_trans hxy hya.le))
      rw [h1, h2, sub_self]
    · have h1 : max a (min b y) = b := by
        rw [min_eq_left (le_trans hbx.le hxy), max_eq_right hab]
      have h2 : max a (min b x) = b := by
        rw [min_eq_left hbx.le, max_eq_right hab]
      rw [h1, h2, sub_self]

private lemma sum_clamp_eq {s : ℕ → I} {M : ℕ} (hs0 : s 0 = 0) (hsM : s M = 1)
    (hmono : Monotone s) {a b : I} (hab : a ≤ b) (g : I → ℂ) :
    ∑ j ∈ Finset.range M,
      (if max a (s j) ≤ min b (s (j + 1)) then g (min b (s (j + 1))) - g (max a (s j)) else 0) =
      g b - g a := by
  have hterm : ∀ j ∈ Finset.range M,
      (if max a (s j) ≤ min b (s (j + 1)) then g (min b (s (j + 1))) - g (max a (s j)) else 0) =
        g (max a (min b (s (j + 1)))) - g (max a (min b (s j))) :=
    fun j _ => clamp_sub_eq hab (hmono (Nat.le_succ j)) g
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => g (max a (min b (s j)))) M,
    hsM, hs0]
  have h1 : max a (min b (1 : I)) = b := by
    rw [min_eq_left (show b ≤ (1 : I) from unitInterval.le_one b), max_eq_right hab]
  have h0 : max a (min b (0 : I)) = a := by
    rw [min_eq_right (show (0 : I) ≤ b from unitInterval.nonneg b),
      max_eq_left (show (0 : I) ≤ a from unitInterval.nonneg a)]
  rw [h1, h0]

private theorem no_calabiYau_dim_one (X : ClosedComplexManifold.{0} 1) : ¬ IsCalabiYau X := by
  rintro ⟨hSC, _, ⟨vol, hvol⟩, _⟩
  have : SimplyConnectedSpace X.carrier := hSC
  have hcov_all : ∀ p : X.carrier, ∃ (U : Set X.carrier) (f : X.carrier → ℂ),
      IsOpen U ∧ p ∈ U ∧ IsPathConnected U ∧ IsPrimOn vol U f :=
    fun p => exists_local_prim vol p
  let U : X.carrier → Set X.carrier := fun p => (hcov_all p).choose
  let f : X.carrier → X.carrier → ℂ := fun p => (hcov_all p).choose_spec.choose
  have hUopen : ∀ p, IsOpen (U p) := fun p => (hcov_all p).choose_spec.choose_spec.1
  have hpU : ∀ p, p ∈ U p := fun p => (hcov_all p).choose_spec.choose_spec.2.1
  have hUpath : ∀ p, IsPathConnected (U p) := fun p => (hcov_all p).choose_spec.choose_spec.2.2.1
  have hfprim : ∀ p, IsPrimOn vol (U p) (f p) :=
    fun p => (hcov_all p).choose_spec.choose_spec.2.2.2
  let HasPathInc (γ : I → X.carrier) (v : ℂ) : Prop :=
    ∃ (t : ℕ → I) (N : ℕ) (p : ℕ → X.carrier),
      t 0 = 0 ∧ Monotone t ∧ t N = 1 ∧
      (∀ i < N, γ '' Set.Icc (t i) (t (i + 1)) ⊆ U (p i)) ∧
      v = ∑ i ∈ Finset.range N, (f (p i) (γ (t (i + 1))) - f (p i) (γ (t i)))
  have exists_pathInc : ∀ (γ : I → X.carrier), Continuous γ → ∃ v, HasPathInc γ v := by
    intro γ hγ
    have hc1 : ∀ p : X.carrier, IsOpen (γ ⁻¹' U p) := fun p => (hUopen p).preimage hγ
    have hc2 : (Set.univ : Set I) ⊆ ⋃ p : X.carrier, γ ⁻¹' U p := by
      intro t _
      exact Set.mem_iUnion.mpr ⟨γ t, hpU (γ t)⟩
    obtain ⟨t, ht0, hmono, ⟨N, hN⟩, hsub⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval hc1 hc2
    let p : ℕ → X.carrier := fun i => (hsub i).choose
    refine ⟨∑ i ∈ Finset.range N, (f (p i) (γ (t (i + 1))) - f (p i) (γ (t i))),
      t, N, p, ht0, hmono, hN N le_rfl, ?_, rfl⟩
    intro i _
    exact Set.image_subset_iff.mpr (hsub i).choose_spec
  have pathInc_unique : ∀ (γ : I → X.carrier), Continuous γ →
      ∀ {v₁ v₂}, HasPathInc γ v₁ → HasPathInc γ v₂ → v₁ = v₂ := by
    intro γ hγ v₁ v₂ ⟨t₁, N₁, p₁, ht₁0, hmono₁, ht₁N, hsub₁, hv₁⟩
      ⟨t₂, N₂, p₂, ht₂0, hmono₂, ht₂N, hsub₂, hv₂⟩
    rw [hv₁, hv₂]
    have hLHS : ∑ i ∈ Finset.range N₁, (f (p₁ i) (γ (t₁ (i + 1))) - f (p₁ i) (γ (t₁ i))) =
        ∑ i ∈ Finset.range N₁, ∑ j ∈ Finset.range N₂,
          (if max (t₁ i) (t₂ j) ≤ min (t₁ (i + 1)) (t₂ (j + 1))
           then f (p₁ i) (γ (min (t₁ (i + 1)) (t₂ (j + 1)))) - f (p₁ i) (γ (max (t₁ i) (t₂ j)))
           else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (sum_clamp_eq ht₂0 ht₂N hmono₂ (hmono₁ (Nat.le_succ i)) (fun u => f (p₁ i) (γ u))).symm
    have hRHS : ∑ j ∈ Finset.range N₂, (f (p₂ j) (γ (t₂ (j + 1))) - f (p₂ j) (γ (t₂ j))) =
        ∑ j ∈ Finset.range N₂, ∑ i ∈ Finset.range N₁,
          (if max (t₂ j) (t₁ i) ≤ min (t₂ (j + 1)) (t₁ (i + 1))
           then f (p₂ j) (γ (min (t₂ (j + 1)) (t₁ (i + 1)))) - f (p₂ j) (γ (max (t₂ j) (t₁ i)))
           else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (sum_clamp_eq ht₁0 ht₁N hmono₁ (hmono₂ (Nat.le_succ j)) (fun u => f (p₂ j) (γ u))).symm
    rw [hLHS, hRHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
    rw [max_comm (t₂ j) (t₁ i), min_comm (t₂ (j + 1)) (t₁ (i + 1))]
    split_ifs with hab
    · have hi' : i < N₁ := Finset.mem_range.mp hi
      have hj' : j < N₂ := Finset.mem_range.mp hj
      set a := max (t₁ i) (t₂ j)
      set b := min (t₁ (i + 1)) (t₂ (j + 1))
      have hSsub : γ '' Set.Icc a b ⊆ U (p₁ i) ∩ U (p₂ j) := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨hsub₁ i hi' ⟨u, ⟨le_trans (le_max_left _ _) hu.1,
          le_trans hu.2 (min_le_left _ _)⟩, rfl⟩,
          hsub₂ j hj' ⟨u, ⟨le_trans (le_max_right _ _) hu.1,
          le_trans hu.2 (min_le_right _ _)⟩, rfl⟩⟩
      exact prim_diff_const_on_preconnected vol (hUopen (p₁ i)) (hUopen (p₂ j))
        (hfprim (p₁ i)) (hfprim (p₂ j))
        (isPreconnected_Icc.image γ hγ.continuousOn) hSsub
        ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩ ⟨b, Set.right_mem_Icc.mpr hab, rfl⟩
    · rfl
  have pathInc_homotopy : ∀ {x₀ x₁ : X.carrier} (γ₀ γ₁ : Path x₀ x₁)
      (H : Path.Homotopy γ₀ γ₁) {v₀ v₁ : ℂ},
      HasPathInc γ₀ v₀ → HasPathInc γ₁ v₁ → v₀ = v₁ := by
    intro x₀ x₁ γ₀ γ₁ H v₀ v₁ hv₀ hv₁
    have hc1 : ∀ p : X.carrier, IsOpen ((H : I × I → X.carrier) ⁻¹' U p) :=
      fun p => (hUopen p).preimage H.continuous
    have hc2 : (Set.univ : Set (I × I)) ⊆ ⋃ p : X.carrier, (H : I × I → X.carrier) ⁻¹' U p := by
      intro z _
      exact Set.mem_iUnion.mpr ⟨H z, hpU (H z)⟩
    obtain ⟨s, hs0, hmono, ⟨M, hM⟩, hsub⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hc1 hc2
    have hMpos : 0 < M := by
      by_contra h0
      have hMeq : M = 0 := Nat.eq_zero_of_not_pos h0
      have h01 : (0 : I) = 1 := by rw [← hs0, ← hMeq, hM M le_rfl]
      exact zero_ne_one (congrArg Subtype.val h01)
    let q : ℕ → ℕ → X.carrier := fun i j => (hsub i j).choose
    have hqsub : ∀ i j,
        (H : I × I → X.carrier) '' (Set.Icc (s i) (s (i + 1)) ×ˢ Set.Icc (s j) (s (j + 1))) ⊆
          U (q i j) :=
      fun i j => Set.image_subset_iff.mpr (hsub i j).choose_spec
    let colL : ℕ → ℂ := fun i =>
      ∑ j ∈ Finset.range M, (f (q i j) (H (s i, s (j + 1))) - f (q i j) (H (s i, s j)))
    let colR : ℕ → ℂ := fun i =>
      ∑ j ∈ Finset.range M,
        (f (q i j) (H (s (i + 1), s (j + 1))) - f (q i j) (H (s (i + 1), s j)))
    have hcol_eq : ∀ i, colR i = colL i := by
      intro i
      have hdiff : colR i - colL i =
          ∑ j ∈ Finset.range M,
            ((f (q i j) (H (s (i + 1), s (j + 1))) - f (q i j) (H (s i, s (j + 1)))) -
             (f (q i j) (H (s (i + 1), s j)) - f (q i j) (H (s i, s j)))) := by
        simp only [colR, colL, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      let hedge : ℕ → ℂ := fun j =>
        if j < M then f (q i j) (H (s (i + 1), s j)) - f (q i j) (H (s i, s j)) else 0
      have hterm : ∀ j ∈ Finset.range M,
          (f (q i j) (H (s (i + 1), s (j + 1))) - f (q i j) (H (s i, s (j + 1)))) -
          (f (q i j) (H (s (i + 1), s j)) - f (q i j) (H (s i, s j))) =
            hedge (j + 1) - hedge j := by
        intro j hj
        have hjlt : j < M := Finset.mem_range.mp hj
        have hleft : hedge j = f (q i j) (H (s (i + 1), s j)) - f (q i j) (H (s i, s j)) :=
          if_pos hjlt
        rw [hleft]
        congr 1
        by_cases hj1 : j + 1 < M
        · rw [show hedge (j + 1) =
            f (q i (j + 1)) (H (s (i + 1), s (j + 1))) - f (q i (j + 1)) (H (s i, s (j + 1)))
            from if_pos hj1]
          let seg : I → X.carrier := fun u => H (u, s (j + 1))
          have hseg_cont : Continuous seg := H.continuous.comp (continuous_id.prodMk continuous_const)
          have hSsub : seg '' Set.Icc (s i) (s (i + 1)) ⊆ U (q i j) ∩ U (q i (j + 1)) := by
            rintro _ ⟨u, hu, rfl⟩
            exact ⟨hqsub i j ⟨(u, s (j + 1)), ⟨hu, Set.right_mem_Icc.mpr (hmono (Nat.le_succ j))⟩, rfl⟩,
              hqsub i (j + 1) ⟨(u, s (j + 1)), ⟨hu, Set.left_mem_Icc.mpr (hmono (Nat.le_succ (j + 1)))⟩, rfl⟩⟩
          exact prim_diff_const_on_preconnected vol (hUopen (q i j)) (hUopen (q i (j + 1)))
            (hfprim (q i j)) (hfprim (q i (j + 1)))
            (isPreconnected_Icc.image seg hseg_cont.continuousOn) hSsub
            ⟨s i, Set.left_mem_Icc.mpr (hmono (Nat.le_succ i)), rfl⟩
            ⟨s (i + 1), Set.right_mem_Icc.mpr (hmono (Nat.le_succ i)), rfl⟩
        · rw [show hedge (j + 1) = 0 from if_neg hj1]
          have hsj1 : s (j + 1) = 1 := hM (j + 1) (by omega)
          rw [hsj1, H.target, H.target, sub_self]
      have hsum : colR i - colL i = hedge M - hedge 0 := by
        rw [hdiff, Finset.sum_congr rfl hterm, Finset.sum_range_sub hedge M]
      have hM0 : hedge M = 0 := if_neg (lt_irrefl M)
      have h00 : hedge 0 = 0 := by
        rw [show hedge 0 = f (q i 0) (H (s (i + 1), s 0)) - f (q i 0) (H (s i, s 0))
          from if_pos hMpos, hs0, H.source, H.source, sub_self]
      rw [hM0, h00, sub_self] at hsum
      exact sub_eq_zero.mp hsum
    have hstep : ∀ i, colR i = colL (i + 1) := by
      intro i
      refine Finset.sum_congr rfl fun j _ => ?_
      let seg : I → X.carrier := fun v => H (s (i + 1), v)
      have hseg_cont : Continuous seg := H.continuous.comp (continuous_const.prodMk continuous_id)
      have hSsub : seg '' Set.Icc (s j) (s (j + 1)) ⊆ U (q i j) ∩ U (q (i + 1) j) := by
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨hqsub i j ⟨(s (i + 1), v), ⟨Set.right_mem_Icc.mpr (hmono (Nat.le_succ i)), hv⟩, rfl⟩,
          hqsub (i + 1) j ⟨(s (i + 1), v), ⟨Set.left_mem_Icc.mpr (hmono (Nat.le_succ (i + 1))), hv⟩, rfl⟩⟩
      exact prim_diff_const_on_preconnected vol (hUopen (q i j)) (hUopen (q (i + 1) j))
        (hfprim (q i j)) (hfprim (q (i + 1) j))
        (isPreconnected_Icc.image seg hseg_cont.continuousOn) hSsub
        ⟨s j, Set.left_mem_Icc.mpr (hmono (Nat.le_succ j)), rfl⟩
        ⟨s (j + 1), Set.right_mem_Icc.mpr (hmono (Nat.le_succ j)), rfl⟩
    have hind : ∀ k, colL k = colL 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [← hstep k, hcol_eq k, ih]
    have h0_inc : HasPathInc γ₀ (colL 0) := by
      refine ⟨s, M, fun j => q 0 j, hs0, hmono, hM M le_rfl, ?_, ?_⟩
      · intro j _
        rintro _ ⟨v, hv, rfl⟩
        have hEq : γ₀ v = H (s 0, v) := by rw [hs0]; exact (H.apply_zero v).symm
        rw [hEq]
        exact hqsub 0 j ⟨(s 0, v), ⟨Set.left_mem_Icc.mpr (hmono (Nat.le_succ 0)), hv⟩, rfl⟩
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hs0, H.apply_zero]
        rfl
    have h1_inc : HasPathInc γ₁ (colR (M - 1)) := by
      have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hMpos
      refine ⟨s, M, fun j => q (M - 1) j, hs0, hmono, hM M le_rfl, ?_, ?_⟩
      · intro j _
        rintro _ ⟨v, hv, rfl⟩
        have hEq : γ₁ v = H (s (M - 1 + 1), v) := by
          rw [hM1, hM M le_rfl]; exact (H.apply_one v).symm
        rw [hEq]
        exact hqsub (M - 1) j
          ⟨(s (M - 1 + 1), v), ⟨Set.right_mem_Icc.mpr (hmono (Nat.le_succ (M - 1))), hv⟩, rfl⟩
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hM1, hM M le_rfl, H.apply_one]
        rfl
    have hv0_eq : v₀ = colL 0 := pathInc_unique γ₀ γ₀.continuous hv₀ h0_inc
    have hv1_eq : v₁ = colR (M - 1) := pathInc_unique γ₁ γ₁.continuous hv₁ h1_inc
    rw [hv0_eq, hv1_eq, hcol_eq (M - 1), hind (M - 1)]
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X.carrier)
  have hjoined : ∀ x : X.carrier, Joined x₀ x := fun x => PathConnectedSpace.joined x₀ x
  let γOf : (x : X.carrier) → Path x₀ x := fun x => (hjoined x).somePath
  let F : X.carrier → ℂ := fun x => (exists_pathInc (γOf x) (γOf x).continuous).choose
  have hF_spec : ∀ x, HasPathInc (γOf x) (F x) :=
    fun x => (exists_pathInc (γOf x) (γOf x).continuous).choose_spec
  have hF_any : ∀ {x : X.carrier} (γ : Path x₀ x) {v : ℂ}, HasPathInc γ v → F x = v := by
    intro x γ v hv
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (γOf x) γ
    exact pathInc_homotopy (γOf x) γ H (hF_spec x) hv
  have hF_local : ∀ (p x y : X.carrier), x ∈ U p → y ∈ U p → F y = F x + (f p y - f p x) := by
    intro p x y hx hy
    obtain ⟨γ₂, hγ₂⟩ := (hUpath p).joinedIn x hx y hy
    obtain ⟨t, N, q, ht0, hmono, htN, hsub, hv⟩ := hF_spec x
    let half : I → I := fun u => ⟨(u : ℝ) / 2, by constructor <;> linarith [unitInterval.nonneg u, unitInterval.le_one u]⟩
    let t' : ℕ → I := fun i => if i ≤ N then half (t i) else 1
    let q' : ℕ → X.carrier := fun i => if i < N then q i else p
    have ht'0 : t' 0 = 0 := by
      ext
      simp [t', half, ht0]
    have ht'N : t' N = ⟨1 / 2, by norm_num⟩ := by
      ext
      simp [t', half, htN]
    have ht'N1 : t' (N + 1) = 1 := by
      ext
      simp [t']
    have hmono' : Monotone t' := by
      intro i j hij
      change (t' i : ℝ) ≤ (t' j : ℝ)
      by_cases hi : i ≤ N <;> by_cases hj : j ≤ N
      · simp only [t', if_pos hi, if_pos hj, half]
        have : (t i : ℝ) ≤ (t j : ℝ) := hmono hij
        linarith
      · simp only [t', if_pos hi, if_neg hj, half]
        change (t i : ℝ) / 2 ≤ 1
        linarith [unitInterval.le_one (t i)]
      · omega
      · simp only [t', if_neg hi, if_neg hj, le_refl]
    have htrans_inc : HasPathInc ((γOf x).trans γ₂) (F x + (f p y - f p x)) := by
      refine ⟨t', N + 1, q', ht'0, hmono', ht'N1, ?_, ?_⟩
      · intro i hi
        by_cases hiN : i < N
        · rw [show q' i = q i from if_pos hiN]
          rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
          have hu_le : (u : ℝ) ≤ 1 / 2 := by
            have h1 : (u : ℝ) ≤ (t' (i + 1) : ℝ) := hu2
            have h2 : (t' (i + 1) : ℝ) ≤ (t' N : ℝ) := hmono' (by omega)
            rw [ht'N] at h2
            linarith
          have h2u : 2 * (u : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
            constructor <;> linarith [unitInterval.nonneg u]
          let u2 : I := ⟨2 * (u : ℝ), h2u⟩
          have htrans_val : ((γOf x).trans γ₂) u = γOf x u2 := by
            rw [Path.trans_apply, dif_pos hu_le]
          rw [htrans_val]
          refine hsub i hiN ⟨u2, ⟨?_, ?_⟩, rfl⟩
          · change (t i : ℝ) ≤ 2 * (u : ℝ)
            have h1 : (t' i : ℝ) ≤ (u : ℝ) := hu1
            simp only [t', if_pos (le_of_lt hiN), half] at h1
            linarith
          · change 2 * (u : ℝ) ≤ (t (i + 1) : ℝ)
            have h1 : (u : ℝ) ≤ (t' (i + 1) : ℝ) := hu2
            simp only [t', if_pos (Nat.succ_le_of_lt hiN), half] at h1
            linarith
        · have hiEq : i = N := by omega
          subst i
          rw [show q' N = p from if_neg (lt_irrefl N)]
          rintro _ ⟨u, ⟨hu1, _⟩, rfl⟩
          have hu_ge : 1 / 2 ≤ (u : ℝ) := by
            have h1 : (t' N : ℝ) ≤ (u : ℝ) := hu1
            rw [ht'N] at h1
            exact h1
          by_cases heq : (u : ℝ) = 1 / 2
          · have hu_le : (u : ℝ) ≤ 1 / 2 := le_of_eq heq
            have hval : ((γOf x).trans γ₂) u = x := by
              rw [Path.trans_apply, dif_pos hu_le]
              have h1 : (⟨2 * (u : ℝ), by constructor <;> linarith⟩ : I) = 1 := by
                ext; simp [heq]
              simp [h1]
            rw [hval]
            exact hx
          · have hu_gt : ¬ (u : ℝ) ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne hu_ge (Ne.symm heq))
            rw [Path.trans_apply, dif_neg hu_gt]
            exact hγ₂ _
      · rw [Finset.sum_range_succ, hv]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hiN : i < N := Finset.mem_range.mp hi
          rw [show q' i = q i from if_pos hiN]
          have ht1_le : (t' (i + 1) : ℝ) ≤ 1 / 2 := by
            have := hmono' (show i + 1 ≤ N by omega)
            rw [ht'N] at this
            exact this
          have ht0_le : (t' i : ℝ) ≤ 1 / 2 := by
            have := hmono' (show i ≤ N by omega)
            rw [ht'N] at this
            exact this
          have h1 : ((γOf x).trans γ₂) (t' (i + 1)) = γOf x (t (i + 1)) := by
            rw [Path.trans_apply, dif_pos ht1_le]
            congr 1
            ext
            simp [t', if_pos (Nat.succ_le_of_lt hiN), half]
            ring
          have h0 : ((γOf x).trans γ₂) (t' i) = γOf x (t i) := by
            rw [Path.trans_apply, dif_pos ht0_le]
            congr 1
            ext
            simp [t', if_pos (le_of_lt hiN), half]
            ring
          rw [h1, h0]
        · rw [show q' N = p from if_neg (lt_irrefl N)]
          have hN1_val : ((γOf x).trans γ₂) (t' (N + 1)) = y := by
            rw [ht'N1]
            exact ((γOf x).trans γ₂).target
          have hN_le : (t' N : ℝ) ≤ 1 / 2 := by rw [ht'N]
          have hN_val : ((γOf x).trans γ₂) (t' N) = x := by
            rw [Path.trans_apply, dif_pos hN_le]
            have h1 : (⟨2 * (t' N : ℝ), by constructor <;> linarith [unitInterval.nonneg (t' N)]⟩ : I) = 1 := by
              ext; simp [ht'N]
            simp [h1]
          rw [hN1_val, hN_val]
    exact (hF_any ((γOf x).trans γ₂) htrans_inc)
  have hF_prim : IsPrimOn vol Set.univ F := by
    intro e w hw _
    let p := e.val.symm (ofCLM w)
    have hlocal_eq : ∀ᶠ z in nhds w,
        F (e.val.symm (ofCLM z)) = f p (e.val.symm (ofCLM z)) + (F p - f p p) := by
      have hopen : IsOpen (ofCLM ⁻¹' (e.val.target ∩ e.val.symm ⁻¹' U p)) :=
        (e.val.isOpen_inter_preimage_symm (hUopen p)).preimage ofCLM.continuous
      have hmem : w ∈ ofCLM ⁻¹' (e.val.target ∩ e.val.symm ⁻¹' U p) := ⟨hw, hpU p⟩
      filter_upwards [hopen.mem_nhds hmem] with z hz
      have hEq := hF_local p p (e.val.symm (ofCLM z)) (hpU p) hz.2
      linear_combination hEq
    have hderiv_fp : HasDerivAt (fun z => f p (e.val.symm (ofCLM z)) + (F p - f p p))
        (coef vol e w) w :=
      (hfprim p e w hw (hpU p)).add_const (F p - f p p)
    exact hderiv_fp.congr_of_eventuallyEq hlocal_eq
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    let e : ComplexChart X := ⟨chartAt (ComplexCoordinates 1) p, chart_mem_atlas _ p⟩
    let w₀ : ℂ := toCLM (e.val p)
    have hw₀ : ofCLM w₀ ∈ e.val.target := by
      rw [show w₀ = toCLM (e.val p) from rfl, ofCLM_toCLM]
      exact e.val.map_source (mem_chart_source _ p)
    have hchart_cont : ContinuousAt (fun z => F (e.val.symm (ofCLM z))) w₀ :=
      (hF_prim e w₀ hw₀ trivial).continuousAt
    have he_cont : ContinuousAt (fun q => toCLM (e.val q)) p :=
      ContinuousAt.comp (g := fun z => toCLM z) toCLM.continuous.continuousAt
        (e.val.continuousAt (mem_chart_source _ p))
    have hcomp_cont : ContinuousAt (fun q => F (e.val.symm (ofCLM (toCLM (e.val q))))) p :=
      ContinuousAt.comp (g := fun z => F (e.val.symm (ofCLM z))) hchart_cont he_cont
    refine hcomp_cont.congr ?_
    filter_upwards [e.val.open_source.mem_nhds (mem_chart_source _ p)] with q hq
    rw [ofCLM_toCLM, e.val.left_inv hq]
  obtain ⟨p₀, _, hp₀max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.norm.continuousOn
  let e : ComplexChart X := ⟨chartAt (ComplexCoordinates 1) p₀, chart_mem_atlas _ p₀⟩
  let w₀ : ℂ := toCLM (e.val p₀)
  have hw₀ : w₀ ∈ ofCLM ⁻¹' e.val.target := by
    change ofCLM (toCLM (e.val p₀)) ∈ e.val.target
    rw [ofCLM_toCLM]
    exact e.val.map_source (mem_chart_source _ p₀)
  obtain ⟨r, hrpos, hrsub⟩ :=
    Metric.isOpen_iff.mp (e.val.open_target.preimage ofCLM.continuous) w₀ hw₀
  let h : ℂ → ℂ := fun z => F (e.val.symm (ofCLM z))
  have hh_deriv : ∀ z ∈ Metric.ball w₀ r, HasDerivAt h (coef vol e z) z :=
    fun z hz => hF_prim e z (hrsub hz) trivial
  have hh_max : IsMaxOn (norm ∘ h) (Metric.ball w₀ r) w₀ := by
    intro z _
    have hp0eq : h w₀ = F p₀ := by
      simp [h, w₀, ofCLM_toCLM, e.val.left_inv (mem_chart_source _ p₀)]
    change ‖h z‖ ≤ ‖h w₀‖
    rw [hp0eq]
    exact hp₀max (Set.mem_univ _)
  have hh_const : Set.EqOn h (Function.const ℂ (h w₀)) (Metric.ball w₀ r) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball w₀ r).isPreconnected Metric.isOpen_ball
      (fun z hz => (hh_deriv z hz).differentiableAt.differentiableWithinAt)
      (Metric.mem_ball_self hrpos) hh_max
  have hderiv_zero : HasDerivAt h 0 w₀ :=
    (hasDerivAt_const w₀ (h w₀)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrpos)) hh_const)
  have hcoef0 : coef vol e w₀ = 0 :=
    (hh_deriv w₀ (Metric.mem_ball_self hrpos)).unique hderiv_zero
  exact coef_ne_zero vol e w₀ (hvol e (ofCLM w₀) hw₀) hcoef0

end

end OMA.P_mo_373281_R1_H2

theorem OMA.solution : OMA.R_mo_373281_R1.H2 :=
  OMA.P_mo_373281_R1_H2.no_calabiYau_dim_one
