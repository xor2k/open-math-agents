import OMAStatements.S_mo_308214

open OMA.S_mo_308214

namespace OMA.P308214

open scoped Manifold ContDiff Topology

section target

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- evaluation at a point -/
noncomputable def ev (x : M) : Fn I M →ₐ[ℝ] ℝ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

theorem bump (x : M) {U : Set M} (hU : U ∈ 𝓝 x) : ∃ f : SmoothBumpFunction I x, tsupport f ⊆ U :=
  (SmoothBumpFunction.nhds_basis_support (I := I) hU).ex_mem

/-- a bump function as an element of the algebra -/
noncomputable def sm {x : M} (f : SmoothBumpFunction I x) : Fn I M := ⟨f, f.contMDiff⟩

theorem sep {x y : M} (h : ∀ f : Fn I M, f x = f y) : x = y := by
  by_contra hxy
  obtain ⟨f, hf⟩ := bump (I := I) x (isOpen_compl_singleton.mem_nhds hxy : ({y}ᶜ : Set M) ∈ 𝓝 x)
  have h1 : f x = f y := h (sm f)
  have h2 : f y = 0 := by
    by_contra h3
    exact hf (subset_tsupport _ h3) rfl
  rw [f.eq_one, h2] at h1
  exact one_ne_zero h1

theorem point [CompactSpace M] (φ : Fn I M →ₐ[ℝ] ℝ) : ∃ x : M, ∀ f, φ f = f x := by
  by_contra h
  push Not at h
  choose f hf using h
  let g : M → Fn I M := fun x => f x - algebraMap ℝ (Fn I M) (φ (f x))
  have g0 : ∀ x, φ (g x) = 0 := by
    intro x
    show φ (f x - algebraMap ℝ (Fn I M) (φ (f x))) = 0
    rw [map_sub, AlgHom.commutes]
    exact sub_self _
  have g1 : ∀ x, g x x ≠ 0 := fun x h => hf x (sub_eq_zero.1 h).symm
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | g x y ≠ 0}) fun x _ =>
    (isOpen_ne_fun (g x).contMDiff.continuous continuous_const).mem_nhds (g1 x)
  let h : Fn I M := ∑ x ∈ t, g x * g x
  have h0 : φ h = 0 := by
    show φ (∑ x ∈ t, g x * g x) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_mul, g0, zero_mul]
  have h1 : ∀ y, h y ≠ 0 := by
    intro y
    have e : h y = ∑ x ∈ t, g x y * g x y := by
      show ev y (∑ x ∈ t, g x * g x) = _
      rw [map_sum]
      rfl
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    rw [e]
    exact (Finset.sum_pos' (fun z _ => mul_self_nonneg (g z y)) ⟨x, hx, mul_self_pos.2 hy⟩).ne'
  let k : Fn I M := ⟨fun y => (h y)⁻¹, h.contMDiff.inv₀ h1⟩
  have hk : h * k = 1 := by
    ext y
    exact mul_inv_cancel₀ (h1 y)
  have h2 := congrArg φ hk
  rw [map_mul, h0, zero_mul, map_one] at h2
  exact zero_ne_one h2

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]

theorem continuous_of (F : N → M) (hF : ∀ f : Fn I M, ContMDiff J 𝓘(ℝ, ℝ) ∞ fun y => f (F y)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun y U hU => ?_
  obtain ⟨f, hf⟩ := bump (I := I) (F y) hU
  have h1 : ContinuousAt (fun z => f (F z)) y := (hF (sm f)).continuous.continuousAt
  have h2 : f (F y) ≠ 0 := by
    rw [f.eq_one]
    exact one_ne_zero
  have h3 : ∀ᶠ z in 𝓝 y, f (F z) ≠ 0 := h1.eventually_ne h2
  show F ⁻¹' U ∈ 𝓝 y
  filter_upwards [h3] with z hz
  exact hf (subset_tsupport _ hz)

theorem smooth_of (F : N → M) (hF : ∀ f : Fn I M, ContMDiff J 𝓘(ℝ, ℝ) ∞ fun y => f (F y)) : ContMDiff J I ∞ F := by
  have hc := continuous_of F hF
  intro y
  rw [contMDiffAt_iff_target]
  refine ⟨hc.continuousAt, ?_⟩
  obtain ⟨f, -⟩ := bump (I := I) (F y) Filter.univ_mem
  let u : M → E := fun x => f x • extChartAt I (F y) x
  have hu : ContMDiff I 𝓘(ℝ, E) ∞ u := f.contMDiff_smul contMDiffOn_extChartAt
  let L := (Module.finBasis ℝ E).equivFunL
  have h1 : ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ fun x => L (u x) :=
    L.contDiff.contMDiff.comp hu
  have h2 : ContMDiff J 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ fun z => L (u (F z)) :=
    contMDiff_pi_space.2 fun i => hF ⟨fun x => L (u x) i, contMDiff_pi_space.1 h1 i⟩
  have h3 : ContMDiff J 𝓘(ℝ, E) ∞ fun z => L.symm (L (u (F z))) := L.symm.contDiff.contMDiff.comp h2
  refine (h3 y).congr_of_eventuallyEq ?_
  have h4 : ∀ᶠ z in 𝓝 y, f (F z) = 1 := hc.continuousAt.eventually f.eventuallyEq_one
  filter_upwards [h4] with z hz
  show extChartAt I (F y) (F z) = L.symm (L (f (F z) • extChartAt I (F y) (F z)))
  rw [ContinuousLinearEquiv.symm_apply_apply, hz, one_smul]

theorem bijective [CompactSpace M] :
    Function.Bijective (pullback : ContMDiffMap J I N M ∞ → (Fn I M →ₐ[ℝ] Fn J N)) := by
  constructor
  · intro F G h
    ext y
    exact sep (I := I) fun f => congrArg (fun Φ : Fn I M →ₐ[ℝ] Fn J N => Φ f y) h
  · intro Φ
    choose F hF using fun y : N => point ((ev (I := J) y).comp Φ)
    have h : ∀ f : Fn I M, ContMDiff J 𝓘(ℝ, ℝ) ∞ fun y => f (F y) := by
      intro f
      have e : (fun y => f (F y)) = Φ f := funext fun y => (hF y f).symm
      rw [e]
      exact (Φ f).contMDiff
    refine ⟨⟨F, smooth_of F h⟩, ?_⟩
    ext f y
    exact (hF y f).symm

end target

section both

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

theorem comp_eq (e : Fn I M ≃ₐ[ℝ] Fn J N) (F : ContMDiffMap I J M N ∞) (G : ContMDiffMap J I N M ∞)
    (hF : pullback F = (e.symm : Fn J N →ₐ[ℝ] Fn I M)) (hG : pullback G = (e : Fn I M →ₐ[ℝ] Fn J N)) (y : N) :
    F (G y) = y := by
  refine sep (I := J) fun f => ?_
  have h1 : f (F (G y)) = e.symm f (G y) := congrArg (fun Φ : Fn J N →ₐ[ℝ] Fn I M => Φ f (G y)) hF
  have h2 : e.symm f (G y) = e (e.symm f) y := congrArg (fun Φ : Fn I M →ₐ[ℝ] Fn J N => Φ (e.symm f) y) hG
  rw [h1, h2, e.apply_symm_apply]

theorem diffeo : Nonempty (Diffeomorph I J M N ∞) ↔ Nonempty (Fn I M ≃ₐ[ℝ] Fn J N) := by
  constructor
  · rintro ⟨D⟩
    let F : ContMDiffMap I J M N ∞ := ⟨D, D.contMDiff⟩
    let G : ContMDiffMap J I N M ∞ := ⟨D.symm, D.symm.contMDiff⟩
    refine ⟨AlgEquiv.ofAlgHom (pullback G) (pullback F) ?_ ?_⟩
    · ext f y
      exact congrArg f (D.apply_symm_apply y)
    · ext f x
      exact congrArg f (D.symm_apply_apply x)
  · rintro ⟨e⟩
    obtain ⟨G, hG⟩ := (bijective (I := I) (M := M) (J := J) (N := N)).2 (e : Fn I M →ₐ[ℝ] Fn J N)
    obtain ⟨F, hF⟩ := (bijective (I := J) (M := N) (J := I) (N := M)).2 (e.symm : Fn J N →ₐ[ℝ] Fn I M)
    exact ⟨{ toFun := F, invFun := G, left_inv := comp_eq e.symm G F hG hF, right_inv := comp_eq e F G hF hG,
             contMDiff_toFun := F.contMDiff, contMDiff_invFun := G.contMDiff }⟩

end both

end OMA.P308214

theorem OMA.solution : type_of% @OMA.S_mo_308214.main := by
  intro E _ _ _ H _ I M _ _ _ _ _
  refine ⟨fun φ => ?_, fun E' _ _ H' _ J N _ _ => ⟨OMA.P308214.bijective, fun h1 h2 h3 h4 => OMA.P308214.diffeo⟩⟩
  obtain ⟨x, hx⟩ := OMA.P308214.point φ
  exact ⟨x, hx, fun y hy => OMA.P308214.sep (I := I) fun f => (hy f).symm.trans (hx f)⟩
