import OMAStatements.S_mo_328720

open Set Filter Topology Manifold
open OMA.S_mo_328720

namespace OMA.Mo328720Proof

private theorem rank_iff_minors (A : E →ₗ[ℂ] E) :
    Module.finrank ℂ A.range ≤ 1 ↔ ∀ u v i j, minor A u v i j = 0 := by
  constructor
  · intro h u v i j
    let a : A.range := ⟨A u, ⟨u, rfl⟩⟩
    let b : A.range := ⟨A v, ⟨v, rfl⟩⟩
    by_cases hz : Module.finrank ℂ A.range = 0
    · let _ : Subsingleton A.range := Module.finrank_zero_iff.mp hz
      have ha : A u = 0 := congrArg Subtype.val (Subsingleton.elim a 0)
      simp [minor, ha]
    · have h₁ : Module.finrank ℂ A.range = 1 := by omega
      obtain ⟨w, _, hw⟩ := finrank_eq_one_iff'.mp h₁
      obtain ⟨c, hc⟩ := hw a
      obtain ⟨d, hd⟩ := hw b
      have ha : A u = c • (w : E) := (congrArg Subtype.val hc).symm
      have hb : A v = d • (w : E) := (congrArg Subtype.val hd).symm
      simp only [minor, ha, hb, Pi.smul_apply, smul_eq_mul]
      ring
  · intro h
    by_cases hA : ∃ u, A u ≠ 0
    · obtain ⟨u, hu⟩ := hA
      obtain ⟨i, hi⟩ : ∃ i, A u i ≠ 0 := by
        by_contra! hzero
        exact hu (funext hzero)
      have hr : A.range ≤ ℂ ∙ A u := by
        rintro _ ⟨v, rfl⟩
        refine Submodule.mem_span_singleton.mpr ⟨A v i / A u i, ?_⟩
        funext j
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
        have hj := sub_eq_zero.mp (h u v i j)
        calc
          A v i * A u j = A u j * A v i := mul_comm _ _
          _ = A u i * A v j := hj.symm
          _ = A v j * A u i := mul_comm _ _
      exact (Submodule.finrank_mono hr).trans (finrank_span_singleton hu).le
    · have hz : A = 0 := by
        apply LinearMap.ext
        intro u
        exact not_ne_iff.mp (fun h => hA ⟨u, h⟩)
      rw [hz, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le _

private theorem chart_minors {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace E N] (f : M → N) (x y : M) (hy : y ∈ locus f) :
    ∀ u v i j, minor (inCharts f x y) u v i j = 0 := by
  apply (rank_iff_minors _).mp
  let e := chartAt E x
  let d := chartAt E (f x)
  let P : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (e y)).toLinearMap
  let Q : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) d (f y)).toLinearMap
  change Module.finrank ℂ (Q.comp ((D f y).comp P)).range ≤ 1
  rw [LinearMap.range_comp]
  calc
    _ ≤ Module.finrank ℂ ((D f y).comp P).range := Submodule.finrank_map_le _ _
    _ ≤ Module.finrank ℂ (D f y).range :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    _ ≤ 1 := hy

private theorem isolated {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace E N] (f : M → N) (x : M) (hx : x ∈ locus f)
    (ht : transverse f x) : ∃ U, IsOpen U ∧ U ∩ locus f = {x} := by
  obtain ⟨u, v, i, j, L, hL⟩ := ht
  let e := chartAt E x
  let g : E → E := fun z k => minor (inCharts f x (e.symm z)) (u k) (v k) (i k) (j k)
  let p := hL.toOpenPartialHomeomorph g
  have hp : (p : E → E) = g := hL.toOpenPartialHomeomorph_coe
  have hx₀ : x ∈ e.source := mem_chart_source E x
  have hx₁ : e x ∈ p.source := hL.mem_toOpenPartialHomeomorph_source
  have vanish (y : M) (hy₀ : y ∈ e.source) (hy : y ∈ locus f) : p (e y) = 0 := by
    rw [hp]
    funext k
    change minor (inCharts f x (e.symm (e y))) (u k) (v k) (i k) (j k) = 0
    rw [e.left_inv hy₀]
    exact chart_minors f x y hy _ _ _ _
  refine ⟨e.source ∩ e ⁻¹' p.source, e.isOpen_inter_preimage p.open_source, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨hy₀, hy₁⟩, hy⟩
    apply Set.mem_singleton_iff.mpr
    apply e.injOn hy₀ hx₀
    exact p.injOn hy₁ hx₁ ((vanish y hy₀ hy).trans (vanish x hx₀ hx).symm)
  · intro hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨⟨hx₀, hx₁⟩, hx⟩

end OMA.Mo328720Proof

theorem OMA.solution : type_of% @OMA.S_mo_328720.main := by
  intro M N _ _ _ _ _ f _ hc ht
  have hd : IsDiscrete (locus f) :=
    isDiscrete_iff_forall_mem_exists_isOpen.mpr (fun x hx => Mo328720Proof.isolated f x hx (ht x hx))
  have hf : (locus f).Finite := by
    let _ : DiscreteTopology (locus f) := isDiscrete_iff_discreteTopology.mp hd
    let _ : CompactSpace (locus f) := isCompact_iff_compactSpace.mp hc.isCompact
    exact Set.finite_coe_iff.mp finite_of_compact_of_discrete
  refine ⟨fun x => Mo328720Proof.rank_iff_minors (D f x), hf, ?_⟩
  intro t hT
  let _ : TopologicalSpace (locus f) := t
  let _ : T1Space (locus f) := hT
  let _ : Finite (locus f) := hf
  have hdim := topologicalKrullDim_zero_of_discreteTopology (locus f)
  refine ⟨hdim, ?_⟩
  rintro ⟨x, hx⟩
  apply le_antisymm hdim
  apply Order.krullDim_nonneg_iff.mpr
  exact ⟨⟨{⟨x, hx⟩}, isIrreducible_singleton, isClosed_singleton⟩⟩
