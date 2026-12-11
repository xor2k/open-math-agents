import OMAStatements.S_mo_453128

noncomputable section

open Set Filter Topology
open scoped UniformConvergence Pointwise

namespace OMA.QCompletionProof

open OMA.S_mo_453128

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

private theorem empty_test : (∅ : Set (WeakDual 𝕜 E)) ∈ testSets 𝕜 E := by
  intro ε hε
  exact ⟨univ, univ_mem, by simp⟩

private theorem union_test {S T : Set (WeakDual 𝕜 E)}
    (hS : S ∈ testSets 𝕜 E) (hT : T ∈ testSets 𝕜 E) :
    S ∪ T ∈ testSets 𝕜 E := by
  intro ε hε
  obtain ⟨U, hU, hSU⟩ := hS ε hε
  obtain ⟨V, hV, hTV⟩ := hT ε hε
  exact ⟨U ∩ V, inter_mem hU hV, fun x hx φ hφ =>
    hφ.elim (hSU x hx.1 φ) (hTV x hx.2 φ)⟩

private theorem singleton_test (φ : WeakDual 𝕜 E) :
    {φ} ∈ testSets 𝕜 E := by
  intro ε hε
  have hc : Continuous (fun x : E => φ x) := (WeakDual.toStrongDual φ).continuous
  have hb : (fun x : E => φ x) ⁻¹' Metric.ball 0 ε ∈ 𝓝 (0 : E) :=
    hc.continuousAt (by simpa only [map_zero] using Metric.ball_mem_nhds (0 : 𝕜) hε)
  refine ⟨_, hb, fun x hx ψ hψ => ?_⟩
  rw [Set.mem_singleton_iff.mp hψ]
  exact mem_ball_zero_iff.mp hx

private theorem nhds_basis (f : Ambient 𝕜 E) :
    (𝓝 f).HasBasis
      (fun p : Set (WeakDual 𝕜 E) × ℝ => p.1 ∈ testSets 𝕜 E ∧ 0 < p.2)
      (fun p => {g | ∀ φ ∈ p.1, dist (values 𝕜 E g φ) (values 𝕜 E f φ) < p.2}) := by
  exact UniformOnFun.hasBasis_nhds_of_basis _ _ _ _
    ⟨∅, empty_test⟩ (fun S hS T hT =>
      ⟨S ∪ T, union_test hS hT, subset_union_left, subset_union_right⟩)
    Metric.uniformity_basis_dist

private theorem approx_iff_closure {A : Set (Ambient 𝕜 E)} {f : Ambient 𝕜 E} :
    Approximates 𝕜 E A f ↔ f ∈ closure A := by
  rw [mem_closure_iff_nhds]
  constructor
  · intro h U hU
    obtain ⟨⟨S, ε⟩, ⟨hS, hε⟩, hsub⟩ := (nhds_basis f).mem_iff.mp hU
    obtain ⟨g, hg, hd⟩ := h S hS ε hε
    exact ⟨g, hsub hd, hg⟩
  · intro h S hS ε hε
    obtain ⟨g, hg, hgA⟩ := h _ ((nhds_basis f).mem_iff.mpr ⟨(S, ε), ⟨hS, hε⟩, Subset.rfl⟩)
    exact ⟨g, hgA, hg⟩

private theorem value_cont (φ : WeakDual 𝕜 E) :
    Continuous (fun f : Ambient 𝕜 E => values 𝕜 E f φ) :=
  (UniformOnFun.uniformContinuous_eval_of_mem 𝕜 _ (mem_singleton φ)
    (singleton_test φ)).continuous

private theorem ambient_t2 : T2Space (Ambient 𝕜 E) := by
  let F : Ambient 𝕜 E → (WeakDual 𝕜 E → 𝕜) := values 𝕜 E
  have hc : Continuous F := continuous_pi value_cont
  exact T2Space.of_injective_continuous (UniformOnFun.toFun _).injective hc

private theorem completion_of_closure {A : Set (Ambient 𝕜 E)} {f : Ambient 𝕜 E}
    (hA : ∀ g ∈ A, InCompletion 𝕜 E g) (hf : f ∈ closure A) :
    InCompletion 𝕜 E f := by
  have ht : Tendsto (id : Ambient 𝕜 E → Ambient 𝕜 E) (𝓝[A] f) (𝓝 f) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have : (𝓝[A] f).NeBot := (mem_closure_iff_clusterPt.mp hf).neBot
  refine ⟨?_, ?_, ?_⟩
  · intro φ ψ
    exact closure_minimal (fun g hg => (hA g hg).1 φ ψ)
      (isClosed_eq (value_cont (φ + ψ)) ((value_cont φ).add (value_cont ψ))) hf
  · intro c φ
    exact closure_minimal (fun g hg => (hA g hg).2.1 c φ)
      (isClosed_eq (value_cont (c • φ)) (continuous_const.mul (value_cont φ))) hf
  · intro S hS
    have hu := UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp ht S hS
    apply (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hu).continuous
    exact (eventually_mem_nhdsWithin.mono fun g hg => (hA g hg).2.2 S hS).frequently

private theorem generated_completion {f : Ambient 𝕜 E} (hf : Generated 𝕜 E f) :
    InCompletion 𝕜 E f := by
  induction hf with
  | eval x =>
    refine ⟨fun φ ψ => rfl, fun c φ => rfl, fun S hS => ?_⟩
    exact (WeakDual.eval_continuous x).comp continuous_subtype_val
  | add hf hg ihf ihg =>
    obtain ⟨hfa, hfs, hfc⟩ := ihf
    obtain ⟨hga, hgs, hgc⟩ := ihg
    refine ⟨fun φ ψ => ?_, fun c φ => ?_, fun S hS => (hfc S hS).add (hgc S hS)⟩
    · simp only [UniformOnFun.toFun_add, Pi.add_apply, hfa, hga]
      ac_rfl
    · simp only [UniformOnFun.toFun_add, Pi.add_apply, hfs, hgs, mul_add]
  | smul c hf ih =>
    obtain ⟨hfa, hfs, hfc⟩ := ih
    refine ⟨fun φ ψ => ?_, fun d φ => ?_, fun S hS => ?_⟩
    · simp only [UniformOnFun.toFun_smul, Pi.smul_apply, smul_eq_mul, hfa, mul_add]
    · simp only [UniformOnFun.toFun_smul, Pi.smul_apply, smul_eq_mul, hfs]
      ac_rfl
    · exact continuous_const.mul (hfc S hS)
  | approx A hA hB hF ih =>
    exact completion_of_closure ih (approx_iff_closure.mp hF)

private def generatedSubmodule : Submodule 𝕜 (Ambient 𝕜 E) where
  carrier := {f | Generated 𝕜 E f}
  zero_mem' := by
    change Generated 𝕜 E (0 : Ambient 𝕜 E)
    convert Generated.eval (𝕜 := 𝕜) (E := E) 0 using 1
    apply (UniformOnFun.toFun _).injective
    funext φ
    exact (map_zero (WeakDual.toStrongDual φ)).symm
  add_mem' := Generated.add
  smul_mem' := Generated.smul

private theorem bounded_iff (M : Submodule 𝕜 (Ambient 𝕜 E)) (A : Set M) :
    Bornology.IsVonNBounded 𝕜 A ↔
      HasBounds 𝕜 E (Subtype.val '' A : Set (Ambient 𝕜 E)) := by
  have hb : (𝓝 (0 : M)).HasBasis
      (fun p : Set (WeakDual 𝕜 E) × ℝ => p.1 ∈ testSets 𝕜 E ∧ 0 < p.2)
      (fun p => {g : M | ∀ φ ∈ p.1, ‖values 𝕜 E (g : Ambient 𝕜 E) φ‖ < p.2}) := by
    rw [nhds_subtype_eq_comap]
    simpa [dist_zero_right] using (nhds_basis (0 : Ambient 𝕜 E)).comap (Subtype.val : M → _)
  rw [hb.isVonNBounded_iff]
  constructor
  · intro h S hS
    obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (h (S, 1) ⟨hS, zero_lt_one⟩)
    let c : 𝕜 := ((max r 0 : ℝ) : 𝕜)
    have hc : r ≤ ‖c‖ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (le_max_right r 0)]
      exact le_max_left r 0
    refine ⟨‖c‖, ?_⟩
    rintro g ⟨a, ha, rfl⟩ φ hφ
    obtain ⟨b, hb', rfl⟩ := Set.mem_smul_set.mp (hr c hc ha)
    change ‖c * values 𝕜 E (b : Ambient 𝕜 E) φ‖ ≤ ‖c‖
    rw [norm_mul]
    calc
      _ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left (le_of_lt (hb' φ hφ)) (norm_nonneg c)
      _ = _ := mul_one _
  · intro h
    rintro ⟨S, ε⟩ ⟨hS, hε⟩
    obtain ⟨C, hC⟩ := h S hS
    apply absorbs_iff_norm.mpr
    refine ⟨(max C 0 + 1) / ε, fun c hc a ha => ?_⟩
    have hpos : 0 < ‖c‖ := lt_of_lt_of_le (div_pos (by positivity) hε) hc
    apply (Set.mem_smul_set_iff_inv_smul_mem₀ (norm_pos_iff.mp hpos) _ _).mpr
    intro φ hφ
    change ‖c⁻¹ * values 𝕜 E (a : Ambient 𝕜 E) φ‖ < ε
    rw [norm_mul, norm_inv, ← div_eq_inv_mul]
    apply (div_lt_iff₀ hpos).mpr
    have hle := (div_le_iff₀ hε).mp hc
    have hbound := hC _ ⟨a, ha, rfl⟩ φ hφ
    rw [mul_comm ε]
    linarith [le_max_left C (0 : ℝ)]

private theorem generated_quasiComplete :
    QuasiCompleteSpace 𝕜 (generatedSubmodule (𝕜 := 𝕜) (E := E)) := by
  let M := generatedSubmodule (𝕜 := 𝕜) (E := E)
  refine ⟨fun {A} hA hclosed => ?_⟩
  let B : Set (Ambient 𝕜 E) := (Subtype.val : M → Ambient 𝕜 E) '' A
  have hB : HasBounds 𝕜 E B := (bounded_iff M A).mp hA
  have hgen : ∀ g ∈ B, Generated 𝕜 E g := by
    rintro g ⟨a, ha, rfl⟩
    exact a.property
  have hBC : IsClosed B := by
    apply closure_eq_iff_isClosed.mp
    refine Subset.antisymm (fun f hf => ?_) subset_closure
    have hmem : f ∈ M := Generated.approx B hgen hB (approx_iff_closure.mpr hf)
    let a : M := ⟨f, hmem⟩
    have ha : a ∈ closure A := closure_subtype.mpr hf
    rw [hclosed.closure_eq] at ha
    exact ⟨a, ha, rfl⟩
  exact isUniformEmbedding_subtype_val.isUniformInducing.isComplete_iff.mp
    hBC.isComplete

private theorem generated_mem {f : Ambient 𝕜 E} (hf : Generated 𝕜 E f)
    (M : Submodule 𝕜 (Ambient 𝕜 E)) (hM : QuasiCompleteSpace 𝕜 M)
    (he : ∀ x : E, evaluation 𝕜 E x ∈ M) : f ∈ M := by
  have : T2Space (Ambient 𝕜 E) := ambient_t2
  have : ContinuousConstSMul 𝕜 M := by
    constructor
    intro c
    have hc : UniformContinuous (fun g : Ambient 𝕜 E => c • g) :=
      uniformContinuous_const_smul c
    exact continuous_induced_rng.mpr (hc.continuous.comp continuous_subtype_val)
  induction hf with
  | eval x => exact he x
  | add hf hg ihf ihg => exact M.add_mem ihf ihg
  | smul c hf ih => exact M.smul_mem c ih
  | approx A hA hB hF ih =>
    let B : Set M := (Subtype.val : M → Ambient 𝕜 E) ⁻¹' A
    have hBA : (Subtype.val : M → Ambient 𝕜 E) '' B = A := by
      ext g
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hg
        exact ⟨⟨g, ih g hg⟩, hg, rfl⟩
    have hb : Bornology.IsVonNBounded 𝕜 B := (bounded_iff M B).mpr (hBA ▸ hB)
    have hc : IsComplete (closure B) := hM.quasiComplete hb.closure isClosed_closure
    have hi := isUniformEmbedding_subtype_val.isUniformInducing.isComplete_iff.mpr hc
    have hsub : A ⊆ (Subtype.val : M → Ambient 𝕜 E) '' closure B := by
      rw [← hBA]
      exact image_mono subset_closure
    obtain ⟨a, ha, rfl⟩ := closure_minimal hsub hi.isClosed (approx_iff_closure.mp hF)
    exact a.property

end OMA.QCompletionProof

open OMA.S_mo_453128 OMA.QCompletionProof in
theorem OMA.solution : type_of% @OMA.S_mo_453128.main := by
  intro 𝕜 E _ _ _ _ _ _ f
  constructor
  · intro hf M _ hM he
    exact generated_mem hf M hM he
  · intro hf
    exact hf generatedSubmodule (fun g hg => generated_completion hg)
      generated_quasiComplete (fun x => Generated.eval x)
