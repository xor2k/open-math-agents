import OMAStatements.S_mo_267820
open OMA.S_mo_267820
open Set Filter Topology

namespace Mo267820

def glueSetoid : Setoid (Bool × ℝ) where
  r := GlueRel
  iseqv := by
    constructor
    · intro a
      exact Or.inl rfl
    · intro a b h
      rcases h with h | ⟨ha, hb, h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hb, ha, h.symm⟩
    · intro a b c hab hbc
      rcases hab with rfl | ⟨ha, hb, hab⟩
      · exact hbc
      rcases hbc with rfl | ⟨hb', hc, hbc⟩
      · exact Or.inr ⟨ha, hb, hab⟩
      · exact Or.inr ⟨ha, hc, hab.trans hbc⟩

lemma chart_eq (b c : Bool) (x y : ℝ) :
    chartInv b x = chartInv c y ↔ GlueRel (b, x) (c, y) := by
  constructor
  · intro h
    exact Quotient.exact (s := glueSetoid) h
  · exact Quot.sound

lemma cross_eq (x y : ℝ) :
    chartInv false x = chartInv true y ↔ 0 < x ∧ y = x ^ 2 := by
  rw [chart_eq]
  simp only [GlueRel, Prod.mk.injEq, Bool.false_eq_true, false_and, false_or,
    Prod.snd, Prod.fst, Bool.false_eq_true, if_false, if_true]
  constructor
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, h.symm⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨hx, by positivity, rfl⟩

lemma chart_injective (b : Bool) : Function.Injective (chartInv b) := by
  intro x y h
  rcases (chart_eq b b x y).mp h with h | ⟨hx, hy, h⟩
  · exact congrArg Prod.snd h
  · cases b
    · change x ^ 2 = y ^ 2 at h
      have hp : (x - y) * (x + y) = 0 := by nlinarith only [h]
      rcases mul_eq_zero.mp hp with he | he <;> linarith
    · exact h

def atlasTopology : TopologicalSpace M where
  IsOpen U := IsOpen (chartInv false ⁻¹' U) ∧ IsOpen (chartInv true ⁻¹' U)
  isOpen_univ := by simp
  isOpen_inter := by
    intro U V hU hV
    exact ⟨hU.1.inter hV.1, hU.2.inter hV.2⟩
  isOpen_sUnion := by
    intro S h
    change IsOpen (chartInv false ⁻¹' ⋃₀ S) ∧ IsOpen (chartInv true ⁻¹' ⋃₀ S)
    simp only [preimage_sUnion]
    exact ⟨isOpen_iUnion fun U => isOpen_iUnion fun hU => (h U hU).1,
      isOpen_iUnion fun U => isOpen_iUnion fun hU => (h U hU).2⟩

instance : TopologicalSpace M := atlasTopology

lemma chart_continuous (b : Bool) : Continuous (chartInv b) := by
  rw [continuous_def]
  intro U hU
  change IsOpen (chartInv false ⁻¹' U) ∧ IsOpen (chartInv true ⁻¹' U) at hU
  cases b
  · exact hU.1
  · exact hU.2

lemma own_image (b : Bool) (U : Set ℝ) :
    chartInv b ⁻¹' (chartInv b '' U) = U := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    exact chart_injective b he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma true_preimage (U : Set ℝ) :
    chartInv true ⁻¹' (chartInv false '' U) = Ioi 0 ∩ Real.sqrt ⁻¹' U := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨hp, rfl⟩ := (cross_eq x y).mp hxy
    refine ⟨?_, ?_⟩
    · change 0 < x ^ 2
      positivity
    · change Real.sqrt (x ^ 2) ∈ U
      rwa [Real.sqrt_sq hp.le]
  · rintro ⟨hy, hU⟩
    change 0 < y at hy
    exact ⟨Real.sqrt y, hU, (cross_eq _ _).mpr
      ⟨Real.sqrt_pos.2 hy, (Real.sq_sqrt hy.le).symm⟩⟩

lemma false_preimage (U : Set ℝ) :
    chartInv false ⁻¹' (chartInv true '' U) =
      Ioi 0 ∩ (fun x : ℝ => x ^ 2) ⁻¹' U := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨hp, rfl⟩ := (cross_eq x y).mp hyx.symm
    exact ⟨hp, hy⟩
  · rintro ⟨hx, hU⟩
    exact ⟨x ^ 2, hU, ((cross_eq x (x ^ 2)).mpr ⟨hx, rfl⟩).symm⟩

lemma square_continuous : Continuous (fun x : ℝ => x ^ 2) :=
  continuous_id.pow 2

lemma chart_open (b : Bool) : IsOpenMap (chartInv b) := by
  intro U hU
  change IsOpen (chartInv false ⁻¹' (chartInv b '' U)) ∧
    IsOpen (chartInv true ⁻¹' (chartInv b '' U))
  cases b
  · rw [own_image, true_preimage]
    exact ⟨hU, isOpen_Ioi.inter (hU.preimage Real.continuous_sqrt)⟩
  · rw [false_preimage, own_image]
    exact ⟨isOpen_Ioi.inter (hU.preimage square_continuous), hU⟩

lemma chart_embedding (b : Bool) : IsOpenEmbedding (chartInv b) := by
  first
  | exact (chart_open b).isOpenEmbedding (chart_continuous b) (chart_injective b)
  | exact (chart_open b).isOpenEmbedding (chart_injective b) (chart_continuous b)
  | exact IsOpenEmbedding.of_continuous_injective_isOpenMap
      (chart_continuous b) (chart_injective b) (chart_open b)
  | exact?

lemma chart_cover : range (chartInv false) ∪ range (chartInv true) = univ := by
  apply eq_univ_of_forall
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨b, x⟩
  cases b
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

lemma eventually_pos : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x :=
  self_mem_nhdsWithin

lemma right_tendsto {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (hf : Continuous f) : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
  (hf.tendsto 0).mono_left nhdsWithin_le_nhds

lemma not_t2 : ¬ T2Space M := by
  intro h
  letI : T2Space M := h
  have h₁ := right_tendsto (chart_continuous false)
  have hc : Continuous (fun x : ℝ => chartInv true (x ^ 2)) :=
    (chart_continuous true).comp square_continuous
  have h₂ : Tendsto (chartInv false) (𝓝[>] (0 : ℝ)) (𝓝 (chartInv true 0)) := by
    have hh := right_tendsto hc
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
    apply hh.congr'
    exact eventually_pos.mono fun x hx => ((cross_eq x (x ^ 2)).mpr ⟨hx, rfl⟩).symm
  have he := tendsto_nhds_unique h₁ h₂
  exact (lt_irrefl (0 : ℝ)) ((cross_eq 0 0).mp he).1

lemma square_deriv (x : ℝ) : deriv (fun t : ℝ => t ^ 2) x = 2 * x := by
  convert ((hasDerivAt_id x).pow 2).deriv using 1 <;> simp <;> ring

lemma no_metric (s : ℝ) : ¬ HasMetric s := by
  rintro ⟨g₁, g₂, hc₁, hc₂, hg₁, hg₂, ht⟩
  let f : ℝ → ℝ := fun x => (2 * x) ^ 2 * g₂ (x ^ 2)
  have hf : Continuous f :=
    ((continuous_const.mul continuous_id).pow 2).mul (hc₂.comp square_continuous)
  have hz : f 0 = 0 := by simp [f]
  have h₁ := right_tendsto hc₁
  have h₂ : Tendsto g₁ (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
    apply (right_tendsto hf).congr'
    refine eventually_pos.mono fun x hx => ?_
    simpa [f, square_deriv] using (ht x hx).symm
  have he : g₁ 0 = f 0 := tendsto_nhds_unique h₁ h₂
  simpa [he, hz] using hg₁ 0

lemma smooth_sqrt : ContDiffOn ℝ (↑(⊤ : ℕ∞)) Real.sqrt (Ioi 0) := by
  intro x hx
  have hp : 0 < x := hx
  apply ContDiffAt.contDiffWithinAt
  first
  | exact Real.contDiffAt_sqrt (ne_of_gt hp)
  | exact Real.contDiffAt_sqrt hp
  | exact?

end Mo267820

theorem OMA.solution : type_of% @OMA.S_mo_267820.main := by
  refine ⟨Mo267820.atlasTopology, Mo267820.chart_embedding false,
    Mo267820.chart_embedding true, Mo267820.chart_cover, Mo267820.cross_eq,
    ?_, Mo267820.smooth_sqrt, Mo267820.not_t2, Mo267820.no_metric 1,
    Mo267820.no_metric (-1)⟩
  exact (contDiff_id.pow 2).contDiffOn
