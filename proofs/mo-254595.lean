import OMAStatements.S_mo_254595
import Mathlib

namespace OMA.P_mo_254595

open MeasureTheory Set Cardinal OMA.S_mo_254595

/-- the unit interval -/
abbrev X : Type := Set.Icc (0 : ℝ) 1

/-- the product space of all 0-1 functions on X -/
def Y : Type := X → Bool

instance : TopologicalSpace Y := inferInstanceAs (TopologicalSpace (X → Bool))
instance : CompactSpace Y := inferInstanceAs (CompactSpace (X → Bool))
instance : T2Space Y := inferInstanceAs (T2Space (X → Bool))
instance : MeasurableSpace Y := borel Y
instance : BorelSpace Y := ⟨rfl⟩

/-- the zero function -/
def y0 : Y := fun _ => false

/-- indicator of a point -/
noncomputable def e (x : X) : Y := fun s => by classical exact decide (s = x)

lemma e_apply (x s : X) : e x s = true ↔ s = x := by simp [e]

lemma e_ne (x s : X) (h : s ≠ x) : e x s = y0 s := by simp [e, y0, h]

lemma baire_le (Z : Type) [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] :
    baireSigma Z ≤ ‹MeasurableSpace Z› :=
  iSup_le fun g => g.continuous.measurable.comap_le

lemma sing_meas (c : X) : @MeasurableSet X (baireSigma X) {c} := by
  have h0 : @MeasurableSet ℝ (borel ℝ) {0} := measurableSet_singleton (0 : ℝ)
  have : @MeasurableSet X (MeasurableSpace.comap (fun z : X => dist z c) (borel ℝ)) {c} :=
    ⟨{0}, h0, by ext z; simp⟩
  exact le_iSup (fun f : ContinuousMap X ℝ => MeasurableSpace.comap (fun z : X => f z) (borel ℝ))
    ⟨fun z => dist z c, by fun_prop⟩ _ this

lemma cnt_meas {D : Set X} (hD : D.Countable) : @MeasurableSet X (baireSigma X) D := by
  letI : MeasurableSpace X := baireSigma X
  haveI : MeasurableSingletonClass X := ⟨sing_meas⟩
  exact hD.measurableSet

lemma meas_of_const_off {f : X → ℝ} {C : Set X} (hC : C.Countable) (c : ℝ)
    (h : ∀ x, x ∉ C → f x = c) : @Measurable X ℝ (baireSigma X) (borel ℝ) f := by
  intro B _
  by_cases hc : c ∈ B
  · have hsub : (f ⁻¹' B)ᶜ ⊆ C := by
      intro x hx
      by_contra hxC
      exact hx (by rw [mem_preimage, h x hxC]; exact hc)
    have := @MeasurableSet.compl X _ (baireSigma X) (cnt_meas (hC.mono hsub))
    rwa [compl_compl] at this
  · have hsub : f ⁻¹' B ⊆ C := by
      intro x hx
      by_contra hxC
      exact hc (by rw [mem_preimage, h x hxC] at hx; exact hx)
    exact cnt_meas (hC.mono hsub)

lemma exists_cnt (g : ContinuousMap Y ℝ) :
    ∃ C : Set X, C.Countable ∧ ∀ x, x ∉ C → g (e x) = g y0 := by
  have hU : ∀ m : ℕ, ∃ I : Finset X, ∀ x, x ∉ I → |g (e x) - g y0| < 1 / ((m : ℝ) + 1) := by
    intro m
    have ho : IsOpen {y : Y | |g y - g y0| < 1 / ((m : ℝ) + 1)} :=
      isOpen_lt (by fun_prop) continuous_const
    have hmem : y0 ∈ {y : Y | |g y - g y0| < 1 / ((m : ℝ) + 1)} := by
      simp only [mem_setOf_eq, sub_self, abs_zero]; positivity
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 ho y0 hmem
    refine ⟨I, fun x hx => hsub ?_⟩
    intro i hi
    have hix : i ≠ x := fun h => hx (h ▸ hi)
    rw [e_ne x i hix]
    exact (hu i hi).2
  choose I hI using hU
  refine ⟨⋃ m, (I m : Set X), countable_iUnion fun m => (I m).countable_toSet, fun x hx => ?_⟩
  by_contra hne
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hne))
  have hxm : x ∉ I m := fun h => hx (mem_iUnion.2 ⟨m, h⟩)
  have := hI m x hxm
  linarith

lemma e_meas : @Measurable X Y (baireSigma X) (baireSigma Y) e := by
  have key : (baireSigma Y).comap e ≤ baireSigma X := by
    show (⨆ g : ContinuousMap Y ℝ,
      MeasurableSpace.comap (fun z : Y => g z) (borel ℝ)).comap e ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun g => ?_
    rw [MeasurableSpace.comap_comp]
    obtain ⟨C, hC, hg⟩ := exists_cnt g
    exact (meas_of_const_off (f := (fun z : Y => g z) ∘ e) hC (g y0) hg).comap_le
  exact Measurable.of_comap_le key

lemma dirac_reg (y : Y) : (Measure.dirac y).Regular where
  lt_top_of_isCompact := fun K _ => measure_lt_top _ _
  outerRegular := by
    intro A hA r hr
    by_cases hy : y ∈ A
    · refine ⟨univ, subset_univ _, isOpen_univ, ?_⟩
      rw [Measure.dirac_apply' _ hA, indicator_of_mem hy] at hr
      simpa using hr
    · refine ⟨{y}ᶜ, subset_compl_singleton_iff.2 hy, isOpen_compl_singleton, ?_⟩
      rw [Measure.dirac_apply' _ hA, indicator_of_notMem hy] at hr
      rw [Measure.dirac_apply' _ (measurableSet_singleton y).compl]
      simpa using hr
  innerRegular := by
    intro U hU r hr
    by_cases hy : y ∈ U
    · refine ⟨{y}, singleton_subset_iff.2 hy, isCompact_singleton, ?_⟩
      rw [Measure.dirac_apply' _ hU.measurableSet, indicator_of_mem hy] at hr
      rw [Measure.dirac_apply' _ (measurableSet_singleton y)]
      simpa using hr
    · rw [Measure.dirac_apply' _ hU.measurableSet, indicator_of_notMem hy] at hr
      exact absurd hr not_lt_zero'

lemma exists_nonborel : ∃ S : Set X, ¬ @MeasurableSet X (borel X) S := by
  by_contra h
  push_neg at h
  have hb : borel X = MeasurableSpace.generateFrom (TopologicalSpace.countableBasis X) :=
    (TopologicalSpace.isBasis_countableBasis X).borel_eq_generateFrom
  have h1 := MeasurableSpace.cardinal_measurableSet_le_continuum
    (s := TopologicalSpace.countableBasis X)
    ((TopologicalSpace.countable_countableBasis X).le_aleph0.trans aleph0_le_continuum)
  have h2 : #(Set X) ≤ #{t // @MeasurableSet X
      (MeasurableSpace.generateFrom (TopologicalSpace.countableBasis X)) t} :=
    Cardinal.mk_le_of_injective (f := fun s => ⟨s, hb ▸ h s⟩)
      (fun a b hab => by simpa using hab)
  have h3 : #(Set X) = 2 ^ 𝔠 := by rw [Cardinal.mk_set, Cardinal.mk_Icc_real zero_lt_one]
  exact absurd (h2.trans h1) (by rw [h3]; exact not_le.2 (Cardinal.cantor _))

end OMA.P_mo_254595

open MeasureTheory Set OMA.S_mo_254595 OMA.P_mo_254595 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254595.main) := by
  intro h
  obtain ⟨S, hS⟩ := exists_nonborel
  have hopen : IsOpen {y : Y | ∃ s ∈ S, y s = true} := by
    have : {y : Y | ∃ s ∈ S, y s = true} = ⋃ s ∈ S, (fun y : Y => y s) ⁻¹' {true} := by
      ext y; simp
    rw [this]
    exact isOpen_biUnion fun s _ => (isOpen_discrete _).preimage (continuous_apply s)
  have hk := h X Y (@ProbabilityTheory.Kernel.deterministic X Y (baireSigma X) (baireSigma Y) e
    e_meas) (fun x => Measure.dirac (e x))
    (fun x => by
      rw [@ProbabilityTheory.Kernel.deterministic_apply X Y (baireSigma X) (baireSigma Y)]
      infer_instance)
    (fun x => dirac_reg (e x))
    (fun x E hE => by
      rw [@ProbabilityTheory.Kernel.deterministic_apply X Y (baireSigma X) (baireSigma Y),
        @Measure.dirac_apply' Y (baireSigma Y) _ _ hE,
        Measure.dirac_apply' _ (baire_le Y E hE)])
    {y : Y | ∃ s ∈ S, y s = true}
    hopen.measurableSet
  have hmem : ∀ x : X, e x ∈ {y : Y | ∃ s ∈ S, y s = true} ↔ x ∈ S := by
    intro x
    constructor
    · rintro ⟨s, hs, hsx⟩
      rwa [(e_apply x s).1 hsx] at hs
    · intro hx
      exact ⟨x, hx, (e_apply x x).2 rfl⟩
  have h1 : @MeasurableSet ℝ (borel ℝ) ({1}ᶜ) :=
    MeasurableSpace.measurableSet_generateFrom (by show IsOpen ({1}ᶜ : Set ℝ); exact isOpen_compl_singleton)
  have h2 := hk h1
  have h3 : (fun x : X => ((Measure.dirac (e x)) {y : Y | ∃ s ∈ S, y s = true}).toReal) ⁻¹' {1}ᶜ
      = Sᶜ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    rw [Measure.dirac_apply' _ hopen.measurableSet]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem ((hmem x).2 hx)]; simp [hx]
    · rw [indicator_of_notMem (fun hh => hx ((hmem x).1 hh))]; simp [hx]
  rw [h3] at h2
  have h4 := @MeasurableSet.compl X _ (borel X) h2
  rw [compl_compl] at h4
  exact hS h4
