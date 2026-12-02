import OMAStatements.S_mo_340025

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OMA.P_mo_340025

open OMA.S_mo_340025

/-- The sets that distinguish the paired points at only countably many indices. -/
private abbrev pairSpace {Y : Type} (l r : ℝ → Y) : MeasurableSpace Y where
  MeasurableSet' s := {a | ¬ (l a ∈ s ↔ r a ∈ s)}.Countable
  measurableSet_empty := by simp
  measurableSet_compl s hs := by simpa only [Set.mem_compl_iff, not_iff_not] using hs
  measurableSet_iUnion s hs := by
    classical
    refine (Set.countable_iUnion hs).mono ?_
    intro a ha
    by_contra hn
    have h i : l a ∈ s i ↔ r a ∈ s i := by
      by_contra hi
      exact hn (Set.mem_iUnion.2 ⟨i, hi⟩)
    exact ha (by simp only [Set.mem_iUnion, h])

private abbrev targetSpace : MeasurableSpace (ℝ × Bool) :=
  MeasurableSpace.generateFrom (Set.range fun x : ℝ × Bool => ({x} : Set (ℝ × Bool)))

private lemma measurable_target_mk (b : Bool) :
    @Measurable ℝ (ℝ × Bool) _ targetSpace (fun a => (a, b)) := by
  have h : Measurable (fun a : ℝ => (a, b)) := measurable_id.prodMk measurable_const
  refine h.mono le_rfl (MeasurableSpace.generateFrom_le ?_)
  rintro _ ⟨x, rfl⟩
  exact measurableSet_singleton x

private lemma targetSpace_le :
    targetSpace ≤ pairSpace (fun a => (a, false)) (fun a => (a, true)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨x, rfl⟩
  change {a : ℝ | ¬ ((a, false) ∈ ({x} : Set (ℝ × Bool)) ↔
    (a, true) ∈ ({x} : Set (ℝ × Bool)))}.Countable
  refine (Set.countable_singleton x.1).mono ?_
  intro a ha
  by_contra hn
  have hl : (a, false) ≠ x := fun h => hn (congrArg Prod.fst h)
  have hr : (a, true) ≠ x := fun h => hn (congrArg Prod.fst h)
  exact ha (by simp [hl, hr])

private lemma counterexample :
    ∃ (A X : Type) (mA : MeasurableSpace A) (mX : MeasurableSpace X),
      letI := mA
      letI := mX
      ∃ ν μ : Kernel A X, IsMarkovKernel ν ∧ IsMarkovKernel μ ∧
        (∀ a, ν a ≪ μ a) ∧ ¬ JointDensity ν μ := by
  classical
  refine ⟨ℝ, ℝ × Bool, inferInstance, targetSpace, ?_⟩
  let : MeasurableSpace (ℝ × Bool) := targetSpace
  let : MeasurableSingletonClass (ℝ × Bool) :=
    ⟨fun x => MeasurableSpace.GenerateMeasurable.basic _ ⟨x, rfl⟩⟩
  let c : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hc : c ≠ 0 := by simp [c]
  have hDirac (b : Bool) : Measurable (fun a : ℝ => Measure.dirac (a, b)) :=
    Measure.measurable_dirac.comp (measurable_target_mk b)
  let ν : Kernel ℝ (ℝ × Bool) := ⟨_, hDirac false⟩
  let μ : Kernel ℝ (ℝ × Bool) :=
    ⟨fun a => c • (Measure.dirac (a, false) + Measure.dirac (a, true)),
      Measure.measurable_of_measurable_coe _ fun s hs => by
        simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
        exact measurable_const.mul
          (((Measure.measurable_coe hs).comp (hDirac false)).add
            ((Measure.measurable_coe hs).comp (hDirac true)))⟩
  refine ⟨ν, μ, ⟨fun _ => Measure.dirac.isProbabilityMeasure⟩, ⟨fun a => ⟨?_⟩⟩, ?_, ?_⟩
  · change (c • (Measure.dirac (a, false) + Measure.dirac (a, true))) Set.univ = 1
    simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  · intro a
    exact (Measure.AbsolutelyContinuous.rfl.add_right _).smul_right hc
  · rintro ⟨f, hf, _, hIntegral⟩
    let t : Set (ℝ × (ℝ × Bool)) := (fun p => ENNReal.ofReal (f p)) ⁻¹' ({0} : Set ℝ≥0∞)ᶜ
    have ht : MeasurableSet t := hf.ennreal_ofReal (measurableSet_singleton 0).compl
    have hprod : (inferInstance : MeasurableSpace (ℝ × (ℝ × Bool))) ≤
        pairSpace (fun a => (a, (a, false))) (fun a => (a, (a, true))) := by
      change MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _ ≤ _
      refine sup_le ?_ ?_
      · rintro _ ⟨s, _, rfl⟩
        change {a : ℝ | ¬ (a ∈ s ↔ a ∈ s)}.Countable
        simp
      · rintro _ ⟨s, hs, rfl⟩
        exact targetSpace_le s hs
    have hcount : {a : ℝ | ¬ ((a, (a, false)) ∈ t ↔ (a, (a, true)) ∈ t)}.Countable :=
      hprod t ht
    apply Set.not_countable_univ (α := ℝ)
    refine hcount.mono ?_
    intro a _
    have hμ (b : Bool) : μ a {(a, b)} = c := by
      cases b <;> simp [μ, Measure.add_apply, Measure.smul_apply]
    have hvalue (b : Bool) : c * ENNReal.ofReal (f (a, (a, b))) = ν a {(a, b)} := by
      simpa only [Measure.restrict_singleton, hμ, lintegral_smul_measure, lintegral_dirac,
        smul_eq_mul] using hIntegral a {(a, b)} (measurableSet_singleton _)
    have hνfalse : ν a {(a, false)} = 1 :=
      Measure.dirac_apply_of_mem (Set.mem_singleton _)
    have hνtrue : ν a {(a, true)} = 0 := by
      change Measure.dirac (a, false) {(a, true)} = 0
      simp
    have hleft : ENNReal.ofReal (f (a, (a, false))) ≠ 0 := by
      intro hzero
      simpa [hzero, hνfalse] using hvalue false
    have hright : ENNReal.ofReal (f (a, (a, true))) = 0 := by
      exact (mul_eq_zero.mp ((hvalue true).trans hνtrue)).resolve_left hc
    change ¬ (ENNReal.ofReal (f (a, (a, false))) ≠ 0 ↔
      ENNReal.ofReal (f (a, (a, true))) ≠ 0)
    exact fun h => h.mp hleft hright

end OMA.P_mo_340025

theorem OMA.solution : type_of% @OMA.S_mo_340025.main := by
  refine ⟨?_, OMA.P_mo_340025.counterexample⟩
  intro A X _ _ _ ν μ _ _ hac
  refine ⟨fun p => (ν.rnDeriv μ p.1 p.2).toReal, (ν.measurable_rnDeriv μ).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_⟩
  intro a s hs
  rw [← Kernel.setLIntegral_rnDeriv (hac a) hs]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ν.rnDeriv_ne_top μ (a := a))] with x hx
  exact ENNReal.ofReal_toReal hx
