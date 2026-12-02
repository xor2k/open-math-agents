import OMAStatements.S_mo_204409
import Mathlib

open MeasureTheory Set
open scoped ENNReal Function

namespace OMA.S_mo_204409

private abbrev unitInterval : Set ℝ := Icc 0 1

private noncomputable def μ : Measure ℝ := volume.restrict unitInterval

private instance : IsProbabilityMeasure μ where
  measure_univ := by simp [μ, Real.volume_Icc]

private lemma refMass_eq (A : Set ℝ) (hA : MeasurableSet A) : refMass A = μ.real A :=
  (measureReal_restrict_apply hA).symm

private def IsContent (m : Charge) : Prop :=
  (∀ A, 0 ≤ m A) ∧ m ∅ = 0 ∧
  (∀ A B, Disjoint A B → m (A ∪ B) = m A + m B)

-- adapted from `Ch.mono` in proofs/mo-97773.lean
private lemma IsContent.mono {m : Charge} (hm : IsContent m) {A B : Set ℝ}
    (hAB : A ⊆ B) : m A ≤ m B := by
  have h := hm.2.2 A (B \ A) disjoint_sdiff_right
  rw [union_sdiff_cancel hAB] at h
  linarith [hm.1 (B \ A)]

private lemma IsExtension.isContent {m : Charge} (hm : IsExtension m) : IsContent m :=
  ⟨hm.1, hm.2.1, hm.2.2.2.1⟩

private def probabilities : Set Charge :=
  {m | IsContent m ∧ m univ = 1}

private def extensions : Set Charge := {m | IsExtension m}

private lemma isCompact_probabilities : IsCompact probabilities := by
  let cube : Set Charge := {m | ∀ A, m A ∈ Icc (0 : ℝ) 1}
  let addLaw (p : {p : Set ℝ × Set ℝ // Disjoint p.1 p.2}) : Set Charge :=
    {m | m (p.1.1 ∪ p.1.2) = m p.1.1 + m p.1.2}
  let ends : Set Charge := {m | m ∅ = 0} ∩ {m | m univ = 1}
  have heq : probabilities = cube ∩ (ends ∩ ⋂ p, addLaw p) := by
    ext m
    simp only [probabilities, mem_ofPred_eq, mem_inter_iff, mem_iInter, cube, ends, addLaw]
    constructor
    · rintro ⟨hm, ht⟩
      refine ⟨fun A => ⟨hm.1 A, ht ▸ hm.mono (subset_univ A)⟩, ⟨hm.2.1, ht⟩, ?_⟩
      exact fun p => hm.2.2 _ _ p.2
    · rintro ⟨hb, ⟨h0, h1⟩, hadd⟩
      exact ⟨⟨fun A => (hb A).1, h0, fun A B h => hadd ⟨(A, B), h⟩⟩, h1⟩
  rw [heq]
  refine (isCompact_pi_infinite fun _ => isCompact_Icc).inter_right ?_
  exact ((isClosed_eq (continuous_apply ∅) continuous_const).inter
      (isClosed_eq (continuous_apply univ) continuous_const)).inter
    (isClosed_iInter fun p => isClosed_eq (continuous_apply (p.1.1 ∪ p.1.2))
      ((continuous_apply p.1.1).add (continuous_apply p.1.2)))

private def agreement (A : {A : Set ℝ // MeasurableSet A}) : Set Charge :=
  {m | m A.1 = refMass A.1}

private lemma isClosed_agreement (A : {A : Set ℝ // MeasurableSet A}) :
    IsClosed (agreement A) :=
  isClosed_eq (continuous_apply _) continuous_const

private lemma extensions_eq : extensions = probabilities ∩ ⋂ A, agreement A := by
  ext m
  simp only [extensions, probabilities, agreement, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  exact ⟨fun hm => ⟨⟨hm.isContent, hm.2.2.1⟩, fun A => hm.2.2.2.2 _ A.2⟩,
    fun ⟨⟨hc, h1⟩, h⟩ => ⟨hc.1, hc.2.1, h1, hc.2.2, fun A hA => h ⟨A, hA⟩⟩⟩

private lemma isCompact_extensions : IsCompact extensions := by
  rw [extensions_eq]
  exact isCompact_probabilities.inter_right (isClosed_iInter isClosed_agreement)

/-- A finite collection of measurable sets determines a finite partition by membership. -/
private lemma extensions_nonempty : extensions.Nonempty := by
  classical
  rw [extensions_eq]
  refine isCompact_probabilities.inter_iInter_nonempty agreement isClosed_agreement ?_
  intro S
  let pattern : ℝ → (S → Bool) := fun x A => if x ∈ A.1.1 then true else false
  have hp : Measurable pattern := measurable_pi_lambda _ fun A =>
    Measurable.ite A.1.2 measurable_const measurable_const
  let g : ℝ → ℝ := Function.invFun pattern ∘ pattern
  have hpre (A : Set ℝ) : MeasurableSet (g ⁻¹' A) := by
    have h : MeasurableSet (Function.invFun pattern ⁻¹' A) :=
      (Set.to_countable _).measurableSet
    exact hp h
  let m : Charge := fun A => μ.real (g ⁻¹' A)
  refine ⟨m, ⟨⟨⟨fun _ => measureReal_nonneg, by simp [m], ?_⟩, ?_⟩, ?_⟩⟩
  · intro A B hd
    have h : Disjoint (g ⁻¹' A) (g ⁻¹' B) := hd.preimage g
    exact measureReal_union h (hpre B)
  · simp [m, measureReal_def]
  · simp only [mem_iInter]
    intro A hA
    have hfix : g ⁻¹' A.1 = A.1 := by
      ext x
      have h := congrFun (Function.apply_invFun_apply (f := pattern) (a := x)) ⟨A, hA⟩
      change (if g x ∈ A.1 then true else false) = (if x ∈ A.1 then true else false) at h
      change g x ∈ A.1 ↔ x ∈ A.1
      split at h <;> split at h <;> simp_all
    change μ.real (g ⁻¹' A.1) = refMass A.1
    rw [hfix, refMass_eq _ A.2]

private lemma IsContent.inter {m : Charge} (hm : IsContent m) (X : Set ℝ) :
    IsContent (fun A => m (X ∩ A)) := by
  refine ⟨fun _ => hm.1 _, by simpa using hm.2.1, fun A B hd => ?_⟩
  change m (X ∩ (A ∪ B)) = m (X ∩ A) + m (X ∩ B)
  rw [inter_union_distrib_left]
  exact hm.2.2 _ _ (hd.mono inter_subset_right inter_subset_right)

private lemma IsContent.split {m : Charge} (hm : IsContent m) (X A : Set ℝ) :
    m (X ∩ A) + m (Xᶜ ∩ A) = m A := by
  have hd : Disjoint (X ∩ A) (Xᶜ ∩ A) :=
    disjoint_compl_right.mono inter_subset_left inter_subset_left
  rw [← hm.2.2 _ _ hd, ← union_inter_distrib_right, union_compl_self, univ_inter]

-- adapted from `Ch.biUnion` in proofs/mo-97773.lean
private lemma IsContent.biUnion {m : Charge} (hm : IsContent m)
    {ι : Type*} (s : Finset ι) (F : ι → Set ℝ) (hd : Pairwise (Disjoint on F)) :
    m (⋃ i ∈ s, F i) = ∑ i ∈ s, m (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hm.2.1]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, hm.2.2, ih]
    rw [disjoint_iUnion₂_right]
    exact fun i hi => hd (by rintro rfl; exact ha hi)

private lemma IsContent.tsum_le {m : Charge} (hm : IsContent m) {F : ℕ → Set ℝ}
    (hd : Pairwise (Disjoint on F)) :
    (∑' i, ENNReal.ofReal (m (F i))) ≤ ENNReal.ofReal (m (⋃ i, F i)) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hm.1 (F i)), ← hm.biUnion s F hd]
  exact ENNReal.ofReal_le_ofReal (hm.mono (iUnion₂_subset fun i _ => subset_iUnion F i))

/-- The two restrictions add up to Lebesgue measure on measurable sets. -/
private lemma exists_measure_inter {m : Charge} (hm : IsExtension m) (X : Set ℝ) :
    ∃ ν : Measure ℝ, ∀ A : Set ℝ, MeasurableSet A →
      ν A = ENNReal.ofReal (m (X ∩ A)) := by
  let k : Set ℝ → ℝ≥0∞ := fun A => ENNReal.ofReal (m (X ∩ A))
  let l : Set ℝ → ℝ≥0∞ := fun A => ENNReal.ofReal (m (Xᶜ ∩ A))
  have hc := hm.isContent
  have hkl (A : Set ℝ) (hA : MeasurableSet A) : k A + l A = μ A := by
    rw [show k A + l A = ENNReal.ofReal (m A) by
      exact (ENNReal.ofReal_add (hm.1 _) (hm.1 _)).symm.trans
        (congrArg ENNReal.ofReal (hc.split X A))]
    rw [hm.2.2.2.2 _ hA, refMass_eq _ hA, ofReal_measureReal]
  have hadd {F : ℕ → Set ℝ} (hF : ∀ i, MeasurableSet (F i))
      (hd : Pairwise (Disjoint on F)) : k (⋃ i, F i) = ∑' i, k (F i) := by
    have hk : (∑' i, k (F i)) ≤ k (⋃ i, F i) := (hc.inter X).tsum_le hd
    have hl : (∑' i, l (F i)) ≤ l (⋃ i, F i) := (hc.inter Xᶜ).tsum_le hd
    have hsum : k (⋃ i, F i) + l (⋃ i, F i) = (∑' i, k (F i)) + ∑' i, l (F i) := by
      rw [← ENNReal.tsum_add, hkl _ (MeasurableSet.iUnion hF), measure_iUnion hd hF]
      exact tsum_congr fun i => (hkl _ (hF i)).symm
    refine le_antisymm ?_ hk
    apply ENNReal.le_of_add_le_add_right (a := l (⋃ i, F i)) ENNReal.ofReal_ne_top
    rw [hsum]
    exact add_le_add_right hl _
  have h0 : k ∅ = 0 := by simp [k, hm.2.1]
  exact ⟨Measure.ofMeasurable (fun A _ => k A) h0 (fun _ hF hd => hadd hF hd),
    fun A hA => Measure.ofMeasurable_apply A hA⟩

private lemma half_measurable {m : Charge} (hm : IsExtension m) {X : Set ℝ}
    (hX : X ⊆ unitInterval)
    (hs : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → m (X ∩ Icc a b) = (b - a) / 2)
    (A : Set ℝ) (hA : MeasurableSet A) : m (X ∩ A) = refMass A / 2 := by
  obtain ⟨ν, hν⟩ := exists_measure_inter hm X
  let c : ℝ≥0∞ := ENNReal.ofReal ((1 : ℝ) / 2)
  have heq : ν = c • μ := by
    apply Measure.ext_of_Icc' _ _
    · intro a b _
      rw [hν _ measurableSet_Icc]
      exact ENNReal.ofReal_ne_top
    · intro a b _
      have hclip : X ∩ Icc a b = X ∩ (Icc a b ∩ unitInterval) := by
        ext x
        exact ⟨fun h => ⟨h.1, h.2, hX h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
      rw [hν _ measurableSet_Icc, hclip, Measure.smul_apply, smul_eq_mul,
        show μ (Icc a b) = volume (Icc a b ∩ unitInterval) from
          Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc]
      change ENNReal.ofReal (m (X ∩ Icc (max a 0) (min b 1))) =
        c * volume (Icc (max a 0) (min b 1))
      by_cases h : max a 0 ≤ min b 1
      · rw [hs _ _ (le_max_right _ _) h (min_le_right _ _), Real.volume_Icc]
        change ENNReal.ofReal ((min b 1 - max a 0) / 2) =
          ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (min b 1 - max a 0)
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1
        ring
      · simp [Icc_eq_empty h, hm.2.1]
  have h := congrArg (fun v : Measure ℝ => (v A).toReal) heq
  change (ν A).toReal = (c • μ).real A at h
  rw [hν _ hA, ENNReal.toReal_ofReal (hm.1 _), measureReal_ennreal_smul_apply,
    ← refMass_eq _ hA] at h
  rw [h]
  dsimp only [c]
  rw [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 : ℝ) / 2)]
  ring

end OMA.S_mo_204409

open OMA.S_mo_204409 in
theorem OMA.solution : type_of% @OMA.S_mo_204409.main := by
  obtain ⟨m, hm⟩ := isCompact_extensions.extremePoints_nonempty extensions_nonempty
  have hme := mem_extremePoints.mp hm
  refine ⟨m, hme.1, ?_⟩
  rintro ⟨X, hX, hsplit⟩
  have hExt : IsExtension m := hme.1
  have hC := hExt.isContent
  have hhalf (A : Set ℝ) (hA : MeasurableSet A) : m (X ∩ A) = refMass A / 2 :=
    half_measurable hExt hX hsplit A hA
  have hhalf_compl (A : Set ℝ) (hA : MeasurableSet A) : m (Xᶜ ∩ A) = refMass A / 2 := by
    have h := hC.split X A
    rw [hhalf A hA, hExt.2.2.2.2 A hA] at h
    linarith
  let double (Y : Set ℝ) : Charge := fun A => 2 * m (Y ∩ A)
  have hdouble (Y : Set ℝ) (hY : ∀ A, MeasurableSet A → m (Y ∩ A) = refMass A / 2) :
      double Y ∈ extensions := by
    have hI := hC.inter Y
    have hmass : refMass univ = 1 := (hExt.2.2.2.2 univ MeasurableSet.univ).symm.trans hExt.2.2.1
    refine ⟨fun A => mul_nonneg (by norm_num) (hC.1 _), ?_, ?_, ?_, ?_⟩
    · simp [double, hC.2.1]
    · change 2 * m (Y ∩ univ) = 1
      rw [hY _ MeasurableSet.univ, hmass]
      norm_num
    · intro A B hd
      simp only [double]
      have h := hI.2.2 A B hd
      dsimp only at h
      rw [h, mul_add]
    · intro A hA
      simp only [double, hY A hA]
      ring
  have hmid : midpoint ℝ (double X) (double Xᶜ) = m := by
    funext A
    rw [midpoint_eq_smul_add]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, invOf_eq_inv, double]
    linarith [hC.split X A]
  have hs : m ∈ openSegment ℝ (double X) (double Xᶜ) :=
    hmid ▸ midpoint_mem_openSegment (double X) (double Xᶜ)
  have hleft := (hme.2 _ (hdouble X hhalf) _ (hdouble Xᶜ hhalf_compl) hs).1
  have hmass : m X = 1 / 2 := by
    simpa only [inter_eq_left.mpr hX, sub_zero] using hsplit 0 1 le_rfl zero_le_one le_rfl
  have hh := congrFun hleft X
  change 2 * m (X ∩ X) = m X at hh
  rw [inter_self, hmass] at hh
  norm_num at hh
