import OMAStatements.S_mo_136511

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_136511

private lemma monotone_atIndex {n : ℕ} (u : Partition n) : Monotone (atIndex u) :=
  u.2.comp Fin.clamp_monotone

-- The bound for a monotone partition is adapted from `var_lower` in proofs/mo-389354.lean.
private lemma partitionSum_le_variation {X : Type*} [PseudoEMetricSpace X]
    (f : Time → X) {n : ℕ} (u : Partition n) :
    partitionSum (fun a b ↦ edist (f a) (f b)) n u ≤ eVariationOn f univ :=
  eVariationOn.sum_le (f := f) (n := n) (monotone_atIndex u) (fun _ ↦ mem_univ _)

private lemma clamp_val_eq {n : ℕ} (i : Fin (n + 1)) : Fin.clamp i.val n = i := by
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ i.isLt)

private lemma range_partition {n : ℕ} (u : Partition n) :
    atIndex u '' Iic n = range u.1 := by
  ext x
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨Fin.clamp i n, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, Nat.le_of_lt_succ i.isLt, by simp only [atIndex, clamp_val_eq]⟩

private lemma variation_finset_partition {X : Type*} [PseudoEMetricSpace X]
    (s : Finset Time) :
    ∃ (n : ℕ) (u : Partition n), ∀ f : Time → X,
      eVariationOn f (s : Set Time) = partitionSum (fun a b ↦ edist (f a) (f b)) n u := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact ⟨0, ⟨fun _ ↦ ⟨0, by simp⟩, monotone_const⟩, fun f ↦ by simp [partitionSum]⟩
  · let n := s.card - 1
    have hc : s.card = n + 1 := by
      have := Finset.card_pos.mpr hs
      dsimp [n]
      omega
    let u : Partition n := ⟨s.orderEmbOfFin hc, (s.orderEmbOfFin hc).monotone⟩
    refine ⟨n, u, fun f ↦ ?_⟩
    have hr : atIndex u '' Iic n = (s : Set Time) :=
      (range_partition u).trans (s.range_orderEmbOfFin hc)
    rw [← hr, eVariationOn.image_range_of_monotone f (monotone_atIndex u)]
    exact Finset.sum_congr rfl (fun i _ ↦ edist_comm _ _)

private noncomputable def rationalTime (q : ℚ) : Time :=
  projIcc 0 1 zero_le_one (q : ℝ)

private lemma denseRange_rationalTime : DenseRange rationalTime :=
  (projIcc_surjective (zero_le_one : (0 : ℝ) ≤ 1)).denseRange.comp
    Rat.denseRange_cast continuous_projIcc

-- Running maxima make an arbitrary sequence of rational approximations monotone.
open Classical in
private lemma variation_eq_iSup_finsets {X : Type*} [PseudoEMetricSpace X]
    (f : Time → X) (hf : Continuous f) :
    eVariationOn f univ = ⨆ s : Finset ℚ, eVariationOn f (↑(s.image rationalTime) : Set Time) := by
  apply le_antisymm
  · conv_lhs => unfold eVariationOn
    refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
    let L (v : ℕ → Time) :=
      ∑ i ∈ Finset.range n, edist (f (partialSups v (i + 1))) (f (partialSups v i))
    have hL : Continuous L := by
      have h (j : ℕ) : Continuous (fun v : ℕ → Time ↦ partialSups v j) := by
        simp only [partialSups_eq_sup'_range]
        exact Continuous.finset_sup'_apply _ (fun a _ ↦ continuous_apply a)
      exact continuous_finsetSum _ (fun i _ ↦ (hf.comp (h (i + 1))).edist (hf.comp (h i)))
    have hdense : DenseRange (Pi.map (fun _ : ℕ ↦ rationalTime)) :=
      DenseRange.piMap (fun _ ↦ denseRange_rationalTime)
    have hbound : L u ≤ ⨆ s : Finset ℚ, eVariationOn f (↑(s.image rationalTime) : Set Time) := by
      refine hdense.induction_on u (isClosed_le hL continuous_const) (fun v ↦ ?_)
      let w : ℕ → Time := partialSups (fun i ↦ rationalTime (v i))
      let s := (Finset.range (n + 1)).image v
      have hw : ∀ i ≤ n, w i ∈ (↑(s.image rationalTime) : Set Time) := by
        intro i hi
        obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup'
          (s := Finset.range (i + 1)) Finset.nonempty_range_add_one
          (fun j ↦ rationalTime (v j))
        change w i ∈ s.image rationalTime
        rw [show w i = rationalTime (v j) by simpa only [w, partialSups_eq_sup'_range] using he]
        have hj' := Finset.mem_range.mp hj
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      exact le_iSup_of_le s (eVariationOn.sum_le_of_monotoneOn_Iic
        (f := f) ((partialSups_monotone _).monotoneOn _) hw)
    simpa only [L, hu.partialSups_eq] using hbound
  · exact iSup_le fun s ↦ eVariationOn.mono f (subset_univ _)

end OMA.S_mo_136511

open OMA.S_mo_136511

theorem OMA.solution : type_of% @OMA.S_mo_136511.main := by
  classical
  intro G X _ _ _ _ μ T γ hT hγ
  let f : G → Time → X := fun g ↦ T g ∘ γ
  have htime (g : G) : Continuous (f g) :=
    hT.comp (continuous_const.prodMk hγ)
  have hgroup (a : Time) : Continuous (fun g ↦ f g a) :=
    hT.comp (continuous_id.prodMk continuous_const)
  have hdist (a b : Time) : Measurable (fun g ↦ edist (f g a) (f g b)) :=
    ((hgroup a).edist (hgroup b)).measurable
  let F (n : ℕ) (u : Partition n) (g : G) :=
    partitionSum (fun a b ↦ edist (f g a) (f g b)) n u
  have hmeas (n : ℕ) (u : Partition n) : Measurable (F n u) := by
    unfold F partitionSum
    exact Finset.measurable_sum _ (fun i _ ↦ hdist _ _)
  have hint (n : ℕ) (u : Partition n) :
      (∫⁻ g, F n u g ∂μ) =
        partitionSum (fun a b ↦ ∫⁻ g, edist (f g a) (f g b) ∂μ) n u := by
    unfold F partitionSum
    exact lintegral_finsetSum _ (fun i _ ↦ hdist _ _)
  change (⨆ n, ⨆ u : Partition n, partitionSum
    (fun a b ↦ ∫⁻ g, edist (f g a) (f g b) ∂μ) n u) =
    (∫⁻ g, eVariationOn (f g) univ ∂μ)
  simp_rw [← hint]
  apply le_antisymm
  · exact iSup_le fun n ↦ iSup_le fun u ↦
      lintegral_mono fun g ↦ partitionSum_le_variation (f g) u
  · -- Finite unions direct the family of variations on finite sets of rational times.
    let V (s : Finset ℚ) (g : G) := eVariationOn (f g) (↑(s.image rationalTime) : Set Time)
    have hrep (s : Finset ℚ) : ∃ n u, V s = F n u := by
      obtain ⟨n, u, heq⟩ := variation_finset_partition (X := X) (s.image rationalTime)
      exact ⟨n, u, funext fun g ↦ heq (f g)⟩
    have hVmeas (s : Finset ℚ) : Measurable (V s) := by
      obtain ⟨n, u, heq⟩ := hrep s
      rw [heq]
      exact hmeas n u
    have hVmono : Monotone V := by
      intro s t hst g
      exact eVariationOn.mono (f g) (Finset.coe_subset.mpr (Finset.image_subset_image hst))
    have hVsup (g : G) : eVariationOn (f g) univ = ⨆ s, V s g :=
      variation_eq_iSup_finsets (f g) (htime g)
    simp_rw [hVsup]
    rw [lintegral_iSup_directed_of_measurable hVmeas hVmono.directed_le]
    refine iSup_le fun s ↦ ?_
    obtain ⟨n, u, heq⟩ := hrep s
    rw [heq]
    exact le_iSup_of_le n (le_iSup (fun u ↦ ∫⁻ g, F n u g ∂μ) u)
