import OMAStatements.S_mo_275935
import Mathlib

open OMA.S_mo_275935
open MeasureTheory unitInterval
open scoped BigOperators ENNReal

lemma clique_event_measurable (n : ℕ) (H : SimpleGraph (Fin n)) :
    MeasurableSet {G : SimpleGraph (Fin n) | H ≤ G} := by
  have hS : MeasurableSet {s : Set (Sym2 (Fin n)) | H.edgeSet ⊆ s} :=
    MeasurableSet.of_discrete
  convert hS.preimage SimpleGraph.measurable_edgeSet using 1
  ext G
  simp

lemma clique_graph_probability (n : ℕ) (p : I) (H : SimpleGraph (Fin n)) :
    SimpleGraph.binomialRandom (Fin n) p {G | H ≤ G} =
      (toNNReal p : ℝ≥0∞) ^ H.edgeSet.ncard := by
  classical
  let μ : Sym2 (Fin n) → Measure Prop := fun i =>
    toNNReal p • Measure.dirac (i ∈ (Sym2.diagSetᶜ : Set (Sym2 (Fin n)))) +
      toNNReal (σ p) • Measure.dirac False
  let B : Sym2 (Fin n) → Set Prop := fun i =>
    if i ∈ H.edgeSet then {True} else if i ∈ Sym2.diagSet then {False} else Set.univ
  have hsum : (toNNReal p : ℝ≥0∞) + (toNNReal (σ p) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_one]
    congr 1
    apply NNReal.eq
    change (p : ℝ) + (1 - (p : ℝ)) = 1
    ring
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    ⟨by simp [μ]⟩
  have hE : (fun (s : Set (Sym2 (Fin n))) i => i ∈ s) ''
      (SimpleGraph.edgeSet '' {G | H ≤ G}) = Set.pi (↑(Finset.univ : Finset (Sym2 (Fin n)))) B := by
    ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_univ, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩ i
      by_cases hi : i ∈ H.edgeSet
      · have : i ∈ G.edgeSet := (show H.edgeSet ⊆ G.edgeSet by simpa using hG) hi
        simp [B, hi, this]
      · by_cases hd : i ∈ (Sym2.diagSet : Set (Sym2 (Fin n)))
        · have : i ∉ G.edgeSet := fun h => (G.edgeSet_subset_compl_diagSet h) hd
          simp only [B, if_neg hi, if_pos hd, Set.mem_singleton_iff]
          exact eq_false this
        · simp only [B, if_neg hi, if_neg hd, Set.mem_univ]
    · intro hf
      let S : Set (Sym2 (Fin n)) := {i | f i}
      have hH : H.edgeSet ⊆ S := by
        intro i hi
        have h := hf i
        simpa [B, hi, S] using h
      have hD : S ⊆ Sym2.diagSetᶜ := by
        intro i hi hd
        have hne : i ∉ H.edgeSet := fun h => (H.edgeSet_subset_compl_diagSet h) hd
        have h := hf i
        have hn : f i = False := by
          simpa only [B, if_neg hne, if_pos hd, Set.mem_singleton_iff] using h
        exact Eq.mp hn hi
      have he : (SimpleGraph.fromEdgeSet S).edgeSet = S := by
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        ext i
        exact ⟨fun h => h.1, fun h => ⟨h, hD h⟩⟩
      refine ⟨S, ⟨SimpleGraph.fromEdgeSet S, ?_, he⟩, rfl⟩
      simpa [← SimpleGraph.edgeSet_subset_edgeSet, he] using hH
  unfold SimpleGraph.binomialRandom
  rw [Measure.comap_apply]
  case hfi => exact SimpleGraph.edgeSet_injective
  case hf => exact fun _ _ => MeasurableSet.of_discrete
  case hs => exact clique_event_measurable n H
  unfold ProbabilityTheory.setBernoulli
  rw [Measure.comap_apply]
  case hfi => exact fun s t h => Set.ext fun i => Iff.of_eq (congrFun h i)
  case hf => exact fun _ _ => MeasurableSet.of_discrete
  case hs => exact MeasurableSet.of_discrete
  change Measure.infinitePi μ _ = _
  rw [hE, Measure.infinitePi_pi μ (fun _ _ => MeasurableSet.of_discrete)]
  have hB (i : Sym2 (Fin n)) : μ i (B i) =
      if i ∈ H.edgeSet then (toNNReal p : ℝ≥0∞) else 1 := by
    by_cases hi : i ∈ H.edgeSet
    · have h : ¬ i.IsDiag := H.edgeSet_subset_compl_diagSet hi
      simp [μ, B, hi, h, Measure.add_apply, Measure.smul_apply]
    · by_cases hd : i ∈ (Sym2.diagSet : Set (Sym2 (Fin n)))
      · have h : i.IsDiag := hd
        simp [μ, B, hi, h, Measure.add_apply, Measure.smul_apply, hsum]
      · have h : ¬ i.IsDiag := hd
        simp [B, hi, h]
  simp only [hB, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  congr 1
  have hF : (Finset.univ.filter fun i => i ∈ H.edgeSet) = H.edgeSet.toFinset := by
    ext i
    simp
  rw [hF]
  simpa using (Set.ncard_coe_finset H.edgeSet.toFinset).symm

noncomputable def cliqueGraph {n : ℕ} (s : Finset (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.map (Function.Embedding.subtype (· ∈ (s : Set (Fin n))))
    (⊤ : SimpleGraph (s : Set (Fin n)))

lemma cliqueGraph_le {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    cliqueGraph s ≤ G ↔ G.IsClique (s : Set (Fin n)) := by
  change (∀ ⦃a b⦄, (cliqueGraph s).Adj a b → G.Adj a b) ↔ _
  constructor
  · intro h x hx y hy hxy
    apply h
    exact ⟨hxy, ⟨⟨x, hx⟩, ⟨y, hy⟩, by simpa using hxy, rfl, rfl⟩⟩
  · intro h x y he
    rcases he with ⟨hne, ⟨a, b, _, rfl, rfl⟩⟩
    exact h a.property b.property hne

lemma cliqueGraph_edges {n : ℕ} (s : Finset (Fin n)) :
    (cliqueGraph s).edgeSet.ncard = s.card.choose 2 := by
  classical
  unfold cliqueGraph
  rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective]
  · have hc := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := (s : Set (Fin n)))
    have he : (⊤ : SimpleGraph (s : Set (Fin n))).edgeSet.ncard =
      (⊤ : SimpleGraph (s : Set (Fin n))).edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset]
      exact Set.ncard_coe_finset _
    rw [he, hc]
    simp
  · exact (Function.Embedding.subtype (· ∈ (s : Set (Fin n)))).sym2Map.injective

lemma clique_count {n r : ℕ} (G : SimpleGraph (Fin n)) :
    cliqueDensity r G =
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        Set.indicator {H : SimpleGraph (Fin n) | cliqueGraph s ≤ H} (fun _ => (1 : ℝ)) G) /
      (n.choose r : ℝ) := by
  classical
  unfold cliqueDensity
  congr 1
  rw [Finset.sum_congr rfl (fun s _ => Set.indicator_apply _ _ _), ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  apply congrArg Finset.card
  ext s
  simp [cliqueGraph_le]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

lemma clique_expectation_convex (n r : ℕ) (h : ∀ p : I, expectedDensity n r p = (p : ℝ) ^ r.choose 2) :
    ConvexOn ℝ (Set.Icc 0 1) (fun p : ℝ =>
        if h : p ∈ Set.Icc 0 1 then expectedDensity n r ⟨p, h⟩ else 0) := by
  refine ((convexOn_pow (r.choose 2)).subset ?_ (convex_Icc 0 1)).congr ?_
  · exact fun _ hx => hx.1
  · intro p hp
    simp [hp, h]

theorem OMA.solution : type_of% @OMA.S_mo_275935.main := by
  intro n r hr
  have h (p : I) :
      expectedDensity n r p = (p : ℝ) ^ r.choose 2 := by
    classical
    let A (s : Finset (Fin n)) : Set (SimpleGraph (Fin n)) := {G | cliqueGraph s ≤ G}
    have hA (s : Finset (Fin n)) : MeasurableSet (A s) :=
      clique_event_measurable n _
    have hi (s : Finset (Fin n)) :
        Integrable ((A s).indicator (fun _ => (1 : ℝ))) (SimpleGraph.binomialRandom (Fin n) p) :=
      (integrable_const _).indicator (hA s)
    have hterm (s : Finset (Fin n)) (hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard r) :
        (∫ G, (A s).indicator (fun _ => (1 : ℝ)) G ∂SimpleGraph.binomialRandom (Fin n) p) =
          (p : ℝ) ^ r.choose 2 := by
      have hcard : s.card = r := (Finset.mem_powersetCard.mp hs).2
      rw [integral_indicator (hA s)]
      simp only [integral_const, Measure.real, smul_eq_mul, mul_one]
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      rw [show SimpleGraph.binomialRandom (Fin n) p (A s) =
        (toNNReal p : ℝ≥0∞) ^ (cliqueGraph s).edgeSet.ncard from clique_graph_probability n p _,
        cliqueGraph_edges, hcard, ENNReal.toReal_pow]
      rfl
    unfold expectedDensity
    simp only [clique_count, integral_div]
    rw [integral_finsetSum _ (fun s _ => hi s)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hn : (n.choose r : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hr).ne'
    exact mul_div_cancel_left₀ _ hn
  exact ⟨h, clique_expectation_convex n r h⟩
