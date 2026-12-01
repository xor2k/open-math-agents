import OMAStatements.S_mo_306974
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected numbers of small clusters in a random binary square

We establish:
1. For every `k : ℕ` and `p ∈ [0, 1]`, `meanCount k p L / L^2 → density k p` as `L → ∞`,
   by decomposing placements of each size-`k` animal into interior placements (whose
   animal and boundary lie entirely inside the `L × L` window) and `O(L)` boundary placements.
2. For `k = 1, 2, 3, 4`, exact enumeration of the animals and their boundary sizes yields
   explicit polynomials for `density k p` whose successive differences `density k p - density (k+1) p`
   are strictly positive on `(0, 1)` via Bernstein-basis decompositions, implying
   `meanCount (k+1) p L < meanCount k p L` for all sufficiently large `L`.
-/

namespace MO306974Proof

open OMA.S_mo_306974
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators

section PercolationMeasure
open scoped Classical

lemma isProbabilityMeasure_bernoulli (p : unitInterval) :
    IsProbabilityMeasure (bernoulliMeasure true false p) := by
  refine ⟨?_⟩
  rw [bernoulliMeasure_apply p MeasurableSet.univ]
  simp

lemma prescribed_eq_univ_pi {V : Type*} [Fintype V] (S T : Finset V) (hST : Disjoint S T) :
    {ω : V → Bool | SitePercolation.prescribed S T ω} =
      Set.univ.pi (fun i : V => if i ∈ S then {true} else if i ∈ T then {false} else Set.univ) := by
  ext ω
  simp only [Set.mem_ofPred_eq, SitePercolation.prescribed, Set.mem_univ_pi]
  constructor
  · rintro ⟨hS, hT⟩ i
    by_cases hiS : i ∈ S
    · simp [hiS, hS i hiS]
    · by_cases hiT : i ∈ T
      · simp [hiS, hiT, hT i hiT]
      · simp [hiS, hiT]
  · intro h
    refine ⟨fun i hiS => ?_, fun i hiT => ?_⟩
    · have hi := h i
      simpa [hiS] using hi
    · have hiS : i ∉ S := Finset.disjoint_right.mp hST hiT
      have hi := h i
      simpa [hiS, hiT] using hi

lemma measurableSet_prescribed {V : Type*} [Fintype V] (S T : Finset V) (hST : Disjoint S T) :
    MeasurableSet {ω : V → Bool | SitePercolation.prescribed S T ω} := by
  rw [prescribed_eq_univ_pi S T hST]
  refine MeasurableSet.univ_pi (fun i => ?_)
  split_ifs
  · exact MeasurableSet.singleton true
  · exact MeasurableSet.singleton false
  · exact MeasurableSet.univ

lemma siteLaw_isProbability {V : Type*} [Fintype V] (p : unitInterval) :
    IsProbabilityMeasure (SitePercolation.siteLaw (V := V) p) := by
  have : ∀ _ : V, IsProbabilityMeasure (bernoulliMeasure true false p) :=
    fun _ => isProbabilityMeasure_bernoulli p
  dsimp [SitePercolation.siteLaw]
  infer_instance

lemma siteLaw_prescribed_real {V : Type*} [Fintype V] (p : unitInterval)
    (S T : Finset V) (hST : Disjoint S T) :
    (SitePercolation.siteLaw p).real {ω : V → Bool | SitePercolation.prescribed S T ω} =
      (p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ T.card := by
  have : ∀ _ : V, IsProbabilityMeasure (bernoulliMeasure true false p) :=
    fun _ => isProbabilityMeasure_bernoulli p
  have : IsProbabilityMeasure (SitePercolation.siteLaw (V := V) p) := siteLaw_isProbability p
  rw [prescribed_eq_univ_pi S T hST]
  dsimp [SitePercolation.siteLaw]
  rw [Measure.real_def, Measure.pi_pi]
  have hfactor : ∀ i : V,
      (bernoulliMeasure true false p
        (if i ∈ S then {true} else if i ∈ T then {false} else Set.univ)).toReal =
      if i ∈ S then (p : ℝ) else if i ∈ T then 1 - (p : ℝ) else 1 := by
    intro i
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      rw [bernoulliMeasure_apply p (MeasurableSet.singleton true)]
      simp [unitInterval.toNNReal]
      rfl
    · by_cases hiT : i ∈ T
      · simp only [hiS, hiT, ↓reduceIte]
        rw [bernoulliMeasure_apply p (MeasurableSet.singleton false)]
        simp [unitInterval.toNNReal, unitInterval.coe_symm_eq]
        rfl
      · simp only [hiS, hiT, ↓reduceIte]
        rw [bernoulliMeasure_apply p MeasurableSet.univ]
        simp
  rw [ENNReal.toReal_prod]
  simp_rw [hfactor]
  have hprod : (∏ i : V, if i ∈ S then (p : ℝ) else if i ∈ T then 1 - (p : ℝ) else 1) =
      (∏ _i ∈ S, (p : ℝ)) * (∏ _i ∈ T, (1 - (p : ℝ))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
    have hS : (Finset.univ.filter (fun i : V => i ∈ S)) = S := by ext; simp
    rw [hS]
    have h1 : ∏ x ∈ S, (if x ∈ S then (p : ℝ) else if x ∈ T then 1 - (p : ℝ) else 1) =
        ∏ _x ∈ S, (p : ℝ) := by
      refine Finset.prod_congr rfl (fun x hx => ?_)
      simp [hx]
    have h2 : ∏ x ∈ Finset.univ.filter (fun i : V => i ∉ S),
        (if x ∈ S then (p : ℝ) else if x ∈ T then 1 - (p : ℝ) else 1) =
        ∏ _x ∈ T, (1 - (p : ℝ)) := by
      have hsub : T ⊆ Finset.univ.filter (fun i : V => i ∉ S) := by
        intro x hx
        simp [Finset.disjoint_right.mp hST hx]
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl (fun x hx => ?_)
        have hxS : x ∉ S := Finset.disjoint_right.mp hST hx
        simp [hxS, hx]
      · intro x hx hxT
        have hxS : x ∉ S := (Finset.mem_filter.mp hx).2
        simp [hxS, hxT]
    rw [h1, h2]
  rw [hprod, Finset.prod_const, Finset.prod_const]

end PercolationMeasure

section BulkLimit
open scoped Classical

lemma disjoint_boundary (A : Shape) : Disjoint A (boundary A) := by
  rw [Finset.disjoint_left]
  intro z hz hzb
  simp [boundary, hz] at hzb

lemma shift_injective (d : Site) : Function.Injective (fun z : Site => d + z) := by
  intro a b hab
  exact add_left_cancel hab

lemma card_shift (d : Site) (A : Shape) : (shift d A).card = A.card :=
  Finset.card_image_of_injective A (shift_injective d)

lemma mem_shift {d z : Site} {A : Shape} : z ∈ shift d A ↔ ∃ a ∈ A, d + a = z := by
  rw [shift, Finset.mem_image]

lemma disjoint_shift_boundary (d : Site) (A : Shape) : Disjoint (shift d A) (shift d (boundary A)) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rcases mem_shift.mp hz1 with ⟨a, ha, rfl⟩
  rcases mem_shift.mp hz2 with ⟨b, hb, hab⟩
  have hEq : b = a := add_left_cancel hab
  subst hEq
  exact Finset.disjoint_left.mp (disjoint_boundary A) ha hb

lemma disjoint_subtype_event {L : ℕ} (A : Shape) (d : Site) :
    Disjoint ((shift d A).subtype (· ∈ AnimalBulk.window L))
      ((shift d (boundary A)).subtype (· ∈ AnimalBulk.window L)) := by
  rw [Finset.disjoint_left]
  rintro ⟨z, hz⟩ h1 h2
  simp only [Finset.mem_subtype] at h1 h2
  exact Finset.disjoint_left.mp (disjoint_shift_boundary d A) h1 h2

lemma measurableSet_event (L : ℕ) (A : Shape) (d : Site) :
    MeasurableSet (AnimalBulk.event L A d) :=
  measurableSet_prescribed _ _ (disjoint_subtype_event A d)

lemma card_canon (A : Shape) : (canon A).card = A.card :=
  card_shift _ A

lemma mem_canon {A : Shape} {u : Site} :
    u ∈ canon A ↔ ∃ z ∈ A,
      (-(lower (A.image Prod.fst)), -(lower (A.image Prod.snd))) + z = u :=
  mem_shift

lemma animals_card : ∀ k : ℕ, ∀ A ∈ animals k, A.card = k
  | 0, A, hA => by simp [animals] at hA
  | 1, A, hA => by
    simp only [animals, Finset.mem_singleton] at hA
    subst hA
    simp
  | k + 2, A, hA => by
    simp only [animals, Finset.mem_biUnion, Finset.mem_image] at hA
    rcases hA with ⟨B, hB, z, hz, rfl⟩
    rw [card_canon, Finset.card_insert_of_notMem]
    · rw [animals_card (k + 1) B hB]
    · exact fun hzB => Finset.disjoint_left.mp (disjoint_boundary B) hzB hz

lemma lower_le {s : Finset ℤ} (hs : s.Nonempty) {x : ℤ} (hx : x ∈ s) : lower s ≤ x := by
  dsimp [lower]
  rw [dif_pos hs]
  exact Finset.min'_le s x hx

lemma lower_mem {s : Finset ℤ} (hs : s.Nonempty) : lower s ∈ s := by
  dsimp [lower]
  rw [dif_pos hs]
  exact Finset.min'_mem s hs

lemma exists_tight_canon {B : Shape} (hB : B.Nonempty) :
    ∃ w h, AnimalBulk.Tight (canon B) w h := by
  have h1 : (B.image Prod.fst).Nonempty := hB.image Prod.fst
  have h2 : (B.image Prod.snd).Nonempty := hB.image Prod.snd
  set x0 := lower (B.image Prod.fst)
  set y0 := lower (B.image Prod.snd)
  have hx0_mem : x0 ∈ B.image Prod.fst := lower_mem h1
  have hy0_mem : y0 ∈ B.image Prod.snd := lower_mem h2
  rcases Finset.mem_image.mp hx0_mem with ⟨zx, hzx, hzx_eq⟩
  rcases Finset.mem_image.mp hy0_mem with ⟨zy, hzy, hzy_eq⟩
  have hCB : (canon B).Nonempty := hB.image _
  have hC1 : ((canon B).image Prod.fst).Nonempty := hCB.image Prod.fst
  have hC2 : ((canon B).image Prod.snd).Nonempty := hCB.image Prod.snd
  set xmax := ((canon B).image Prod.fst).max' hC1
  set ymax := ((canon B).image Prod.snd).max' hC2
  have hxmax_mem : xmax ∈ (canon B).image Prod.fst := Finset.max'_mem _ hC1
  have hymax_mem : ymax ∈ (canon B).image Prod.snd := Finset.max'_mem _ hC2
  rcases Finset.mem_image.mp hxmax_mem with ⟨ux, hux, hux_eq⟩
  rcases Finset.mem_image.mp hymax_mem with ⟨uy, huy, huy_eq⟩
  have hnonneg : ∀ u ∈ canon B, 0 ≤ u.1 ∧ 0 ≤ u.2 := by
    intro u hu
    rcases mem_canon.mp hu with ⟨z, hz, rfl⟩
    have hx : x0 ≤ z.1 := lower_le h1 (Finset.mem_image_of_mem Prod.fst hz)
    have hy : y0 ≤ z.2 := lower_le h2 (Finset.mem_image_of_mem Prod.snd hz)
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have hux0 : 0 ≤ ux.1 := (hnonneg ux hux).1
  have huy0 : 0 ≤ uy.2 := (hnonneg uy huy).2
  refine ⟨(xmax + 1).toNat, (ymax + 1).toNat, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu
    have hu_nn := hnonneg u hu
    have hux_le : u.1 ≤ xmax := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst hu)
    have huy_le : u.2 ≤ ymax := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.snd hu)
    refine ⟨hu_nn.1, ?_, hu_nn.2, ?_⟩
    · rw [Int.toNat_of_nonneg (by omega)]; omega
    · rw [Int.toNat_of_nonneg (by omega)]; omega
  · refine ⟨(-x0, -y0) + zx, Finset.mem_image_of_mem _ hzx, ?_⟩
    simp [hzx_eq]
  · refine ⟨(-x0, -y0) + zy, Finset.mem_image_of_mem _ hzy, ?_⟩
    simp [hzy_eq]
  · refine ⟨ux, hux, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  · refine ⟨uy, huy, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    omega

lemma animals_tight : ∀ k : ℕ, ∀ A ∈ animals k, ∃ w h, AnimalBulk.Tight A w h
  | 0, A, hA => by simp [animals] at hA
  | 1, A, hA => by
    simp only [animals, Finset.mem_singleton] at hA
    subst hA
    refine ⟨1, 1, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro z hz; simp at hz; subst hz; omega
    · exact ⟨(0, 0), Finset.mem_singleton_self _, rfl⟩
    · exact ⟨(0, 0), Finset.mem_singleton_self _, rfl⟩
    · exact ⟨(0, 0), Finset.mem_singleton_self _, rfl⟩
    · exact ⟨(0, 0), Finset.mem_singleton_self _, rfl⟩
  | k + 2, A, hA => by
    simp only [animals, Finset.mem_biUnion, Finset.mem_image] at hA
    rcases hA with ⟨B, _, z, _, rfl⟩
    exact exists_tight_canon (Finset.insert_nonempty z B)

lemma tight_sides_of_mem {k : ℕ} {A : Shape} (hA : A ∈ animals k) :
    AnimalBulk.Tight A (AnimalBulk.sides A).1 (AnimalBulk.sides A).2 := by
  have hex : ∃ w h, AnimalBulk.Tight A w h := animals_tight k A hA
  dsimp [AnimalBulk.sides]
  rw [dif_pos hex]
  exact hex.choose_spec.choose_spec

lemma sides_pos_of_tight {A : Shape} {w h : ℕ} (ht : AnimalBulk.Tight A w h) :
    1 ≤ w ∧ 1 ≤ h := by
  rcases ht.xmax with ⟨zx, _, hzx⟩
  rcases ht.box zx (by assumption) with ⟨hx0, _, _, _⟩
  rcases ht.ymax with ⟨zy, _, hzy⟩
  rcases ht.box zy (by assumption) with ⟨_, _, hy0, _⟩
  omega

lemma meanCount_eq_sum (k L : ℕ) (p : unitInterval) :
    AnimalBulk.meanCount k p L =
      ∑ A ∈ animals k, ∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
        (SitePercolation.siteLaw p).real (AnimalBulk.event L A d) := by
  have : IsProbabilityMeasure (SitePercolation.siteLaw (V := ↥(AnimalBulk.window L)) p) :=
    siteLaw_isProbability p
  dsimp [AnimalBulk.meanCount, AnimalBulk.countAt]
  have hcast : ∀ ω : ↥(AnimalBulk.window L) → Bool,
      ((∑ A ∈ animals k,
        ((AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2).filter
          (fun d => ω ∈ AnimalBulk.event L A d)).card : ℕ) : ℝ) =
      ∑ A ∈ animals k, ∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
        (AnimalBulk.event L A d).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    push_cast
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases hmem : ω ∈ AnimalBulk.event L A d
    · simp [hmem]
    · simp [hmem]
  simp_rw [hcast]
  have hint1 : ∀ A ∈ animals k,
      Integrable (fun ω => ∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
        (AnimalBulk.event L A d).indicator (fun _ => (1 : ℝ)) ω)
        (SitePercolation.siteLaw p) := by
    intro A _
    refine integrable_finsetSum _ (fun d _ => ?_)
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_event L A d)
  rw [integral_finsetSum (animals k) hint1]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  have hint2 : ∀ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
      Integrable ((AnimalBulk.event L A d).indicator (fun _ => (1 : ℝ)))
        (SitePercolation.siteLaw p) :=
    fun d _ => (integrable_const (1 : ℝ)).indicator (measurableSet_event L A d)
  rw [integral_finsetSum _ hint2]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [integral_indicator (measurableSet_event L A d), setIntegral_const, smul_eq_mul, mul_one]

noncomputable def interiorPlacements (L w h : ℕ) : Finset Site :=
  (Finset.Ico (1 : ℤ) ((L : ℤ) - w)) ×ˢ (Finset.Ico (1 : ℤ) ((L : ℤ) - h))

lemma interiorPlacements_subset (L w h : ℕ) :
    interiorPlacements L w h ⊆ AnimalBulk.placements L w h := by
  intro d hd
  simp only [interiorPlacements, AnimalBulk.placements, Finset.mem_product, Finset.mem_Ico] at hd ⊢
  omega

lemma mem_window_iff {L : ℕ} {z : Site} :
    z ∈ AnimalBulk.window L ↔ 0 ≤ z.1 ∧ z.1 < (L : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (L : ℤ) := by
  simp [AnimalBulk.window, Finset.mem_product, Finset.mem_Ico, and_assoc]

lemma mem_offsets_bound {o : Site} (ho : o ∈ offsets) :
    -1 ≤ o.1 ∧ o.1 ≤ 1 ∧ -1 ≤ o.2 ∧ o.2 ≤ 1 := by
  simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma interior_event_real {k L : ℕ} {A : Shape} (hA : A ∈ animals k) (p : unitInterval)
    {d : Site} (hd : d ∈ interiorPlacements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2) :
    (SitePercolation.siteLaw p).real (AnimalBulk.event L A d) =
      (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (boundary A).card := by
  have ht := tight_sides_of_mem hA
  set w := (AnimalBulk.sides A).1
  set h := (AnimalBulk.sides A).2
  simp only [interiorPlacements, Finset.mem_product, Finset.mem_Ico] at hd
  have hS_sub : ∀ x ∈ shift d A, x ∈ AnimalBulk.window L := by
    intro x hx
    rcases mem_shift.mp hx with ⟨z, hz, rfl⟩
    have hzb := ht.box z hz
    rw [mem_window_iff]
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have hT_sub : ∀ x ∈ shift d (boundary A), x ∈ AnimalBulk.window L := by
    intro x hx
    rcases mem_shift.mp hx with ⟨u, hu, rfl⟩
    simp only [boundary, Finset.mem_sdiff, Finset.mem_biUnion] at hu
    rcases hu with ⟨⟨z, hz, hu_off⟩, _⟩
    rcases mem_shift.mp hu_off with ⟨o, ho, rfl⟩
    have hzb := ht.box z hz
    have hob := mem_offsets_bound ho
    rw [mem_window_iff]
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have hScard : ((shift d A).subtype (· ∈ AnimalBulk.window L)).card = k := by
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr hS_sub, card_shift, animals_card k A hA]
  have hTcard : ((shift d (boundary A)).subtype (· ∈ AnimalBulk.window L)).card = (boundary A).card := by
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr hT_sub, card_shift]
  dsimp [AnimalBulk.event]
  rw [siteLaw_prescribed_real p _ _ (disjoint_subtype_event A d), hScard, hTcard]

lemma event_real_bounds {L : ℕ} (A : Shape) (d : Site) (p : unitInterval) :
    0 ≤ (SitePercolation.siteLaw p).real (AnimalBulk.event L A d) ∧
      (SitePercolation.siteLaw p).real (AnimalBulk.event L A d) ≤ 1 := by
  have : IsProbabilityMeasure (SitePercolation.siteLaw (V := ↥(AnimalBulk.window L)) p) :=
    siteLaw_isProbability p
  refine ⟨MeasureTheory.measureReal_nonneg, ?_⟩
  exact (MeasureTheory.measureReal_mono (Set.subset_univ (AnimalBulk.event L A d))).trans_eq
    (by simp)

lemma cast_toNat_eq {z : ℤ} (hz : 0 ≤ z) : (z.toNat : ℝ) = (z : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg hz

lemma card_placements (L w h : ℕ) (hL : max w h + 1 ≤ L) :
    ((AnimalBulk.placements L w h).card : ℝ) = ((L : ℝ) + 1 - w) * ((L : ℝ) + 1 - h) := by
  have hw : w ≤ L := le_trans (le_trans (le_max_left w h) (Nat.le_succ _)) hL
  have hh : h ≤ L := le_trans (le_trans (le_max_right w h) (Nat.le_succ _)) hL
  dsimp [AnimalBulk.placements]
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico]
  push_cast
  rw [cast_toNat_eq (by omega), cast_toNat_eq (by omega)]
  push_cast; ring

lemma card_interiorPlacements (L w h : ℕ) (hL : max w h + 1 ≤ L) :
    ((interiorPlacements L w h).card : ℝ) = ((L : ℝ) - 1 - w) * ((L : ℝ) - 1 - h) := by
  have hw : w + 1 ≤ L := le_trans (Nat.add_le_add_right (le_max_left w h) 1) hL
  have hh : h + 1 ≤ L := le_trans (Nat.add_le_add_right (le_max_right w h) 1) hL
  dsimp [interiorPlacements]
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico]
  push_cast
  rw [cast_toNat_eq (by omega), cast_toNat_eq (by omega)]
  push_cast; ring

lemma tendsto_lin_div (a : ℝ) :
    Filter.Tendsto (fun L : ℕ => ((L : ℝ) - a) / (L : ℝ)) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun L : ℕ => (1 : ℝ) - a / (L : ℝ)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat a)
  rw [sub_zero] at h0
  refine h0.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  field_simp

lemma tendsto_quad_div (a b c : ℝ) :
    Filter.Tendsto (fun L : ℕ => (((L : ℝ) - a) * ((L : ℝ) - b) * c) / (L : ℝ) ^ 2)
      Filter.atTop (nhds c) := by
  have h1 := (tendsto_lin_div a).mul (tendsto_lin_div b)
  have h2 := h1.mul_const c
  simp only [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  field_simp

lemma tendsto_animal_sum {k : ℕ} {A : Shape} (hA : A ∈ animals k) (p : unitInterval) :
    Filter.Tendsto
      (fun L : ℕ => (∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
        (SitePercolation.siteLaw p).real (AnimalBulk.event L A d)) / (L : ℝ) ^ 2)
      Filter.atTop (nhds ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (boundary A).card)) := by
  set w := (AnimalBulk.sides A).1
  set h := (AnimalBulk.sides A).2
  set c : ℝ := (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (boundary A).card
  have hc_nonneg : 0 ≤ c := by
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    positivity
  have hL_ev : ∀ᶠ L : ℕ in Filter.atTop,
      (((L : ℝ) - 1 - w) * ((L : ℝ) - 1 - h) * c) / (L : ℝ) ^ 2 ≤
        (∑ d ∈ AnimalBulk.placements L w h,
          (SitePercolation.siteLaw p).real (AnimalBulk.event L A d)) / (L : ℝ) ^ 2 ∧
      (∑ d ∈ AnimalBulk.placements L w h,
          (SitePercolation.siteLaw p).real (AnimalBulk.event L A d)) / (L : ℝ) ^ 2 ≤
        (((L : ℝ) - 1 - w) * ((L : ℝ) - 1 - h) * c +
          (((L : ℝ) + 1 - w) * ((L : ℝ) + 1 - h) -
            ((L : ℝ) - 1 - w) * ((L : ℝ) - 1 - h))) / (L : ℝ) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop (max w h + 1)] with L hL
    have hsplit : ∑ d ∈ AnimalBulk.placements L w h,
          (SitePercolation.siteLaw p).real (AnimalBulk.event L A d) =
        (∑ d ∈ interiorPlacements L w h,
          (SitePercolation.siteLaw p).real (AnimalBulk.event L A d)) +
        (∑ d ∈ AnimalBulk.placements L w h \ interiorPlacements L w h,
          (SitePercolation.siteLaw p).real (AnimalBulk.event L A d)) := by
      rw [← Finset.sum_sdiff (interiorPlacements_subset L w h)]
      ring
    have hint_sum : ∑ d ∈ interiorPlacements L w h,
        (SitePercolation.siteLaw p).real (AnimalBulk.event L A d) =
        ((interiorPlacements L w h).card : ℝ) * c := by
      have hcongr : ∑ d ∈ interiorPlacements L w h,
          (SitePercolation.siteLaw p).real (AnimalBulk.event L A d) =
          ∑ _d ∈ interiorPlacements L w h, c :=
        Finset.sum_congr rfl (fun d hd => interior_event_real hA p hd)
      rw [hcongr]
      simp [c]
    have hbd_nonneg : 0 ≤ ∑ d ∈ AnimalBulk.placements L w h \ interiorPlacements L w h,
        (SitePercolation.siteLaw p).real (AnimalBulk.event L A d) :=
      Finset.sum_nonneg (fun d _ => (event_real_bounds A d p).1)
    have hbd_le : ∑ d ∈ AnimalBulk.placements L w h \ interiorPlacements L w h,
        (SitePercolation.siteLaw p).real (AnimalBulk.event L A d) ≤
        ((AnimalBulk.placements L w h \ interiorPlacements L w h).card : ℝ) := by
      calc ∑ d ∈ AnimalBulk.placements L w h \ interiorPlacements L w h,
            (SitePercolation.siteLaw p).real (AnimalBulk.event L A d)
          ≤ ∑ _d ∈ AnimalBulk.placements L w h \ interiorPlacements L w h, (1 : ℝ) :=
            Finset.sum_le_sum (fun d _ => (event_real_bounds A d p).2)
        _ = _ := by simp
    have hsdiff_card : ((AnimalBulk.placements L w h \ interiorPlacements L w h).card : ℝ) =
        ((AnimalBulk.placements L w h).card : ℝ) - ((interiorPlacements L w h).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (interiorPlacements_subset L w h)]
      have hle : (interiorPlacements L w h).card ≤ (AnimalBulk.placements L w h).card :=
        Finset.card_le_card (interiorPlacements_subset L w h)
      rw [Nat.cast_sub hle]
    rw [card_interiorPlacements L w h hL] at hint_sum
    rw [hsdiff_card, card_placements L w h hL, card_interiorPlacements L w h hL] at hbd_le
    have hL2 : 0 ≤ (L : ℝ) ^ 2 := by positivity
    refine ⟨div_le_div_of_nonneg_right ?_ hL2, div_le_div_of_nonneg_right ?_ hL2⟩
    · linarith
    · linarith
  have hlo : Filter.Tendsto
      (fun L : ℕ => (((L : ℝ) - 1 - w) * ((L : ℝ) - 1 - h) * c) / (L : ℝ) ^ 2)
      Filter.atTop (nhds c) := by
    have ht := tendsto_quad_div (1 + (w : ℝ)) (1 + (h : ℝ)) c
    refine ht.congr (fun L => ?_)
    ring
  have hhi : Filter.Tendsto
      (fun L : ℕ => (((L : ℝ) - 1 - w) * ((L : ℝ) - 1 - h) * c +
        (((L : ℝ) + 1 - w) * ((L : ℝ) + 1 - h) -
          ((L : ℝ) - 1 - w) * ((L : ℝ) - 1 - h))) / (L : ℝ) ^ 2)
      Filter.atTop (nhds c) := by
    have h1 := tendsto_quad_div (1 + (w : ℝ)) (1 + (h : ℝ)) c
    have h2 := tendsto_quad_div ((w : ℝ) - 1) ((h : ℝ) - 1) 1
    have h3 := tendsto_quad_div (1 + (w : ℝ)) (1 + (h : ℝ)) 1
    have hsum := h1.add (h2.sub h3)
    simp only [sub_self, add_zero] at hsum
    refine hsum.congr (fun L => ?_)
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hL_ev.mono fun _ h => h.1) (hL_ev.mono fun _ h => h.2)

lemma tendsto_meanCount_div (k : ℕ) (p : unitInterval) :
    Filter.Tendsto (fun L : ℕ => AnimalBulk.meanCount k p L / (L : ℝ) ^ 2)
      Filter.atTop (nhds (density k p)) := by
  have hsum : Filter.Tendsto
      (fun L : ℕ => ∑ A ∈ animals k,
        (∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
          (SitePercolation.siteLaw p).real (AnimalBulk.event L A d)) / (L : ℝ) ^ 2)
      Filter.atTop (nhds (∑ A ∈ animals k, (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (boundary A).card)) :=
    tendsto_finsetSum (animals k) (fun A hA => tendsto_animal_sum hA p)
  refine hsum.congr (fun L => ?_)
  rw [meanCount_eq_sum, Finset.sum_div]

end BulkLimit

section FiniteEnumeration

def siteLtN (a b : ℕ × ℕ) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

def insertSortedN (x : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [x]
  | y :: ys => if siteLtN x y then x :: y :: ys else if x == y then y :: ys else y :: insertSortedN x ys

def sortDedupN (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.foldr insertSortedN []

def offsetsN : List (ℕ × ℕ) :=
  [(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1),(2,2)]

def boundaryStep (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let pts := l.flatMap (fun z => offsetsN.map (fun o => (z.1 + o.1, z.2 + o.2)))
  sortDedupN (pts.filter (fun u => !(l.any (fun z => z.1 + 1 == u.1 && z.2 + 1 == u.2))))

def listLtN : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => siteLtN x y || (x == y && listLtN xs ys)

def insertShapeN (x : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) → List (List (ℕ × ℕ))
  | [] => [x]
  | y :: ys => if listLtN x y then x :: y :: ys else if x == y then y :: ys else y :: insertShapeN x ys

def minFstN : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => xs.foldl (fun m z => min m z.1) x.1

def minSndN : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => xs.foldl (fun m z => min m z.2) x.2

def canonN (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let mx := minFstN l
  let my := minSndN l
  l.map (fun z => (z.1 - mx, z.2 - my))

def nextAnimalsN (prev : List (List (ℕ × ℕ))) : List (List (ℕ × ℕ)) :=
  prev.foldl (fun acc l =>
    (boundaryStep l).foldl (fun acc2 u =>
      let shifted := l.map (fun z => (z.1 + 1, z.2 + 1))
      insertShapeN (canonN (insertSortedN u shifted)) acc2) acc) []

def animalsN : ℕ → List (List (ℕ × ℕ))
  | 0 => []
  | 1 => [[(0, 0)]]
  | k + 2 => nextAnimalsN (animalsN (k + 1))

def animals4W : List (List (Nat × Nat) × Nat × (Nat × Nat)) := [
  ([(0,0),(0,1),(0,2),(0,3)], 0, (1,0)),
  ([(0,0),(0,1),(0,2),(1,0)], 0, (2,1)),
  ([(0,0),(0,1),(0,2),(1,1)], 0, (2,2)),
  ([(0,0),(0,1),(0,2),(1,2)], 0, (2,3)),
  ([(0,0),(0,1),(0,2),(1,3)], 0, (2,4)),
  ([(0,0),(0,1),(0,3),(1,2)], 3, (1,4)),
  ([(0,0),(0,1),(1,0),(1,1)], 1, (2,2)),
  ([(0,0),(0,1),(1,0),(1,2)], 1, (2,3)),
  ([(0,0),(0,1),(1,0),(2,0)], 1, (3,1)),
  ([(0,0),(0,1),(1,0),(2,1)], 1, (3,2)),
  ([(0,0),(0,1),(1,1),(1,2)], 2, (2,3)),
  ([(0,0),(0,1),(1,1),(2,0)], 2, (3,1)),
  ([(0,0),(0,1),(1,1),(2,1)], 2, (3,2)),
  ([(0,0),(0,1),(1,1),(2,2)], 2, (3,3)),
  ([(0,0),(0,1),(1,2),(1,3)], 3, (2,4)),
  ([(0,0),(0,1),(1,2),(2,1)], 3, (3,2)),
  ([(0,0),(0,1),(1,2),(2,2)], 3, (3,3)),
  ([(0,0),(0,1),(1,2),(2,3)], 3, (3,4)),
  ([(0,0),(0,2),(0,3),(1,1)], 4, (1,4)),
  ([(0,0),(0,2),(1,0),(1,1)], 4, (2,1)),
  ([(0,0),(0,2),(1,1),(1,2)], 4, (2,3)),
  ([(0,0),(0,2),(1,1),(1,3)], 4, (2,4)),
  ([(0,0),(0,2),(1,1),(2,0)], 4, (3,1)),
  ([(0,0),(0,2),(1,1),(2,1)], 4, (3,2)),
  ([(0,0),(0,2),(1,1),(2,2)], 4, (3,3)),
  ([(0,0),(0,3),(1,1),(1,2)], 8, (1,4)),
  ([(0,0),(1,0),(1,1),(1,2)], 0, (0,1)),
  ([(0,0),(1,0),(1,1),(2,0)], 1, (0,1)),
  ([(0,0),(1,0),(1,1),(2,1)], 2, (0,1)),
  ([(0,0),(1,0),(1,1),(2,2)], 3, (0,1)),
  ([(0,0),(1,0),(1,2),(2,1)], 4, (0,1)),
  ([(0,0),(1,0),(2,0),(2,1)], 5, (0,1)),
  ([(0,0),(1,0),(2,0),(3,0)], 6, (0,1)),
  ([(0,0),(1,0),(2,0),(3,1)], 6, (4,2)),
  ([(0,0),(1,0),(2,1),(2,2)], 7, (3,3)),
  ([(0,0),(1,0),(2,1),(3,0)], 7, (4,1)),
  ([(0,0),(1,0),(2,1),(3,1)], 7, (4,2)),
  ([(0,0),(1,0),(2,1),(3,2)], 7, (4,3)),
  ([(0,0),(1,1),(1,2),(1,3)], 0, (0,0)),
  ([(0,0),(1,1),(1,2),(2,0)], 8, (3,1)),
  ([(0,0),(1,1),(1,2),(2,1)], 1, (0,0)),
  ([(0,0),(1,1),(1,2),(2,2)], 2, (0,0)),
  ([(0,0),(1,1),(1,2),(2,3)], 3, (0,0)),
  ([(0,0),(1,1),(1,3),(2,2)], 4, (0,0)),
  ([(0,0),(1,1),(2,0),(2,1)], 9, (3,2)),
  ([(0,0),(1,1),(2,0),(2,2)], 9, (3,3)),
  ([(0,0),(1,1),(2,0),(3,0)], 9, (4,1)),
  ([(0,0),(1,1),(2,0),(3,1)], 9, (4,2)),
  ([(0,0),(1,1),(2,1),(2,2)], 5, (0,0)),
  ([(0,0),(1,1),(2,1),(3,0)], 10, (4,1)),
  ([(0,0),(1,1),(2,1),(3,1)], 6, (0,0)),
  ([(0,0),(1,1),(2,1),(3,2)], 7, (0,0)),
  ([(0,0),(1,1),(2,2),(2,3)], 8, (0,0)),
  ([(0,0),(1,1),(2,2),(3,1)], 9, (0,0)),
  ([(0,0),(1,1),(2,2),(3,2)], 10, (0,0)),
  ([(0,0),(1,1),(2,2),(3,3)], 11, (0,0)),
  ([(0,1),(0,2),(0,3),(1,0)], 0, (2,0)),
  ([(0,1),(0,2),(1,0),(1,1)], 1, (2,0)),
  ([(0,1),(0,2),(1,0),(1,2)], 2, (2,0)),
  ([(0,1),(0,2),(1,0),(1,3)], 3, (2,0)),
  ([(0,1),(0,2),(1,0),(2,0)], 12, (3,1)),
  ([(0,1),(0,2),(1,0),(2,1)], 12, (3,2)),
  ([(0,1),(0,2),(1,1),(2,0)], 1, (3,0)),
  ([(0,1),(0,3),(1,0),(1,2)], 4, (2,0)),
  ([(0,1),(1,0),(1,1),(1,2)], 0, (0,2)),
  ([(0,1),(1,0),(1,1),(2,0)], 1, (0,2)),
  ([(0,1),(1,0),(1,1),(2,1)], 2, (0,2)),
  ([(0,1),(1,0),(1,1),(2,2)], 3, (0,2)),
  ([(0,1),(1,0),(1,2),(1,3)], 8, (2,0)),
  ([(0,1),(1,0),(1,2),(2,0)], 14, (3,1)),
  ([(0,1),(1,0),(1,2),(2,1)], 4, (0,2)),
  ([(0,1),(1,0),(1,2),(2,2)], 10, (2,0)),
  ([(0,1),(1,0),(1,2),(2,3)], 11, (2,0)),
  ([(0,1),(1,0),(2,0),(2,1)], 5, (0,2)),
  ([(0,1),(1,0),(2,0),(3,0)], 6, (0,2)),
  ([(0,1),(1,0),(2,0),(3,1)], 7, (0,2)),
  ([(0,1),(1,0),(2,1),(2,2)], 8, (0,2)),
  ([(0,1),(1,0),(2,1),(3,0)], 9, (0,2)),
  ([(0,1),(1,0),(2,1),(3,1)], 10, (0,2)),
  ([(0,1),(1,0),(2,1),(3,2)], 11, (0,2)),
  ([(0,1),(1,1),(1,2),(2,0)], 5, (3,0)),
  ([(0,1),(1,1),(2,0),(2,1)], 6, (3,0)),
  ([(0,1),(1,1),(2,0),(2,2)], 7, (3,0)),
  ([(0,1),(1,1),(2,0),(3,0)], 15, (0,2)),
  ([(0,1),(1,1),(2,0),(3,1)], 16, (0,2)),
  ([(0,1),(1,1),(2,1),(3,0)], 6, (4,0)),
  ([(0,1),(1,2),(2,0),(2,1)], 9, (3,0)),
  ([(0,1),(1,2),(2,1),(3,0)], 9, (4,0)),
  ([(0,2),(0,3),(1,0),(1,1)], 12, (2,0)),
  ([(0,2),(0,3),(1,1),(2,0)], 12, (3,0)),
  ([(0,2),(1,0),(1,1),(1,2)], 0, (0,3)),
  ([(0,2),(1,0),(1,1),(1,3)], 14, (2,0)),
  ([(0,2),(1,0),(1,1),(2,0)], 1, (0,3)),
  ([(0,2),(1,0),(1,1),(2,1)], 2, (0,3)),
  ([(0,2),(1,0),(1,1),(2,2)], 3, (0,3)),
  ([(0,2),(1,0),(1,2),(2,1)], 4, (0,3)),
  ([(0,2),(1,1),(1,2),(2,0)], 12, (0,3)),
  ([(0,2),(1,1),(1,3),(2,0)], 14, (3,0)),
  ([(0,2),(1,1),(2,0),(2,1)], 13, (0,3)),
  ([(0,2),(1,1),(2,0),(2,2)], 14, (0,3)),
  ([(0,2),(1,1),(2,0),(3,0)], 15, (0,3)),
  ([(0,2),(1,1),(2,0),(3,1)], 16, (0,3)),
  ([(0,2),(1,1),(2,1),(3,0)], 15, (4,0)),
  ([(0,2),(1,2),(2,0),(2,1)], 17, (3,0)),
  ([(0,2),(1,2),(2,1),(3,0)], 17, (4,0)),
  ([(0,3),(1,0),(1,1),(1,2)], 0, (0,4)),
  ([(0,3),(1,0),(1,2),(2,1)], 4, (0,4)),
  ([(0,3),(1,1),(1,2),(2,0)], 12, (0,4)),
  ([(0,3),(1,2),(2,0),(2,1)], 18, (0,4)),
  ([(0,3),(1,2),(2,1),(3,0)], 19, (0,4))
]

def animals4List : List (List (ℕ × ℕ)) := animals4W.map Prod.fst

def isSortedN : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => siteLtN a b && isSortedN (b :: rest)

def isSortedShapeList : List (List (ℕ × ℕ)) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => listLtN a b && isSortedShapeList (b :: rest)

def checkWitnesses (a3 : List (List (ℕ × ℕ))) : Bool :=
  animals4W.all (fun (s, idx, u) =>
    match a3[idx]? with
    | none => false
    | some l =>
      let shifted := l.map (fun z => (z.1 + 1, z.2 + 1))
      (boundaryStep l).elem u && (canonN (insertSortedN u shifted) == s))

def checkAllSteps (a3 : List (List (ℕ × ℕ))) : Bool :=
  a3.all (fun l =>
    let shifted := l.map (fun z => (z.1 + 1, z.2 + 1))
    (boundaryStep l).all (fun u => animals4List.elem (canonN (insertSortedN u shifted))))

lemma animalsN1_sorted : (animalsN 1).all isSortedN = true := by decide
lemma animalsN2_sorted : (animalsN 2).all isSortedN = true := by decide
lemma animalsN3_sorted : (animalsN 3).all isSortedN = true := by decide
lemma animals4_sorted : animals4List.all isSortedN = true := by decide

lemma animalsN1_nonempty : (animalsN 1).all (fun l => !l.isEmpty) = true := by decide
lemma animalsN2_nonempty : (animalsN 2).all (fun l => !l.isEmpty) = true := by decide
lemma animalsN3_nonempty : (animalsN 3).all (fun l => !l.isEmpty) = true := by decide
lemma animals4_nonempty : animals4List.all (fun l => !l.isEmpty) = true := by decide

lemma animalsN1_shapeSorted : isSortedShapeList (animalsN 1) = true := by decide
lemma animalsN2_shapeSorted : isSortedShapeList (animalsN 2) = true := by decide
lemma animalsN3_shapeSorted : isSortedShapeList (animalsN 3) = true := by decide
lemma animals4_shapeSorted : isSortedShapeList animals4List = true := by decide

lemma animals4_witnesses : checkWitnesses (animalsN 3) = true := by decide
lemma animals4_allSteps : checkAllSteps (animalsN 3) = true := by decide

lemma animals1_bbound : (animalsN 1).all (fun l => (boundaryStep l).length < 21) = true := by decide
lemma animals2_bbound : (animalsN 2).all (fun l => (boundaryStep l).length < 21) = true := by decide
lemma animals3_bbound : (animalsN 3).all (fun l => (boundaryStep l).length < 21) = true := by decide
lemma animals4_bbound : animals4List.all (fun l => (boundaryStep l).length < 21) = true := by decide

lemma hist1_dec :
    (List.range 21).map (fun b => (animalsN 1).countP (fun l => (boundaryStep l).length == b)) =
      [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0] := by decide

lemma hist2_dec :
    (List.range 21).map (fun b => (animalsN 2).countP (fun l => (boundaryStep l).length == b)) =
      [0,0,0,0,0,0,0,0,0,0,2,0,2,0,0,0,0,0,0,0,0] := by decide

lemma hist3_dec :
    (List.range 21).map (fun b => (animalsN 3).countP (fun l => (boundaryStep l).length == b)) =
      [0,0,0,0,0,0,0,0,0,0,0,0,6,0,8,4,2,0,0,0,0] := by decide

lemma hist4_dec :
    (List.range 21).map (fun b => animals4List.countP (fun l => (boundaryStep l).length == b)) =
      [0,0,0,0,0,0,0,0,0,0,0,0,1,0,18,8,28,21,24,8,2] := by decide

end FiniteEnumeration

section Bridge
open scoped Classical

def toSite (p : ℕ × ℕ) : Site := ((p.1 : ℤ), (p.2 : ℤ))

lemma toSite_injective : Function.Injective toSite := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [toSite, Prod.mk.injEq] at h
  ext <;> omega

noncomputable def toShape (l : List (ℕ × ℕ)) : Shape := (l.map toSite).toFinset

lemma mem_toShape {l : List (ℕ × ℕ)} {z : Site} : z ∈ toShape l ↔ ∃ p ∈ l, toSite p = z := by
  simp [toShape]

lemma siteLtN_trans {a b c : ℕ × ℕ} (hab : siteLtN a b = true) (hbc : siteLtN b c = true) :
    siteLtN a c = true := by
  simp only [siteLtN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  omega

lemma siteLtN_irrefl (a : ℕ × ℕ) : siteLtN a a = false := by
  simp [siteLtN]

lemma siteLtN_asymm {a b : ℕ × ℕ} (hab : siteLtN a b = true) :
    siteLtN b a = false ∧ a ≠ b := by
  simp only [siteLtN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt,
    beq_eq_false_iff_ne] at hab ⊢
  constructor
  · omega
  · intro heq; subst heq; omega

lemma siteLtN_trich (a b : ℕ × ℕ) :
    siteLtN a b = true ∨ a = b ∨ siteLtN b a = true := by
  simp only [siteLtN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases Nat.lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h))

lemma isSortedN_pairwise : ∀ {l : List (ℕ × ℕ)},
    isSortedN l = true → l.Pairwise (fun a b => siteLtN a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSortedN, Bool.and_eq_true] at h
    have hp := isSortedN_pairwise h.2
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hp⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact siteLtN_trans h.1 ((List.pairwise_cons.mp hp).1 x hx')

lemma isSortedN_nodup {l : List (ℕ × ℕ)} (h : isSortedN l = true) : l.Nodup :=
  (isSortedN_pairwise h).imp (fun hab => (siteLtN_asymm hab).2)

lemma isSortedN_eq_of_toFinset_eq : ∀ {l₁ l₂ : List (ℕ × ℕ)},
    isSortedN l₁ = true → isSortedN l₂ = true → l₁.toFinset = l₂.toFinset → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by
    have hb : b ∈ ([] : List (ℕ × ℕ)).toFinset := by rw [h]; simp
    simp at hb
  | a :: _, [], _, _, h => by
    have ha : a ∈ ([] : List (ℕ × ℕ)).toFinset := by rw [← h]; simp
    simp at ha
  | a :: xs, b :: ys, h1, h2, h => by
    have hp1 := isSortedN_pairwise h1
    have hp2 := isSortedN_pairwise h2
    have h1' : isSortedN xs = true := by
      cases xs with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp h1).2
    have h2' : isSortedN ys = true := by
      cases ys with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp h2).2
    have ha_mem : a ∈ b :: ys := by
      have : a ∈ (b :: ys).toFinset := by rw [← h]; simp
      simpa using this
    have hb_mem : b ∈ a :: xs := by
      have : b ∈ (a :: xs).toFinset := by rw [h]; simp
      simpa using this
    have hab : a = b := by
      rcases List.mem_cons.mp ha_mem with rfl | ha_ys
      · rfl
      · rcases List.mem_cons.mp hb_mem with rfl | hb_xs
        · rfl
        · exfalso
          have hba := (List.pairwise_cons.mp hp2).1 a ha_ys
          have hab' := (List.pairwise_cons.mp hp1).1 b hb_xs
          exact absurd hab' (by simp [(siteLtN_asymm hba).1])
    subst hab
    congr 1
    refine isSortedN_eq_of_toFinset_eq h1' h2' ?_
    ext x
    simp only [List.mem_toFinset]
    have hax : a ∉ xs := fun hmem => absurd ((List.pairwise_cons.mp hp1).1 a hmem) (by simp [siteLtN_irrefl])
    have hay : a ∉ ys := fun hmem => absurd ((List.pairwise_cons.mp hp2).1 a hmem) (by simp [siteLtN_irrefl])
    have hiff : x ∈ a :: xs ↔ x ∈ a :: ys := by
      simpa only [List.mem_toFinset] using Finset.ext_iff.mp h x
    constructor
    · intro hx
      have hx' : x ∈ a :: ys := hiff.mp (List.mem_cons_of_mem a hx)
      rcases List.mem_cons.mp hx' with rfl | hy
      · exact absurd hx hax
      · exact hy
    · intro hy
      have hy' : x ∈ a :: xs := hiff.mpr (List.mem_cons_of_mem a hy)
      rcases List.mem_cons.mp hy' with rfl | hx
      · exact absurd hy hay
      · exact hx

lemma isSortedN_eq_of_toShape_eq {l₁ l₂ : List (ℕ × ℕ)}
    (h1 : isSortedN l₁ = true) (h2 : isSortedN l₂ = true) (h : toShape l₁ = toShape l₂) :
    l₁ = l₂ := by
  refine isSortedN_eq_of_toFinset_eq h1 h2 ?_
  ext x
  simp only [List.mem_toFinset]
  have hiff : toSite x ∈ toShape l₁ ↔ toSite x ∈ toShape l₂ := by rw [h]
  simp only [mem_toShape, toSite_injective.eq_iff, exists_eq_right] at hiff
  exact hiff

lemma listLtN_irrefl : ∀ a : List (ℕ × ℕ), listLtN a a = false
  | [] => rfl
  | x :: xs => by
    simp only [listLtN, siteLtN_irrefl, beq_self_eq_true, Bool.true_and, Bool.false_or]
    exact listLtN_irrefl xs

lemma listLtN_trans : ∀ {a b c : List (ℕ × ℕ)},
    listLtN a b = true → listLtN b c = true → listLtN a c = true
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, hab, _ => by simp [listLtN] at hab
  | _ :: _, _ :: _, [], _, hbc => by simp [listLtN] at hbc
  | x :: xs, y :: ys, z :: zs, hab, hbc => by
    simp only [listLtN, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
    rcases hab with hxy | ⟨rfl, hxs⟩
    · rcases hbc with hyz | ⟨rfl, _⟩
      · exact Or.inl (siteLtN_trans hxy hyz)
      · exact Or.inl hxy
    · rcases hbc with hyz | ⟨rfl, hys⟩
      · exact Or.inl hyz
      · exact Or.inr ⟨rfl, listLtN_trans hxs hys⟩

lemma listLtN_ne {a b : List (ℕ × ℕ)} (h : listLtN a b = true) : a ≠ b := by
  intro heq; subst heq; rw [listLtN_irrefl] at h; exact Bool.false_ne_true h

lemma isSortedShapeList_pairwise : ∀ {L : List (List (ℕ × ℕ))},
    isSortedShapeList L = true → L.Pairwise (fun a b => listLtN a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSortedShapeList, Bool.and_eq_true] at h
    have hp := isSortedShapeList_pairwise h.2
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hp⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact listLtN_trans h.1 ((List.pairwise_cons.mp hp).1 x hx')

lemma isSortedShapeList_nodup {L : List (List (ℕ × ℕ))} (h : isSortedShapeList L = true) :
    L.Nodup :=
  (isSortedShapeList_pairwise h).imp listLtN_ne

lemma insertSortedN_sorted (x : ℕ × ℕ) : ∀ {l : List (ℕ × ℕ)},
    isSortedN l = true → isSortedN (insertSortedN x l) = true
  | [], _ => rfl
  | y :: ys, h => by
    dsimp [insertSortedN]
    split_ifs with hxy heq
    · simp only [isSortedN, Bool.and_eq_true]
      exact ⟨hxy, h⟩
    · exact h
    · have hlt : siteLtN y x = true := by
        rcases siteLtN_trich x y with h1 | h1 | h1
        · exact absurd h1 hxy
        · exfalso; apply heq; simp [h1]
        · exact h1
      cases ys with
      | nil =>
        simp [insertSortedN, isSortedN, hlt]
      | cons z zs =>
        have h' := h
        simp only [isSortedN, Bool.and_eq_true] at h'
        have ih := insertSortedN_sorted x h'.2
        dsimp [insertSortedN]
        by_cases hxz : siteLtN x z = true
        · rw [if_pos hxz]
          simp only [isSortedN, Bool.and_eq_true]
          exact ⟨hlt, hxz, h'.2⟩
        · by_cases heq2 : (x == z) = true
          · rw [if_neg hxz, if_pos heq2]
            exact h
          · rw [if_neg hxz, if_neg heq2]
            dsimp [insertSortedN] at ih
            rw [if_neg hxz, if_neg heq2] at ih
            simp only [isSortedN, Bool.and_eq_true]
            exact ⟨h'.1, ih⟩

lemma insertSortedN_toFinset (x : ℕ × ℕ) : ∀ l : List (ℕ × ℕ),
    (insertSortedN x l).toFinset = insert x l.toFinset
  | [] => rfl
  | y :: ys => by
    dsimp [insertSortedN]
    split_ifs with hxy heq
    · simp
    · have : x = y := by simpa using heq
      subst this
      ext z; simp
    · rw [List.toFinset_cons, insertSortedN_toFinset x ys, List.toFinset_cons]
      ext z; simp; tauto

lemma toShape_insertSortedN (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    toShape (insertSortedN x l) = insert (toSite x) (toShape l) := by
  ext z
  simp only [mem_toShape, Finset.mem_insert]
  have h := insertSortedN_toFinset x l
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p ∈ (insertSortedN x l).toFinset := List.mem_toFinset.mpr hp
    rw [h, Finset.mem_insert, List.mem_toFinset] at hp'
    rcases hp' with rfl | hp'
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hp', rfl⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · refine ⟨x, List.mem_toFinset.mp (by rw [h]; simp), rfl⟩
    · refine ⟨p, List.mem_toFinset.mp (by rw [h]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hp)), rfl⟩

lemma sortDedupN_sorted : ∀ l : List (ℕ × ℕ), isSortedN (sortDedupN l) = true
  | [] => rfl
  | x :: xs => insertSortedN_sorted x (sortDedupN_sorted xs)

lemma sortDedupN_toFinset : ∀ l : List (ℕ × ℕ), (sortDedupN l).toFinset = l.toFinset
  | [] => rfl
  | x :: xs => by
    change (insertSortedN x (sortDedupN xs)).toFinset = (x :: xs).toFinset
    rw [insertSortedN_toFinset, sortDedupN_toFinset xs, List.toFinset_cons]

lemma boundaryStep_sorted (l : List (ℕ × ℕ)) : isSortedN (boundaryStep l) = true :=
  sortDedupN_sorted _

lemma offsets_eq_offsetsN :
    offsets = (offsetsN.map (fun o => ((o.1 : ℤ) - 1, (o.2 : ℤ) - 1))).toFinset := by
  ext ⟨x, y⟩
  simp [offsets, offsetsN]

lemma mem_boundary {A : Shape} {w : Site} :
    w ∈ boundary A ↔ (∃ a ∈ A, ∃ o ∈ offsets, a + o = w) ∧ w ∉ A := by
  simp only [boundary, Finset.mem_sdiff, Finset.mem_biUnion, mem_shift]

lemma shift_boundary (d : Site) (A : Shape) :
    shift d (boundary A) = boundary (shift d A) := by
  ext z
  simp only [mem_shift, mem_boundary]
  constructor
  · rintro ⟨w, ⟨⟨a, ha, o, ho, rfl⟩, hw⟩, rfl⟩
    refine ⟨⟨d + a, ⟨a, ha, rfl⟩, o, ho, by abel⟩, ?_⟩
    rintro ⟨a', ha', ha'_eq⟩
    apply hw
    have ha'_eq' : a' = a + o := add_left_cancel ha'_eq
    subst ha'_eq'
    exact ha'
  · rintro ⟨⟨a', ⟨a, ha, rfl⟩, o, ho, rfl⟩, hz⟩
    refine ⟨a + o, ⟨⟨a, ha, o, ho, rfl⟩, ?_⟩, by abel⟩
    intro hao
    apply hz
    exact ⟨a + o, hao, by abel⟩

lemma toShape_boundaryStep (l : List (ℕ × ℕ)) :
    toShape (boundaryStep l) = shift (1, 1) (boundary (toShape l)) := by
  rw [shift_boundary]
  ext ⟨zx, zy⟩
  have hmem : ∀ u, u ∈ boundaryStep l ↔
      (∃ a ∈ l, ∃ o ∈ offsetsN, (a.1 + o.1, a.2 + o.2) = u) ∧
        ¬ ∃ a ∈ l, a.1 + 1 = u.1 ∧ a.2 + 1 = u.2 := by
    intro u
    rw [← List.mem_toFinset, boundaryStep, sortDedupN_toFinset, List.mem_toFinset,
      List.mem_filter, List.mem_flatMap]
    simp only [List.mem_map, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
      beq_iff_eq, not_and, not_exists]
  rw [mem_toShape, mem_boundary]
  constructor
  · rintro ⟨⟨ux, uy⟩, hu, hzu⟩
    rw [hmem] at hu
    rcases hu with ⟨⟨⟨ax, ay⟩, ha, ⟨ox, oy⟩, ho, hu_eq⟩, hnot⟩
    simp only [toSite, Prod.mk.injEq] at hzu hu_eq
    refine ⟨⟨((ax : ℤ) + 1, (ay : ℤ) + 1), mem_shift.mpr ⟨toSite (ax, ay),
      mem_toShape.mpr ⟨(ax, ay), ha, rfl⟩, by ext <;> simp [toSite] <;> ring⟩,
      ((ox : ℤ) - 1, (oy : ℤ) - 1), ?_, ?_⟩, ?_⟩
    · rw [offsets_eq_offsetsN, List.mem_toFinset, List.mem_map]
      exact ⟨(ox, oy), ho, rfl⟩
    · ext <;> simp <;> omega
    · rintro hmem_shift
      rcases mem_shift.mp hmem_shift with ⟨a, ha_sh, ha_eq⟩
      rcases mem_toShape.mp ha_sh with ⟨⟨bx, by_⟩, hb, rfl⟩
      apply hnot
      have ha1 := congrArg Prod.fst ha_eq
      have ha2 := congrArg Prod.snd ha_eq
      simp only [toSite, Prod.fst_add, Prod.snd_add] at ha1 ha2
      refine ⟨(bx, by_), hb, ?_, ?_⟩ <;> omega
  · rintro ⟨⟨w, hw, o, ho, hwo⟩, hnot⟩
    rcases mem_shift.mp hw with ⟨a, ha_sh, rfl⟩
    rcases mem_toShape.mp ha_sh with ⟨⟨ax, ay⟩, ha, rfl⟩
    rw [offsets_eq_offsetsN, List.mem_toFinset, List.mem_map] at ho
    rcases ho with ⟨⟨ox, oy⟩, hoN, ho_eq⟩
    refine ⟨(ax + ox, ay + oy), (hmem _).mpr ⟨⟨(ax, ay), ha, (ox, oy), hoN, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨⟨bx, by_⟩, hb, h1, h2⟩
      apply hnot
      refine mem_shift.mpr ⟨toSite (bx, by_), mem_toShape.mpr ⟨(bx, by_), hb, rfl⟩, ?_⟩
      have h1' := congrArg Prod.fst hwo
      have h2' := congrArg Prod.snd hwo
      have ho1 := congrArg Prod.fst ho_eq
      have ho2 := congrArg Prod.snd ho_eq
      simp only [toSite, Prod.fst_add, Prod.snd_add] at h1' h2' ho1 ho2
      ext <;> simp only [toSite, Prod.fst_add, Prod.snd_add] <;> omega
    · have h1' := congrArg Prod.fst hwo
      have h2' := congrArg Prod.snd hwo
      have ho1 := congrArg Prod.fst ho_eq
      have ho2 := congrArg Prod.snd ho_eq
      simp only [toSite, Prod.fst_add, Prod.snd_add] at h1' h2' ho1 ho2
      ext <;> simp only [toSite] <;> omega

lemma card_boundary_toShape (l : List (ℕ × ℕ)) :
    (boundary (toShape l)).card = (boundaryStep l).length := by
  have h1 : (boundary (toShape l)).card = (shift (1, 1) (boundary (toShape l))).card :=
    (card_shift (1, 1) _).symm
  rw [h1, ← toShape_boundaryStep l, toShape, List.toFinset_card_of_nodup]
  · simp
  · exact (isSortedN_nodup (boundaryStep_sorted l)).map toSite_injective

lemma foldl_minFst_le : ∀ (xs : List (ℕ × ℕ)) (m : ℕ),
    xs.foldl (fun a z => min a z.1) m ≤ m ∧
      ∀ z ∈ xs, xs.foldl (fun a z => min a z.1) m ≤ z.1
  | [], m => ⟨le_rfl, fun _ h => by simp at h⟩
  | x :: xs, m => by
    have ih := foldl_minFst_le xs (min m x.1)
    refine ⟨le_trans ih.1 (min_le_left _ _), fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact le_trans ih.1 (min_le_right _ _)
    · exact ih.2 z hz'

lemma foldl_minFst_mem : ∀ (xs : List (ℕ × ℕ)) (m : ℕ),
    xs.foldl (fun a z => min a z.1) m = m ∨ ∃ z ∈ xs, xs.foldl (fun a z => min a z.1) m = z.1
  | [], m => Or.inl rfl
  | x :: xs, m => by
    simp only [List.foldl_cons]
    rcases foldl_minFst_mem xs (min m x.1) with h | h
    · by_cases hmx : m ≤ x.1
      · exact Or.inl (h.trans (min_eq_left hmx))
      · exact Or.inr ⟨x, List.mem_cons_self, h.trans (min_eq_right (le_of_not_ge hmx))⟩
    · rcases h with ⟨z, hz, hzeq⟩
      exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hzeq⟩

lemma minFstN_le {l : List (ℕ × ℕ)} {z : ℕ × ℕ} (hz : z ∈ l) : minFstN l ≤ z.1 := by
  cases l with
  | nil => simp at hz
  | cons x xs =>
    rcases List.mem_cons.mp hz with hzx | hz'
    · subst hzx; exact (foldl_minFst_le xs z.1).1
    · exact (foldl_minFst_le xs x.1).2 z hz'

lemma minFstN_mem : ∀ {l : List (ℕ × ℕ)}, l ≠ [] → ∃ z ∈ l, minFstN l = z.1
  | [], hl => absurd rfl hl
  | x :: xs, _ => by
    rcases foldl_minFst_mem xs x.1 with h | ⟨z, hz, hzeq⟩
    · exact ⟨x, List.mem_cons_self, h⟩
    · exact ⟨z, List.mem_cons_of_mem x hz, hzeq⟩

lemma foldl_minSnd_le : ∀ (xs : List (ℕ × ℕ)) (m : ℕ),
    xs.foldl (fun a z => min a z.2) m ≤ m ∧
      ∀ z ∈ xs, xs.foldl (fun a z => min a z.2) m ≤ z.2
  | [], m => ⟨le_rfl, fun _ h => by simp at h⟩
  | x :: xs, m => by
    have ih := foldl_minSnd_le xs (min m x.2)
    refine ⟨le_trans ih.1 (min_le_left _ _), fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact le_trans ih.1 (min_le_right _ _)
    · exact ih.2 z hz'

lemma foldl_minSnd_mem : ∀ (xs : List (ℕ × ℕ)) (m : ℕ),
    xs.foldl (fun a z => min a z.2) m = m ∨ ∃ z ∈ xs, xs.foldl (fun a z => min a z.2) m = z.2
  | [], m => Or.inl rfl
  | x :: xs, m => by
    simp only [List.foldl_cons]
    rcases foldl_minSnd_mem xs (min m x.2) with h | h
    · by_cases hmx : m ≤ x.2
      · exact Or.inl (h.trans (min_eq_left hmx))
      · exact Or.inr ⟨x, List.mem_cons_self, h.trans (min_eq_right (le_of_not_ge hmx))⟩
    · rcases h with ⟨z, hz, hzeq⟩
      exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hzeq⟩

lemma minSndN_le {l : List (ℕ × ℕ)} {z : ℕ × ℕ} (hz : z ∈ l) : minSndN l ≤ z.2 := by
  cases l with
  | nil => simp at hz
  | cons x xs =>
    rcases List.mem_cons.mp hz with hzx | hz'
    · subst hzx; exact (foldl_minSnd_le xs z.2).1
    · exact (foldl_minSnd_le xs x.2).2 z hz'

lemma minSndN_mem : ∀ {l : List (ℕ × ℕ)}, l ≠ [] → ∃ z ∈ l, minSndN l = z.2
  | [], hl => absurd rfl hl
  | x :: xs, _ => by
    rcases foldl_minSnd_mem xs x.2 with h | ⟨z, hz, hzeq⟩
    · exact ⟨x, List.mem_cons_self, h⟩
    · exact ⟨z, List.mem_cons_of_mem x hz, hzeq⟩

lemma lower_image_fst {l : List (ℕ × ℕ)} (hl : l ≠ []) :
    lower ((toShape l).image Prod.fst) = (minFstN l : ℤ) := by
  rcases minFstN_mem hl with ⟨z0, hz0, hmin⟩
  have hne : ((toShape l).image Prod.fst).Nonempty := by
    refine ⟨(z0.1 : ℤ), Finset.mem_image.mpr ⟨toSite z0, mem_toShape.mpr ⟨z0, hz0, rfl⟩, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [hmin]
    exact lower_le hne (Finset.mem_image.mpr ⟨toSite z0, mem_toShape.mpr ⟨z0, hz0, rfl⟩, rfl⟩)
  · dsimp [lower]
    rw [dif_pos hne]
    refine Finset.le_min' _ _ _ (fun x hx => ?_)
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases mem_toShape.mp hu with ⟨p, hp, rfl⟩
    dsimp [toSite]
    exact_mod_cast minFstN_le hp

lemma lower_image_snd {l : List (ℕ × ℕ)} (hl : l ≠ []) :
    lower ((toShape l).image Prod.snd) = (minSndN l : ℤ) := by
  rcases minSndN_mem hl with ⟨z0, hz0, hmin⟩
  have hne : ((toShape l).image Prod.snd).Nonempty := by
    refine ⟨(z0.2 : ℤ), Finset.mem_image.mpr ⟨toSite z0, mem_toShape.mpr ⟨z0, hz0, rfl⟩, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [hmin]
    exact lower_le hne (Finset.mem_image.mpr ⟨toSite z0, mem_toShape.mpr ⟨z0, hz0, rfl⟩, rfl⟩)
  · dsimp [lower]
    rw [dif_pos hne]
    refine Finset.le_min' _ _ _ (fun x hx => ?_)
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases mem_toShape.mp hu with ⟨p, hp, rfl⟩
    dsimp [toSite]
    exact_mod_cast minSndN_le hp

lemma toShape_canonN {l : List (ℕ × ℕ)} (hl : l ≠ []) :
    toShape (canonN l) = canon (toShape l) := by
  ext ⟨zx, zy⟩
  rw [mem_toShape, mem_canon]
  rw [lower_image_fst hl, lower_image_snd hl]
  constructor
  · rintro ⟨p, hp_map, hzp⟩
    rw [canonN, List.mem_map] at hp_map
    rcases hp_map with ⟨q, hq, rfl⟩
    refine ⟨toSite q, mem_toShape.mpr ⟨q, hq, rfl⟩, ?_⟩
    have hqx : ((q.1 - minFstN l : ℕ) : ℤ) = (q.1 : ℤ) - (minFstN l : ℤ) :=
      Nat.cast_sub (minFstN_le hq)
    have hqy : ((q.2 - minSndN l : ℕ) : ℤ) = (q.2 : ℤ) - (minSndN l : ℤ) :=
      Nat.cast_sub (minSndN_le hq)
    simp only [toSite, hqx, hqy] at hzp ⊢
    rcases hzp with ⟨h1, h2⟩
    ext <;> dsimp <;> omega
  · rintro ⟨u, hu, hu_eq⟩
    rcases mem_toShape.mp hu with ⟨q, hq, rfl⟩
    refine ⟨(q.1 - minFstN l, q.2 - minSndN l), List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
    have hqx : ((q.1 - minFstN l : ℕ) : ℤ) = (q.1 : ℤ) - (minFstN l : ℤ) :=
      Nat.cast_sub (minFstN_le hq)
    have hqy : ((q.2 - minSndN l : ℕ) : ℤ) = (q.2 : ℤ) - (minSndN l : ℤ) :=
      Nat.cast_sub (minSndN_le hq)
    have h1 := congrArg Prod.fst hu_eq
    have h2 := congrArg Prod.snd hu_eq
    simp only [toSite, Prod.fst_add, Prod.snd_add] at h1 h2
    ext <;> simp only [toSite, hqx, hqy] <;> omega

lemma canon_shift (d : Site) {B : Shape} (hB : B.Nonempty) :
    canon (shift d B) = canon B := by
  have hB1 : (B.image Prod.fst).Nonempty := hB.image Prod.fst
  have hB2 : (B.image Prod.snd).Nonempty := hB.image Prod.snd
  have hS1 : ((shift d B).image Prod.fst).Nonempty := (hB.image _).image Prod.fst
  have hS2 : ((shift d B).image Prod.snd).Nonempty := (hB.image _).image Prod.snd
  have hf : lower ((shift d B).image Prod.fst) = d.1 + lower (B.image Prod.fst) := by
    refine le_antisymm ?_ ?_
    · rcases Finset.mem_image.mp (lower_mem hB1) with ⟨z, hz, hz_eq⟩
      have hmem : d.1 + z.1 ∈ (shift d B).image Prod.fst :=
        Finset.mem_image.mpr ⟨d + z, mem_shift.mpr ⟨z, hz, rfl⟩, rfl⟩
      have hle := lower_le hS1 hmem
      change lower ((shift d B).image Prod.fst) ≤ d.1 + z.1 at hle
      omega
    · rcases Finset.mem_image.mp (lower_mem hS1) with ⟨w, hw, hw_eq⟩
      rcases mem_shift.mp hw with ⟨z, hz, rfl⟩
      have hle := lower_le hB1 (Finset.mem_image_of_mem Prod.fst hz)
      change lower (B.image Prod.fst) ≤ z.1 at hle
      change d.1 + z.1 = lower ((shift d B).image Prod.fst) at hw_eq
      omega
  have hs : lower ((shift d B).image Prod.snd) = d.2 + lower (B.image Prod.snd) := by
    refine le_antisymm ?_ ?_
    · rcases Finset.mem_image.mp (lower_mem hB2) with ⟨z, hz, hz_eq⟩
      have hmem : d.2 + z.2 ∈ (shift d B).image Prod.snd :=
        Finset.mem_image.mpr ⟨d + z, mem_shift.mpr ⟨z, hz, rfl⟩, rfl⟩
      have hle := lower_le hS2 hmem
      change lower ((shift d B).image Prod.snd) ≤ d.2 + z.2 at hle
      omega
    · rcases Finset.mem_image.mp (lower_mem hS2) with ⟨w, hw, hw_eq⟩
      rcases mem_shift.mp hw with ⟨z, hz, rfl⟩
      have hle := lower_le hB2 (Finset.mem_image_of_mem Prod.snd hz)
      change lower (B.image Prod.snd) ≤ z.2 at hle
      change d.2 + z.2 = lower ((shift d B).image Prod.snd) at hw_eq
      omega
  ext z
  simp only [mem_canon, mem_shift]
  rw [hf, hs]
  constructor
  · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    ext <;> simp
  · rintro ⟨a, ha, rfl⟩
    refine ⟨d + a, ⟨a, ha, rfl⟩, ?_⟩
    ext <;> simp

lemma toShape_step (l : List (ℕ × ℕ)) (u : ℕ × ℕ) :
    toShape (canonN (insertSortedN u (l.map (fun z => (z.1 + 1, z.2 + 1))))) =
      canon (insert (toSite u - (1, 1)) (toShape l)) := by
  have hne : insertSortedN u (l.map (fun z => (z.1 + 1, z.2 + 1))) ≠ [] := by
    cases l
    · simp [insertSortedN]
    · simp only [List.map_cons, insertSortedN]; split_ifs <;> simp
  rw [toShape_canonN hne, toShape_insertSortedN]
  have hsh : toShape (l.map (fun z => (z.1 + 1, z.2 + 1))) = shift (1, 1) (toShape l) := by
    ext z
    simp only [mem_toShape, mem_shift, List.mem_map]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨toSite q, ⟨q, hq, rfl⟩, ?_⟩
      ext <;> simp [toSite] <;> omega
    · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨(q.1 + 1, q.2 + 1), ⟨q, hq, rfl⟩, ?_⟩
      ext <;> simp [toSite] <;> omega
  rw [hsh]
  have hins : insert (toSite u) (shift (1, 1) (toShape l)) =
      shift (1, 1) (insert (toSite u - (1, 1)) (toShape l)) := by
    ext z
    simp only [Finset.mem_insert, mem_shift]
    constructor
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨toSite u - (1, 1), Or.inl rfl, by ext <;> simp⟩
      · exact ⟨a, Or.inr ha, rfl⟩
    · rintro ⟨a, (rfl | ha), rfl⟩
      · exact Or.inl (by ext <;> simp)
      · exact Or.inr ⟨a, ha, rfl⟩
  rw [hins, canon_shift (1, 1) (Finset.insert_nonempty _ _)]

lemma insertShapeN_toFinset (x : List (ℕ × ℕ)) : ∀ L : List (List (ℕ × ℕ)),
    (insertShapeN x L).toFinset = insert x L.toFinset
  | [] => rfl
  | y :: ys => by
    dsimp [insertShapeN]
    split_ifs with hxy heq
    · simp
    · have : x = y := by simpa using heq
      subst this; ext z; simp
    · rw [List.toFinset_cons, insertShapeN_toFinset x ys, List.toFinset_cons]
      ext z; simp; tauto

lemma foldl_insertShapeN_toFinset {α : Type*} (f : α → List (ℕ × ℕ)) :
    ∀ (xs : List α) (acc : List (List (ℕ × ℕ))),
      (xs.foldl (fun a x => insertShapeN (f x) a) acc).toFinset =
        acc.toFinset ∪ (xs.map f).toFinset
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.toFinset_cons]
    rw [foldl_insertShapeN_toFinset f xs (insertShapeN (f x) acc), insertShapeN_toFinset]
    ext z; simp

lemma foldl_nextAnimals_toFinset :
    ∀ (prev : List (List (ℕ × ℕ))) (acc : List (List (ℕ × ℕ))),
      (prev.foldl (fun a l =>
        (boundaryStep l).foldl (fun a2 u =>
          insertShapeN (canonN (insertSortedN u (l.map (fun z => (z.1 + 1, z.2 + 1))))) a2) a)
        acc).toFinset =
      acc.toFinset ∪
        (prev.flatMap (fun l => (boundaryStep l).map (fun u =>
          canonN (insertSortedN u (l.map (fun z => (z.1 + 1, z.2 + 1))))))).toFinset
  | [], acc => by simp
  | l :: ls, acc => by
    simp only [List.foldl_cons, List.flatMap_cons, List.toFinset_append]
    rw [foldl_nextAnimals_toFinset ls, foldl_insertShapeN_toFinset]
    ext z; simp

lemma nextAnimalsN_toShape {prev : List (List (ℕ × ℕ))} {m : ℕ}
    (hprev : (prev.map toShape).toFinset = animals (m + 1)) :
    ((nextAnimalsN prev).map toShape).toFinset = animals (m + 2) := by
  have hflat : (nextAnimalsN prev).toFinset =
      (prev.flatMap (fun l => (boundaryStep l).map (fun u =>
        canonN (insertSortedN u (l.map (fun z => (z.1 + 1, z.2 + 1))))))).toFinset := by
    dsimp [nextAnimalsN]
    rw [foldl_nextAnimals_toFinset]
    simp
  ext A
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' : s ∈ (nextAnimalsN prev).toFinset := List.mem_toFinset.mpr hs
    rw [hflat, List.mem_toFinset, List.mem_flatMap] at hs'
    rcases hs' with ⟨l, hl, hu_map⟩
    rw [List.mem_map] at hu_map
    rcases hu_map with ⟨u, hu, rfl⟩
    rw [toShape_step]
    have hlA : toShape l ∈ animals (m + 1) := by
      rw [← hprev, List.mem_toFinset, List.mem_map]
      exact ⟨l, hl, rfl⟩
    have huB : toSite u - (1, 1) ∈ boundary (toShape l) := by
      have h1 : toSite u ∈ toShape (boundaryStep l) := mem_toShape.mpr ⟨u, hu, rfl⟩
      rw [toShape_boundaryStep l] at h1
      rcases mem_shift.mp h1 with ⟨w, hw, hw_eq⟩
      have : toSite u - (1, 1) = w := by rw [← hw_eq]; ext <;> simp
      rwa [this]
    simp only [animals, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨toShape l, hlA, toSite u - (1, 1), huB, rfl⟩
  · intro hA
    simp only [animals, Finset.mem_biUnion, Finset.mem_image] at hA
    rcases hA with ⟨B, hB, z, hz, rfl⟩
    rw [← hprev, List.mem_toFinset, List.mem_map] at hB
    rcases hB with ⟨l, hl, rfl⟩
    have hz1 : (1, 1) + z ∈ toShape (boundaryStep l) := by
      rw [toShape_boundaryStep]
      exact mem_shift.mpr ⟨z, hz, rfl⟩
    rcases mem_toShape.mp hz1 with ⟨u, hu, hu_eq⟩
    have hz_eq : z = toSite u - (1, 1) := by rw [hu_eq]; ext <;> simp
    have hs' : canonN (insertSortedN u (l.map (fun z => (z.1 + 1, z.2 + 1)))) ∈
        (nextAnimalsN prev).toFinset := by
      rw [hflat, List.mem_toFinset, List.mem_flatMap]
      exact ⟨l, hl, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
    rw [List.mem_toFinset] at hs'
    refine ⟨_, hs', ?_⟩
    rw [toShape_step, ← hz_eq]

lemma toShape_animalsN1 : ((animalsN 1).map toShape).toFinset = animals 1 := by
  ext A
  simp [animalsN, animals, toShape, toSite]

lemma toShape_animalsN2 : ((animalsN 2).map toShape).toFinset = animals 2 :=
  nextAnimalsN_toShape toShape_animalsN1

lemma toShape_animalsN3 : ((animalsN 3).map toShape).toFinset = animals 3 :=
  nextAnimalsN_toShape toShape_animalsN2

lemma toShape_animals4 : (animals4List.map toShape).toFinset = animals 4 := by
  have hw := animals4_witnesses
  have ha := animals4_allSteps
  simp only [checkWitnesses, List.all_eq_true] at hw
  simp only [checkAllSteps, List.all_eq_true] at ha
  ext A
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [animals4List, List.mem_map] at hs
    rcases hs with ⟨⟨s', idx, u⟩, hmem, rfl⟩
    have hitem := hw (s', idx, u) hmem
    dsimp only at hitem
    cases hget : (animalsN 3)[idx]? with
    | none => simp [hget] at hitem
    | some l =>
      simp only [hget, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq, beq_iff_eq] at hitem
      have hl_mem : l ∈ animalsN 3 := List.mem_of_getElem? hget
      have hlA : toShape l ∈ animals 3 := by
        rw [← toShape_animalsN3, List.mem_toFinset, List.mem_map]
        exact ⟨l, hl_mem, rfl⟩
      have huB : toSite u - (1, 1) ∈ boundary (toShape l) := by
        have h1 : toSite u ∈ toShape (boundaryStep l) := mem_toShape.mpr ⟨u, hitem.1, rfl⟩
        rw [toShape_boundaryStep l] at h1
        rcases mem_shift.mp h1 with ⟨w, hw', hw_eq⟩
        have : toSite u - (1, 1) = w := by rw [← hw_eq]; ext <;> simp
        rwa [this]
      rw [← hitem.2, toShape_step]
      rw [animals]
      simp only [Finset.mem_biUnion, Finset.mem_image]
      exact ⟨toShape l, hlA, toSite u - (1, 1), huB, rfl⟩
  · intro hA
    rw [animals] at hA
    simp only [Finset.mem_biUnion, Finset.mem_image] at hA
    rcases hA with ⟨B, hB, z, hz, rfl⟩
    rw [← toShape_animalsN3, List.mem_toFinset, List.mem_map] at hB
    rcases hB with ⟨l, hl, rfl⟩
    have hz1 : (1, 1) + z ∈ toShape (boundaryStep l) := by
      rw [toShape_boundaryStep]
      exact mem_shift.mpr ⟨z, hz, rfl⟩
    rcases mem_toShape.mp hz1 with ⟨u, hu, hu_eq⟩
    have hz_eq : z = toSite u - (1, 1) := by rw [hu_eq]; ext <;> simp
    have hmem := ha l hl u hu
    simp only [List.elem_eq_mem, decide_eq_true_eq] at hmem
    refine ⟨_, hmem, ?_⟩
    rw [toShape_step, ← hz_eq]

lemma list_sum_countP_eq {α : Type*} (L : List α) (f : α → ℕ) (M : ℕ)
    (hbound : ∀ x ∈ L, f x < M) (g : ℕ → ℝ) :
    (L.map (fun x => g (f x))).sum =
      ∑ b ∈ Finset.range M, ((L.countP (fun x => f x == b) : ℕ) : ℝ) * g b := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : f x < M := hbound x List.mem_cons_self
    have hxs : ∀ y ∈ xs, f y < M := fun y hy => hbound y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, ih hxs]
    have hsplit : ∑ b ∈ Finset.range M, ((List.countP (fun y => f y == b) (x :: xs) : ℕ) : ℝ) * g b =
        ∑ b ∈ Finset.range M,
          ((if f x == b then (1 : ℝ) else 0) + ((xs.countP (fun y => f y == b) : ℕ) : ℝ)) * g b := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [List.countP_cons]
      split_ifs <;> push_cast <;> ring
    rw [hsplit]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    have hite : ∑ b ∈ Finset.range M, (if f x == b then (1 : ℝ) else 0) * g b =
        ∑ b ∈ Finset.range M, if b = f x then g (f x) else 0 := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases h : b = f x
      · subst h; simp
      · have hne : (f x == b) = false := beq_false_of_ne (Ne.symm h)
        simp [h, hne]
    rw [hite, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hx)]

lemma list_sum_map_mul_const (c : ℝ) (g : List (ℕ × ℕ) → ℝ) :
    ∀ L : List (List (ℕ × ℕ)), (L.map (fun l => c * g l)).sum = c * (L.map g).sum
  | [] => by simp
  | x :: xs => by simp [list_sum_map_mul_const c g xs, mul_add]

lemma density_eq_hist_sum {k : ℕ} {L : List (List (ℕ × ℕ))}
    (hsort : L.all isSortedN = true) (hshape : isSortedShapeList L = true)
    (hbound : L.all (fun l => (boundaryStep l).length < 21) = true)
    (heq : (L.map toShape).toFinset = animals k) (p : ℝ) :
    density k p = (p : ℝ) ^ k *
      ∑ b ∈ Finset.range 21, ((L.countP (fun l => (boundaryStep l).length == b) : ℕ) : ℝ) * (1 - p) ^ b := by
  dsimp [density]
  rw [← heq]
  have hnodup : (L.map toShape).Nodup := by
    refine (isSortedShapeList_nodup hshape).map_on (fun l₁ hl₁ l₂ hl₂ h => ?_)
    simp only [List.all_eq_true] at hsort
    exact isSortedN_eq_of_toShape_eq (hsort l₁ hl₁) (hsort l₂ hl₂) h
  rw [List.sum_toFinset _ hnodup, List.map_map]
  have hcongr : L.map ((fun A => p ^ k * (1 - p) ^ (boundary A).card) ∘ toShape) =
      L.map (fun l => p ^ k * (1 - p) ^ (boundaryStep l).length) := by
    refine List.map_congr_left (fun l _ => ?_)
    simp [card_boundary_toShape l]
  rw [hcongr, list_sum_map_mul_const]
  congr 1
  simp only [List.all_eq_true, decide_eq_true_eq] at hbound
  exact list_sum_countP_eq L (fun l => (boundaryStep l).length) 21 hbound (fun b => (1 - p) ^ b)

lemma list_zipWith_map_right {α β γ δ : Type*} (f : α → γ → δ) (g : β → γ) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      List.zipWith f l₁ (l₂.map g) = List.zipWith (fun a b => f a (g b)) l₁ l₂
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.zipWith_cons_cons]
    congr 1
    exact list_zipWith_map_right f g as bs (by simpa using h)

lemma list_zipWith_self {α β : Type*} (f : α → α → β) :
    ∀ l : List α, List.zipWith f l l = l.map (fun x => f x x)
  | [] => rfl
  | x :: xs => by
    change f x x :: List.zipWith f xs xs = f x x :: xs.map (fun x => f x x)
    rw [list_zipWith_self f xs]

lemma sum_range_eq_list_map (n : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.range n, f b = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

lemma sum_range_eq_zipWith (n : ℕ) (f : ℕ → ℕ) (h : List ℕ)
    (heq : (List.range n).map f = h) (g : ℕ → ℝ) :
    ∑ b ∈ Finset.range n, (f b : ℝ) * g b =
      (List.zipWith (fun (b : ℕ) (c : ℕ) => (c : ℝ) * g b) (List.range n) h).sum := by
  rw [← heq]
  have hzw := list_zipWith_map_right (fun (b : ℕ) (c : ℕ) => (c : ℝ) * g b) f
    (List.range n) (List.range n) rfl
  rw [hzw, list_zipWith_self, sum_range_eq_list_map]

lemma density1_eq (p : ℝ) : density 1 p = p * (1 - p) ^ 8 := by
  rw [density_eq_hist_sum animalsN1_sorted animalsN1_shapeSorted animals1_bbound toShape_animalsN1 p,
    sum_range_eq_zipWith 21 _ _ hist1_dec (fun b => (1 - p) ^ b)]
  have hrange : List.range 21 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] := by
    decide
  rw [hrange]
  simp

lemma density2_eq (p : ℝ) : density 2 p = p ^ 2 * (2 * (1 - p) ^ 10 + 2 * (1 - p) ^ 12) := by
  rw [density_eq_hist_sum animalsN2_sorted animalsN2_shapeSorted animals2_bbound toShape_animalsN2 p,
    sum_range_eq_zipWith 21 _ _ hist2_dec (fun b => (1 - p) ^ b)]
  congr 1
  norm_num [List.range_succ]

lemma density3_eq (p : ℝ) :
    density 3 p = p ^ 3 * (6 * (1 - p) ^ 12 + 8 * (1 - p) ^ 14 + 4 * (1 - p) ^ 15 + 2 * (1 - p) ^ 16) := by
  rw [density_eq_hist_sum animalsN3_sorted animalsN3_shapeSorted animals3_bbound toShape_animalsN3 p,
    sum_range_eq_zipWith 21 _ _ hist3_dec (fun b => (1 - p) ^ b)]
  congr 1
  norm_num [List.range_succ]
  ring

lemma density4_eq (p : ℝ) :
    density 4 p = p ^ 4 * ((1 - p) ^ 12 + 18 * (1 - p) ^ 14 + 8 * (1 - p) ^ 15 + 28 * (1 - p) ^ 16 +
      21 * (1 - p) ^ 17 + 24 * (1 - p) ^ 18 + 8 * (1 - p) ^ 19 + 2 * (1 - p) ^ 20) := by
  rw [density_eq_hist_sum animals4_sorted animals4_shapeSorted animals4_bbound toShape_animals4 p,
    sum_range_eq_zipWith 21 _ _ hist4_dec (fun b => (1 - p) ^ b)]
  congr 1
  norm_num [List.range_succ]
  ring

lemma density_succ_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    density (k + 1) p < density k p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · rw [density1_eq, density2_eq]
    have hdiff : p * (1 - p) ^ 8 - p ^ 2 * (2 * (1 - p) ^ 10 + 2 * (1 - p) ^ 12) =
        p * (1 - p) ^ 8 * ((1 - p) ^ 5 + p * (1 - p) ^ 4 + 6 * p ^ 2 * (1 - p) ^ 3 +
          8 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5) := by ring
    have hpos : 0 < p * (1 - p) ^ 8 - p ^ 2 * (2 * (1 - p) ^ 10 + 2 * (1 - p) ^ 12) := by
      rw [hdiff]; positivity
    linarith
  · rw [density2_eq, density3_eq]
    have hdiff : p ^ 2 * (2 * (1 - p) ^ 10 + 2 * (1 - p) ^ 12) -
        p ^ 3 * (6 * (1 - p) ^ 12 + 8 * (1 - p) ^ 14 + 4 * (1 - p) ^ 15 + 2 * (1 - p) ^ 16) =
        p ^ 2 * (1 - p) ^ 10 * (4 * (1 - p) ^ 7 + 4 * p * (1 - p) ^ 6 + 18 * p ^ 2 * (1 - p) ^ 5 +
          46 * p ^ 3 * (1 - p) ^ 4 + 56 * p ^ 4 * (1 - p) ^ 3 + 38 * p ^ 5 * (1 - p) ^ 2 +
          14 * p ^ 6 * (1 - p) + 2 * p ^ 7) := by ring
    have hpos : 0 < p ^ 2 * (2 * (1 - p) ^ 10 + 2 * (1 - p) ^ 12) -
        p ^ 3 * (6 * (1 - p) ^ 12 + 8 * (1 - p) ^ 14 + 4 * (1 - p) ^ 15 + 2 * (1 - p) ^ 16) := by
      rw [hdiff]; positivity
    linarith
  · rw [density3_eq, density4_eq]
    have hdiff : p ^ 3 * (6 * (1 - p) ^ 12 + 8 * (1 - p) ^ 14 + 4 * (1 - p) ^ 15 + 2 * (1 - p) ^ 16) -
        p ^ 4 * ((1 - p) ^ 12 + 18 * (1 - p) ^ 14 + 8 * (1 - p) ^ 15 + 28 * (1 - p) ^ 16 +
          21 * (1 - p) ^ 17 + 24 * (1 - p) ^ 18 + 8 * (1 - p) ^ 19 + 2 * (1 - p) ^ 20) =
        p ^ 3 * (1 - p) ^ 12 * (20 * (1 - p) ^ 9 + 34 * p * (1 - p) ^ 8 + 77 * p ^ 2 * (1 - p) ^ 7 +
          251 * p ^ 3 * (1 - p) ^ 6 + 477 * p ^ 4 * (1 - p) ^ 5 + 542 * p ^ 5 * (1 - p) ^ 4 +
          392 * p ^ 6 * (1 - p) ^ 3 + 178 * p ^ 7 * (1 - p) ^ 2 + 46 * p ^ 8 * (1 - p) + 5 * p ^ 9) := by
      ring
    have hpos : 0 < p ^ 3 * (6 * (1 - p) ^ 12 + 8 * (1 - p) ^ 14 + 4 * (1 - p) ^ 15 + 2 * (1 - p) ^ 16) -
        p ^ 4 * ((1 - p) ^ 12 + 18 * (1 - p) ^ 14 + 8 * (1 - p) ^ 15 + 28 * (1 - p) ^ 16 +
          21 * (1 - p) ^ 17 + 24 * (1 - p) ^ 18 + 8 * (1 - p) ^ 19 + 2 * (1 - p) ^ 20) := by
      rw [hdiff]; positivity
    linarith

lemma eventually_meanCount_lt (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    ∀ᶠ L : ℕ in Filter.atTop, AnimalBulk.meanCount (k + 1) p L < AnimalBulk.meanCount k p L := by
  have h1 := tendsto_meanCount_div k p
  have h2 := tendsto_meanCount_div (k + 1) p
  have hsub := h1.sub h2
  have hpos : 0 < density k p - density (k + 1) p :=
    sub_pos.mpr (density_succ_lt hp0 hp1 hk1 hk3)
  have hev : ∀ᶠ L : ℕ in Filter.atTop,
      0 < AnimalBulk.meanCount k p L / (L : ℝ) ^ 2 -
        AnimalBulk.meanCount (k + 1) p L / (L : ℝ) ^ 2 :=
    hsub.eventually (Ioi_mem_nhds hpos)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with L hL_diff hL1
  have hL2 : 0 < (L : ℝ) ^ 2 := by positivity
  rw [← sub_div, div_pos_iff_of_pos_right hL2] at hL_diff
  linarith

end Bridge

end MO306974Proof

/-- Solution to mo-306974: establishes the bulk density limit for all animal sizes
and strict monotonicity of both limiting densities and large-square mean counts for sizes 1 through 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_306974.main := by
  refine ⟨MO306974Proof.tendsto_meanCount_div, fun p hp0 hp1 k hk1 hk3 => ?_⟩
  exact ⟨MO306974Proof.density_succ_lt hp0 hp1 hk1 hk3,
    MO306974Proof.eventually_meanCount_lt p hp0 hp1 hk1 hk3⟩

