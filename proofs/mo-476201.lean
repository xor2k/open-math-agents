import OMAStatements.S_mo_476201
import Mathlib

namespace OMA.P_mo_476201

open OMA.S_mo_476201
open Filter Set TopologicalSpace
open scoped Topology

universe u

private abbrev TrivialGroup : Type u := PUnit

private def weights (p : JoinPoint TrivialGroup) : ℕ → ℝ := p.val.1

private theorem chart_weight (s : Finset ℕ) (p : JoinChart TrivialGroup s) (i : ℕ) :
    weights (chartMap s p) i = if hi : i ∈ s then p.1.val ⟨i, hi⟩ else 0 := by
  classical
  by_cases hi : i ∈ s <;> simp [weights, chartMap, chartPoint, hi]

private theorem label_eq (p : JoinPoint TrivialGroup) (i : ℕ) :
    p.val.2 i = if weights p i = 0 then none else some PUnit.unit := by
  classical
  rcases p with ⟨_, ⟨⟨s, q⟩, rfl⟩⟩
  by_cases hi : i ∈ s <;> simp [weights, chartPoint, hi]

/-- In the one-element group, the label at a positive weight is forced. -/
private theorem strong_eq_induced :
    strongTopology TrivialGroup = induced weights inferInstance := by
  classical
  change induced weights inferInstance ⊓ generateFrom _ = induced weights inferInstance
  apply inf_eq_left.mpr
  apply le_generateFrom
  rintro _ ⟨i, V, _, rfl⟩
  by_cases h : PUnit.unit ∈ V
  · refine isOpen_induced_iff.mpr ⟨{w | w i ≠ 0}, ?_, ?_⟩
    · exact isOpen_ne.preimage (continuous_apply i)
    · ext p
      by_cases hw : weights p i = 0 <;> simp [label_eq, hw, h]
  · have hV : V = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x
      cases x
      exact h
    simp [hV]

/-- A point on the edge from level zero to level `n + 1`. -/
private noncomputable def edge (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    JoinPoint TrivialGroup := by
  classical
  let s : Finset ℕ := {0, n + 1}
  let a : ↥s := ⟨0, by simp [s]⟩
  let b : ↥s := ⟨n + 1, by simp [s]⟩
  refine chartMap s (⟨Pi.single a (1 - t) + Pi.single b t, ?_, ?_⟩, fun _ => PUnit.unit)
  · intro j
    simp only [Pi.add_apply, Pi.single_apply]
    apply add_nonneg
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  · rw [Pi.add_def, Finset.sum_add_distrib]
    simp

private theorem edge_weight (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (i : ℕ) :
    weights (edge n t ht ht') i =
      (if i = 0 then 1 - t else 0) + (if i = n + 1 then t else 0) := by
  classical
  unfold edge
  rw [chart_weight]
  by_cases hi : i ∈ ({0, n + 1} : Finset ℕ)
  · simp [hi, Pi.single_apply, Subtype.ext_iff]
  · have h0 : i ≠ 0 := fun h => hi (by simp [h])
    have hn : i ≠ n + 1 := fun h => hi (by simp [h])
    simp [hi, h0, hn]

private noncomputable def spike (n : ℕ) : JoinPoint TrivialGroup :=
  edge n (1 / ((n : ℝ) + 1)) (by positivity)
    ((div_le_iff₀ (by positivity)).2 (by simp))

private noncomputable def vertexZero : JoinPoint TrivialGroup := edge 0 0 le_rfl zero_le_one

private theorem spike_weight (n i : ℕ) :
    weights (spike n) i =
      (if i = 0 then 1 - 1 / ((n : ℝ) + 1) else 0) +
        (if i = n + 1 then 1 / ((n : ℝ) + 1) else 0) :=
  edge_weight _ _ _ _ _

private theorem vertexZero_weight (i : ℕ) :
    weights vertexZero i = if i = 0 then 1 else 0 := by
  simp [vertexZero, edge_weight]

private theorem spike_weight_pos (n : ℕ) : 0 < weights (spike n) (n + 1) := by
  rw [spike_weight]
  simp only [Nat.succ_ne_zero, if_false, if_true, zero_add]
  positivity

private def spikes : Set (JoinPoint TrivialGroup) :=
  weights ⁻¹' range (weights.{u} ∘ spike)

private theorem spikes_closed_realization : IsClosed[realizationTopology TrivialGroup] spikes := by
  unfold realizationTopology
  refine isClosed_iSup_iff.mpr fun s => isClosed_coinduced.mpr ?_
  let indices : Set ℕ := Nat.succ ⁻¹' (s : Set ℕ)
  have hfinite : indices.Finite := s.finite_toSet.preimage Nat.succ_injective.injOn
  have hpre :
      chartMap s ⁻¹' spikes = (weights ∘ chartMap s) ⁻¹' ((weights ∘ spike) '' indices) := by
    ext p
    change (∃ n, weights (spike n) = weights (chartMap s p)) ↔
      ∃ n, n ∈ indices ∧ weights (spike n) = weights (chartMap s p)
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_, hn⟩
      change n + 1 ∈ s
      by_contra h
      have heq := congrFun hn (n + 1)
      simp [chart_weight, h] at heq
      exact (spike_weight_pos n).ne' heq
    · rintro ⟨n, _, hn⟩
      exact ⟨n, hn⟩
  rw [hpre]
  refine (hfinite.image (weights ∘ spike)).isClosed.preimage (continuous_pi fun i => ?_)
  classical
  by_cases hi : i ∈ s
  · simp only [Function.comp_apply, chart_weight, dif_pos hi]
    exact (continuous_apply (⟨i, hi⟩ : ↥s)).comp (continuous_subtype_val.comp continuous_fst)
  · simpa only [Function.comp_apply, chart_weight, dif_neg hi] using
      (continuous_const : Continuous fun _ : JoinChart TrivialGroup s => (0 : ℝ))

private theorem spike_tendsto_strong :
    Tendsto spike atTop (@nhds _ (strongTopology TrivialGroup) vertexZero) := by
  rw [strong_eq_induced, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  intro i
  by_cases hi : i = 0
  · subst i
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Function.comp_apply, spike_weight, vertexZero_weight] using h
  · rw [vertexZero_weight, if_neg hi]
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    have hne : i ≠ n + 1 := by omega
    simp [Function.comp_apply, spike_weight, hi, hne]

private theorem vertexZero_not_mem_spikes : vertexZero ∉ spikes := by
  change ¬ ∃ n, weights (spike n) = weights vertexZero
  rintro ⟨n, hn⟩
  have heq := congrFun hn (n + 1)
  rw [vertexZero_weight, if_neg (Nat.succ_ne_zero n)] at heq
  exact (spike_weight_pos n).ne' heq

private theorem topologies_ne :
    realizationTopology TrivialGroup.{u} ≠ strongTopology TrivialGroup.{u} := by
  intro h
  let _ : TopologicalSpace (JoinPoint TrivialGroup.{u}) := strongTopology TrivialGroup.{u}
  have hclosed := spikes_closed_realization.{u}
  rw [h] at hclosed
  exact vertexZero_not_mem_spikes
    (hclosed.mem_of_tendsto spike_tendsto_strong
      (Eventually.of_forall fun n => ⟨n, rfl⟩))

end OMA.P_mo_476201

open OMA.P_mo_476201 in
/-- The realization and strong topologies differ already for the one-element group. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476201.main) := by
  intro h
  exact topologies_ne (h PUnit)
