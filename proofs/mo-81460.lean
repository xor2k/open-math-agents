import OMAStatements.S_mo_81460
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Separation.Hausdorff

open Filter Topology OMA.S_mo_81460

namespace ZRProof

variable {K : Type} [Field K]

local instance zr : TopologicalSpace (ValuationSubring K) := zariskiRiemannTopology K

lemma convergence (f : Filter (ValuationSubring K)) (V : ValuationSubring K) :
    f ≤ 𝓝 V ↔ ∀ x ∈ V, {W : ValuationSubring K | x ∈ W} ∈ f := by
  unfold zr zariskiRiemannTopology
  rw [TopologicalSpace.nhds_generateFrom]
  simp only [le_iInf_iff, le_principal_iff]
  constructor
  · intro h x hx
    exact h _ ⟨hx, x, rfl⟩
  · rintro h s ⟨hs, x, rfl⟩
    exact h x hs

lemma spec (V W : ValuationSubring K) :
    W ∈ closure ({V} : Set (ValuationSubring K)) ↔ W ≤ V := by
  rw [← specializes_iff_mem_closure, specializes_iff_pure, convergence]
  exact ⟨fun h _ hx => h _ hx, fun h _ hx => h hx⟩

def limitRing (f : Ultrafilter (ValuationSubring K)) : ValuationSubring K where
  carrier := {x | {V : ValuationSubring K | x ∈ V} ∈ f}
  zero_mem' := Eventually.of_forall fun V => V.zero_mem
  one_mem' := Eventually.of_forall fun V => V.one_mem
  add_mem' := by
    intro x y hx hy
    exact mem_of_superset (inter_mem hx hy) fun V h => V.add_mem x y h.1 h.2
  mul_mem' := by
    intro x y hx hy
    exact mem_of_superset (inter_mem hx hy) fun V h => V.mul_mem x y h.1 h.2
  neg_mem' := by
    intro x hx
    exact mem_of_superset hx fun V h => V.neg_mem x h
  mem_or_inv_mem' := by
    intro x
    apply Ultrafilter.union_mem_iff.mp
    exact Eventually.of_forall fun V => V.mem_or_inv_mem x

lemma compactOf (s : Set (ValuationSubring K))
    (h : ∀ f : Ultrafilter (ValuationSubring K), s ∈ f → limitRing f ∈ s) :
    IsCompact s := by
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro f hf
  exact ⟨limitRing f, h f hf, (convergence _ _).mpr fun _ hx => hx⟩

lemma nonHaus (h : ∃ V : ValuationSubring K, V ≠ ⊤) :
    ¬ T2Space (ValuationSubring K) := by
  rintro hT
  obtain ⟨V, hV⟩ := h
  have hm := (spec ⊤ V).mpr le_top
  rw [isClosed_singleton.closure_eq] at hm
  exact hV hm

end ZRProof

open ZRProof

theorem OMA.solution : type_of% @OMA.S_mo_81460.main := by
  constructor
  · intro K inst
    letI := zariskiRiemannTopology K
    refine ⟨spec, ?_, ?_, nonHaus, ⟨compactOf _ (fun _ _ => Set.mem_univ _)⟩,
      fun x => compactOf _ (fun _ hx => hx)⟩
    · apply (t0Space_iff_or_notMem_closure _).mpr
      intro V W h
      rw [spec, spec]
      exact or_iff_not_imp_left.mpr fun h₁ h₂ => h (le_antisymm (not_not.mp h₁) h₂)
    · exact Set.eq_univ_of_forall fun V => (spec ⊤ V).mpr le_top
  · apply nonHaus
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨(Rat.padicValuation 2).valuationSubring, ?_⟩
    rw [Ne, Valuation.valuationSubring_eq_top_iff, not_not,
      Valuation.isNontrivial_iff_exists_lt_one]
    refine ⟨((2 : ℕ) : ℚ), by norm_num, ?_⟩
    rw [Rat.padicValuation_self]
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
