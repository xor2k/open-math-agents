import OMAStatements.S_mo_510007
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_510007 Set

namespace OrthantProof

variable {n : ℕ}

noncomputable def signs (x : NonzeroVec n) : Fin n → Bool :=
  fun i => decide (0 < x.1 i)

lemma pos_of_same {x y : NonzeroVec n} (h : connectedComponent x = connectedComponent y)
    (i : Fin n) (hx : 0 < x.1 i) : 0 < y.1 i := by
  by_contra! hy
  have hc : Continuous (fun z : NonzeroVec n => z.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  obtain ⟨z, _, hz⟩ := isPreconnected_connectedComponent.intermediate_value
    mem_connectedComponent (connectedComponent_eq_iff_mem.mp h) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (y.1 i) (x.1 i) from ⟨hy, hx.le⟩)
  exact z.2 i hz

noncomputable def componentSigns : ConnectedComponents (NonzeroVec n) → Fin n → Bool :=
  Quotient.lift (s := connectedComponentSetoid (NonzeroVec n)) signs (by
    intro x y h
    change connectedComponent x = connectedComponent y at h
    funext i
    exact decide_eq_decide.mpr ⟨pos_of_same h i, pos_of_same h.symm i⟩)

def side (b : Bool) : Set ℝ := if b then Ioi 0 else Iio 0

def orthant (b : Fin n → Bool) : Set (Fin n → ℝ) :=
  Set.pi univ (fun i => side (b i))

lemma mem_orthant (x : NonzeroVec n) : x.1 ∈ orthant (signs x) := by
  intro i _
  by_cases hi : 0 < x.1 i
  · simp [side, signs, hi]
  · simpa [side, signs, hi] using lt_of_le_of_ne (le_of_not_gt hi) (x.2 i)

lemma preconnected (b : Fin n → Bool) :
    IsPreconnected ((Subtype.val : NonzeroVec n → Fin n → ℝ) ⁻¹' orthant b) := by
  have hs : orthant b ⊆ Set.range (Subtype.val : NonzeroVec n → Fin n → ℝ) := by
    intro x hx
    refine ⟨⟨x, fun i => ?_⟩, rfl⟩
    have hi : x i ∈ side (b i) := hx i (mem_univ i)
    unfold side at hi
    split at hi
    · exact (mem_Ioi.mp hi).ne'
    · exact (mem_Iio.mp hi).ne
  have he : Topology.IsInducing (Subtype.val : NonzeroVec n → Fin n → ℝ) := ⟨rfl⟩
  rw [← he.isPreconnected_image,
    Set.image_preimage_eq_of_subset hs]
  apply isPreconnected_univ_pi
  intro i
  unfold side
  split
  · exact isPreconnected_Ioi
  · exact isPreconnected_Iio

lemma bijective (n : ℕ) : Function.Bijective (componentSigns (n := n)) := by
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    intro h
    change signs x = signs y at h
    apply ConnectedComponents.coe_eq_coe'.mpr
    apply (preconnected (signs y)).subset_connectedComponent (mem_orthant y)
    rw [← h]
    exact mem_orthant x
  · intro b
    let x : NonzeroVec n := ⟨fun i => if b i then 1 else -1, by
      intro i
      cases hi : b i <;> simp [hi]⟩
    refine ⟨ConnectedComponents.mk x, ?_⟩
    change signs x = b
    funext i
    cases hi : b i <;> simp [signs, x, hi]

end OrthantProof

theorem OMA.solution : type_of% @OMA.S_mo_510007.main := by
  intro n
  let e := Equiv.ofBijective _ (OrthantProof.bijective n)
  refine ⟨⟨e, fun x => rfl⟩, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
