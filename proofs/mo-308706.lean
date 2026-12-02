import OMAStatements.S_mo_308706
import Mathlib

namespace H308706
open OMA.S_mo_308706

lemma nil_of_comm {G : Type} [Group G] (x g : G) (h : x * g = g * x) : g ∈ nilpotentizer x := by
  have hc : ∀ a ∈ ({x, g} : Set G), ∀ b ∈ ({x, g} : Set G), a * b = b * a := by
    intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  letI := Subgroup.closureCommGroupOfComm hc
  show Group.IsNilpotent (Subgroup.closure ({x, g} : Set G))
  infer_instance

lemma not_nil {G : Type} [Group G] (x y : G) (hx : x ≠ 1)
    (hz : ∀ z : G, z * x = x * z → z * y = y * z → z = 1) : y ∉ nilpotentizer x := by
  intro hn
  change Group.IsNilpotent (Subgroup.closure ({x, y} : Set G)) at hn
  set K := Subgroup.closure ({x, y} : Set G)
  have hxK : x ∈ K := Subgroup.subset_closure (by simp)
  have hyK : y ∈ K := Subgroup.subset_closure (by simp)
  haveI : Nontrivial K := ⟨⟨⟨x, hxK⟩, 1, fun h => hx (congrArg Subtype.val h)⟩⟩
  apply Group.IsNilpotent.center_ne_bot (G := K)
  rw [eq_bot_iff]
  intro z hz'
  rw [Subgroup.mem_center_iff] at hz'
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply hz
  · exact (congrArg Subtype.val (hz' ⟨x, hxK⟩)).symm
  · exact (congrArg Subtype.val (hz' ⟨y, hyK⟩)).symm
set_option maxRecDepth 20000 in
lemma nil_02 : Equiv.swap (0 : Fin 4) 2 ∈ nilpotentizer (Equiv.swap 0 1 * Equiv.swap 2 3) := by
  show Group.IsNilpotent (Subgroup.closure ({Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap (0 : Fin 4) 2} : Set _))
  set y : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hle : Subgroup.closure ({Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap (0 : Fin 4) 2} : Set _)
      ≤ Subgroup.centralizer {y} := by
    rw [Subgroup.closure_le]
    intro a ha
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    rcases ha with rfl | rfl <;> decide
  have h4 : ∀ z : Equiv.Perm (Fin 4), y * z = z * y → z ^ (2 ^ 2) = 1 := by decide
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine IsPGroup.isNilpotent (p := 2) ?_
  intro g
  refine ⟨2, ?_⟩
  apply Subtype.ext
  simp only [Subgroup.coe_pow, Subgroup.coe_one]
  apply h4
  have := hle g.2
  rw [Subgroup.mem_centralizer_singleton_iff] at this
  exact this.symm
end H308706

theorem OMA.solution : type_of% @OMA.S_mo_308706.main := by
  rintro ⟨H, hH⟩
  have hg : Equiv.swap 0 1 ∈ H := by
    rw [← SetLike.mem_coe, hH]; apply H308706.nil_of_comm; decide
  have hh : Equiv.swap 0 2 ∈ H := by
    rw [← SetLike.mem_coe, hH]; exact H308706.nil_02
  have hp := H.mul_mem hg hh
  rw [← SetLike.mem_coe, hH] at hp
  refine H308706.not_nil _ _ (by decide) ?_ hp
  clear hp hh hg hH H
  decide
