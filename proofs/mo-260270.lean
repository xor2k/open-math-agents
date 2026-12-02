import OMAStatements.S_mo_260270
import Mathlib

namespace OMA.helperB
def E2 {G : Type} [Group G] (P : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ P ∧ x ^ 2 = 1 ∧ ∀ y ∈ P, x * y = y * x}
  one_mem' := ⟨P.one_mem, by simp, fun y _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha2, hac⟩ ⟨hb, hb2, hbc⟩
    refine ⟨P.mul_mem ha hb, ?_, fun y hy => ?_⟩
    · have : Commute a b := hac b hb
      rw [this.mul_pow, ha2, hb2]; simp
    · rw [mul_assoc, hbc y hy, ← mul_assoc, hac y hy, mul_assoc]
  inv_mem' := by
    rintro a ⟨ha, ha2, hac⟩
    refine ⟨P.inv_mem ha, by rw [inv_pow, ha2]; simp, fun y hy => ?_⟩
    have := hac y hy
    calc a⁻¹ * y = a⁻¹ * (y * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * y) * a⁻¹ := by rw [← this]
      _ = y * a⁻¹ := by group

lemma E2_conj {G : Type} [Group G] (P : Subgroup G) (g : G) (hg : g ∈ Subgroup.normalizer (P : Set G))
    (h : G) (hh : h ∈ E2 P) : g * h * g⁻¹ ∈ E2 P := by
  obtain ⟨hP, h2, hc⟩ := hh
  have hg' : g⁻¹ ∈ Subgroup.normalizer (P : Set G) := (Subgroup.normalizer (P : Set G)).inv_mem hg
  refine ⟨(Subgroup.mem_normalizer_iff.1 hg h).1 hP, ?_, fun y hy => ?_⟩
  · rw [conj_pow, h2]; simp
  · have hy' : g⁻¹ * y * g ∈ P := by
      have := (Subgroup.mem_normalizer_iff.1 hg' y).1 hy
      simpa using this
    have := hc _ hy'
    calc g * h * g⁻¹ * y = g * (h * (g⁻¹ * y * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * y * g) * h) * g⁻¹ := by rw [this]
      _ = y * (g * h * g⁻¹) := by group

end OMA.helperB

theorem OMA.solution : type_of% @OMA.S_mo_260270.main := by
  intro G _ _ g
  constructor
  · rintro ⟨P, hP, hpg, hg⟩
    refine ⟨OMA.helperB.E2 P, ?_, fun x hx => hx.2.1, ?_⟩
    · have hnt : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).2 hP
      have := IsPGroup.center_nontrivial hpg
      obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center P)
      have hz1 : (z : P) ≠ 1 := fun h => hz (Subtype.ext h)
      have hzc : ∀ y : P, y * (z : P) = (z : P) * y := Subgroup.mem_center_iff.1 z.2
      have hex : ∃ k, (z : P) ^ (2 ^ k) = 1 := hpg (z : P)
      classical
      have hk0 : Nat.find hex ≠ 0 := by
        intro h0
        have := Nat.find_spec hex
        rw [h0] at this
        exact hz1 (by simpa using this)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      set x : P := (z : P) ^ (2 ^ m) with hx
      have hx1 : x ≠ 1 := fun h => Nat.find_min hex (by omega : m < Nat.find hex) h
      have hx2 : x ^ 2 = 1 := by
        rw [hx, ← pow_mul, ← pow_succ]
        have := Nat.find_spec hex
        rwa [hm] at this
      have hxc : ∀ y : P, (x : P) * y = y * x := by
        intro y
        exact ((Commute.pow_left (show Commute (z : P) y from (hzc y).symm) _)).eq
      intro hbot
      have hmem : (x : G) ∈ OMA.helperB.E2 P := ⟨x.2, by exact_mod_cast congrArg Subtype.val hx2, fun y hy => by
        have := hxc ⟨y, hy⟩
        exact congrArg Subtype.val this⟩
      rw [hbot] at hmem
      exact hx1 (Subtype.ext (Subgroup.mem_bot.1 hmem))
    · rw [Subgroup.mem_normalizer_iff]
      intro h
      refine ⟨fun hh => OMA.helperB.E2_conj P g hg h hh, fun hh => ?_⟩
      have := OMA.helperB.E2_conj P g⁻¹ ((Subgroup.normalizer (P : Set G)).inv_mem hg) _ hh
      have e : g⁻¹ * (g*h*g⁻¹) * g⁻¹⁻¹ = h := by group
      rwa [e] at this
  · rintro ⟨E, hE, hE2, hg⟩
    refine ⟨E, hE, ?_, hg⟩
    intro x
    exact ⟨1, by simpa using Subtype.ext (hE2 x x.2)⟩
