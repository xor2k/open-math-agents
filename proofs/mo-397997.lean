import OMAStatements.S_mo_397997
import Mathlib

open scoped unitInterval
open OMA.S_mo_397997

namespace OMA_Helpers

theorem part1 (X : Type) [TopologicalSpace X] (x₀ : X) (α β : Path x₀ x₀)
    (H : C(I × I, X)) (h0 : ∀ t : I, H (0, t) = α t) (h1 : ∀ t : I, H (1, t) = β t)
    (hs : ∀ s : I, H (s, 0) = H (s, 1)) :
    ∃ g : FundamentalGroup X x₀, loopClass α = g * loopClass β * g⁻¹ := by
  let F : ContinuousMap.Homotopy (α : C(I, X)) (β : C(I, X)) :=
    { toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }
  let p : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have key := Path.Homotopic.map_trans_evalAt F p
  let δ : Path x₀ x₀ :=
    { toFun := fun s => H (s, 0)
      continuous_toFun := by fun_prop
      source' := by simp [h0]
      target' := by simp [h1] }
  have e0 : x₀ = (α : C(I, X)) 0 := α.source.symm
  have e1 : x₀ = (β : C(I, X)) 1 := β.target.symm
  have key2 : (α.trans δ).Homotopic (δ.trans β) := by
    have := key.pathCast e0 e1
    convert this using 1
    · ext t
      simp only [Path.cast_coe, Path.trans_apply]
      split_ifs
      · rfl
      · exact hs _
    · ext t
      simp only [Path.cast_coe, Path.trans_apply]
      split_ifs <;> rfl
  have key3 : loopClass δ * loopClass α = loopClass β * loopClass δ :=
    Path.Homotopic.Quotient.eq.mpr key2
  refine ⟨(loopClass δ)⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, ← key3, inv_mul_cancel_left]

theorem part2 (G : Type) [Group G] (K : Subgroup G) [K.FiniteIndex]
    (h : ∀ x : G, ∃ g : G, g * x * g⁻¹ ∈ K) : K = ⊤ := by
  classical
  let P := (MulAction.toPermHom G (G ⧸ K)).range
  haveI : Fintype (G ⧸ K) := Fintype.ofFinite _
  haveI : Fintype P := Fintype.ofFinite _
  haveI : MulAction.IsPretransitive P (G ⧸ K) := ⟨fun x y => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    exact ⟨⟨_, g, rfl⟩, hg⟩⟩
  haveI : Subsingleton (MulAction.orbitRel.Quotient P (G ⧸ K)) :=
    (MulAction.pretransitive_iff_subsingleton_quotient P (G ⧸ K)).1 inferInstance
  haveI : Fintype (MulAction.orbitRel.Quotient P (G ⧸ K)) := Fintype.ofFinite _
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group P (G ⧸ K)
  have hle : Fintype.card (MulAction.orbitRel.Quotient P (G ⧸ K)) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.2 inferInstance
  have hpos : ∀ q ∈ (Finset.univ : Finset P),
      1 ≤ Fintype.card (MulAction.fixedBy (G ⧸ K) q) := by
    rintro ⟨_, x, rfl⟩ -
    obtain ⟨g, hg⟩ := h x
    refine Fintype.card_pos_iff.2 ⟨⟨((g⁻¹ : G) : G ⧸ K), ?_⟩⟩
    change ((x * g⁻¹ : G) : G ⧸ K) = ((g⁻¹ : G) : G ⧸ K)
    refine (QuotientGroup.eq.2 ?_).symm
    simpa [mul_assoc] using hg
  have hsum : ∑ q : P, 1 = ∑ q : P, Fintype.card (MulAction.fixedBy (G ⧸ K) q) := by
    refine le_antisymm (Finset.sum_le_sum hpos) ?_
    rw [hb]
    simpa using Nat.mul_le_mul_right (Fintype.card P) hle
  have h1 := (Finset.sum_eq_sum_iff_of_le hpos).1 hsum 1 (Finset.mem_univ _)
  have hsub := Fintype.card_le_one_iff_subsingleton.1 h1.symm.le
  refine (Subgroup.eq_top_iff' K).2 fun x => ?_
  have := congrArg Subtype.val (hsub.elim
    ⟨((1 : G) : G ⧸ K), one_smul P _⟩ ⟨(x : G ⧸ K), one_smul P _⟩)
  simpa using QuotientGroup.eq.1 this

theorem part3 (G : Type) [Group G] (H K : Subgroup G)
    (h : ∀ h ∈ H, ∃ g : G, g * h * g⁻¹ ∈ K) :
    (K = ⊥ → H = ⊥) ∧ (K.Normal → H ≤ K) ∧
      (H.map (Abelianization.of (G := G)) ≤ K.map (Abelianization.of (G := G))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    refine (Subgroup.eq_bot_iff_forall H).2 fun x hx => ?_
    obtain ⟨g, hg⟩ := h x hx
    simpa using hg
  · intro hK x hx
    obtain ⟨g, hg⟩ := h x hx
    simpa [mul_assoc] using hK.conj_mem _ hg g⁻¹
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, hg⟩ := h x hx
    refine ⟨_, hg, ?_⟩
    rw [map_mul, map_mul, map_inv, mul_comm (Abelianization.of g), mul_inv_cancel_right]

def a : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
def b : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

def V : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = a ∨ g = b ∨ g = a * b}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_setOf_eq] <;> decide
  inv_mem' := by
    rintro x (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_setOf_eq] <;> decide

def C : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = a}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [Set.mem_setOf_eq] <;> decide
  inv_mem' := by
    rintro x (rfl | rfl) <;> simp only [Set.mem_setOf_eq] <;> decide

theorem sharp : ∃ H K : Subgroup (Equiv.Perm (Fin 4)),
    (∀ h ∈ H, ∃ g : Equiv.Perm (Fin 4), g * h * g⁻¹ ∈ K) ∧
      ∀ g : Equiv.Perm (Fin 4), ¬ (∀ h ∈ H, g * h * g⁻¹ ∈ K) := by
  refine ⟨V, C, ?_, ?_⟩
  · rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl (by simp)⟩
    · exact ⟨1, Or.inr (by simp)⟩
    · exact ⟨Equiv.swap 1 2, Or.inr (by decide)⟩
    · exact ⟨Equiv.swap 1 3, Or.inr (by decide)⟩
  · intro g hg
    have h1 : g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = a := hg a (Or.inr (Or.inl rfl))
    have h2 : g * b * g⁻¹ = 1 ∨ g * b * g⁻¹ = a := hg b (Or.inr (Or.inr (Or.inl rfl)))
    have ha : a ≠ 1 := by decide
    have hb : b ≠ 1 := by decide
    have hab : a ≠ b := by decide
    rcases h1 with h1 | h1
    · exact ha (by simpa using h1)
    rcases h2 with h2 | h2
    · exact hb (by simpa using h2)
    exact hab (by simpa using h1.trans h2.symm)

/-- Push the disc coordinate linearly to `1`. -/
noncomputable def push : C(I × SolidTorus, SolidTorus) where
  toFun q := (q.2.1, ⟨(1 - (q.1 : ℝ)) • (q.2.2 : ℂ) + (q.1 : ℝ) • (1 : ℂ),
    convex_closedBall (0 : ℂ) 1 q.2.2.2 (by simp)
      (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)⟩)
  continuous_toFun := by fun_prop

theorem push_zero (x : SolidTorus) : push (0, x) = x := by
  ext <;> simp [push]

theorem push_one (x : SolidTorus) : push (1, x) = (x.1, ⟨1, by simp⟩) := by
  ext <;> simp [push]

theorem push_fix (s : I) (z : Circle) :
    push (s, (z, ⟨1, by simp⟩)) = (z, ⟨1, by simp⟩) := by
  ext <;> simp [push]

theorem surj : Function.Surjective
    (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(solidTorusBoundary, SolidTorus))
      solidTorusBasepoint) := by
  intro x
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  have g0 : γ 0 = ((1 : Circle), (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1)) := γ.source
  have g1 : γ 1 = ((1 : Circle), (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1)) := γ.target
  let δ : Path solidTorusBasepoint solidTorusBasepoint :=
    { toFun := fun t => ⟨((γ t).1, ⟨1, by simp⟩), by simp [solidTorusBoundary]⟩
      continuous_toFun := by fun_prop
      source' := by
        apply Subtype.ext
        simp only [g0]
        rfl
      target' := by
        apply Subtype.ext
        simp only [g1]
        rfl }
  refine ⟨Path.Homotopic.Quotient.mk δ, ?_⟩
  refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm ⟨?_⟩)
  exact
    { toFun := fun q => push (q.1, γ q.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => push_zero _
      map_one_left := fun t => push_one _
      prop' := by
        rintro s t (rfl | rfl)
        · change push (s, γ 0) = γ 0
          rw [g0, push_fix]
        · change push (s, γ 1) = γ 1
          rw [g1, push_fix] }

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_397997.main := by
  refine ⟨part1, fun G _ K _ h => part2 G K h, part3, sharp, ?_, ?_, surj⟩
  · ext p
    have hp : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    simp only [solidTorusBoundary, solidTorusInterior, Set.mem_setOf_eq, Set.mem_compl_iff,
      not_lt]
    exact ⟨fun h => h.ge, fun h => le_antisymm hp h⟩
  · intro γ hγ
    refine ⟨⟨fun q => push (q.1, γ q.2), by fun_prop⟩, fun t => push_zero _, fun s => ?_,
      fun t => ?_⟩
    · simp [hγ]
    · change push (1, γ t) ∈ _
      rw [push_one]
      simp [solidTorusBoundary]
