import OMAStatements.S_mo_222706
import Mathlib

universe u

namespace OMA.S_mo_222706.H


def Rel (R : Type u) [Ring R] : Prop :=
  ∃ u₁ u₂ v₁ v₂ : R, v₁ * u₁ = 1 ∧ v₁ * u₂ = 0 ∧ v₂ * u₁ = 0 ∧ v₂ * u₂ = 1

def Sum (R : Type u) [Ring R] : Prop :=
  ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id

lemma sum_iff_rel (R : Type u) [Ring R] : Sum R ↔ Rel R := by
  constructor
  · rintro ⟨p, s, h⟩
    refine ⟨(p 1).1, (p 1).2, s (1, 0), s (0, 1), ?_, ?_, ?_, ?_⟩
    · have := congrArg (fun f => (f (1, 0)).1) h
      have e : p (s (1, 0)) = s (1, 0) • p 1 := by
        conv_lhs => rw [← mul_one (s (1,0)), ← smul_eq_mul, map_smul]
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [e] at this
      simpa using this
    · have := congrArg (fun f => (f (1, 0)).2) h
      have e : p (s (1, 0)) = s (1, 0) • p 1 := by
        conv_lhs => rw [← mul_one (s (1,0)), ← smul_eq_mul, map_smul]
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [e] at this
      simpa using this
    · have := congrArg (fun f => (f (0, 1)).1) h
      have e : p (s (0, 1)) = s (0, 1) • p 1 := by
        conv_lhs => rw [← mul_one (s (0,1)), ← smul_eq_mul, map_smul]
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [e] at this
      simpa using this
    · have := congrArg (fun f => (f (0, 1)).2) h
      have e : p (s (0, 1)) = s (0, 1) • p 1 := by
        conv_lhs => rw [← mul_one (s (0,1)), ← smul_eq_mul, map_smul]
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [e] at this
      simpa using this
  · rintro ⟨u₁, u₂, v₁, v₂, h11, h12, h21, h22⟩
    let p : R →ₗ[R] R × R :=
      { toFun := fun r => (r * u₁, r * u₂)
        map_add' := by intro a b; simp [add_mul]
        map_smul' := by intro a b; simp [mul_assoc] }
    let s : R × R →ₗ[R] R :=
      { toFun := fun q => q.1 * v₁ + q.2 * v₂
        map_add' := by intro a b; simp [add_mul]; abel
        map_smul' := by intro a b; simp [mul_assoc, mul_add] }
    refine ⟨p, s, ?_⟩
    ext q <;> simp [p, s, add_mul, mul_assoc, h11, h12, h21, h22]


lemma rel_op (R : Type u) [Ring R] : Rel R ↔ Rel Rᵐᵒᵖ := by
  constructor
  · rintro ⟨u₁, u₂, v₁, v₂, h11, h12, h21, h22⟩
    refine ⟨MulOpposite.op v₁, MulOpposite.op v₂, MulOpposite.op u₁, MulOpposite.op u₂, ?_, ?_, ?_, ?_⟩
    · simp [← MulOpposite.op_mul, h11]
    · simp [← MulOpposite.op_mul, h21]
    · simp [← MulOpposite.op_mul, h12]
    · simp [← MulOpposite.op_mul, h22]
  · rintro ⟨u₁, u₂, v₁, v₂, h11, h12, h21, h22⟩
    refine ⟨MulOpposite.unop v₁, MulOpposite.unop v₂, MulOpposite.unop u₁, MulOpposite.unop u₂, ?_, ?_, ?_, ?_⟩
    · have := congrArg MulOpposite.unop h11; simpa using this
    · have := congrArg MulOpposite.unop h21; simpa using this
    · have := congrArg MulOpposite.unop h12; simpa using this
    · have := congrArg MulOpposite.unop h22; simpa using this

lemma cyc_of_rel (R : Type u) [Ring R] (hR : Rel R) (M : Type u) [AddCommGroup M] [Module R M]
    (S : Finset M) : ∃ m : M, Submodule.span R {m} = Submodule.span R (S : Set M) := by
  obtain ⟨u₁, u₂, v₁, v₂, h11, h12, h21, h22⟩ := hR
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨u₁ • a + u₂ • m, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ rfl
      have hm' : m ∈ Submodule.span R (S : Set M) := by
        rw [← hm]; exact Submodule.mem_span_singleton_self m
      have ha' : a ∈ Submodule.span R ((insert a S : Finset M) : Set M) :=
        Submodule.subset_span (by simp)
      have : m ∈ Submodule.span R ((insert a S : Finset M) : Set M) :=
        Submodule.span_mono (by simp) hm'
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha') (Submodule.smul_mem _ _ this)
    · rw [Submodule.span_le]
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      set n := u₁ • a + u₂ • m with hn
      have e1 : v₁ • n = a := by simp [hn, smul_add, smul_smul, h11, h12]
      have e2 : v₂ • n = m := by simp [hn, smul_add, smul_smul, h21, h22]
      have hmem : n ∈ Submodule.span R {n} := Submodule.mem_span_singleton_self n
      rcases hx with rfl | hx
      · rw [← e1]; exact Submodule.smul_mem _ _ hmem
      · have : x ∈ Submodule.span R (S : Set M) := Submodule.subset_span hx
        rw [← hm] at this
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 this
        rw [← e2, smul_smul]
        exact Submodule.smul_mem _ _ hmem

lemma cyclic_iff (R : Type u) [Ring R] : AllFiniteCyclic R ↔ Rel R := by
  rw [← sum_iff_rel]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h (R × R)
    let p : R →ₗ[R] R × R := LinearMap.toSpanSingleton R (R × R) m
    have hp : Function.Surjective p := by
      intro y
      have : y ∈ Submodule.span R {m} := by rw [hm]; trivial
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
      exact ⟨r, hr⟩
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.2 hp)
    exact ⟨p, s, hs⟩
  · rw [sum_iff_rel]
    intro hR M _ _ hM
    obtain ⟨S, hS⟩ := hM.fg_top
    obtain ⟨m, hm⟩ := cyc_of_rel R hR M S
    exact ⟨m, by rw [hm, hS]⟩

end OMA.S_mo_222706.H

theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by
  intro R _
  refine ⟨?_, ?_⟩
  · rw [OMA.S_mo_222706.H.cyclic_iff]; exact (OMA.S_mo_222706.H.sum_iff_rel R).symm
  · rw [OMA.S_mo_222706.H.cyclic_iff, OMA.S_mo_222706.H.cyclic_iff, ← OMA.S_mo_222706.H.rel_op]
