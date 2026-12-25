import OMAStatements.S_mo_490521
import Mathlib

namespace OMA_Helpers

lemma pow_smul_shift {Q : Type*} [AddCommGroup Q] (l : ℕ) (x : ℕ → Q)
    (h : ∀ n, l • x (n + 1) = x n) (k n : ℕ) : l ^ k • x (n + k) = x n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ← add_assoc, h, ih]

lemma tate_zero {Q : Type*} [AddCommGroup Q] [AddGroup.FG Q] (l : ℕ) (x : ℕ → Q)
    (h0 : x 0 = 0) (h : ∀ n, l • x (n + 1) = x n) (n : ℕ) : x n = 0 := by
  haveI : Module.Finite ℤ Q := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hmono : Monotone (fun n => Submodule.span ℤ {x n}) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨(l : ℤ), by rw [natCast_zsmul, h]⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian (R := ℤ) (M := Q)).mpr inferInstance
    ⟨_, hmono⟩
  have h1 : x (n + N) ∈ Submodule.span ℤ {x N} := by
    have h2 : Submodule.span ℤ {x N} = Submodule.span ℤ {x (n + N)} := hN (n + N) (by omega)
    rw [h2]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  have h3 : l ^ N • x N = 0 := by
    have := pow_smul_shift l x h N 0
    rwa [zero_add, h0] at this
  rw [← pow_smul_shift l x h N n, ← hc, smul_comm, h3, smul_zero]

lemma tate_mem {P : Type*} [AddCommGroup P] (P0 : AddSubgroup P) [AddGroup.FG (P ⧸ P0)]
    (l : ℕ) (x : ℕ → P) (h0 : x 0 = 0) (h : ∀ n, l • x (n + 1) = x n) (n : ℕ) :
    x n ∈ P0 := by
  rw [← QuotientAddGroup.eq_zero_iff]
  refine tate_zero l (fun n => (QuotientAddGroup.mk' P0) (x n)) (by simp only [h0, map_zero])
    (fun n => ?_) n
  simp only [← map_nsmul, h]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_490521.main := by
  intro l PA PX _ _ PA0 PX0 _ _ α hα
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨h0, h⟩
    exact ⟨by simp only [h0, map_zero], fun n => by simp only [← map_nsmul, h]⟩
  · rintro x ⟨hx0, hx⟩ y ⟨hy0, hy⟩ hxy
    funext n
    exact hα.injOn (OMA_Helpers.tate_mem PA0 l x hx0 hx n)
      (OMA_Helpers.tate_mem PA0 l y hy0 hy n) (congrFun hxy n)
  · rintro y ⟨hy0, hy⟩
    choose x hx hxy using fun n => hα.surjOn (OMA_Helpers.tate_mem PX0 l y hy0 hy n)
    refine ⟨x, ⟨?_, fun n => ?_⟩, funext hxy⟩
    · exact hα.injOn (hx 0) PA0.zero_mem (by rw [hxy, hy0, map_zero])
    · exact hα.injOn (PA0.nsmul_mem (hx (n + 1)) l) (hx n) (by rw [map_nsmul, hxy, hxy, hy])
