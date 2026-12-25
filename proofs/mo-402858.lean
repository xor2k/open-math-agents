import OMAStatements.S_mo_402858

/-!
# Proper classes and Russell's class: proofs

Source: https://mathoverflow.net/questions/402858
-/

open OMA.S_mo_402858

private lemma toClass_inj {x y : ZFSet.{0}} (h : toClass x = toClass y) : x = y := by
  apply ZFSet.ext
  intro z
  show z ∈ toClass x ↔ z ∈ toClass y
  rw [h]

private lemma elem_iff (A : Set ZFSet.{0}) : (∃ B : Set ZFSet.{0}, ElemOf A B) ↔ IsSetClass A := by
  constructor
  · rintro ⟨B, x, hx, -⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨Set.univ, x, hx, Set.mem_univ x⟩

private lemma russell_not_set : ¬ IsSetClass russell := by
  rintro ⟨x, hx⟩
  have h : x ∈ toClass x ↔ x ∈ russell := by rw [hx]
  have h2 : x ∈ x ↔ x ∉ x := h
  by_cases hxx : x ∈ x
  · exact (h2.mp hxx) hxx
  · exact hxx (h2.mpr hxx)

private lemma single_empty_iff (A : Set ZFSet.{0}) : ¬ IsSetClass A ↔ singletonClass A = ∅ := by
  constructor
  · intro h
    ext y
    constructor
    · intro hy
      exact absurd ⟨y, hy⟩ h
    · intro hy
      exact False.elim hy
  · rintro h ⟨x, hx⟩
    have hmem : x ∈ singletonClass A := hx
    rw [h] at hmem
    exact False.elim hmem

private lemma single_set (x : ZFSet.{0}) : singletonClass (toClass x) = {x} := by
  ext y
  constructor
  · intro hy
    exact Set.mem_singleton_iff.mpr (toClass_inj hy)
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    exact (rfl : toClass x = toClass x)

private lemma russell_univ : russell = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    show x ∉ x
    exact ZFSet.mem_irrefl x

theorem OMA.solution : type_of% @OMA.S_mo_402858.main := by
  refine ⟨elem_iff, russell_not_set, ?_, ⟨russell, rfl⟩, ?_, single_empty_iff, single_set,
    russell_univ, ?_⟩
  · rintro B ⟨x, hx, -⟩
    exact russell_not_set ⟨x, hx⟩
  · exact (single_empty_iff russell).mp russell_not_set
  · rw [← russell_univ]
    exact russell_not_set
