import OMAStatements.S_mo_414783
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414783.main := by
  intro K _ S T a b ha hb hab U V
  classical
  constructor
  · intro H
    by_contra hne
    push_neg at hne
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    let g : K × K → K × K := fun p => ((p.2-p.1)/(b-a), p.1 - (p.2-p.1)/(b-a)*a)
    let fA : K × K → Finset K := fun p =>
      if h : ∃ x ∈ S, (g p).1 * x + (g p).2 ∉ T then {h.choose} else ∅
    let fB : K × K → Finset K := fun p =>
      if h : ∃ y ∈ T, ∀ x ∈ S, (g p).1 * x + (g p).2 ≠ y then {h.choose} else ∅
    have hAS : ∀ x ∈ (U ×ˢ V).biUnion fA, x ∈ S := by
      intro x hx
      obtain ⟨p, -, hx⟩ := Finset.mem_biUnion.mp hx
      simp only [fA] at hx
      split_ifs at hx with h
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact h.choose_spec.1
      · simp at hx
    have hBT : ∀ x ∈ (U ×ˢ V).biUnion fB, x ∈ T := by
      intro x hx
      obtain ⟨p, -, hx⟩ := Finset.mem_biUnion.mp hx
      simp only [fB] at hx
      split_ifs at hx with h
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact h.choose_spec.1
      · simp at hx
    obtain ⟨m, c, hm, hu, hv, hA, hB⟩ :=
      H ((U ×ˢ V).biUnion fA) ((U ×ˢ V).biUnion fB) hAS hBT
    have hp : (m*a+c, m*b+c) ∈ U ×ˢ V := Finset.mem_product.mpr ⟨hu, hv⟩
    have hg : g (m*a+c, m*b+c) = (m, c) := by
      simp only [g, Prod.mk.injEq]
      have : (m*b+c - (m*a+c))/(b-a) = m := by field_simp; ring
      rw [this]; constructor <;> ring
    have key : ∀ x, (g (m*a+c, m*b+c)).1 * x + (g (m*a+c, m*b+c)).2 = m*x+c := by
      intro x; rw [hg]
    by_cases h1 : ∃ x ∈ S, m * x + c ∉ T
    · have h1' : ∃ x ∈ S, (g (m*a+c, m*b+c)).1 * x + (g (m*a+c, m*b+c)).2 ∉ T := by
        simp only [key]; exact h1
      have hmem := hA h1'.choose (Finset.mem_biUnion.mpr ⟨_, hp, by simp [fA, h1']⟩)
      have spec := h1'.choose_spec.2
      rw [key] at spec
      exact spec hmem
    · push_neg at h1
      obtain ⟨y, hy, hy2⟩ := hne m c hm hu hv h1
      have h1' : ∃ y ∈ T, ∀ x ∈ S, (g (m*a+c, m*b+c)).1 * x + (g (m*a+c, m*b+c)).2 ≠ y := by
        simp only [key]; exact ⟨y, hy, hy2⟩
      obtain ⟨x, hx, hx2⟩ :=
        hB h1'.choose (Finset.mem_biUnion.mpr ⟨_, hp, by simp [fB, h1']⟩)
      have spec := h1'.choose_spec.2 x hx
      rw [key] at spec
      exact spec hx2
  · rintro ⟨m, c, hm, hu, hv, h1, h2⟩ A B hA hB
    exact ⟨m, c, hm, hu, hv, fun x hx => h1 x (hA x hx), fun y hy => h2 y (hB y hy)⟩
