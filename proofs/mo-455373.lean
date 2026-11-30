import OMAStatements.S_mo_455373
import Mathlib

namespace OMA.P_mo_455373

open OMA.S_mo_455373

/-! Part 1: the law that keeps every entry of the first list and records the heads of the
remaining lists. -/

/-- `xi [l₁, l₂, …, lₙ] = [[a, head l₂, …, head lₙ] for a in l₁]`. -/
def xi (α : Type) (x : NEList (NEList α)) : NEList (NEList α) :=
  NEList.map (fun a => (a, x.2.map NEList.head)) x.1

lemma map_comp {α β γ : Type} (f : α → β) (g : β → γ) (p : NEList α) :
    NEList.map g (NEList.map f p) = NEList.map (g ∘ f) p := by
  simp [NEList.map, List.map_map]

lemma join_map {α β : Type} (g : α → β) (L : NEList (NEList α)) :
    NEList.join (NEList.map (NEList.map g) L) = NEList.map g (NEList.join L) := by
  obtain ⟨⟨a, as⟩, ls⟩ := L
  simp [NEList.join, NEList.map, NEList.toList, List.map_flatten, List.map_map,
    Function.comp_def]

lemma tailsAux_map_head {α : Type} (L : List (NEList α)) :
    NEList.tailsAux (L.map NEList.head) =
      (NEList.tailsAux L).map (fun t => (t.1.1, t.2.map NEList.head)) := by
  induction L with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, NEList.tailsAux, ih]
    rfl

lemma xi_law : IsDistribLawList xi := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α β f x
    obtain ⟨l, ls⟩ := x
    simp [xi, NEList.map, NEList.head, List.map_map, Function.comp_def]
  · intro α w
    obtain ⟨a, as⟩ := w
    simp [xi, NEList.map, NEList.pure, NEList.head, List.map_map, Function.comp_def]
  · intro α z
    obtain ⟨L, Ls⟩ := z
    have h1 : NEList.map (xi α) (xi (NEList α) (L, Ls)) =
        NEList.map (NEList.map (fun a => (a, (Ls.map NEList.head).map NEList.head))) L := by
      simp only [xi, map_comp]
      rfl
    rw [h1, join_map]
    simp only [xi]
    congr 3
    simp [NEList.map, NEList.join, NEList.head, List.map_map, Function.comp_def]
  · intro α x
    obtain ⟨l, ls⟩ := x
    simp [xi, NEList.map, NEList.head, List.map_map, Function.comp_def]
  · intro α x
    obtain ⟨l, ls⟩ := x
    have key : (NEList.tailsAux ls).map (fun t => NEList.head (xi α t)) =
        NEList.tailsAux (ls.map NEList.head) := by
      rw [tailsAux_map_head]; rfl
    simp [xi, NEList.map, NEList.tails, List.map_map, Function.comp_def]
    exact ⟨key.symm, fun _ _ => key.symm⟩


/-! Part 2: no law for the non-empty set monad. -/

section SetLaw

variable (ξ : ∀ α : Type, NEList (NESet α) → NESet (NEList α)) (h : IsDistribLawSet ξ)
include h

lemma collapse {β γ : Type} (f : β → γ) (x : NEList (NESet β)) (w : NEList γ)
    (hx : NEList.map (NESet.map f) x = NEList.map NESet.pure w) (e : NEList β)
    (he : e ∈ (ξ β x).1) : NEList.map f e = w := by
  have h1 := h.1 β γ f x
  rw [hx, h.2.1] at h1
  have h2 : NEList.map f e ∈ (NESet.map (NEList.map f) (ξ β x)).1 := ⟨e, he, rfl⟩
  rw [← h1] at h2
  simpa [NESet.pure] using h2

lemma sym {β : Type} (σ : β → β) (x : NEList (NESet β))
    (hx : NEList.map (NESet.map σ) x = x) (e : NEList β)
    (he : e ∈ (ξ β x).1) : NEList.map σ e ∈ (ξ β x).1 := by
  have h1 := h.1 β β σ x
  rw [hx] at h1
  rw [h1]
  exact ⟨e, he, rfl⟩

lemma counit {β : Type} (x : NEList (NESet β)) (e : NEList β)
    (he : e ∈ (ξ β x).1) : e.1 ∈ x.1.1 := by
  have h1 := h.2.2.2.1 β x
  have h2 : NEList.head e ∈ (NESet.map NEList.head (ξ β x)).1 := ⟨e, he, rfl⟩
  rw [h1] at h2
  exact h2

end SetLaw

/-- `{2, 3}` -/
def s23 : NESet ℕ := ⟨{2, 3}, Set.insert_nonempty 2 {3}⟩
/-- `{1}` -/
def s1 : NESet ℕ := ⟨{1}, Set.singleton_nonempty 1⟩

/-- the collapsing map `3 ↦ 2` -/
def c23 (z : ℕ) : ℕ := if z = 3 then 2 else z

/-- `[{1}, {2, 3}]` -/
def x0 : NEList (NESet ℕ) := (s1, [s23])
/-- `[{2, 3}]` -/
def y0 : NEList (NESet ℕ) := (s23, [])

lemma S_sub (ξ : ∀ α : Type, NEList (NESet α) → NESet (NEList α)) (h : IsDistribLawSet ξ)
    (e : NEList ℕ) (he : e ∈ (ξ ℕ x0).1) : e = (1, [2]) ∨ e = (1, [3]) := by
  have hcol : NEList.map (NESet.map c23) x0 = NEList.map NESet.pure (1, [2]) := by
    simp only [x0, s1, s23, NEList.map, NESet.map, NESet.pure, List.map_cons, List.map_nil,
      Prod.mk.injEq, List.cons.injEq, and_true, Subtype.mk.injEq]
    constructor
    · simp [c23]
    · rw [Set.image_insert_eq, Set.image_singleton]; simp [c23]
  have := collapse ξ h c23 _ _ hcol e he
  obtain ⟨u, l⟩ := e
  simp only [NEList.map, Prod.mk.injEq] at this
  obtain ⟨hu, hl⟩ := this
  have hu' : u = 1 := by
    unfold c23 at hu; split_ifs at hu <;> omega
  subst hu'
  match l, hl with
  | [v], hl =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
    unfold c23 at hl
    split_ifs at hl with hv
    · simp [hv]
    · simp [hl]
  | [], hl => simp at hl
  | _ :: _ :: _, hl => simp at hl

lemma T_sub (ξ : ∀ α : Type, NEList (NESet α) → NESet (NEList α)) (h : IsDistribLawSet ξ)
    (e : NEList ℕ) (he : e ∈ (ξ ℕ y0).1) : e = (2, []) ∨ e = (3, []) := by
  have hcol : NEList.map (NESet.map c23) y0 = NEList.map NESet.pure (2, []) := by
    simp only [y0, s23, NEList.map, NESet.map, NESet.pure, List.map_nil,
      Prod.mk.injEq, and_true, Subtype.mk.injEq]
    rw [Set.image_insert_eq, Set.image_singleton]; simp [c23]
  have := collapse ξ h c23 _ _ hcol e he
  have hc := counit ξ h y0 e he
  obtain ⟨u, l⟩ := e
  simp only [NEList.map, Prod.mk.injEq, List.map_eq_nil_iff] at this
  obtain ⟨-, hl⟩ := this
  subst hl
  simp only [y0, s23, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with hc | hc <;> simp [hc]

lemma swap23_x0 : NEList.map (NESet.map (Equiv.swap 2 3 : ℕ → ℕ)) x0 = x0 := by
  simp only [x0, s1, s23, NEList.map, NESet.map, List.map_cons, List.map_nil,
    Prod.mk.injEq, List.cons.injEq, and_true, Subtype.mk.injEq]
  constructor
  · rw [Set.image_singleton, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  · rw [Set.image_insert_eq, Set.image_singleton, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Set.pair_comm]

lemma swap23_y0 : NEList.map (NESet.map (Equiv.swap 2 3 : ℕ → ℕ)) y0 = y0 := by
  simp only [y0, s23, NEList.map, NESet.map, List.map_nil,
    Prod.mk.injEq, and_true, Subtype.mk.injEq]
  rw [Set.image_insert_eq, Set.image_singleton, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Set.pair_comm]

/-- marks the two one-element lists `[2]` and `[3]` -/
def g (z : NEList ℕ) : ℕ := if z = (2, []) ∨ z = (3, []) then 1 else 0

lemma no_law (ξ : ∀ α : Type, NEList (NESet α) → NESet (NEList α)) (h : IsDistribLawSet ξ) :
    False := by
  have hS : (ξ ℕ x0).1 = {(1, [2]), (1, [3])} := by
    obtain ⟨e0, he0⟩ := (ξ ℕ x0).2
    have hs := sym ξ h _ x0 swap23_x0 e0 he0
    have both : (1, [2]) ∈ (ξ ℕ x0).1 ∧ (1, [3]) ∈ (ξ ℕ x0).1 := by
      rcases S_sub ξ h e0 he0 with rfl | rfl
      · exact ⟨he0, by simpa [NEList.map, Equiv.swap_apply_def] using hs⟩
      · exact ⟨by simpa [NEList.map, Equiv.swap_apply_def] using hs, he0⟩
    ext e
    constructor
    · intro he
      rcases S_sub ξ h e he with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      exacts [both.1, both.2]
  have hT : (ξ ℕ y0).1 = {(2, []), (3, [])} := by
    obtain ⟨e0, he0⟩ := (ξ ℕ y0).2
    have hs := sym ξ h _ y0 swap23_y0 e0 he0
    have both : (2, []) ∈ (ξ ℕ y0).1 ∧ (3, []) ∈ (ξ ℕ y0).1 := by
      rcases T_sub ξ h e0 he0 with rfl | rfl
      · exact ⟨he0, by simpa [NEList.map, Equiv.swap_apply_def] using hs⟩
      · exact ⟨by simpa [NEList.map, Equiv.swap_apply_def] using hs, he0⟩
    ext e
    constructor
    · intro he
      rcases T_sub ξ h e he with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      exacts [both.1, both.2]
  have hc := h.2.2.2.2 ℕ x0
  have ht : NEList.map (ξ ℕ) (NEList.tails x0) = (ξ ℕ x0, [ξ ℕ y0]) := rfl
  rw [ht] at hc
  -- shape of the elements of the right-hand side
  have hcol : NEList.map (NESet.map g) (ξ ℕ x0, [ξ ℕ y0]) = NEList.map NESet.pure (0, [1]) := by
    simp only [NEList.map, NESet.map, NESet.pure, List.map_cons, List.map_nil,
      Prod.mk.injEq, List.cons.injEq, and_true, Subtype.mk.injEq]
    rw [hS, hT]
    constructor
    · rw [Set.image_insert_eq, Set.image_singleton]; simp [g]
    · rw [Set.image_insert_eq, Set.image_singleton]; simp [g]
  have hsw1 : NEList.map (NESet.map (Equiv.swap ((1, [2]) : NEList ℕ) (1, [3]) : NEList ℕ → NEList ℕ))
      (ξ ℕ x0, [ξ ℕ y0]) = (ξ ℕ x0, [ξ ℕ y0]) := by
    simp only [NEList.map, NESet.map, List.map_cons, List.map_nil,
      Prod.mk.injEq, List.cons.injEq, and_true]
    constructor
    · apply Subtype.ext
      simp only
      rw [hS, Set.image_insert_eq, Set.image_singleton, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Set.pair_comm]
    · apply Subtype.ext
      simp only
      rw [hT, Set.image_insert_eq, Set.image_singleton]
      simp [Equiv.swap_apply_def]
  have hsw2 : NEList.map (NESet.map (Equiv.swap ((2, []) : NEList ℕ) (3, []) : NEList ℕ → NEList ℕ))
      (ξ ℕ x0, [ξ ℕ y0]) = (ξ ℕ x0, [ξ ℕ y0]) := by
    simp only [NEList.map, NESet.map, List.map_cons, List.map_nil,
      Prod.mk.injEq, List.cons.injEq, and_true]
    constructor
    · apply Subtype.ext
      simp only
      rw [hS, Set.image_insert_eq, Set.image_singleton]
      simp [Equiv.swap_apply_def]
    · apply Subtype.ext
      simp only
      rw [hT, Set.image_insert_eq, Set.image_singleton, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Set.pair_comm]
  set X := ξ (NEList ℕ) (ξ ℕ x0, [ξ ℕ y0]) with hX
  have target : (((1, [2]), [(3, [])]) : NEList (NEList ℕ)) ∈ X.1 := by
    obtain ⟨e, he⟩ := X.2
    have h1 := counit ξ h _ e he
    have h2 := collapse ξ h g _ _ hcol e he
    have h3 := sym ξ h _ _ hsw1 e he
    have h4 := sym ξ h _ _ hsw2 e he
    have h5 := sym ξ h _ _ hsw2 _ h3
    simp only [hS] at h1
    obtain ⟨u, l⟩ := e
    simp only [NEList.map, Prod.mk.injEq] at h2
    obtain ⟨-, hl⟩ := h2
    match l, hl with
    | [v], hl =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, g] at hl
      have hv : v = (2, []) ∨ v = (3, []) := by
        by_contra hv
        rw [if_neg hv] at hl
        exact absurd hl (by decide)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with rfl | rfl <;> rcases hv with rfl | rfl
      · simpa [NEList.map, Equiv.swap_apply_def] using h4
      · exact he
      · simpa [NEList.map, Equiv.swap_apply_def] using h5
      · simpa [NEList.map, Equiv.swap_apply_def] using h3
    | [], hl => simp at hl
    | _ :: _ :: _, hl => simp at hl
  rw [← hc] at target
  obtain ⟨e', he', heq⟩ := target
  rw [hS] at he'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he'
  rcases he' with rfl | rfl <;> simp [NEList.tails, NEList.tailsAux] at heq

end OMA.P_mo_455373

theorem OMA.solution : type_of% @OMA.S_mo_455373.main :=
  ⟨⟨OMA.P_mo_455373.xi, OMA.P_mo_455373.xi_law⟩,
    fun ⟨ξ, h⟩ => OMA.P_mo_455373.no_law ξ h⟩
