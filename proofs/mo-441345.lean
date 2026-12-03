import OMAStatements.S_mo_441345
import Mathlib

namespace OMA.S_mo_441345.Solution

lemma p_singleton {G : Type*} [Nonempty G] {p : List G → G}
    (hp : HasGroupProducts p) (a : G) : p [a] = a := by
  let b : G := Classical.arbitrary G
  have huniq := hp.2 [] [b] (p [a, b]) (by simp)
  have h1 : p ([] ++ p [a] :: [b]) = p [a, b] := by
    simpa using (hp.1 [] [a] [b] (by simp)).symm
  have h2 : p ([] ++ a :: [b]) = p [a, b] := by
    simp
  exact huniq.unique h1 h2

lemma p_mul_assoc {G : Type*} {p : List G → G}
    (hp : HasGroupProducts p) (a b c : G) :
    p [p [a, b], c] = p [a, p [b, c]] := by
  have h1 : p [p [a, b], c] = p [a, b, c] := by
    simpa using (hp.1 [] [a, b] [c] (by simp)).symm
  have h2 : p [a, b, c] = p [a, p [b, c]] := by
    simpa using hp.1 [a] [b, c] [] (by simp)
  exact h1.trans h2

noncomputable def groupOfHasGroupProducts {G : Type*} [Nonempty G] {p : List G → G}
    (hp : HasGroupProducts p) : Group G :=
  let g0 : G := Classical.arbitrary G
  let he := hp.2 [g0] [] g0 (by simp)
  let e : G := Classical.choose he.exists
  have he_spec : p [g0, e] = g0 := by
    simpa using Classical.choose_spec he.exists
  have h_one_mul : ∀ a : G, p [e, a] = a := by
    intro a
    have h1 : p [g0, p [e, a]] = p [g0, a] := by
      rw [← p_mul_assoc hp g0 e a, he_spec]
    have huniq := hp.2 [g0] [] (p [g0, a]) (by simp)
    exact huniq.unique (by simpa using h1) (by simp)
  have h_mul_one : ∀ a : G, p [a, e] = a := by
    intro a
    have h1 : p [p [a, e], a] = p [a, a] := by
      rw [p_mul_assoc hp a e a, h_one_mul a]
    have huniq := hp.2 [] [a] (p [a, a]) (by simp)
    exact huniq.unique (by simpa using h1) (by simp)
  { mul := fun a b => p [a, b]
    mul_assoc := p_mul_assoc hp
    one := e
    one_mul := h_one_mul
    mul_one := h_mul_one
    inv := fun a => Classical.choose (hp.2 [] [a] e (by simp)).exists
    inv_mul_cancel := fun a =>
      Classical.choose_spec (hp.2 [] [a] e (by simp)).exists }

lemma p_eq_prod {G : Type*} [Nonempty G] {p : List G → G}
    (hp : HasGroupProducts p) :
    letI : Group G := groupOfHasGroupProducts hp
    ∀ xs : List G, xs ≠ [] → p xs = xs.prod := by
  let : Group G := groupOfHasGroupProducts hp
  intro xs hxs
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simpa [groupOfHasGroupProducts] using p_singleton hp a
    | cons b rest' =>
      have hrec : p (b :: rest') = (b :: rest').prod := ih (by simp)
      have hassoc : p (a :: b :: rest') = p [a, p (b :: rest')] := by
        simpa using hp.1 [a] (b :: rest') [] (by simp)
      rw [hassoc, hrec]
      rfl

lemma hasGroupProducts_of_group {G : Type*} [Group G] {p : List G → G}
    (hxs : ∀ xs : List G, xs ≠ [] → p xs = xs.prod) :
    HasGroupProducts p := by
  constructor
  · intro left block right hblock
    have h1 : left ++ block ++ right ≠ [] := by
      simp [hblock]
    have h2 : left ++ [p block] ++ right ≠ [] := by
      simp
    rw [hxs _ h1, hxs _ h2, hxs _ hblock]
    simp [List.prod_append]
  · intro left right target _
    refine ⟨left.prod⁻¹ * target * right.prod⁻¹, ?_, ?_⟩
    · dsimp only
      have hne : left ++ (left.prod⁻¹ * target * right.prod⁻¹) :: right ≠ [] := by simp
      rw [hxs _ hne]
      simp [List.prod_append, mul_assoc]
    · intro x hx
      have hne : left ++ x :: right ≠ [] := by simp
      rw [hxs _ hne, List.prod_append, List.prod_cons] at hx
      calc
        x = left.prod⁻¹ * (left.prod * (x * right.prod)) * right.prod⁻¹ := by
          simp [mul_assoc]
        _ = left.prod⁻¹ * target * right.prod⁻¹ := by
          rw [hx]

end OMA.S_mo_441345.Solution

theorem OMA.solution : type_of% @OMA.S_mo_441345.main := by
  intro G _ p
  constructor
  · intro hp
    exact ⟨OMA.S_mo_441345.Solution.groupOfHasGroupProducts hp,
      OMA.S_mo_441345.Solution.p_eq_prod hp⟩
  · rintro ⟨group, hxs⟩
    let : Group G := group
    exact OMA.S_mo_441345.Solution.hasGroupProducts_of_group hxs
