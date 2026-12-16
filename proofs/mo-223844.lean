import OMAStatements.S_mo_223844

namespace OMA.S_mo_223844_Solution

open OMA.S_mo_223844

variable {k K : Type} [Field k] [Field K] {p n : ℕ}

private def mapF (p n : ℕ) (z : k × k) : k × k :=
  (z.1 ^ p, z.1 ^ n + z.2)

private def mapG (p n : ℕ) (z : k × k) : k × k :=
  (z.1, z.2 ^ p - z.1 ^ n)

private lemma admissible_mapF (p n : ℕ) [Fact p.Prime] [CharP k p] :
    admissible p n false true (mapF (k := k) p n) := by
  refine ⟨Poly.pow Poly.fst p, Poly.add (Poly.pow Poly.fst n) Poly.snd, ?_⟩
  intro z
  change (z.1 ^ n + z.2) ^ p = (z.1 ^ p) ^ n ↔ z.2 = 0
  rw [add_pow_char, pow_right_comm z.1 n p, add_eq_left]
  exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero

private lemma admissible_mapG (p n : ℕ) :
    admissible p n true false (mapG (k := k) p n) := by
  refine ⟨Poly.fst, Poly.sub (Poly.pow Poly.snd p) (Poly.pow Poly.fst n), ?_⟩
  intro z
  change z.2 ^ p - z.1 ^ n = 0 ↔ z.2 ^ p = z.1 ^ n
  exact sub_eq_zero

private lemma mapG_comp_mapF (p n : ℕ) [Fact p.Prime] [CharP k p] :
    mapG (k := k) p n ∘ mapF p n = fr p := by
  funext z
  refine Prod.ext rfl ?_
  change (z.1 ^ n + z.2) ^ p - (z.1 ^ p) ^ n = z.2 ^ p
  rw [add_pow_char, pow_right_comm z.1 n p, add_sub_cancel_left]

private lemma mapF_comp_mapG (p n : ℕ) :
    mapF (k := k) p n ∘ mapG p n = fr p := by
  funext z
  refine Prod.ext rfl ?_
  change z.1 ^ n + (z.2 ^ p - z.1 ^ n) = z.2 ^ p
  rw [add_sub_cancel]

variable {V : Bool → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

private lemma bijective_comp (T : Theory k K p n V) {i j : Bool}
    {f g : k × k → k × k} (a : admissible p n i j f) (b : admissible p n j i g)
    (h : g ∘ f = fr p) : Function.Bijective (T.pull a ∘ T.pull b) := by
  have c : admissible p n i i (g ∘ f) := by
    refine ⟨?_, ?_, fun z => (b.2.2 (f z)).trans (a.2.2 z)⟩
    · rw [h]
      exact Poly.pow Poly.fst p
    · rw [h]
      exact Poly.pow Poly.snd p
  have e : T.pull a ∘ T.pull b = T.pull c := funext (T.comp a b c)
  rw [e]
  have aux : ∀ (u : k × k → k × k), u = fr p → ∀ d : admissible p n i i u,
      Function.Bijective (T.pull d) := by
    intro u hu
    subst u
    exact T.frobenius
  exact aux _ h c

private noncomputable def equivOfTheory [Fact p.Prime] [CharP k p]
    (T : Theory k K p n V) : V true ≃ₗ[K] V false := by
  have a := admissible_mapF (k := k) p n
  have b := admissible_mapG (k := k) p n
  have h₁ := bijective_comp T a b (mapG_comp_mapF p n)
  have h₂ := bijective_comp T b a (mapF_comp_mapG p n)
  exact LinearEquiv.ofBijective (T.pull a)
    ⟨Function.Injective.of_comp h₂.1, Function.Surjective.of_comp h₁.2⟩

end OMA.S_mo_223844_Solution

theorem OMA.solution : type_of% @OMA.S_mo_223844.main := by
  intro k K _ _ p n _ _ A B _ _ _ _ TA TB ⟨e⟩
  exact ⟨(OMA.S_mo_223844_Solution.equivOfTheory TA).trans
    (e.trans (OMA.S_mo_223844_Solution.equivOfTheory TB).symm)⟩
