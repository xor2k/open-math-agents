import OMAStatements.S_arxiv_2607_14837
import Mathlib

open MvPolynomial OMA.S_arxiv_2607_14837 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main := by
  classical
  intro n G t ht C L hL
  -- injective coding of the colours used
  let S : Finset C := Finset.univ.biUnion L
  let e : C → ℚ := fun c => if h : c ∈ S then ((S.equivFin ⟨c, h⟩ : ℕ) : ℚ) else 0
  have hmem : ∀ i, ∀ c ∈ L i, c ∈ S := fun i c hc =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hc⟩
  have he : ∀ i, Set.InjOn e (L i : Set C) := by
    intro i a ha b hb hab
    have ha' := hmem i a ha
    have hb' := hmem i b hb
    simp only [e, dif_pos ha', dif_pos hb'] at hab
    have := Nat.cast_injective (R := ℚ) hab
    have := S.equivFin.injective (Fin.ext this)
    simpa using this
  -- the polynomial is homogeneous
  have hhom : (graphPolynomial G).IsHomogeneous (orderedEdges G).card := by
    unfold graphPolynomial
    have := IsHomogeneous.prod (orderedEdges G) (fun e => (X e.1 - X e.2 : MvPolynomial (Fin n) ℚ)) 1
      (fun e _ => (isHomogeneous_X ℚ e.1).sub (isHomogeneous_X ℚ e.2))
    simpa using this
  have hdeg : (graphPolynomial G).totalDegree = t.degree := by
    have hne : graphPolynomial G ≠ 0 := fun h => ht (by simp [h])
    rw [hhom.totalDegree hne]
    have := hhom ht
    rw [Finsupp.degree_eq_weight_one]
    exact this.symm
  obtain ⟨x, hx, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
      (graphPolynomial G) t ht hdeg (fun i => (L i).image e)
      (fun i => by
        rw [Finset.card_image_of_injOn (he i)]
        exact hL i)
  have hex : ∀ i, ∃ c ∈ L i, e c = x i := fun i => Finset.mem_image.1 (hx i)
  choose c hcL hce using hex
  have hprod : ∀ ed ∈ orderedEdges G, x ed.1 - x ed.2 ≠ 0 := by
    have := hne
    unfold graphPolynomial at this
    rw [map_prod] at this
    have h2 : ∏ ed ∈ orderedEdges G, (x ed.1 - x ed.2) ≠ 0 := by simpa using this
    exact Finset.prod_ne_zero_iff.1 h2
  refine ⟨SimpleGraph.Coloring.mk c ?_, hcL⟩
  intro a b hab heq
  have hxx : x a = x b := by rw [← hce a, ← hce b, heq]
  rcases lt_or_gt_of_ne hab.ne with hlt | hlt
  · have := hprod (a, b) (by simp [orderedEdges, hlt, hab])
    exact this (sub_eq_zero.2 hxx)
  · have := hprod (b, a) (by simp [orderedEdges, hlt, hab.symm])
    exact this (sub_eq_zero.2 hxx.symm)
