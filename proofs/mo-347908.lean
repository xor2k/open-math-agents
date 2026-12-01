import OMAStatements.S_mo_347908

open Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n _ α perm g _ _ _ _ hperm
  let y : L := MvPolynomial.aeval (α : Fin n → L) g
  let S : Finset L :=
    Finset.univ.image fun σ => MvPolynomial.aeval (fun i => α (perm σ i)) g
  let p : Polynomial L := (minpoly K y).map (algebraMap K L)
  change p = ∏ z ∈ S, (X - C z) ∧
    ∀ P : Polynomial K, P.map (algebraMap K L) = ∏ z ∈ S, (X - C z) →
      P = minpoly K y
  have heval (σ : L ≃ₐ[K] L) :
      MvPolynomial.aeval (fun i => α (perm σ i)) g = σ y := by
    change _ = σ.toAlgHom (MvPolynomial.aeval (α : Fin n → L) g)
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun a : Fin n → L => MvPolynomial.aeval a g)
      (funext fun i => (hperm σ i).symm)
  have hy : IsIntegral K y := IsGalois.integral K y
  have hmonic : p.Monic := (minpoly.monic hy).map _
  have hroots : p.roots.toFinset = S := by
    ext z
    simp only [S, Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and, heval]
    rw [mem_roots hmonic.ne_zero]
    change ((minpoly K y).map (algebraMap K L)).eval z = 0 ↔ _
    rw [eval_map, ← aeval_def, ← minpoly.eq_iff_aeval_minpoly_eq_zero hy,
      eq_comm (a := minpoly K y)]
    exact Normal.minpoly_eq_iff_mem_orbit (F := K) (x := z) (y := y)
  have hsep : (minpoly K y).Separable := IsGalois.separable K y
  have hnodup : p.roots.Nodup := nodup_roots (hsep.map (f := algebraMap K L))
  have hsplit : p.Splits := IsGalois.splits K y
  have hprod : p = ∏ z ∈ S, (X - C z) := by
    calc
      p = (p.roots.map (fun z => X - C z)).prod := hsplit.eq_prod_roots_of_monic hmonic
      _ = ∏ z ∈ p.roots.toFinset, (X - C z) := by
        rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      _ = ∏ z ∈ S, (X - C z) := by rw [hroots]
  refine ⟨hprod, fun P hP => ?_⟩
  exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
    (hP.trans hprod.symm)
