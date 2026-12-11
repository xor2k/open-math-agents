import OMAStatements.S_mo_428174

open scoped nonZeroDivisors NumberField
open Module

theorem OMA.solution : type_of% @OMA.S_mo_428174.main := by
  classical
  intro K _ _ m n v hv I b e d Z y
  let aOf (c : Fin n × Fin d → ℤ) (i : Fin n) : I i :=
    show ↥(I i : Submodule (𝓞 K) K) from
      ∑ j, c (i, j) • b i j
  let combine (a : ∀ i, I i) : Fin m → K := ∑ i, (a i : K) • v i
  have combine_inj : Function.Injective combine := by
    intro a a' h
    have hh : (fun i => (a i : K)) = fun i => (a' i : K) :=
      hv.fintypeLinearCombination_injective (by
        simpa only [Fintype.linearCombination_apply] using h)
    funext i
    exact Subtype.ext (congrFun hh i)
  have coord (c : Fin n × Fin d → ℤ) (r : Fin m × Fin d) :
      (Z.mulVec (fun p => (c p : ℚ))) r = e.repr (combine (aOf c) r.1) r.2 := by
    change (∑ p : Fin n × Fin d,
      e.repr ((b p.1 p.2 : K) * v p.1 r.1) r.2 * (c p : ℚ)) =
      e.coord r.2 (combine (aOf c) r.1)
    rw [Fintype.sum_prod_type]
    simp only [combine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = e.coord r.2
      ((I i : Submodule (𝓞 K) K).subtype (∑ j, c (i, j) • b i j) * v i r.1)
    simp only [map_sum, map_zsmul, Finset.sum_mul, smul_mul_assoc]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul]
    exact mul_comm _ _
  have satisfies (c : Fin n × Fin d → ℤ) :
      (∀ r : Fin m × Fin d,
        (Z.mulVec (fun p => (c p : ℚ))) r = e.repr (y r.1) r.2) ↔
      combine (aOf c) = y := by
    simp only [coord]
    constructor
    · intro h
      funext k
      apply e.repr.injective
      ext j
      exact h (k, j)
    · intro h r
      rw [h]
  constructor
  · rintro ⟨a, ha⟩
    let c : Fin n × Fin d → ℤ := fun p => (b p.1).repr (a p.1) p.2
    have hc : aOf c = a := by
      funext i
      exact (b i).sum_repr (a i)
    refine ⟨c, (satisfies c).2 (by rw [hc]; exact ha), ?_⟩
    intro c' hc'
    have h' : aOf c' = a := combine_inj ((satisfies c').1 hc' |>.trans ha.symm)
    funext ⟨i, j⟩
    have he : (b i).repr (aOf c' i) = fun k => c' (i, k) :=
      (b i).repr_sum_self (fun k => c' (i, k))
    change c' (i, j) = (b i).repr (a i) j
    rw [← congrFun he j, congrFun h' i]
  · rintro ⟨c, hc, _⟩
    exact ⟨aOf c, (satisfies c).1 hc⟩
