import OMAStatements.S_arxiv_2108_13566

open OMA.S_arxiv_2108_13566

private theorem chainDegree_succ (n k : ℕ) :
    chainDegree n (k + 1) = chainDegree n k *
      LinearMap.range (ExteriorAlgebra.ι ℤ) :=
  pow_succ _ _

private theorem mul_ι_mem_chainDegree {n k : ℕ} {x : CutChains n}
    (hx : x ∈ chainDegree n k) (v : Cuts n) :
    x * ExteriorAlgebra.ι ℤ v ∈ chainDegree n (k + 1) := by
  rw [chainDegree_succ]
  exact Submodule.mul_mem_mul hx (LinearMap.mem_range_self _ v)

private theorem coarsen_mul_ι {n : ℕ} (x : CutChains n) (v : Cuts n) :
    coarsen n (x * ExteriorAlgebra.ι ℤ v) =
      cutWeight n v • x - coarsen n x * ExteriorAlgebra.ι ℤ v :=
  CliffordAlgebra.contractRight_mul_ι (cutWeight n) v x

private theorem coarsen_degree (n k : ℕ) :
    chainDegree n (k + 1) ≤ (chainDegree n k).comap (coarsen n) := by
  induction k with
  | zero =>
    change (LinearMap.range (ExteriorAlgebra.ι ℤ)) ^ 1 ≤
      ((LinearMap.range (ExteriorAlgebra.ι ℤ)) ^ 0).comap (coarsen n)
    rw [pow_one, pow_zero]
    rintro _ ⟨v, rfl⟩
    change CliffordAlgebra.contractRight (ExteriorAlgebra.ι ℤ v) (cutWeight n) ∈
      (1 : Submodule ℤ (CutChains n))
    rw [CliffordAlgebra.contractRight_ι]
    exact Submodule.mem_one.mpr ⟨_, rfl⟩
  | succ k ih =>
    rw [chainDegree_succ n (k + 1), Submodule.mul_le]
    rintro x hx _ ⟨v, rfl⟩
    change coarsen n (x * ExteriorAlgebra.ι ℤ v) ∈ chainDegree n (k + 1)
    rw [coarsen_mul_ι]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) (mul_ι_mem_chainDegree (ih hx) v)

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13566.main := by
  intro n hn
  refine ⟨CliffordAlgebra.contractRight_contractRight (cutWeight n), ?_, ?_⟩
  · intro k x hx
    exact coarsen_degree n k hx
  · intro k x hx hcycle
    let i : Fin n := ⟨0, hn⟩
    let v : Cuts n := Pi.single i 1
    have hv : cutWeight n v = 1 := by
      simp [cutWeight, LinearMap.sum_apply, v, Pi.single_apply]
    refine ⟨x * ExteriorAlgebra.ι ℤ v, mul_ι_mem_chainDegree hx v, ?_⟩
    rw [coarsen_mul_ι, hv, hcycle, one_smul, zero_mul, sub_zero]
