import OMAStatements.S_arxiv_2506_06932

open OMA.S_arxiv_2506_06932

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_06932.main := by
  intro p hp d m
  let c : ℤ_[p] := p
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have cancel : Function.Injective (fun X : Matrix d d ℤ_[p] => c • X) := by
    intro X Y h
    exact Matrix.ext fun i j =>
      mul_left_cancel₀ hc (congrArg (fun Z : Matrix d d ℤ_[p] => Z i j) h)
  have scale_succ (k : ℕ) (X : Matrix d d ℤ_[p]) :
      scale p d (k + 1) X = c • scale p d k X := by
    change c ^ (k + 1) • X = c • (c ^ k • X)
    rw [pow_succ', mul_smul]
  have mem_succ (k : ℕ) (X : Matrix d d ℤ_[p]) :
      c • X ∈ lattice p d (k + 1) ↔ X ∈ lattice p d k := by
    simp only [lattice, LinearMap.mem_range, scale_succ, cancel.eq_iff]
  let f : lattice p d m →ₗ[ℤ_[p]] lattice p d (m + 1) :=
    (c • (LinearMap.id : Matrix d d ℤ_[p] →ₗ[ℤ_[p]] Matrix d d ℤ_[p])).restrict
      fun X hX => (mem_succ m X).2 hX
  have hf : Function.Bijective f := by
    constructor
    · intro A B h
      exact Subtype.ext (cancel (congrArg Subtype.val h))
    · intro B
      obtain ⟨X, hX⟩ := LinearMap.mem_range.mp B.property
      let A : lattice p d m := ⟨scale p d m X, LinearMap.mem_range_self _ _⟩
      exact ⟨A, Subtype.ext ((scale_succ m X).symm.trans hX)⟩
  have hcomap : (nextLattice p d (m + 1)).comap f = nextLattice p d m :=
    SetLike.ext fun A => mem_succ (m + 1) A.val
  let e := LinearEquiv.ofBijective f hf
  have hmap : (nextLattice p d m).map (e : _ →ₗ[ℤ_[p]] _) = nextLattice p d (m + 1) := by
    change (nextLattice p d m).map f = _
    rw [← hcomap, Submodule.map_comap_eq_of_surjective hf.2]
  refine ⟨Submodule.Quotient.equiv _ _ e hmap, ?_⟩
  intro A B h
  change Submodule.Quotient.mk (f A) = Submodule.Quotient.mk B
  exact congrArg Submodule.Quotient.mk (Subtype.ext h.symm)
