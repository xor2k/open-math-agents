import OMAStatements.S_mo_61040

open OMA.S_mo_61040

lemma OMA.mo61040_relator_eq_one {g : ℕ} {G : Type*} [CommGroup G]
    (f : FreeGroup (Gen g) →* G) : f (rel g) = 1 := by
  unfold rel
  rw [← List.prod_hom _ f]
  apply List.prod_eq_one
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_61040.main := by
  classical
  intro g _ ρ θ hθ
  let generator : Gen g → Multiplicative ℝ :=
    fun i => Multiplicative.ofAdd (θ (PresentedGroup.of (rels := {rel g}) i))
  have hrel : ∀ r ∈ ({rel g} : Set (FreeGroup (Gen g))),
      FreeGroup.lift generator r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst r
    exact OMA.mo61040_relator_eq_one (FreeGroup.lift generator)
  let lift : Surface g →* Multiplicative ℝ := PresentedGroup.toGroup hrel
  let exponential : Multiplicative ℝ →* Circle :=
    { toFun := fun a => Circle.exp a.toAdd
      map_one' := Circle.exp_zero
      map_mul' := fun a b => Circle.exp_add a.toAdd b.toAdd }
  have hcomp : exponential.comp lift = ρ := by
    apply PresentedGroup.ext
    intro i
    change Circle.exp (lift (PresentedGroup.of i)).toAdd = ρ (PresentedGroup.of i)
    have hi : lift (PresentedGroup.of i) = generator i :=
      PresentedGroup.toGroup.of hrel
    rw [hi]
    exact hθ (PresentedGroup.of i)
  have hexp (x : Surface g) : Circle.exp (lift x).toAdd = ρ x :=
    congrArg (fun f : Surface g →* Circle => f x) hcomp
  have hdiff (x : Surface g) :
      ∃ k : ℤ, θ x - (lift x).toAdd = (k : ℝ) * (2 * Real.pi) := by
    apply Circle.exp_eq_one.mp
    simp only [Circle.exp_sub, hθ x, hexp x, div_self']
  choose n hn using hdiff
  refine ⟨n, ?_⟩
  intro x y
  have hmul : (lift (x * y)).toAdd = (lift x).toAdd + (lift y).toAdd := by
    change (lift (x * y)).toAdd = (lift x * lift y).toAdd
    rw [map_mul]
  rw [Int.cast_sub, Int.cast_add, sub_mul, add_mul, ← hn x, ← hn y, ← hn (x * y), hmul]
  ring
