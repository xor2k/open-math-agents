import OMAStatements.S_mo_249634

open OMA.S_mo_249634

lemma OMA.boundedPI_reverse {k L M : Type*} [Field k] [Finite k]
    [Field L] [Field M] [Algebra k L] [Algebra k M]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : L →ₐ[k] M) (hf : BoundedPI p f) :
    ∃ g : M →ₐ[k] L, BoundedPI p g := by
  classical
  letI : Fintype k := Fintype.ofFinite k
  letI : CharP M p :=
    charP_of_injective_algebraMap (algebraMap k M).injective p
  unfold BoundedPI at hf
  obtain ⟨e, he⟩ := hf
  obtain ⟨d, _, hcard⟩ := FiniteField.card k p
  let n : ℕ := (d : ℕ) * e
  have hen : e ≤ n := calc
    e = 1 * e := (one_mul e).symm
    _ ≤ n := Nat.mul_le_mul_right e (Nat.succ_le_of_lt d.pos)
  have hfix (a : k) : a ^ (p ^ n) = a := by
    change a ^ (p ^ ((d : ℕ) * e)) = a
    rw [pow_mul, ← hcard]
    exact FiniteField.pow_card_pow e a
  let powerMap : M →ₐ[k] M :=
    { toRingHom := iterateFrobenius M p n
      commutes' := by
        intro a
        change (algebraMap k M a) ^ (p ^ n) = algebraMap k M a
        rw [← map_pow (algebraMap k M) a, hfix a] }
  have hRange (y : M) : powerMap y ∈ f.range := by
    apply (f.mem_range).2
    change ∃ x : L, f x = y ^ (p ^ n)
    obtain ⟨x, hx⟩ := he (y ^ (p ^ (n - e)))
    refine ⟨x, hx.trans ?_⟩
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hen]
  have hInj : Function.Injective f := f.toRingHom.injective
  let i : L ≃ₐ[k] f.range := AlgEquiv.ofInjective f hInj
  let j : M →ₐ[k] f.range := powerMap.codRestrict f.range hRange
  let g : M →ₐ[k] L := i.symm.toAlgHom.comp j
  have hg (y : M) : f (g y) = y ^ (p ^ n) := by
    calc
      f (g y) = (i (g y) : M) := (AlgEquiv.ofInjective_apply f hInj (g y)).symm
      _ = (j y : M) := by
        change (i (i.symm (j y)) : M) = (j y : M)
        exact congrArg Subtype.val (i.apply_symm_apply (j y))
      _ = y ^ (p ^ n) := rfl
  refine ⟨g, ?_⟩
  unfold BoundedPI
  refine ⟨n, ?_⟩
  intro x
  exact ⟨f x, hInj ((hg (f x)).trans (map_pow f x (p ^ n)).symm)⟩

theorem OMA.solution : type_of% @OMA.S_mo_249634.main := by
  intro k F _ _ _ _ p _ _
  constructor
  · rintro ⟨f, hf⟩
    exact OMA.boundedPI_reverse p f hf
  · rintro ⟨g, hg⟩
    exact OMA.boundedPI_reverse p g hg
