import OMAStatements.S_mo_92030

namespace OMA.S_mo_92030.Proof

open scoped BigOperators

variable {K L I H A B : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [Ring A] [Algebra K A] [Ring B] [Algebra K B]

private theorem dividedPower_one (a : A) : dividedPower (K := K) a 1 = a := by
  simp [dividedPower]

private theorem map_dividedPower (f : A →ₐ[K] B) (a : A) (n : ℕ) :
    f (dividedPower (K := K) a n) = dividedPower (K := K) (f a) n := by
  simp [dividedPower, map_smul]

private theorem bracket_weight (b : Module.Basis I K L)
    (d : H → LieDerivation K L L) (weight : I ↪ (H → K))
    (hd : ∀ h i, d h (b i) = weight i h • b i)
    (i j k : I) (hk : b.repr ⁅b i, b j⁆ k ≠ 0) :
    weight k = weight i + weight j := by
  classical
  funext h
  let c : L →ₗ[K] K := (Finsupp.lapply k).comp b.repr.toLinearMap
  have hc : c.comp (d h).toLinearMap = weight k h • c := by
    apply b.ext
    intro l
    change c (d h (b l)) = weight k h • c (b l)
    rw [hd, map_smul]
    change weight l h * b.repr (b l) k = weight k h * b.repr (b l) k
    by_cases hl : l = k
    · subst l
      rfl
    · simp [hl]
  have hlie : d h ⁅b i, b j⁆ = (weight i h + weight j h) • ⁅b i, b j⁆ := by
    rw [LieDerivation.apply_lie_eq_add, hd, hd, lie_smul, smul_lie, add_smul]
    exact add_comm _ _
  have he := DFunLike.congr_fun hc ⁅b i, b j⁆
  change c (d h ⁅b i, b j⁆) = weight k h • c ⁅b i, b j⁆ at he
  rw [hlie, map_smul] at he
  exact mul_right_cancel₀ hk he.symm

variable [Fintype I]

private theorem rootBracket_eq_sum (b : Module.Basis I K L)
    (d : H → LieDerivation K L L) (weight : I ↪ (H → K))
    (hd : ∀ h i, d h (b i) = weight i h • b i)
    (x : I → ℕ → A) (i j : I) :
    rootBracket b weight x i j = ∑ k, b.repr ⁅b i, b j⁆ k • x k 1 := by
  classical
  unfold rootBracket
  split
  next h =>
    symm
    apply Finset.sum_eq_single h.choose
    · intro k _ hne
      have hz : b.repr ⁅b i, b j⁆ k = 0 := by
        by_contra hk
        exact hne (weight.injective ((bracket_weight b d weight hd i j k hk).trans
          h.choose_spec.symm))
      rw [hz, zero_smul]
    · simp
  next h =>
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hz : b.repr ⁅b i, b j⁆ k = 0 := by
      by_contra hk
      exact h ⟨k, bracket_weight b d weight hd i j k hk⟩
    rw [hz, zero_smul]

private theorem map_basis_sum (b : Module.Basis I K L) (f : L →ₗ[K] A) (v : L) :
    (∑ k, b.repr v k • f (b k)) = f v := by
  calc
    _ = f (∑ k, b.repr v k • b k) := by simp only [map_sum, map_smul]
    _ = f v := congrArg f (b.sum_repr v)

private theorem relations_of_hom (b : Module.Basis I K L) (x : I → ℕ → A)
    (f : UniversalEnvelopingAlgebra K L →ₐ[K] A)
    (hf : ∀ i n, f (dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i)) n) =
      x i n) : Relations b x := by
  let _ : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
  let ι := UniversalEnvelopingAlgebra.ι K (L := L)
  have hf' (i : I) : f (ι (b i)) = x i 1 := by
    simpa only [dividedPower_one] using hf i 1
  refine ⟨?_, ?_⟩
  · intro i n
    rw [← hf i n, map_dividedPower, hf']
  · intro i j
    rw [← hf' i, ← hf' j, ← map_mul f, ← map_mul f, ← map_sub f]
    change f ⁅ι (b i), ι (b j)⁆ = _
    rw [← ι.map_lie]
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LieHom.coe_toLinearMap, hf'] using
      (map_basis_sum b (f.toLinearMap.comp ι.toLinearMap) ⁅b i, b j⁆).symm

private theorem presentation (b : Module.Basis I K L) (x : I → ℕ → A) :
    Relations b x ↔
      ∃! f : UniversalEnvelopingAlgebra K L →ₐ[K] A,
        ∀ i n, f (dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i)) n) = x i n := by
  classical
  let _ : LieRing A := LieRing.ofAssociativeRing
  let _ : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
  let ι := UniversalEnvelopingAlgebra.ι K (L := L)
  constructor
  · rintro ⟨hn, hb⟩
    let g : L →ₗ[K] A := b.constr K (fun i => x i 1)
    have hg (i : I) : g (b i) = x i 1 := b.constr_basis K _ i
    have hbr (i j : I) : g ⁅b i, b j⁆ = ⁅g (b i), g (b j)⁆ := by
      rw [hg, hg, Ring.lie_def, hb i j]
      simpa only [hg] using (map_basis_sum b g ⁅b i, b j⁆).symm
    let G : L →ₗ⁅K⁆ A :=
      { g with
        map_lie' := by
          intro u v
          change g ⁅u, v⁆ = ⁅g u, g v⁆
          rw [← b.sum_repr u, ← b.sum_repr v]
          simp only [sum_lie_sum, smul_lie, lie_smul, map_sum, map_smul, hbr]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [LieAlgebra.lie_smul (R := K) (b.repr v j) (g (b i)) (g (b j))]
          exact smul_comm _ _ _ }
    let f := UniversalEnvelopingAlgebra.lift K G
    have hf (v : L) : f (ι v) = g v := by
      change UniversalEnvelopingAlgebra.lift K G (UniversalEnvelopingAlgebra.ι K v) = G v
      simp
    refine ⟨f, ?_, ?_⟩
    · intro i n
      change f (dividedPower (ι (b i)) n) = x i n
      rw [map_dividedPower, hf, hg, ← hn]
    · intro f' hf'
      apply UniversalEnvelopingAlgebra.hom_ext
      have he : f'.toLinearMap.comp ι.toLinearMap = f.toLinearMap.comp ι.toLinearMap := by
        apply b.ext
        intro i
        change f' (ι (b i)) = f (ι (b i))
        rw [hf, hg]
        simpa only [dividedPower_one] using hf' i 1
      apply DFunLike.ext
      intro v
      change (f'.toLinearMap.comp ι.toLinearMap) v = (f.toLinearMap.comp ι.toLinearMap) v
      rw [he]
  · rintro ⟨f, hf, _⟩
    exact relations_of_hom b x f hf

private theorem rootRelations_iff (b : Module.Basis I K L)
    (d : H → LieDerivation K L L) (weight : I ↪ (H → K))
    (hd : ∀ h i, d h (b i) = weight i h • b i) (x : I → ℕ → A) :
    RootRelations b weight x ↔ Relations b x := by
  unfold RootRelations Relations
  simp only [rootBracket_eq_sum b d weight hd]

end OMA.S_mo_92030.Proof

open OMA.S_mo_92030
open OMA.S_mo_92030.Proof

theorem OMA.solution : type_of% @OMA.S_mo_92030.main := by
  intro K L I H _ _ _ _ _ b d weight hd
  refine ⟨?_, ?_⟩
  · apply (rootRelations_iff b d weight hd _).2
    exact relations_of_hom b _ (AlgHom.id K _) (fun _ _ => rfl)
  · intro A _ _ x
    exact (rootRelations_iff b d weight hd x).trans (presentation b x)
