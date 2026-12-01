import OMAStatements.S_arxiv_2406_10201

namespace OMA.P_arxiv_2406_10201

open OMA.S_arxiv_2406_10201

/-- In the upper-left block, the two off-diagonal contributions form a derivation image. -/
private theorem mul_entry {A : Type*} [Ring A] (d : A →+ A)
    (hprod : ∀ a b, d (a * b) = d a * b + a * d b) {m n : ℕ}
    {M N : Matrix (Indices m n) (Indices m n) A}
    (hM : blockForm d M) (hN : blockForm d N) (i j : Fin m) :
    ∃ a : A, (M * N) (.inl i) (.inl j) =
      (∑ k : Fin m, M (.inl i) (.inl k) * N (.inl k) (.inl j)) + d a := by
  obtain ⟨F, C, B, D, E, _, rfl⟩ := hM
  obtain ⟨F', C', B', D', E', _, rfl⟩ := hN
  refine ⟨∑ k : Fin n, C i k * B' k j, ?_⟩
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr, map_sum, hprod, Finset.sum_add_distrib]
  ac_rfl

end OMA.P_arxiv_2406_10201

open OMA.S_arxiv_2406_10201 OMA.P_arxiv_2406_10201 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main := by
  intro A _ _ d h1 hprod hdd hcomm m n G hG
  let R := fixedRing d h1 hprod
  let : CommRing R :=
    { R.toRing with
      mul_comm := fun a b => Subtype.ext (by
        change (a : A) * (b : A) = (b : A) * (a : A)
        have ha : d (a : A) = 0 := a.property
        simpa only [ha, zero_mul, add_zero] using hcomm (a : A) (b : A)) }
  let φ : R →+* R := frobenius R 2
  have hblock (g : G) : blockForm d g.val.val := (hG g.val).mp g.property
  have hfixed (g : G) (i j : Fin m) : d (g.val.val (.inl i) (.inl j)) = 0 := by
    obtain ⟨F, C, B, D, E, hF, h⟩ := hblock g
    rw [h, Matrix.fromBlocks_apply₁₁]
    exact hF i j
  let F (g : G) : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i j => ⟨g.val.val (.inl i) (.inl j), hfixed g i j⟩
  let f : G →* Matrix (Fin m) (Fin m) R :=
    { toFun := fun g => (F g).map φ
      map_one' := by
        apply Matrix.ext
        intro i j
        apply Subtype.ext
        change ((1 : Matrix (Indices m n) (Indices m n) A) (.inl i) (.inl j)) ^ 2 =
          (((1 : Matrix (Fin m) (Fin m) R) i j) : A)
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      map_mul' := by
        intro g h
        change (F (g * h)).map φ = (F g).map φ * (F h).map φ
        rw [← Matrix.map_mul]
        apply Matrix.ext
        intro i j
        change φ (F (g * h) i j) = φ ((F g * F h) i j)
        obtain ⟨a, ha⟩ := mul_entry d hprod (hblock g) (hblock h) i j
        let t : R := ⟨d a, hdd a⟩
        have ht : φ t = 0 := by
          apply Subtype.ext
          change d a ^ 2 = 0
          rw [pow_two]
          exact add_left_cancel ((hcomm a a).symm.trans (add_zero (a * a)).symm)
        have hentry : F (g * h) i j = (F g * F h) i j + t := by
          apply Subtype.ext
          change (g.val.val * h.val.val) (.inl i) (.inl j) =
            R.subtype ((F g * F h) i j) + d a
          simpa only [Matrix.mul_apply, map_sum, map_mul, Subring.subtype_apply,
            F, Matrix.of_apply] using ha
        rw [hentry, map_add, ht, add_zero] }
  exact ⟨f.toHomUnits, fun g i j => rfl⟩
