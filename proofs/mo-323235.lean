import OMAStatements.S_mo_323235

open OMA.S_mo_323235

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (2 * m) → α) :
    ∑ r : Fin (2 * m), f r =
      ∑ j : Fin m, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun r => (⟨r.val / 2, by omega⟩, ⟨r.val % 2, by omega⟩)
      left_inv := fun ⟨j, b⟩ => by
        apply Prod.ext
        · exact Fin.ext (by dsimp; omega)
        · exact Fin.ext (by dsimp; omega)
      right_inv := fun r => Fin.ext (by dsimp; omega) }
  calc ∑ r : Fin (2 * m), f r
      = ∑ p : Fin m × Fin 2, f (e p) := (Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)).symm
    _ = ∑ j : Fin m, ∑ b : Fin 2, f (e (j, b)) := Fintype.sum_prod_type _
    _ = ∑ j : Fin m, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Fin.sum_univ_two]
        rfl

theorem OMA.solution : type_of% @OMA.S_mo_323235.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ h2 i hi m
    have hi_ne : i ≠ 0 := by
      intro h; rw [h] at hi; norm_num at hi
    let toF : SpherePts k m → SplitQuadricPts k m := fun ⟨x, hx⟩ =>
      ⟨(fun j => x ⟨2 * j.val, by omega⟩ + i * x ⟨2 * j.val + 1, by omega⟩,
        fun j => x ⟨2 * j.val, by omega⟩ - i * x ⟨2 * j.val + 1, by omega⟩), by
        calc ∑ j : Fin m,
              (x ⟨2 * j.val, by omega⟩ + i * x ⟨2 * j.val + 1, by omega⟩) *
              (x ⟨2 * j.val, by omega⟩ - i * x ⟨2 * j.val + 1, by omega⟩)
            = ∑ j : Fin m, (x ⟨2 * j.val, by omega⟩ ^ 2 + x ⟨2 * j.val + 1, by omega⟩ ^ 2) := by
              apply Finset.sum_congr rfl
              intro j _
              ring_nf; rw [hi]; ring
          _ = ∑ r : Fin (2 * m), x r ^ 2 := (sum_fin_two_mul m (fun r => x r ^ 2)).symm
          _ = 1 := hx⟩
    let invF : SplitQuadricPts k m → SpherePts k m := fun ⟨⟨u, v⟩, huv⟩ =>
      ⟨fun r =>
        if r.val % 2 = 0 then (u ⟨r.val / 2, by omega⟩ + v ⟨r.val / 2, by omega⟩) / 2
        else (u ⟨r.val / 2, by omega⟩ - v ⟨r.val / 2, by omega⟩) / (2 * i), by
        rw [sum_fin_two_mul m]
        calc ∑ j : Fin m,
              ((if (2 * j.val) % 2 = 0
                then (u ⟨(2 * j.val) / 2, by omega⟩ + v ⟨(2 * j.val) / 2, by omega⟩) / 2
                else (u ⟨(2 * j.val) / 2, by omega⟩ - v ⟨(2 * j.val) / 2, by omega⟩) / (2 * i)) ^ 2 +
               (if (2 * j.val + 1) % 2 = 0
                then (u ⟨(2 * j.val + 1) / 2, by omega⟩ + v ⟨(2 * j.val + 1) / 2, by omega⟩) / 2
                else (u ⟨(2 * j.val + 1) / 2, by omega⟩ - v ⟨(2 * j.val + 1) / 2, by omega⟩) / (2 * i)) ^ 2)
            = ∑ j : Fin m, u j * v j := by
              apply Finset.sum_congr rfl
              intro j _
              have hev : (2 * j.val) % 2 = 0 := by omega
              have hodd : ¬ (2 * j.val + 1) % 2 = 0 := by omega
              have hfin1 : (⟨(2 * j.val) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              have hfin2 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              simp only [hev, hodd, if_true, if_false, hfin1, hfin2]
              field_simp [h2, hi_ne]
              ring_nf; rw [hi]; ring
          _ = 1 := huv⟩
    refine ⟨⟨toF, invF, ?_, ?_⟩⟩
    · intro ⟨x, hx⟩
      apply Subtype.ext
      funext r
      dsimp only [toF, invF]
      by_cases hpar : r.val % 2 = 0
      · simp only [hpar, if_true]
        have hr : (⟨2 * (r.val / 2), by omega⟩ : Fin (2 * m)) = r := Fin.ext (by dsimp; omega)
        rw [hr]
        field_simp [h2]
        ring
      · simp only [hpar, if_false]
        have hr : (⟨2 * (r.val / 2) + 1, by omega⟩ : Fin (2 * m)) = r := Fin.ext (by dsimp; omega)
        rw [hr]
        field_simp [h2, hi_ne]
        ring
    · intro ⟨⟨u, v⟩, huv⟩
      apply Subtype.ext
      ext j
      · dsimp only [toF, invF]
        have hev : (2 * j.val) % 2 = 0 := by omega
        have hodd : ¬ (2 * j.val + 1) % 2 = 0 := by omega
        have hfin1 : (⟨(2 * j.val) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        have hfin2 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        simp only [hev, hodd, if_true, if_false, hfin1, hfin2]
        field_simp [h2, hi_ne]
        ring
      · dsimp only [toF, invF]
        have hev : (2 * j.val) % 2 = 0 := by omega
        have hodd : ¬ (2 * j.val + 1) % 2 = 0 := by omega
        have hfin1 : (⟨(2 * j.val) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        have hfin2 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        simp only [hev, hodd, if_true, if_false, hfin1, hfin2]
        field_simp [h2, hi_ne]
        ring
  · intro k _ m
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨⟨u, v⟩, huv⟩ hu
      dsimp only at hu
      have hz : ∑ j : Fin m, u j * v j = 0 := by
        rw [hu]; simp
      exact zero_ne_one (hz.symm.trans huv)
    · intro u hu
      have hex : ∃ j₀ : Fin m, u j₀ ≠ 0 := by
        by_contra h
        push_neg at h
        exact hu (funext h)
      obtain ⟨j₀, hj₀⟩ := hex
      refine ⟨fun j => if j = j₀ then (u j₀)⁻¹ else 0, ?_⟩
      simp [Finset.sum_ite_eq', hj₀]
    · intro u v₁ v₂ t h₁ h₂
      calc ∑ j : Fin m, u j * ((1 - t) * v₁ j + t * v₂ j)
          = (1 - t) * (∑ j : Fin m, u j * v₁ j) + t * (∑ j : Fin m, u j * v₂ j) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = (1 - t) * 1 + t * 1 := by rw [h₁, h₂]
        _ = 1 := by ring
  · have hcS : Fintype.card (SpherePts (ZMod 3) 1) = 4 := by decide
    have hcQ : Fintype.card (SplitQuadricPts (ZMod 3) 1) = 2 := by decide
    refine ⟨hcS, hcQ, ⟨fun e => ?_⟩⟩
    have := Fintype.card_congr e
    omega
