import OMAStatements.S_mo_258460

/-!
Source: https://mathoverflow.net/questions/258460
Credit: @Kay0k1

Discrete elliptic (symmetric irreducible Z-matrix) characterization of positive
eigenfunctions: Kato inequality, strong maximum principle (strict positivity of
any nonnegative eigenvector), uniqueness of the eigenvalue admitting a positive
eigenvector, strict sign-definiteness of any ground-state eigenvector, and
simplicity of the principal eigenvalue.
Applies to finite symmetric irreducible discretizations of -Delta + V in any
number of variables; does not cover unbounded continuous domains directly.
-/

open OMA.S_mo_258460 BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_258460.main := by
  intro n _ A lam hSymm hOff hIrr hMin
  have hKato : ∀ u : Fin n → ℝ,
      ∑ i, ∑ j, |u i| * A i j * |u j| ≤ ∑ i, ∑ j, u i * A i j * u j := by
    intro u
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    by_cases hij : i = j
    · subst hij
      have hsq : |u i| * |u i| = u i * u i := by rw [← abs_mul, abs_mul_self]
      rw [mul_right_comm |u i| (A i i) |u i|, hsq, mul_right_comm (u i) (A i i) (u i)]
    · have hA : A i j ≤ 0 := hOff i j hij
      have habs : u i * u j ≤ |u i| * |u j| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith
  have hPos : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → v ≠ 0 → A.mulVec v = lam • v →
      ∀ i, 0 < v i := by
    intro v hv_nn hv_ne hv_eig
    have hstep : ∀ x y : Fin n, A x y < 0 → v x = 0 → v y = 0 := by
      intro x y hA hx
      by_cases hyx : y = x
      · rwa [hyx]
      · have hrow : ∑ j, A x j * v j = 0 := by
          have h := congr_fun hv_eig x
          simpa [Matrix.mulVec, dotProduct, hx] using h
        have hsum_erase : ∑ j ∈ Finset.univ.erase x, A x j * v j = 0 := by
          have hsplit := Finset.add_sum_erase Finset.univ (fun j => A x j * v j) (Finset.mem_univ x)
          simp only [hx, mul_zero, zero_add] at hsplit
          linarith
        have hterm_le : ∀ j ∈ Finset.univ.erase x, A x j * v j ≤ 0 := fun j hj =>
          mul_nonpos_of_nonpos_of_nonneg (hOff x j (Ne.symm (Finset.mem_erase.mp hj).1)) (hv_nn j)
        have hzero : A x y * v y = 0 :=
          (Finset.sum_eq_zero_iff_of_nonpos hterm_le).mp hsum_erase y
            (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩)
        exact (mul_eq_zero.mp hzero).resolve_left (ne_of_lt hA)
    have hprop : ∀ i j : Fin n, v i = 0 → v j = 0 := by
      intro i j hi
      induction hIrr i j with
      | refl => exact hi
      | tail _ hxy ih => exact hstep _ _ hxy ih
    intro i
    by_contra hi
    push_neg at hi
    exact hv_ne (funext fun j => hprop i j (le_antisymm hi (hv_nn i)))
  have hQuadEig : ∀ (u : Fin n → ℝ) (lam2 : ℝ),
      A.mulVec u = lam2 • u →
      ∑ i, ∑ j, u i * A i j * u j = lam2 * ∑ i, u i ^ 2 := by
    intro u lam2 hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have h := congr_fun hu i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    calc ∑ j, u i * A i j * u j
        = u i * ∑ j, A i j * u j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = u i * (lam2 * u i) := by rw [h]
      _ = lam2 * u i ^ 2 := by ring
  have hUniq : ∀ v w : Fin n → ℝ, (∀ i, 0 < v i) → (∀ i, 0 < w i) →
      ∀ lam2 : ℝ, A.mulVec v = lam • v → A.mulVec w = lam2 • w → lam = lam2 := by
    intro v w hv hw lam2 hve hwe
    have hdot_pos : 0 < ∑ i, v i * w i :=
      Finset.sum_pos (fun i _ => mul_pos (hv i) (hw i)) Finset.univ_nonempty
    have h1 : lam * ∑ i, v i * w i = ∑ i, ∑ j, w i * A i j * v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have h := congr_fun hve i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
      calc lam * (v i * w i) = w i * (lam * v i) := by ring
        _ = w i * ∑ j, A i j * v j := by rw [← h]
        _ = ∑ j, w i * A i j * v j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have h2 : lam2 * ∑ i, v i * w i = ∑ i, ∑ j, v i * A i j * w j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have h := congr_fun hwe i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
      calc lam2 * (v i * w i) = v i * (lam2 * w i) := by ring
        _ = v i * ∑ j, A i j * w j := by rw [← h]
        _ = ∑ j, v i * A i j * w j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hswap : ∑ i, ∑ j, w i * A i j * v j = ∑ i, ∑ j, v i * A i j * w j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hSymm j i]; ring
    nlinarith
  have hMinEig : ∀ w : Fin n → ℝ,
      ∑ i, ∑ j, w i * A i j * w j = lam * ∑ i, w i ^ 2 →
      A.mulVec w = lam • w := by
    intro w hw
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    set b : ℝ := (∑ j, A i j * w j) - lam * w i
    set c : ℝ := A i i - lam
    have hquad : ∀ t : ℝ, 0 ≤ 2 * b * t + c * t ^ 2 := by
      intro t
      let wt : Fin n → ℝ := fun k => w k + if k = i then t else 0
      have hge := hMin wt
      have hnorm : ∑ k, wt k ^ 2 = (∑ k, w k ^ 2) + 2 * t * w i + t ^ 2 := by
        have hsum : ∑ k, wt k ^ 2 = ∑ k, (w k ^ 2 + 2 * t * (if k = i then w k else 0) + (if k = i then t ^ 2 else 0)) := by
          apply Finset.sum_congr rfl; intro k _
          dsimp [wt]
          by_cases hk : k = i <;> simp [hk] <;> ring
        rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq'] <;> ring
      have hform : ∑ k, ∑ l, wt k * A k l * wt l =
          (∑ k, ∑ l, w k * A k l * w l) + 2 * t * (∑ j, A i j * w j) + A i i * t ^ 2 := by
        have h1 : ∑ k, ∑ l, wt k * A k l * wt l =
            (∑ k, ∑ l, w k * A k l * w l) +
            (∑ k, ∑ l, (if k = i then t else 0) * A k l * w l) +
            (∑ k, ∑ l, w k * A k l * (if l = i then t else 0)) +
            (∑ k, ∑ l, (if k = i then t else 0) * A k l * (if l = i then t else 0)) := by
          simp only [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro l _
          dsimp [wt]; ring
        have hcross1 : ∑ k, ∑ l, (if k = i then t else 0) * A k l * w l = t * ∑ j, A i j * w j := by
          rw [Finset.mul_sum]
          have : ∑ k, ∑ l, (if k = i then t else 0) * A k l * w l = ∑ l, t * A i l * w l := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro l _
            simp [Finset.sum_ite_eq']
          rw [this]
          apply Finset.sum_congr rfl; intro l _; ring
        have hcross2 : ∑ k, ∑ l, w k * A k l * (if l = i then t else 0) = t * ∑ j, A i j * w j := by
          have : ∑ k, ∑ l, w k * A k l * (if l = i then t else 0) = ∑ k, w k * A k i * t := by
            apply Finset.sum_congr rfl; intro k _
            simp
          rw [this, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [hSymm k i]; ring
        have hdiag : ∑ k, ∑ l, (if k = i then t else 0) * A k l * (if l = i then t else 0) = A i i * t ^ 2 := by
          have : ∑ k, ∑ l, (if k = i then t else 0) * A k l * (if l = i then t else 0) =
              ∑ k, (if k = i then t else 0) * A k i * t := by
            apply Finset.sum_congr rfl; intro k _
            simp
          rw [this]
          simp [Finset.sum_ite_eq']
          ring
        linarith
      rw [hnorm, hform] at hge
      dsimp [b, c]
      nlinarith
    have hb : b = 0 := by
      by_contra hbn
      have h1 := hquad (-(b / (|c| + 1)))
      have hc_pos : 0 < |c| + 1 := by positivity
      have hcb : c ≤ |c| := le_abs_self c
      have hsq_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hbn
      have hcalc : (2 * b * (-(b / (|c| + 1))) + c * (-(b / (|c| + 1))) ^ 2) * (|c| + 1) ^ 2 =
          b ^ 2 * (c - 2 * (|c| + 1)) := by
        field_simp
        ring
      have hneg : b ^ 2 * (c - 2 * (|c| + 1)) < 0 := by nlinarith
      have hnn : 0 ≤ (2 * b * (-(b / (|c| + 1))) + c * (-(b / (|c| + 1))) ^ 2) * (|c| + 1) ^ 2 :=
        mul_nonneg h1 (sq_nonneg _)
      linarith
    linarith
  have hSign : ∀ u : Fin n → ℝ, u ≠ 0 → A.mulVec u = lam • u →
      (∀ i, 0 < u i) ∨ (∀ i, u i < 0) := by
    intro u hu_ne hu_eig
    let au : Fin n → ℝ := fun i => |u i|
    have hau_ne : au ≠ 0 := by
      intro h; apply hu_ne; funext i
      exact abs_eq_zero.mp (congr_fun h i)
    have hRq : ∑ i, ∑ j, u i * A i j * u j = lam * ∑ i, u i ^ 2 := hQuadEig u lam hu_eig
    have hau_norm : ∑ i, au i ^ 2 = ∑ i, u i ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; dsimp [au]; exact sq_abs (u i)
    have hau_min : ∑ i, ∑ j, au i * A i j * au j = lam * ∑ i, au i ^ 2 :=
      le_antisymm (by rw [hau_norm, ← hRq]; exact hKato u) (hMin au)
    have hau_eig : A.mulVec au = lam • au := hMinEig au hau_min
    have hau_pos : ∀ i, 0 < au i := hPos au (fun i => abs_nonneg _) hau_ne hau_eig
    have hdiff_zero : ∑ i, ∑ j, A i j * (u i * u j - au i * au j) = 0 := by
      have heq : ∑ i, ∑ j, A i j * (u i * u j - au i * au j) =
          (∑ i, ∑ j, u i * A i j * u j) - ∑ i, ∑ j, au i * A i j * au j := by
        simp only [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      rw [heq, hRq, hau_min, hau_norm, sub_self]
    have hterm_nn : ∀ i j : Fin n, 0 ≤ A i j * (u i * u j - au i * au j) := by
      intro i j
      by_cases hij : i = j
      · subst hij; dsimp [au]
        have : |u i| * |u i| = u i * u i := by rw [← abs_mul, abs_mul_self]
        rw [this, sub_self, mul_zero]
      · have hA : A i j ≤ 0 := hOff i j hij
        have hle : u i * u j ≤ au i * au j := by dsimp [au]; rw [← abs_mul]; exact le_abs_self _
        nlinarith
    have hsame_step : ∀ x y : Fin n, A x y < 0 → (0 < u x ↔ 0 < u y) := by
      intro x y hA
      have hrow_zero : ∑ j, A x j * (u x * u j - au x * au j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hterm_nn i j))).mp
          hdiff_zero x (Finset.mem_univ x)
      have hentry_zero : A x y * (u x * u y - au x * au y) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn x j)).mp
          hrow_zero y (Finset.mem_univ y)
      have hprod_eq : u x * u y = |u x| * |u y| := by
        have := (mul_eq_zero.mp hentry_zero).resolve_left (ne_of_lt hA)
        dsimp [au] at this; linarith
      have hprod_pos : 0 < u x * u y := by
        rw [hprod_eq]; exact mul_pos (hau_pos x) (hau_pos y)
      constructor <;> intro h <;> nlinarith
    have hsame : ∀ i j : Fin n, 0 < u i ↔ 0 < u j := by
      intro i j
      induction hIrr i j with
      | refl => exact Iff.rfl
      | tail _ hxy ih => exact ih.trans (hsame_step _ _ hxy)
    have h0_ne : u ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ ≠ 0 :=
      abs_pos.mp (hau_pos ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)
    rcases lt_or_gt_of_ne h0_ne with hneg | hpos
    · right; intro i
      have hni : ¬ (0 < u i) := fun h => not_lt_of_gt hneg ((hsame ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ i).mpr h)
      have hne : u i ≠ 0 := abs_pos.mp (hau_pos i)
      exact lt_of_le_of_ne (not_lt.mp hni) hne
    · left; intro i
      exact (hsame ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ i).mp hpos
  have hSimp : ∀ u v : Fin n → ℝ, A.mulVec u = lam • u → A.mulVec v = lam • v →
      u ≠ 0 → ∃ c : ℝ, v = c • u := by
    intro u v hu hv hu_ne
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hu0 : u i0 ≠ 0 := by
      rcases hSign u hu_ne hu with hp | hn
      · exact ne_of_gt (hp i0)
      · exact ne_of_lt (hn i0)
    refine ⟨v i0 / u i0, ?_⟩
    by_contra hne
    let w : Fin n → ℝ := v - (v i0 / u i0) • u
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
    have hw_eig : A.mulVec w = lam • w := by
      dsimp [w]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hv, smul_sub, smul_comm]
    have hw0 : w i0 = 0 := by
      dsimp [w]
      simp [div_mul_cancel₀ _ hu0]
    rcases hSign w hw_ne hw_eig with hp | hn
    · exact absurd hw0 (ne_of_gt (hp i0))
    · exact absurd hw0 (ne_of_lt (hn i0))
  exact ⟨hKato, hPos, hUniq, hSign, hSimp⟩
