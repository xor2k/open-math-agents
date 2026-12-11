import OMAStatements.S_mo_301030

namespace OMA.S_mo_301030_Proof

open Polynomial OMA.S_mo_301030
open scoped BigOperators

private lemma cone_coeff {K : Type*} [Semiring K] (F : K[X][X]) (r i : ℕ) :
    (tangentCone F r).coeff i = if i ≤ r then (F.coeff i).coeff (r - i) else 0 := by
  simp only [tangentCone, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private lemma tail_coeff {K : Type*} [Semiring K] (F : K[X][X]) (d r i : ℕ) :
    (sliceTail F d r).coeff i = if i ≤ d - r then (F.coeff (r + i)).coeff 0 else 0 := by
  simp only [sliceTail, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private noncomputable def shift {K : Type*} [CommRing K] (p : K[X]) (k : ℕ) : K[X] :=
  (Polynomial.divX^[k]) p

private lemma shift_coeff {K : Type*} [CommRing K] (p : K[X]) (k n : ℕ) :
    (shift p k).coeff n = p.coeff (n + k) := by
  induction k generalizing n with
  | zero => simp [shift]
  | succ k ih =>
    rw [shift, Function.iterate_succ_apply', coeff_divX]
    change (shift p k).coeff (n + 1) = _
    rw [ih]
    congr 1
    omega

private lemma shift_mul {K : Type*} [CommRing K] (p : K[X]) (k : ℕ)
    (hp : ∀ t < k, p.coeff t = 0) : X ^ k * shift p k = p := by
  ext i
  rw [coeff_X_pow_mul', shift_coeff]
  split_ifs with h
  · congr 1
    omega
  · exact (hp i (by omega)).symm

private noncomputable def scale {K : Type*} [CommRing K] (p : K[X]) (u v : ℕ) : K[X] :=
  X ^ (u - v) * shift p (v - u)

private lemma scale_mul {K : Type*} [CommRing K] (p : K[X]) (u v : ℕ)
    (hp : ∀ t < v - u, p.coeff t = 0) :
    X ^ u * p = scale p u v * X ^ v := by
  have h : u + (v - u) = (u - v) + v := by omega
  calc
    X ^ u * p = X ^ u * (X ^ (v - u) * shift p (v - u)) := by rw [shift_mul _ _ hp]
    _ = scale p u v * X ^ v := by
      rw [scale, ← mul_assoc, ← pow_add, h, pow_add]
      ac_rfl

private lemma scale_eval {K : Type*} [CommRing K] (p : K[X]) (u v : ℕ) :
    (scale p u v).eval 0 = if u ≤ v then p.coeff (v - u) else 0 := by
  rw [← coeff_zero_eq_eval_zero, scale, coeff_X_pow_mul', shift_coeff]
  split_ifs <;> first | rfl | (congr 1; omega)

private def band {R : Type*} [Semiring R] (p : R[X]) (n i j : ℕ) : R :=
  if j ≤ i ∧ i ≤ j + n then p.coeff (i - j) else 0

private lemma syl_left {R : Type*} [CommRing R] (F G : R[X]) (d e : ℕ)
    (i : Fin (d + e)) (j : Fin d) :
    sylvester F G d e i (j.castAdd e) = band G e i j := by
  simp [sylvester, band, Set.mem_Icc]

private lemma syl_right {R : Type*} [CommRing R] (F G : R[X]) (d e : ℕ)
    (i : Fin (d + e)) (j : Fin e) :
    sylvester F G d e i (j.natAdd d) = band F d i j := by
  simp [sylvester, band, Set.mem_Icc]

private def rowWt (r s i : ℕ) : ℕ := min i (r + s)

private def colWt {d e : ℕ} (r s : ℕ) (j : Fin (d + e)) : ℕ :=
  j.addCases (fun k : Fin d ↦ s + min (k : ℕ) r) (fun k : Fin e ↦ r + min (k : ℕ) s)

private lemma sum_min {n a b : ℕ} (h : n = a + b) :
    (∑ i : Fin n, min (i : ℕ) a) = (∑ i : Fin a, (i : ℕ)) + b * a := by
  subst n
  rw [Fin.sum_univ_add]
  simp [Finset.sum_const, smul_eq_mul]

private lemma sum_weights {d e r s : ℕ} (hrd : r ≤ d) (hse : s ≤ e) :
    (∑ j : Fin (d + e), colWt r s j) =
      (∑ i : Fin (d + e), rowWt r s i) + r * s := by
  have hd : d = r + (d - r) := by omega
  have he : e = s + (e - s) := by omega
  have hn : d + e = r + s + ((d - r) + (e - s)) := by omega
  rw [Fin.sum_univ_add]
  simp only [colWt, Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, rowWt]
  rw [sum_min hd, sum_min he, sum_min hn, Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h₁ : ∀ t : ℕ, d * t = r * t + (d - r) * t := fun t ↦ by
    conv_lhs => rw [hd]
    exact Nat.add_mul _ _ _
  have h₂ : ∀ t : ℕ, e * t = s * t + (e - s) * t := fun t ↦ by
    conv_lhs => rw [he]
    exact Nat.add_mul _ _ _
  rw [h₁, h₂]
  ring

private lemma band_vanish {K : Type*} [CommRing K] {P : K[X][X]} {v : ℕ}
    (hP : VanishesBelowOrder P v) (u n i j t : ℕ)
    (ht : t < v + min j u - rowWt u v i) :
    (band P n i j).coeff t = 0 := by
  unfold band
  split_ifs with h
  · apply hP
    simp only [rowWt, min_def] at ht
    split_ifs at ht <;> omega
  · exact coeff_zero _

private noncomputable def scaled {K : Type*} [CommRing K]
    (F G : K[X][X]) (d e r s : ℕ) : Matrix (Fin (d + e)) (Fin (d + e)) K[X] :=
  Matrix.of fun i j ↦ scale (sylvester F G d e i j) (rowWt r s i) (colWt r s j)

private lemma scaled_mul {K : Type*} [CommRing K]
    {F G : K[X][X]} {d e r s : ℕ} (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    Matrix.diagonal (fun i : Fin (d + e) ↦ (X : K[X]) ^ rowWt r s i) * sylvester F G d e =
      scaled F G d e r s * Matrix.diagonal (fun j ↦ (X : K[X]) ^ colWt r s j) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, scaled, Matrix.of_apply]
  apply scale_mul
  intro t ht
  induction j using Fin.addCases with
  | left j =>
    rw [syl_left]
    apply band_vanish hG r e i j t
    simpa only [colWt, Fin.addCases_left] using ht
  | right j =>
    rw [syl_right]
    apply band_vanish hF s d i j t
    simpa only [colWt, Fin.addCases_right, rowWt, Nat.add_comm r s] using ht

private lemma factor_det {K : Type*} [CommRing K]
    {F G : K[X][X]} {d e r s : ℕ} (hrd : r ≤ d) (hse : s ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    resultant F G d e = X ^ (r * s) * (scaled F G d e r s).det := by
  have h := congrArg Matrix.det (scaled_mul (d := d) (e := e) hF hG)
  simp only [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum] at h
  rw [← resultant] at h
  rw [sum_weights hrd hse, pow_add] at h
  let w := ∑ i : Fin (d + e), rowWt r s i
  have hh : X ^ w * resultant F G d e = X ^ w * (X ^ (r * s) * (scaled F G d e r s).det) := by
    dsimp [w]
    rw [h]
    ac_rfl
  ext i
  have hi := congrArg (fun p : K[X] ↦ p.coeff (w + i)) hh
  simpa [coeff_X_pow_mul', Nat.le_add_right] using hi

private def swapBlocks {d e r s : ℕ} (hrd : r ≤ d) (hse : s ≤ e) :
    Equiv.Perm (Fin (d + e)) where
  toFun i := ⟨if (i : ℕ) < r then i
    else if (i : ℕ) < r + s then (i : ℕ) - r + d
    else if (i : ℕ) < d + s then (i : ℕ) - s
    else i, by split_ifs <;> omega⟩
  invFun j := ⟨if (j : ℕ) < r then j
    else if (j : ℕ) < d then (j : ℕ) + s
    else if (j : ℕ) < d + s then (j : ℕ) - d + r
    else j, by split_ifs <;> omega⟩
  left_inv i := by apply Fin.ext; dsimp; split_ifs <;> omega
  right_inv j := by apply Fin.ext; dsimp; split_ifs <;> omega

private lemma interval_card {n a b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ a ≤ (j : ℕ) ∧ (j : ℕ) < b)).card = b - a := by
  have hm : (Finset.univ.filter (fun j : Fin n ↦ a ≤ (j : ℕ) ∧ (j : ℕ) < b)).map
      Fin.valEmbedding = Finset.Ico a b := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hj ↦ ⟨⟨j, by omega⟩, hj, rfl⟩⟩
  rw [← Nat.card_Ico, ← hm, Finset.card_map]

private lemma sign_swapBlocks {d e r s : ℕ} (hrd : r ≤ d) (hse : s ≤ e) :
    (Equiv.Perm.sign (swapBlocks hrd hse) : ℤ) = (-1 : ℤ) ^ (s * (d - r)) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  let τ := swapBlocks hrd hse
  let L (i : Fin (d + e)) := r ≤ (i : ℕ) ∧ (i : ℕ) < r + s
  let R (i : Fin (d + e)) := r + s ≤ (i : ℕ) ∧ (i : ℕ) < d + s
  have hinv (i j : Fin (d + e)) (h : i < j) : τ j < τ i ↔ L i ∧ R j := by
    change (i : ℕ) < (j : ℕ) at h
    change (τ j : ℕ) < (τ i : ℕ) ↔ _
    simp only [τ, L, R, swapBlocks, Equiv.coe_fn_mk, Fin.val_mk]
    split_ifs <;> omega
  have hentry (i j : Fin (d + e)) (h : i < j) :
      (if τ i < τ j then (1 : ℤˣ) else -1) =
        if L i ∧ R j then -1 else 1 := by
    have hh : τ i < τ j ↔ ¬ τ j < τ i :=
      ⟨fun hj ↦ not_lt_of_gt hj, fun hj ↦
        lt_of_le_of_ne (le_of_not_gt hj) (τ.injective.ne (ne_of_lt h))⟩
    by_cases hLR : L i ∧ R j
    · exact (if_neg (fun hij ↦ hh.mp hij ((hinv i j h).mpr hLR))).trans (if_pos hLR).symm
    · exact (if_pos (hh.mpr (fun hij ↦ hLR ((hinv i j h).mp hij)))).trans (if_neg hLR).symm
  have hp (i : Fin (d + e)) :
      (∏ j ∈ Finset.Ioi i, if τ i < τ j then (1 : ℤˣ) else -1) =
        if L i then (-1 : ℤˣ) ^ (d - r) else 1 := by
    by_cases hi : L i
    · have hfilter : (Finset.Ioi i).filter R = Finset.univ.filter R := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_univ, true_and]
        refine ⟨And.right, fun hj ↦ ⟨?_, hj⟩⟩
        change (i : ℕ) < (j : ℕ)
        dsimp [L, R] at hi hj
        omega
      rw [if_pos hi]
      calc
        (∏ j ∈ Finset.Ioi i, if τ i < τ j then (1 : ℤˣ) else -1) =
            ∏ j ∈ Finset.Ioi i, if R j then (-1 : ℤˣ) else 1 := by
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              simp [hentry i j (Finset.mem_Ioi.mp hj), hi]
        _ = (-1 : ℤˣ) ^ (d - r) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilter, Finset.prod_const,
            interval_card (by omega)]
          congr 1
          omega
    · rw [if_neg hi]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp [hentry i j (Finset.mem_Ioi.mp hj), hi]
  have hu : (∏ i : Fin (d + e), ∏ j ∈ Finset.Ioi i, if τ i < τ j then (1 : ℤˣ) else -1) =
      (-1 : ℤˣ) ^ (s * (d - r)) := by
    simp_rw [hp]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      interval_card (by omega), ← pow_mul, Nat.add_sub_cancel_left, Nat.mul_comm]
  simpa only [Units.val_pow_eq_pow_val, Units.coe_neg_one] using
    congrArg (fun z : ℤˣ ↦ (z : ℤ)) hu

private lemma eval_cone_entry {K : Type*} [CommRing K] (P : K[X][X]) (n v i j : ℕ)
    (hv : v ≤ n) :
    (scale (band P n i j) i (v + j)).eval 0 = band (tangentCone P v) v i j := by
  by_cases h : j ≤ i ∧ i ≤ j + v
  · have hn : j ≤ i ∧ i ≤ j + n := by omega
    simp only [scale_eval, band, if_pos h, if_pos hn, if_pos (show i ≤ v + j by omega),
      cone_coeff, if_pos (show i - j ≤ v by omega)]
    congr 1
    omega
  · simp only [scale_eval, band, if_neg h]
    by_cases hu : i ≤ v + j
    · rw [if_pos hu, if_neg (show ¬ (j ≤ i ∧ i ≤ j + n) by omega), coeff_zero]
    · rw [if_neg hu]

private lemma eval_tail_entry {K : Type*} [CommRing K] {P : K[X][X]} {v : ℕ}
    (hP : VanishesBelowOrder P v) (n u i j : ℕ) (hv : v ≤ n) :
    (scale (band P n (u + v + i) (u + j)) (u + v) (u + v)).eval 0 =
      band (sliceTail P n v) (n - v) i j := by
  rw [scale_eval, if_pos (le_refl _), Nat.sub_self]
  by_cases h : j ≤ i ∧ i ≤ j + (n - v)
  · have hn : u + j ≤ u + v + i ∧ u + v + i ≤ u + j + n := by omega
    simp only [band, if_pos h, if_pos hn, tail_coeff, if_pos (show i - j ≤ n - v by omega)]
    congr 2
    omega
  · simp only [band, if_neg h]
    split_ifs with hn
    · exact hP _ _ (by omega)
    · exact coeff_zero _

private noncomputable def evaluated {K : Type*} [CommRing K] (F G : K[X][X])
    (d e r s : ℕ) : Matrix (Fin (d + e)) (Fin (d + e)) K :=
  (evalRingHom 0).mapMatrix (scaled F G d e r s)

private lemma evaluated_left {K : Type*} [CommRing K] (F G : K[X][X]) (d e r s : ℕ)
    (i : Fin (d + e)) (j : Fin d) :
    evaluated F G d e r s i (j.castAdd e) =
      (scale (band G e i j) (rowWt r s i) (s + min (j : ℕ) r)).eval 0 := by
  simp [evaluated, RingHom.mapMatrix_apply, scaled, syl_left, colWt]

private lemma evaluated_right {K : Type*} [CommRing K] (F G : K[X][X]) (d e r s : ℕ)
    (i : Fin (d + e)) (j : Fin e) :
    evaluated F G d e r s i (j.natAdd d) =
      (scale (band F d i j) (rowWt r s i) (r + min (j : ℕ) s)).eval 0 := by
  simp [evaluated, RingHom.mapMatrix_apply, scaled, syl_right, colWt]

private lemma eval_det {K : Type*} [CommRing K]
    {F G : K[X][X]} {d e r s : ℕ} (hrd : r ≤ d) (hse : s ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    (scaled F G d e r s).det.eval 0 =
      (-1 : K) ^ (s * (d - r)) * resultant (tangentCone F r) (tangentCone G s) r s *
        resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s) := by
  let N := evaluated F G d e r s
  let τ := swapBlocks hrd hse
  have hn : r + s + ((d - r) + (e - s)) = d + e := by omega
  let ρ : Fin (r + s) ⊕ Fin ((d - r) + (e - s)) ≃ Fin (d + e) :=
    finSumFinEquiv.trans (finCongr hn)
  have hlo (i : Fin (r + s)) : (ρ (Sum.inl i) : ℕ) = i := by
    simp [ρ, finSumFinEquiv_apply_left]
  have hhi (i : Fin ((d - r) + (e - s))) : (ρ (Sum.inr i) : ℕ) = r + s + (i : ℕ) := by
    simp [ρ, finSumFinEquiv_apply_right]
  have hu (i : Fin (r + s)) : rowWt r s (ρ (Sum.inl i)) = i := by
    rw [rowWt, hlo, Nat.min_eq_left (le_of_lt i.isLt)]
  have hv (i : Fin ((d - r) + (e - s))) : rowWt r s (ρ (Sum.inr i)) = r + s := by
    rw [rowWt, hhi, Nat.min_eq_right (by omega)]
  have h₁ (j : Fin r) : τ (ρ (Sum.inl (j.castAdd s))) =
      Fin.castAdd e (⟨j, by omega⟩ : Fin d) := by
    apply Fin.ext
    simp only [τ, swapBlocks, Equiv.coe_fn_mk, Fin.val_mk, hlo, Fin.val_castAdd]
    rw [if_pos j.isLt]
  have h₂ (j : Fin s) : τ (ρ (Sum.inl (j.natAdd r))) =
      Fin.natAdd d (⟨j, by omega⟩ : Fin e) := by
    apply Fin.ext
    simp only [τ, swapBlocks, Equiv.coe_fn_mk, Fin.val_mk, hlo, Fin.val_natAdd]
    split_ifs <;> omega
  have h₃ (j : Fin (d - r)) : τ (ρ (Sum.inr (j.castAdd (e - s)))) =
      Fin.castAdd e (⟨r + (j : ℕ), by omega⟩ : Fin d) := by
    apply Fin.ext
    simp only [τ, swapBlocks, Equiv.coe_fn_mk, Fin.val_mk, hhi, Fin.val_castAdd]
    split_ifs <;> omega
  have h₄ (j : Fin (e - s)) : τ (ρ (Sum.inr (j.natAdd (d - r)))) =
      Fin.natAdd d (⟨s + (j : ℕ), by omega⟩ : Fin e) := by
    apply Fin.ext
    simp only [τ, swapBlocks, Equiv.coe_fn_mk, Fin.val_mk, hhi, Fin.val_natAdd]
    split_ifs <;> omega
  let B : Matrix (Fin (r + s)) (Fin ((d - r) + (e - s))) K :=
    Matrix.of fun i j ↦ N (ρ (Sum.inl i)) (τ (ρ (Sum.inr j)))
  have hb : Matrix.reindex ρ.symm ρ.symm (N.submatrix id τ) =
      Matrix.fromBlocks (sylvester (tangentCone F r) (tangentCone G s) r s) B 0
        (sylvester (sliceTail F d r) (sliceTail G e s) (d - r) (e - s)) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, id_eq,
        Matrix.fromBlocks_apply₁₁, N]
      induction j using Fin.addCases with
      | left j =>
        rw [h₁, evaluated_left, syl_left, hu, hlo, Fin.val_mk, Nat.min_eq_left (le_of_lt j.isLt)]
        exact eval_cone_entry G e s i j hse
      | right j =>
        rw [h₂, evaluated_right, syl_right, hu, hlo, Fin.val_mk, Nat.min_eq_left (le_of_lt j.isLt)]
        exact eval_cone_entry F d r i j hrd
    · rfl
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, id_eq,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, N]
      induction j using Fin.addCases with
      | left j =>
        rw [h₁, evaluated_left, hv, Fin.val_mk, Nat.min_eq_left (le_of_lt j.isLt), scale_eval,
          if_neg (by omega)]
      | right j =>
        rw [h₂, evaluated_right, hv, Fin.val_mk, Nat.min_eq_left (le_of_lt j.isLt), scale_eval,
          if_neg (by omega)]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, id_eq,
        Matrix.fromBlocks_apply₂₂, N]
      induction j using Fin.addCases with
      | left j =>
        have hm : min (r + (j : ℕ)) r = r := Nat.min_eq_right (by omega)
        rw [h₃, evaluated_left, syl_left, hv, hhi, Fin.val_mk, hm]
        simpa only [Nat.add_comm r s] using eval_tail_entry hG e r i j hse
      | right j =>
        have hm : min (s + (j : ℕ)) s = s := Nat.min_eq_right (by omega)
        rw [h₄, evaluated_right, syl_right, hv, hhi, Fin.val_mk, hm]
        simpa only [Nat.add_comm r s] using eval_tail_entry hF d s i j hrd
  have hs : (Equiv.Perm.sign τ : K) = (-1 : K) ^ (s * (d - r)) := by
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using
      congrArg (fun z : ℤ ↦ (z : K)) (sign_swapBlocks hrd hse)
  have hsquare : (Equiv.Perm.sign τ : K) * (Equiv.Perm.sign τ : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hdet : N.det = (Equiv.Perm.sign τ : K) * (N.submatrix id τ).det := by
    rw [Matrix.det_permute', ← mul_assoc, hsquare, one_mul]
  change (evalRingHom 0) (scaled F G d e r s).det = _
  rw [RingHom.map_det]
  change N.det = _
  rw [hdet, hs, ← Matrix.det_reindex_self ρ.symm (N.submatrix id τ), hb,
    Matrix.det_fromBlocks_zero₂₁, ← resultant, ← resultant, mul_assoc]

private lemma factorization {K : Type*} [CommRing K] (F G : K[X][X]) (d e r s : ℕ)
    (hrd : r ≤ d) (hse : s ≤ e) (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    ∃ Q : K[X], resultant F G d e = X ^ (r * s) * Q ∧
      Q.eval 0 = (-1 : K) ^ (s * (d - r)) *
        resultant (tangentCone F r) (tangentCone G s) r s *
        resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s) :=
  ⟨_, factor_det hrd hse hF hG, eval_det hrd hse hF hG⟩

private lemma outer_degree {K : Type*} [Semiring K] {F : K[X][X]} {d : ℕ}
    (hd : F.natDegree ≤ d) (hc : (F.coeff d).coeff 0 ≠ 0) : F.natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero hd
  intro hz
  exact hc (by rw [hz, coeff_zero])

private lemma cone_top {K : Type*} [Semiring K] (F : K[X][X]) (r : ℕ) :
    (tangentCone F r).coeff r = (F.coeff r).coeff 0 := by
  simp [cone_coeff]

private lemma cone_degree {K : Type*} [Semiring K] {F : K[X][X]} {r : ℕ}
    (hc : (F.coeff r).coeff 0 ≠ 0) : (tangentCone F r).natDegree = r := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by simp [cone_coeff, not_le_of_gt hi]
  · rwa [cone_top]

private lemma tail_degree {K : Type*} [Semiring K] {F : K[X][X]} {d r : ℕ}
    (h : r ≤ d) (hc : (F.coeff d).coeff 0 ≠ 0) : (sliceTail F d r).natDegree = d - r := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by simp [tail_coeff, not_le_of_gt hi]
  · simpa [tail_coeff, Nat.add_sub_cancel' h] using hc

private lemma criterion {K : Type*} [Field K] (F G : K[X][X]) (d e r s : ℕ)
    (hrd : r ≤ d) (hse : s ≤ e) (hd : F.natDegree ≤ d) (he : G.natDegree ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s)
    (hFd : (F.coeff d).coeff 0 ≠ 0) (hGe : (G.coeff e).coeff 0 ≠ 0)
    (hFr : (F.coeff r).coeff 0 ≠ 0) (hGs : (G.coeff s).coeff 0 ≠ 0)
    (ht : IsCoprime (sliceTail F d r) (sliceTail G e s)) :
    ¬ (X ^ (r * s + 1) ∣ resultant F G) ↔ IsCoprime (tangentCone F r) (tangentCone G s) := by
  obtain ⟨Q, hQ, hQ0⟩ := factorization F G d e r s hrd hse hF hG
  have hres : resultant F G = X ^ (r * s) * Q := by
    change resultant F G F.natDegree G.natDegree = _
    rw [outer_degree hd hFd, outer_degree he hGe, hQ]
  have htail : resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s) ≠ 0 := by
    have hh := resultant_ne_zero _ _ ht
    change resultant _ _ (sliceTail F d r).natDegree (sliceTail G e s).natDegree ≠ 0 at hh
    rwa [tail_degree hrd hFd, tail_degree hse hGe] at hh
  have hcone : resultant (tangentCone F r) (tangentCone G s) r s ≠ 0 ↔
      IsCoprime (tangentCone F r) (tangentCone G s) := by
    have hc : tangentCone F r ≠ 0 := by
      intro hz
      apply hFr
      rw [← cone_top, hz, coeff_zero]
    have hh : resultant (tangentCone F r) (tangentCone G s) ≠ 0 ↔
        IsCoprime (tangentCone F r) (tangentCone G s) := by
      simp [resultant_eq_zero_iff, hc]
    change (resultant _ _ (tangentCone F r).natDegree (tangentCone G s).natDegree ≠ 0 ↔ _) at hh
    rwa [cone_degree hFr, cone_degree hGs] at hh
  rw [hres, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), X_dvd_iff,
    coeff_zero_eq_eval_zero, hQ0]
  have hsign : (-1 : K) ^ (s * (d - r)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  change (_ ≠ 0) ↔ _
  simp only [mul_ne_zero_iff, hcone]
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hsign, h⟩, htail⟩⟩

end OMA.S_mo_301030_Proof

open Polynomial OMA.S_mo_301030 OMA.S_mo_301030_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_301030.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ F G d e r s hrd hse _ _ hF hG
    exact factorization F G d e r s hrd hse hF hG
  · intro K _ F G d e r s hrd hse _ _ hF hG
    exact ⟨_, factor_det hrd hse hF hG⟩
  · exact @criterion
  · intro K _ _ F G d e r s hrd hse hd he hF hG hFd hGe hFr hGs ht
    rw [criterion F G d e r s hrd hse hd he hF hG hFd hGe hFr hGs ht]
    simpa [aeval_def] using
      isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K (tangentCone F r) (tangentCone G s)
  · intro K _ F G d e r s hr hrd hs hse hd he hF hG hFd hGe hFr hGs ht
    have hdvd : X ^ (r * s) ∣ resultant F G := by
      change X ^ (r * s) ∣ resultant F G F.natDegree G.natDegree
      rw [outer_degree hd hFd, outer_degree he hGe]
      exact ⟨_, factor_det hrd hse hF hG⟩
    constructor
    · rintro ⟨_, hndvd⟩
      have hlt : r * s < 2 := by
        by_contra! h
        exact hndvd ((pow_dvd_pow X h).trans hdvd)
      have hm : r * s = 1 := by
        have hp : 0 < r * s := Nat.mul_pos (by omega) (by omega)
        omega
      have hr' := Nat.eq_one_of_mul_eq_one_left hm
      have hs' := Nat.eq_one_of_mul_eq_one_right hm
      subst r
      subst s
      exact ⟨rfl, rfl, (criterion F G d e 1 1 hrd hse hd he hF hG hFd hGe hFr hGs ht).mp
        (by simpa using hndvd)⟩
    · rintro ⟨rfl, rfl, hc⟩
      exact ⟨by simpa using hdvd, by
        simpa using (criterion F G d e 1 1 hrd hse hd he hF hG hFd hGe hFr hGs ht).mpr hc⟩
