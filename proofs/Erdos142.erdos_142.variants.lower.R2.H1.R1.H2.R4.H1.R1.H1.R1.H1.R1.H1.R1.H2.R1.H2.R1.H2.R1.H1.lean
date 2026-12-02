import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Real
open scoped BigOperators

private lemma one_add_pow_le (k : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 + ε) ^ k ≤ 1 + ε * ((2 : ℝ) ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc (1 + ε) ^ (k + 1)
        = (1 + ε) ^ k * (1 + ε) := by ring
      _ ≤ (1 + ε * ((2 : ℝ) ^ k - 1)) * (1 + ε) := by gcongr
      _ = 1 + ε * (2 : ℝ) ^ k + ε * ε * ((2 : ℝ) ^ k - 1) := by ring
      _ ≤ 1 + ε * (2 : ℝ) ^ k + ε * 1 * ((2 : ℝ) ^ k - 1) := by gcongr
      _ = 1 + ε * ((2 : ℝ) ^ (k + 1) - 1) := by ring

private lemma pow_half_add_half_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ M : ℕ, 1 ≤ M → (1 + δ / 2) ^ M + δ / 2 ≤ (1 + δ) ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp; linarith
  | succ M hM ih =>
    have h1 : (1 : ℝ) ≤ (1 + δ / 2) ^ M := one_le_pow₀ (by linarith)
    have hmul : δ / 2 ≤ (δ / 2) * (1 + δ / 2) ^ M := by nlinarith
    calc (1 + δ / 2) ^ (M + 1) + δ / 2
        = (1 + δ / 2) ^ M * (1 + δ / 2) + δ / 2 := by ring
      _ ≤ (1 + δ / 2) ^ M * (1 + δ / 2) + (δ / 2) * (1 + δ / 2) ^ M := by linarith
      _ = (1 + δ / 2) ^ M * (1 + δ) := by ring
      _ ≤ (1 + δ) ^ M * (1 + δ) := by
          gcongr
          linarith [ih]
      _ = (1 + δ) ^ (M + 1) := by ring

private def snocDim (l q m : ℕ) (i : Fin (l + 1)) : ℕ :=
  if i.val < l then q else m

private lemma snocDim_castSucc (l q m : ℕ) (j : Fin l) :
    snocDim l q m j.castSucc = q := if_pos j.isLt

private lemma snocDim_last (l q m : ℕ) :
    snocDim l q m (Fin.last l) = m := if_neg (Nat.lt_irrefl l)

private def zEquiv (l q m N : ℕ) :
    ((i : Fin (l + 1)) → Fin (snocDim l q m i) → ZMod N) ≃
      (Fin l → Fin q → ZMod N) × (Fin m → ZMod N) where
  toFun z :=
    (fun j x => z j.castSucc (x.cast (snocDim_castSucc l q m j).symm),
     fun y => z (Fin.last l) (y.cast (snocDim_last l q m).symm))
  invFun p i :=
    Fin.lastCases (motive := fun i => Fin (snocDim l q m i) → ZMod N)
      (fun y => p.2 (y.cast (snocDim_last l q m)))
      (fun j x => p.1 j (x.cast (snocDim_castSucc l q m j))) i
  left_inv z := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  right_inv p := by
    rcases p with ⟨z0, u0⟩
    apply Prod.ext
    · funext j x
      simp
    · funext y
      simp

private def bEquiv (l q m : ℕ) :
    ((i : Fin (l + 1)) → Fin (snocDim l q m i)) ≃
      (Fin l → Fin q) × Fin m where
  toFun b :=
    (fun j => (b j.castSucc).cast (snocDim_castSucc l q m j),
     (b (Fin.last l)).cast (snocDim_last l q m))
  invFun p :=
    Fin.lastCases (motive := fun i => Fin (snocDim l q m i))
      (p.2.cast (snocDim_last l q m).symm)
      (fun j => (p.1 j).cast (snocDim_castSucc l q m j).symm)
  left_inv b := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  right_inv p := by
    rcases p with ⟨b0, y⟩
    apply Prod.ext
    · funext j
      simp
    · simp

private lemma sum_zEquiv_bEquiv {l q m N : ℕ}
    (z0 : Fin l → Fin q → ZMod N) (u0 : Fin m → ZMod N)
    (b0 : Fin l → Fin q) (y : Fin m) :
    (∑ i : Fin (l + 1),
      (zEquiv l q m N).symm (z0, u0) i ((bEquiv l q m).symm (b0, y) i)) =
    u0 y + ∑ j : Fin l, z0 j (b0 j) := by
  rw [Fin.sum_univ_castSucc]
  simp only [zEquiv, bEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.cast_cast, Fin.cast_refl, id_eq]
  rw [add_comm]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk δ hδ
  refine ⟨min (1 / 2) (δ / (2 * (2 : ℝ) ^ k)), max 2 (Nat.ceil (2 / δ)), ?_, ?_, ?_, ?_⟩
  · positivity
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · exact le_max_left _ _
  intro p B hp hB N _ F hF l hl q hq1 hqp v a hav
  let ε : ℝ := min (1 / 2) (δ / (2 * (2 : ℝ) ^ k))
  let L : ℕ := max 2 (Nat.ceil (2 / δ))
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hεk : (1 + ε) ^ k ≤ 1 + δ / 2 := by
    have h1 := one_add_pow_le k hε0 hε1
    have h2 : ε * ((2 : ℝ) ^ k - 1) ≤ ε * (2 : ℝ) ^ k := by
      gcongr
      linarith
    have h3 : ε * (2 : ℝ) ^ k ≤ δ / 2 := by
      have hmin : ε ≤ δ / (2 * (2 : ℝ) ^ k) := min_le_right _ _
      calc ε * (2 : ℝ) ^ k
          ≤ (δ / (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ k := by gcongr
        _ = δ / 2 := by
            have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [hpow]
    linarith
  have hL : exp (-(L : ℝ)) ≤ δ / 2 := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_left 2 (Nat.ceil (2 / δ))
    have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
    have hL_ceil : 2 / δ ≤ (L : ℝ) :=
      (Nat.le_ceil (2 / δ)).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (2 / δ)))
    have hexp : (L : ℝ) ≤ exp (L : ℝ) := by linarith [Real.add_one_le_exp (L : ℝ)]
    rw [Real.exp_neg]
    calc (exp (L : ℝ))⁻¹ ≤ (L : ℝ)⁻¹ := inv_anti₀ hL_pos hexp
      _ ≤ (2 / δ)⁻¹ := inv_anti₀ (by positivity) hL_ceil
      _ = δ / 2 := by field_simp
  have hbound : ∀ M : ℕ, 1 ≤ M → ((1 + ε) ^ k) ^ M + exp (-(L : ℝ)) ≤ (1 + δ) ^ M := by
    intro M hM
    have h1 : ((1 + ε) ^ k) ^ M ≤ (1 + δ / 2) ^ M := by gcongr
    linarith [pow_half_add_half_le hδ.le M hM]
  have hq_pos : 1 ≤ q ^ l := Nat.one_le_pow _ _ hq1
  have hjl1 : 1 ≤ l + 1 := Nat.succ_pos l
  have hjl2 : l + 1 ≤ k - 1 := by omega
  let u₀ : Fin l → (ZMod N)ˣ := fun j => (hav j).unit
  let scaleEquiv : (Fin l → Fin q → ZMod N) ≃ (Fin l → Fin q → ZMod N) :=
    { toFun := fun z j m => (a - v j) * z j m
      invFun := fun z j m => ((u₀ j)⁻¹ : (ZMod N)ˣ) * z j m
      left_inv := fun z => by
        ext j m
        dsimp only
        have hu : (u₀ j : ZMod N) = a - v j := IsUnit.unit_spec (hav j)
        rw [← hu, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun z => by
        ext j m
        dsimp only
        have hu : (u₀ j : ZMod N) = a - v j := IsUnit.unit_spec (hav j)
        rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
  have h2Bp : (2 : ℝ) ≤ B * p := by nlinarith
  constructor
  · -- First part: m = 1
    let d : Fin (l + 1) → ℕ := snocDim l q 1
    have hd : ∀ i, 1 ≤ d i ∧ (d i : ℝ) ≤ B * p := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [d, snocDim_last]
        exact ⟨le_rfl, by push_cast; linarith⟩
      | cast j =>
        simp only [d, snocDim_castSucc]
        exact ⟨hq1, hqp⟩
    have hprod : ∏ i, d i = q ^ l := by
      rw [Fin.prod_univ_castSucc]
      simp [d, snocDim_castSucc, snocDim_last, Finset.prod_const, Finset.card_univ]
    have hF1 := hF (l + 1) hjl1 hjl2 d hd (fun _ => true)
    rw [hprod] at hF1
    have hLHS :
        (𝔼 (z : Fin l → Fin q → ZMod N), 𝔼 (u : ZMod N),
          ∏ b : Fin l → Fin q, F (u + ∑ j, (a - v j) * z j (b j))) =
        (𝔼 (z : (i : Fin (l + 1)) → Fin (d i) → ZMod N),
          ∏ b : (i : Fin (l + 1)) → Fin (d i), F (∑ i, z i (b i))) := by
      have hscale :
          (𝔼 (z : Fin l → Fin q → ZMod N), 𝔼 (u : ZMod N),
            ∏ b : Fin l → Fin q, F (u + ∑ j, (a - v j) * z j (b j))) =
          (𝔼 (z : Fin l → Fin q → ZMod N), 𝔼 (u : ZMod N),
            ∏ b : Fin l → Fin q, F (u + ∑ j, z j (b j))) := by
        exact Fintype.expect_equiv scaleEquiv _ _ (fun _ => rfl)
      rw [hscale]
      symm
      rw [Fintype.expect_equiv (zEquiv l q 1 N) _ (fun p =>
        ∏ b : (i : Fin (l + 1)) → Fin (d i),
          F (∑ i, (zEquiv l q 1 N).symm p i (b i))) (fun z => by
        simp only [Equiv.symm_apply_apply])]
      rw [← Finset.univ_product_univ, Finset.expect_product]
      congr 1; funext z0
      let u1Equiv : (Fin 1 → ZMod N) ≃ ZMod N :=
        { toFun := fun u0 => u0 0
          invFun := fun u _ => u
          left_inv := fun u0 => by funext y; fin_cases y; rfl
          right_inv := fun _ => rfl }
      rw [Fintype.expect_equiv u1Equiv _ (fun u =>
        ∏ b : (i : Fin (l + 1)) → Fin (d i),
          F (∑ i, (zEquiv l q 1 N).symm (z0, fun _ => u) i (b i))) (fun u0 => by
        have hu0 : (fun _ : Fin 1 => u0 0) = u0 := by funext y; fin_cases y; rfl
        simp [u1Equiv, hu0])]
      congr 1; funext u
      rw [Fintype.prod_equiv (bEquiv l q 1) _ (fun p =>
        F (∑ i, (zEquiv l q 1 N).symm (z0, fun _ => u) i ((bEquiv l q 1).symm p i)))
        (fun b => by simp only [Equiv.symm_apply_apply])]
      rw [← Finset.univ_product_univ, Finset.prod_product]
      congr 1; funext b0
      rw [Fin.prod_univ_one]
      congr 1
      exact sum_zEquiv_bEquiv z0 (fun _ => u) b0 0
    simp only [↓reduceIte] at hF1
    linarith [hF1, hbound (q ^ l) hq_pos]
  · -- Second part: m = 2
    intro e
    let d : Fin (l + 1) → ℕ := snocDim l q 2
    have hd : ∀ i, 1 ≤ d i ∧ (d i : ℝ) ≤ B * p := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [d, snocDim_last]
        exact ⟨by norm_num, by exact_mod_cast h2Bp⟩
      | cast j =>
        simp only [d, snocDim_castSucc]
        exact ⟨hq1, hqp⟩
    have hprod : ∏ i, d i = 2 * q ^ l := by
      rw [Fin.prod_univ_castSucc]
      simp [d, snocDim_castSucc, snocDim_last, Finset.prod_const, Finset.card_univ, mul_comm]
    let e' : ((i : Fin (l + 1)) → Fin (d i)) → Bool := fun b => e (bEquiv l q 2 b).1
    have hF2 := hF (l + 1) hjl1 hjl2 d hd e'
    rw [hprod] at hF2
    have hLHS :
        (𝔼 (z : Fin l → Fin q → ZMod N), 𝔼 (u : ZMod N), 𝔼 (w : ZMod N),
          ∏ b : Fin l → Fin q,
            if e b then F (u + ∑ j, (a - v j) * z j (b j)) * F (w + ∑ j, (a - v j) * z j (b j)) else 1) =
        (𝔼 (z : (i : Fin (l + 1)) → Fin (d i) → ZMod N),
          ∏ b : (i : Fin (l + 1)) → Fin (d i),
            if e' b then F (∑ i, z i (b i)) else 1) := by
      have hscale :
          (𝔼 (z : Fin l → Fin q → ZMod N), 𝔼 (u : ZMod N), 𝔼 (w : ZMod N),
            ∏ b : Fin l → Fin q,
              if e b then F (u + ∑ j, (a - v j) * z j (b j)) * F (w + ∑ j, (a - v j) * z j (b j)) else 1) =
          (𝔼 (z : Fin l → Fin q → ZMod N), 𝔼 (u : ZMod N), 𝔼 (w : ZMod N),
            ∏ b : Fin l → Fin q,
              if e b then F (u + ∑ j, z j (b j)) * F (w + ∑ j, z j (b j)) else 1) := by
        exact Fintype.expect_equiv scaleEquiv _ _ (fun _ => rfl)
      rw [hscale]
      symm
      rw [Fintype.expect_equiv (zEquiv l q 2 N) _ (fun p =>
        ∏ b : (i : Fin (l + 1)) → Fin (d i),
          if e' b then F (∑ i, (zEquiv l q 2 N).symm p i (b i)) else 1) (fun z => by
        simp only [Equiv.symm_apply_apply])]
      rw [← Finset.univ_product_univ, Finset.expect_product]
      congr 1; funext z0
      let u2Equiv : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N :=
        { toFun := fun u0 => (u0 0, u0 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun u0 => by funext y; fin_cases y <;> rfl
          right_inv := fun p => by rcases p with ⟨u, w⟩; rfl }
      rw [Fintype.expect_equiv u2Equiv _ (fun p =>
        ∏ b : (i : Fin (l + 1)) → Fin (d i),
          if e' b then F (∑ i, (zEquiv l q 2 N).symm (z0, ![p.1, p.2]) i (b i)) else 1) (fun u0 => by
        have hu0 : ![u0 0, u0 1] = u0 := by funext y; fin_cases y <;> rfl
        simp [u2Equiv, hu0])]
      rw [← Finset.univ_product_univ, Finset.expect_product]
      congr 1; funext u
      congr 1; funext w
      rw [Fintype.prod_equiv (bEquiv l q 2) _ (fun p =>
        if e p.1 then F (∑ i, (zEquiv l q 2 N).symm (z0, ![u, w]) i ((bEquiv l q 2).symm p i)) else 1)
        (fun b => by
          have he' : e' b = e (bEquiv l q 2 b).1 := rfl
          simp only [Equiv.symm_apply_apply, he'])]
      rw [← Finset.univ_product_univ, Finset.prod_product]
      congr 1; funext b0
      rw [Fin.prod_univ_two]
      simp only [sum_zEquiv_bEquiv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs <;> ring
    linarith [hF2, hbound (2 * q ^ l) (by omega)]
