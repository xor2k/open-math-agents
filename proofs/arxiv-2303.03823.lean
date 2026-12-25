import OMAStatements.S_arxiv_2303_03823
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2303_03823

theorem prod_expand {A : Type} [CommRing A] {r : ℕ} (f : Fin r → A) (x : A) :
    ∏ i, (1 + f i * x) = ∑ j ∈ Finset.range (r + 1),
      x ^ j * ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j, ∏ i ∈ S, f i := by
  rw [Finset.prod_one_add, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hS).2, mul_comm]

theorem duality {R : Type} [CommRing R] {r : ℕ} (u : Fin r → Rˣ) (j : ℕ) (hj : j ≤ r) :
    (((detRoots u)⁻¹ : Rˣ) : R) * wedgePower u j = wedgePower (fun i => (u i)⁻¹) (r - j) := by
  unfold wedgePower detRoots
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    rw [Finset.card_compl, Fintype.card_fin, hS]
  · intro S hS
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    rw [Finset.card_compl, Fintype.card_fin, hS]
    omega
  · intro S _
    simp
  · intro S _
    simp
  · intro S _
    have h : (∏ i, u i)⁻¹ * ∏ i ∈ S, u i = ∏ i ∈ Sᶜ, (u i)⁻¹ := by
      rw [← Finset.prod_mul_prod_compl S u, Finset.prod_inv_distrib, mul_inv]
      rw [mul_right_comm, inv_mul_cancel, one_mul]
    have h2 := congrArg (fun z : Rˣ => (z : R)) h
    simpa only [Units.val_mul, Units.coe_prod] using h2

theorem zhao_koszul {R : Type} [CommRing R] {r : ℕ} (u : Fin r → Rˣ) :
    zhaoApproximationTerm u = koszulClass u := by
  unfold zhaoApproximationTerm koszulClass
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ r := by simpa [Nat.lt_succ_iff] using hj
  have e : r + 1 - 1 - j = r - j := by omega
  rw [e, mul_left_comm, duality u _ (Nat.sub_le r j), Nat.sub_sub_self hj']

theorem koszul_prod {R : Type} [CommRing R] {r : ℕ} (u : Fin r → Rˣ) :
    koszulClass u = ∏ i : Fin r, (1 - (((u i)⁻¹ : Rˣ) : R)) := by
  have h := prod_expand (fun i => (((u i)⁻¹ : Rˣ) : R)) (-1)
  simp only [mul_neg, mul_one, ← sub_eq_add_neg] at h
  exact h.symm

theorem wedge_zero {R : Type} [CommRing R] {r : ℕ} (u : Fin r → Rˣ) (j : ℕ) (h : r < j) :
    wedgePower u j = 0 := by
  unfold wedgePower
  rw [Finset.powersetCard_eq_empty.2 (by simpa using h), Finset.sum_empty]

theorem derived_eq {R : Type} [CommRing R] {r : ℕ} (q : Fin r → Rˣ) (j : ℕ) :
    derivedWedgePower q Fin.elim0 j = wedgePower q j := by
  unfold derivedWedgePower lambdaSeries
  rw [Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty, mul_one,
    prod_expand (fun i => PowerSeries.C (q i : R)) PowerSeries.X]
  have e : ∀ k, (∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
      ∏ i ∈ S, PowerSeries.C (q i : R)) = PowerSeries.C (wedgePower q k) := by
    intro k
    simp only [wedgePower, map_sum, map_prod]
  simp only [e, map_sum, mul_comm (PowerSeries.X ^ _), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (wedge_zero q j (by simpa using h)).symm

theorem geom {R : Type} [CommRing R] (a : R) :
    (1 + PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun m => (-a) ^ m) = 1 := by
  ext n
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp [PowerSeries.coeff_one, pow_succ]
    ring

theorem cancel {R : Type} [CommRing R] {r b : ℕ} (q : Fin r → Rˣ) (v : Fin b → Rˣ) :
    lambdaSeries (Fin.append q v) v = lambdaSeries q Fin.elim0 := by
  unfold lambdaSeries
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp [geom]

theorem det_cancel {R : Type} [CommRing R] {r b : ℕ} (q : Fin r → Rˣ) (v : Fin b → Rˣ) :
    derivedDet (Fin.append q v) v = detRoots q := by
  unfold derivedDet detRoots
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [mul_inv_cancel_right]

theorem telescope {n : ℕ} {G : Fin (n + 1) → Type} [∀ i, AddCommGroup (G i)]
    (pr : ∀ i : Fin n, G i.succ →+ G i.castSucc) (vir : ∀ i, G i)
    (T : ∀ i : Fin n, G i.castSucc)
    (h : ∀ i : Fin n, vir i.castSucc = pr i (vir i.succ) + T i) :
    ∀ (k : ℕ) (hk : k ≤ n), vir 0 = chainPushforwardAux pr k hk (vir ⟨k, Nat.lt_succ_of_le hk⟩) +
      ∑ i : Fin k, chainPushforward pr (Fin.castLE hk i).castSucc (T (Fin.castLE hk i)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [Fin.sum_univ_zero, add_zero]
    rfl
  | succ k ih =>
    intro hk
    rw [ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc]
    have h1 := (congrArg (chainPushforwardAux pr k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)).trans
      (map_add _ _ _)
    refine (congrArg (· + _) h1).trans ?_
    refine (add_assoc _ _ _).trans ?_
    exact congrArg (_ + ·) (add_comm _ _)

theorem sum_reindex {H : Type} [AddCommGroup H] (k : ℤ) (hk : 0 ≤ k) (w : ℕ → H) :
    ∑ l ∈ Finset.Icc (-k) 0, zhaoSign (l - 1) • w (l + k).toNat =
      -∑ j ∈ Finset.range (k.toNat + 1), ((-1 : ℤ) ^ (k.toNat - j)) • w j := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun l => (l + k).toNat) (fun j => (j : ℤ) - k) ?_ ?_ ?_ ?_ ?_
  · intro l hl; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro l hl; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro l hl; simp only [Finset.mem_Icc] at *; omega
  · intro l hl; simp only [Finset.mem_range] at *; omega
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    rw [← neg_smul]
    congr 1
    unfold zhaoSign
    split_ifs with h
    · have : Odd (k.toNat - (l + k).toNat) := by
        rw [Int.even_iff] at h; rw [Nat.odd_iff]; omega
      rw [this.neg_one_pow]; rfl
    · have : Even (k.toNat - (l + k).toNat) := by
        rw [Int.even_iff] at h; rw [Nat.even_iff]; omega
      rw [this.neg_one_pow]

end OMA_Helpers

open OMA.S_arxiv_2303_03823 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_03823.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ r u
    exact ⟨duality u, zhao_koszul u, koszul_prod u⟩
  · intro R _ r b q v
    have hd : ∀ j, derivedWedgePower (Fin.append q v) v j = wedgePower q j := by
      intro j
      rw [← derived_eq q j]
      unfold derivedWedgePower
      rw [cancel]
    refine ⟨derived_eq q, cancel q v, fun j hj => (hd j).trans (wedge_zero q j hj),
      det_cancel q v, ?_⟩
    rw [← koszul_prod, ← zhao_koszul]
    unfold zhaoComplexTerm zhaoApproximationTerm
    simp only [hd, det_cancel, Nat.add_sub_cancel]
  · intro n vdim G _ H _ pr p vir dimZ rk w hlast hrk hneg hpos S
    refine ⟨?_, ?_⟩
    · intro i hi
      have h0 : 0 ≤ rk i := (Finset.mem_filter.1 hi).2
      have := hrk i
      omega
    · have key := telescope pr vir (fun i => if 0 ≤ rk i then p i
          (∑ j ∈ Finset.range ((rk i).toNat + 1),
            ((-1 : ℤ) ^ ((rk i).toNat - j)) • w i j) else 0) (by
        intro i
        split_ifs with h
        · rw [hpos i h, sum_reindex _ h, map_neg]
          abel
        · rw [hneg i (not_le.1 h), add_zero]) n le_rfl
      have hl : vir ⟨n, Nat.lt_succ_of_le le_rfl⟩ = 0 := hlast
      rw [hl, map_zero, zero_add] at key
      rw [key, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      change chainPushforward pr i.castSucc (if 0 ≤ rk i then _ else 0) = _
      split_ifs with h
      · rfl
      · exact map_zero _
