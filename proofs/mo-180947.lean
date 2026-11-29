import OMAStatements.S_mo_180947
import Mathlib

namespace OMA.P180947

open Matrix MatrixGroups
open scoped Pointwise

/-! ### Entries of products and inverses in `SL(2, ℤ)` -/

lemma mul00 (M N : SL(2, ℤ)) : (M * N) 0 0 = M 0 0 * N 0 0 + M 0 1 * N 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma mul01 (M N : SL(2, ℤ)) : (M * N) 0 1 = M 0 0 * N 0 1 + M 0 1 * N 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma mul10 (M N : SL(2, ℤ)) : (M * N) 1 0 = M 1 0 * N 0 0 + M 1 1 * N 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma mul11 (M N : SL(2, ℤ)) : (M * N) 1 1 = M 1 0 * N 0 1 + M 1 1 * N 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma inv00 (M : SL(2, ℤ)) : (M⁻¹) 0 0 = M 1 1 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl

lemma inv01 (M : SL(2, ℤ)) : (M⁻¹) 0 1 = -M 0 1 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl

lemma inv10 (M : SL(2, ℤ)) : (M⁻¹) 1 0 = -M 1 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl

lemma inv11 (M : SL(2, ℤ)) : (M⁻¹) 1 1 = M 0 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl

lemma det_eq (M : SL(2, ℤ)) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := M.det_coe
  rw [Matrix.det_fin_two] at h
  exact h

lemma sl_ext (M N : SL(2, ℤ)) (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-! ### The generators -/

/-- `C k` is the conjugate of `[1,0;2,1]` by the translation `[1,2k;0,1]`. -/
def C (k : ℤ) : SL(2, ℤ) :=
  ⟨!![1 + 4 * k, -8 * k ^ 2; 2, 1 - 4 * k], by rw [Matrix.det_fin_two_of]; ring⟩

lemma C00 (k : ℤ) : (C k) 0 0 = 1 + 4 * k := rfl
lemma C01 (k : ℤ) : (C k) 0 1 = -8 * k ^ 2 := rfl
lemma C10 (k : ℤ) : (C k) 1 0 = 2 := rfl
lemma C11 (k : ℤ) : (C k) 1 1 = 1 - 4 * k := rfl

/-! ### Ping-pong sets -/

/-- First column ratio in the closed interval `[2k, 2k+1]`. -/
def X (k : ℤ) : Set SL(2, ℤ) :=
  {N | 0 ≤ (N 0 0 - 2 * k * N 1 0) * ((2 * k + 1) * N 1 0 - N 0 0) ∧ N 1 0 ≠ 0}

/-- First column ratio in the open interval `(2k-1, 2k)`. -/
def Y (k : ℤ) : Set SL(2, ℤ) :=
  {N | 0 < (N 0 0 - (2 * k - 1) * N 1 0) * (2 * k * N 1 0 - N 0 0)}

lemma col_ne (N : SL(2, ℤ)) : N 0 0 ≠ 0 ∨ N 1 0 ≠ 0 := by
  by_contra h
  push Not at h
  have := det_eq N
  rw [h.1, h.2] at this
  simp at this

lemma arithX (k x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0)
    (h : ¬ 0 < (x - (2 * k - 1) * y) * (2 * k * y - x)) :
    0 ≤ (((1 + 4 * k) * x + (-8 * k ^ 2) * y) - 2 * k * (2 * x + (1 - 4 * k) * y)) *
        ((2 * k + 1) * (2 * x + (1 - 4 * k) * y) - ((1 + 4 * k) * x + (-8 * k ^ 2) * y)) ∧
      2 * x + (1 - 4 * k) * y ≠ 0 := by
  have h' := not_lt.mp h
  constructor
  · have e : (((1 + 4 * k) * x + (-8 * k ^ 2) * y) - 2 * k * (2 * x + (1 - 4 * k) * y)) *
        ((2 * k + 1) * (2 * x + (1 - 4 * k) * y) - ((1 + 4 * k) * x + (-8 * k ^ 2) * y)) =
        -((x - (2 * k - 1) * y) * (2 * k * y - x)) := by ring
    rw [e]; linarith
  · intro h0
    have e3 : (x - (2 * k - 1) * y) * (2 * k * y - x) =
        (x - 2 * k * y) ^ 2 - (x - 2 * k * y) * (2 * x + (1 - 4 * k) * y) := by ring
    rw [e3, h0, mul_zero, sub_zero] at h'
    have hs : x - 2 * k * y = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h' (sq_nonneg _))
    have hy : y = 0 := by linarith
    subst hy
    have hx : x = 0 := by simpa using hs
    rcases hxy with h1 | h1
    · exact h1 hx
    · exact h1 rfl

lemma arithY (k x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0)
    (h : ¬ (0 ≤ (x - 2 * k * y) * ((2 * k + 1) * y - x) ∧ y ≠ 0)) :
    0 < (((1 - 4 * k) * x + (8 * k ^ 2) * y) - (2 * k - 1) * (-2 * x + (1 + 4 * k) * y)) *
        (2 * k * (-2 * x + (1 + 4 * k) * y) - ((1 - 4 * k) * x + (8 * k ^ 2) * y)) := by
  have e : (((1 - 4 * k) * x + (8 * k ^ 2) * y) - (2 * k - 1) * (-2 * x + (1 + 4 * k) * y)) *
        (2 * k * (-2 * x + (1 + 4 * k) * y) - ((1 - 4 * k) * x + (8 * k ^ 2) * y)) =
        -((x - 2 * k * y) * ((2 * k + 1) * y - x)) := by ring
  rw [e]
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with h1 | h1
      · exact h1
      · exact absurd rfl h1
    have : 0 < x ^ 2 := by positivity
    nlinarith
  · have : ¬ 0 ≤ (x - 2 * k * y) * ((2 * k + 1) * y - x) := fun h1 => h ⟨h1, hy⟩
    linarith [not_le.mp this]

lemma closed_rat (x y a b : ℚ) (hy : y ≠ 0) (hab : a ≤ b)
    (h : 0 ≤ (x - a * y) * (b * y - x)) : a ≤ x / y ∧ x / y ≤ b := by
  obtain ⟨t, rfl⟩ : ∃ t, x = t * y := ⟨x / y, by field_simp⟩
  rw [mul_div_cancel_right₀ _ hy]
  have e : (t * y - a * y) * (b * y - t * y) = y ^ 2 * ((t - a) * (b - t)) := by ring
  rw [e] at h
  have h2 : 0 ≤ (t - a) * (b - t) := (mul_nonneg_iff_of_pos_left (by positivity)).mp h
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr (lt_of_lt_of_le hc hab))]
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr (lt_of_le_of_lt hab hc))]

lemma open_rat (x y a b : ℚ) (hab : a ≤ b)
    (h : 0 < (x - a * y) * (b * y - x)) : a < x / y ∧ x / y < b := by
  have hy : y ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg x]
  obtain ⟨t, rfl⟩ : ∃ t, x = t * y := ⟨x / y, by field_simp⟩
  rw [mul_div_cancel_right₀ _ hy]
  have e : (t * y - a * y) * (b * y - t * y) = y ^ 2 * ((t - a) * (b - t)) := by ring
  rw [e] at h
  have h2 : 0 < (t - a) * (b - t) := (mul_pos_iff_of_pos_left (by positivity)).mp h
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (le_trans hc hab))]
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (le_trans hab hc))]

lemma memX_rat {k : ℤ} {N : SL(2, ℤ)} (h : N ∈ X k) :
    (2 * k : ℚ) ≤ (N 0 0 : ℚ) / (N 1 0 : ℚ) ∧ (N 0 0 : ℚ) / (N 1 0 : ℚ) ≤ 2 * k + 1 := by
  obtain ⟨h1, h2⟩ := h
  apply closed_rat
  · exact_mod_cast h2
  · linarith
  · exact_mod_cast h1

lemma memY_rat {k : ℤ} {N : SL(2, ℤ)} (h : N ∈ Y k) :
    (2 * k - 1 : ℚ) < (N 0 0 : ℚ) / (N 1 0 : ℚ) ∧ (N 0 0 : ℚ) / (N 1 0 : ℚ) < 2 * k := by
  have h1 : 0 < (N 0 0 - (2 * k - 1) * N 1 0) * (2 * k * N 1 0 - N 0 0) := h
  apply open_rat
  · linarith
  · exact_mod_cast h1

lemma int_lt_rat {j k : ℤ} (h : j < k) : (j : ℚ) + 1 ≤ k := by
  exact_mod_cast h

lemma disjXX {j k : ℤ} (hjk : j ≠ k) : Disjoint (X j) (X k) := by
  rw [Set.disjoint_left]
  intro N h1 h2
  have a1 := memX_rat h1
  have a2 := memX_rat h2
  rcases lt_or_gt_of_ne hjk with h | h
  · have := int_lt_rat h; linarith
  · have := int_lt_rat h; linarith

lemma disjYY {j k : ℤ} (hjk : j ≠ k) : Disjoint (Y j) (Y k) := by
  rw [Set.disjoint_left]
  intro N h1 h2
  have a1 := memY_rat h1
  have a2 := memY_rat h2
  rcases lt_or_gt_of_ne hjk with h | h
  · have := int_lt_rat h; linarith
  · have := int_lt_rat h; linarith

lemma disjXY (j k : ℤ) : Disjoint (X j) (Y k) := by
  rw [Set.disjoint_left]
  intro N h1 h2
  have a1 := memX_rat h1
  have a2 := memY_rat h2
  rcases lt_trichotomy j k with h | h | h
  · have := int_lt_rat h; linarith
  · subst h; linarith
  · have := int_lt_rat h; linarith

lemma pingX (k : ℤ) : C k • (Y k)ᶜ ⊆ X k := by
  rintro _ ⟨N, hN, rfl⟩
  have h := arithX k (N 0 0) (N 1 0) (col_ne N) hN
  show 0 ≤ ((C k * N) 0 0 - 2 * k * (C k * N) 1 0) *
      ((2 * k + 1) * (C k * N) 1 0 - (C k * N) 0 0) ∧ (C k * N) 1 0 ≠ 0
  rw [mul00, mul10, C00, C01, C10, C11]
  exact h

lemma C_inv_entries (k : ℤ) : ((C k)⁻¹) 0 0 = 1 - 4 * k ∧ ((C k)⁻¹) 0 1 = 8 * k ^ 2 ∧
    ((C k)⁻¹) 1 0 = -2 ∧ ((C k)⁻¹) 1 1 = 1 + 4 * k := by
  rw [inv00, inv01, inv10, inv11, C00, C01, C10, C11]
  refine ⟨rfl, by ring, rfl, rfl⟩

lemma pingY (k : ℤ) : (C k)⁻¹ • (X k)ᶜ ⊆ Y k := by
  rintro _ ⟨N, hN, rfl⟩
  have h := arithY k (N 0 0) (N 1 0) (col_ne N) hN
  obtain ⟨e00, e01, e10, e11⟩ := C_inv_entries k
  show 0 < (((C k)⁻¹ * N) 0 0 - (2 * k - 1) * ((C k)⁻¹ * N) 1 0) *
      (2 * k * ((C k)⁻¹ * N) 1 0 - ((C k)⁻¹ * N) 0 0)
  rw [mul00, mul10, e00, e01, e10, e11]
  exact h

/-- The homomorphism from the free group of rank `n`. -/
noncomputable def psi (n : ℕ) : FreeGroup (Fin n) →* SL(2, ℤ) :=
  FreeGroup.lift (fun i : Fin n => C (i.val : ℤ))

lemma psi_of (n : ℕ) (i : Fin n) : psi n (FreeGroup.of i) = C (i.val : ℤ) := by
  simp [psi]

lemma psi_inj (n : ℕ) (hn : 2 ≤ n) : Function.Injective (psi n) := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hne : ∀ i j : Fin n, i ≠ j → ((i.val : ℤ)) ≠ (j.val : ℤ) := by
    intro i j hij h
    apply hij
    apply Fin.ext
    exact_mod_cast h
  apply FreeGroup.injective_lift_of_ping_pong (fun i : Fin n => C (i.val : ℤ))
    (fun i : Fin n => X (i.val : ℤ)) (fun i : Fin n => Y (i.val : ℤ))
  · intro i
    refine ⟨C (i.val : ℤ) * 1, pingX _ ⟨1, ?_, rfl⟩⟩
    intro h1
    have h2 : 0 < (((1 : SL(2, ℤ)) 0 0 : ℤ) - (2 * (i.val : ℤ) - 1) * (1 : SL(2, ℤ)) 1 0) *
        (2 * (i.val : ℤ) * (1 : SL(2, ℤ)) 1 0 - (1 : SL(2, ℤ)) 0 0) := h1
    simp at h2
  · intro i j hij
    exact disjXX (hne i j hij)
  · intro i j hij
    exact disjYY (hne i j hij)
  · intro i j
    exact disjXY _ _
  · intro i
    exact pingX _
  · intro i
    exact pingY _

/-! ### The subgroups -/

/-- Matrices with diagonal entries `1` mod `4`, lower left entry even and upper right entry
divisible by `2 ^ (e + 3)`. -/
def K (e : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {M | (4 : ℤ) ∣ M 0 0 - 1 ∧ (4 : ℤ) ∣ M 1 1 - 1 ∧ (2 : ℤ) ∣ M 1 0 ∧
    (2 : ℤ) ^ (e + 3) ∣ M 0 1}
  one_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  mul_mem' := by
    rintro M N ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    have h4 : (4 : ℤ) ∣ 2 ^ (e + 3) := ⟨2 ^ (e + 1), by ring⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (4 : ℤ) ∣ (M * N) 0 0 - 1
      rw [mul00]
      have e1 : M 0 0 * N 0 0 + M 0 1 * N 1 0 - 1 =
          (M 0 0 - 1) * N 0 0 + (N 0 0 - 1) + M 0 1 * N 1 0 := by ring
      rw [e1]
      exact dvd_add (dvd_add (a1.mul_right _) b1) ((h4.trans a4).mul_right _)
    · show (4 : ℤ) ∣ (M * N) 1 1 - 1
      rw [mul11]
      have e1 : M 1 0 * N 0 1 + M 1 1 * N 1 1 - 1 =
          M 1 0 * N 0 1 + (M 1 1 - 1) * N 1 1 + (N 1 1 - 1) := by ring
      rw [e1]
      exact dvd_add (dvd_add ((h4.trans b4).mul_left _) (a2.mul_right _)) b2
    · show (2 : ℤ) ∣ (M * N) 1 0
      rw [mul10]
      exact dvd_add (a3.mul_right _) (b3.mul_left _)
    · show (2 : ℤ) ^ (e + 3) ∣ (M * N) 0 1
      rw [mul01]
      exact dvd_add (b4.mul_left _) (a4.mul_right _)
  inv_mem' := by
    rintro M ⟨a1, a2, a3, a4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (4 : ℤ) ∣ (M⁻¹) 0 0 - 1
      rw [inv00]; exact a2
    · show (4 : ℤ) ∣ (M⁻¹) 1 1 - 1
      rw [inv11]; exact a1
    · show (2 : ℤ) ∣ (M⁻¹) 1 0
      rw [inv10]; exact (dvd_neg).mpr a3
    · show (2 : ℤ) ^ (e + 3) ∣ (M⁻¹) 0 1
      rw [inv01]; exact (dvd_neg).mpr a4

lemma mem_K {e : ℕ} {M : SL(2, ℤ)} : M ∈ K e ↔ ((4 : ℤ) ∣ M 0 0 - 1 ∧ (4 : ℤ) ∣ M 1 1 - 1 ∧
    (2 : ℤ) ∣ M 1 0 ∧ (2 : ℤ) ^ (e + 3) ∣ M 0 1) := Iff.rfl

lemma K_anti (e : ℕ) : K (e + 1) ≤ K e := by
  intro M hM
  rw [mem_K] at hM ⊢
  exact ⟨hM.1, hM.2.1, hM.2.2.1, Dvd.dvd.trans ⟨2, by ring⟩ hM.2.2.2⟩

lemma C_mem_K0 (k : ℤ) : C k ∈ K 0 := by
  rw [mem_K, C00, C01, C10, C11]
  exact ⟨⟨k, by ring⟩, ⟨-k, by ring⟩, dvd_refl _, ⟨-k ^ 2, by ring⟩⟩

lemma C0_mem_K (e : ℕ) : C 0 ∈ K e := by
  rw [mem_K, C00, C01, C10, C11]
  refine ⟨by simp, by simp, dvd_refl _, by simp⟩

lemma psi_mem_K0 (n : ℕ) (w : FreeGroup (Fin n)) : psi n w ∈ K 0 := by
  have h : (⊤ : Subgroup (FreeGroup (Fin n))) ≤ (K 0).comap (psi n) := by
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    show psi n (FreeGroup.of i) ∈ K 0
    rw [psi_of]
    exact C_mem_K0 _
  exact h (Subgroup.mem_top w)

lemma conj_mem_K (e : ℕ) (M N : SL(2, ℤ)) (hM : M ∈ K e) (hN : N ∈ K (e + 1)) :
    M * N * M⁻¹ ∈ K (e + 1) := by
  have hbase : M * N * M⁻¹ ∈ K e :=
    (K e).mul_mem ((K e).mul_mem hM (K_anti e hN)) ((K e).inv_mem hM)
  rw [mem_K] at hbase hM hN ⊢
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, ?_⟩
  obtain ⟨-, -, -, q, hq⟩ := hM
  obtain ⟨⟨r2, hr2⟩, ⟨r1, hr1⟩, -, q', hq'⟩ := hN
  have ha' : N 0 0 = 4 * r2 + 1 := by linarith
  have hd' : N 1 1 = 4 * r1 + 1 := by linarith
  rw [mul01, mul00, mul01, inv01, inv11, hq, hq', ha', hd']
  exact ⟨M 0 0 ^ 2 * q' + 2 * M 0 0 * q * (r1 - r2) - 2 ^ (e + 2) * q ^ 2 * N 1 0, by ring⟩

lemma C1_pow (m : ℕ) : (C 1 ^ m) 0 0 = 1 + 4 * (m : ℤ) ∧ (C 1 ^ m) 0 1 = -8 * (m : ℤ) ∧
    (C 1 ^ m) 1 0 = 2 * (m : ℤ) ∧ (C 1 ^ m) 1 1 = 1 - 4 * (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    rw [pow_succ, mul00, mul01, mul10, mul11, i1, i2, i3, i4, C00, C01, C10, C11]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩

lemma Gamma_le_K (e : ℕ) : CongruenceSubgroup.Gamma (2 ^ (e + 3)) ≤ K e := by
  intro M hM
  rw [CongruenceSubgroup.Gamma_mem] at hM
  obtain ⟨h00, h01, h10, h11⟩ := hM
  have c : (((2 ^ (e + 3) : ℕ) : ℤ)) = 2 ^ (e + 3) := by push_cast; rfl
  have h4 : (4 : ℤ) ∣ 2 ^ (e + 3) := ⟨2 ^ (e + 1), by ring⟩
  have h2 : (2 : ℤ) ∣ 2 ^ (e + 3) := ⟨2 ^ (e + 2), by ring⟩
  have d00 : (2 : ℤ) ^ (e + 3) ∣ M 0 0 - 1 := by
    rw [← c]
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (M 0 0) _).mp
    rw [h00]; simp
  have d11 : (2 : ℤ) ^ (e + 3) ∣ M 1 1 - 1 := by
    rw [← c]
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (M 1 1) _).mp
    rw [h11]; simp
  have d01 : (2 : ℤ) ^ (e + 3) ∣ M 0 1 := by
    rw [← c]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h01
  have d10 : (2 : ℤ) ^ (e + 3) ∣ M 1 0 := by
    rw [← c]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h10
  rw [mem_K]
  exact ⟨h4.trans d00, h4.trans d11, h2.trans d10, d01⟩

/-- Elements of all `K e` are lower unitriangular. -/
lemma mem_all_K (M : SL(2, ℤ)) (h : ∀ e, M ∈ K e) : M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 1 1 = 1 := by
  have hb : M 0 1 = 0 := by
    have h1 := (mem_K.mp (h (M 0 1).natAbs)).2.2.2
    apply Int.eq_zero_of_abs_lt_dvd h1
    have h2 : (M 0 1).natAbs < 2 ^ ((M 0 1).natAbs + 3) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h3 : ((M 0 1).natAbs : ℤ) < 2 ^ ((M 0 1).natAbs + 3) := by exact_mod_cast h2
    rwa [Int.natCast_natAbs] at h3
  have hd := det_eq M
  rw [hb, zero_mul, sub_zero] at hd
  obtain ⟨⟨p, hp⟩, -, -, -⟩ := mem_K.mp (h 0)
  have ha : M 0 0 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with h1 | h1
    · exact h1
    · omega
  refine ⟨ha, hb, ?_⟩
  rw [ha, one_mul] at hd
  exact hd

end OMA.P180947

open OMA.P180947 Matrix MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_mo_180947.main := by
  intro n hn
  have hinj := psi_inj n hn
  refine ⟨fun k => (K k).comap (psi n), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro w _
    exact psi_mem_K0 n w
  · intro k
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨Subgroup.comap_mono (K_anti k), (FreeGroup.of (⟨1, by omega⟩ : Fin n)) ^ (2 ^ k), ?_, ?_⟩
    · show psi n _ ∈ K k
      rw [map_pow, psi_of]
      obtain ⟨i1, i2, i3, i4⟩ := C1_pow (2 ^ k)
      simp only [Nat.cast_one] at *
      rw [mem_K, i1, i2, i3, i4]
      push_cast
      exact ⟨⟨2 ^ k, by ring⟩, ⟨-2 ^ k, by ring⟩, ⟨2 ^ k, by ring⟩, ⟨-1, by ring⟩⟩
    · intro hmem
      have hmem' : psi n ((FreeGroup.of (⟨1, by omega⟩ : Fin n)) ^ (2 ^ k)) ∈ K (k + 1) := hmem
      rw [map_pow, psi_of] at hmem'
      obtain ⟨i1, i2, i3, i4⟩ := C1_pow (2 ^ k)
      simp only [Nat.cast_one] at *
      rw [mem_K, i2] at hmem'
      obtain ⟨q, hq⟩ := hmem'.2.2.2
      push_cast at hq
      have h2 : (2 : ℤ) ^ k * (16 * q + 8) = 0 := by
        have : (2 : ℤ) ^ (k + 1 + 3) = 16 * 2 ^ k := by ring
        rw [this] at hq
        linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 (by positivity)
      · omega
  · intro k
    constructor
    rintro ⟨x, hx⟩ hxm ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf] at hxm ⊢
    show psi n (g * x * g⁻¹) ∈ K (k + 1)
    rw [map_mul, map_mul, map_inv]
    exact conj_mem_K k _ _ hg hxm
  · intro k
    haveI : NeZero (2 ^ (k + 3)) := ⟨by positivity⟩
    have hle : ((CongruenceSubgroup.Gamma (2 ^ (k + 3))).comap (psi n)) ≤ (K k).comap (psi n) :=
      Subgroup.comap_mono (Gamma_le_K k)
    have hfin : ((CongruenceSubgroup.Gamma (2 ^ (k + 3))).comap (psi n)).FiniteIndex := by
      have : (CongruenceSubgroup.Gamma (2 ^ (k + 3))).comap (psi n) =
          ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 ^ (k + 3))))).comp
            (psi n)).ker := rfl
      rw [this]
      infer_instance
    exact Subgroup.finiteIndex_of_le hle
  · intro hbot
    have hmem : FreeGroup.of (⟨0, by omega⟩ : Fin n) ∈ ⨅ k, (K k).comap (psi n) := by
      rw [Subgroup.mem_iInf]
      intro k
      show psi n _ ∈ K k
      rw [psi_of]
      exact C0_mem_K k
    rw [hbot, Subgroup.mem_bot] at hmem
    have h1 : psi n (FreeGroup.of (⟨0, by omega⟩ : Fin n)) = 1 := by rw [hmem, map_one]
    rw [psi_of] at h1
    have h2 : (C ((0 : ℕ) : ℤ)) 1 0 = (1 : SL(2, ℤ)) 1 0 := by rw [h1]
    rw [C10] at h2
    simp at h2
  · set H : Subgroup (FreeGroup (Fin n)) := ⨅ k, (K k).comap (psi n) with hH
    have hlow : ∀ w : H, (psi n w.1) 0 0 = 1 ∧ (psi n w.1) 0 1 = 0 ∧ (psi n w.1) 1 1 = 1 := by
      intro w
      apply mem_all_K
      intro e
      have h1 : ∀ k, w.1 ∈ (K k).comap (psi n) := Subgroup.mem_iInf.mp w.2
      exact h1 e
    let θ : H →* Multiplicative ℤ := MonoidHom.mk' (fun w => Multiplicative.ofAdd ((psi n w.1) 1 0))
      (by
        intro v w
        show Multiplicative.ofAdd ((psi n (v.1 * w.1)) 1 0) = _
        rw [map_mul, mul10, (hlow w).1, (hlow v).2.2, ← ofAdd_add]
        congr 1
        ring)
    have hθ : Function.Injective θ := by
      intro v w hvw
      have h10 : (psi n v.1) 1 0 = (psi n w.1) 1 0 := Multiplicative.ofAdd.injective hvw
      apply Subtype.ext
      apply hinj
      apply sl_ext
      · rw [(hlow v).1, (hlow w).1]
      · rw [(hlow v).2.1, (hlow w).2.1]
      · exact h10
      · rw [(hlow v).2.2, (hlow w).2.2]
    haveI : IsCyclic H := isCyclic_of_injective θ hθ
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
    refine ⟨{g.1}, ?_⟩
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro x hx
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      rw [hx]
      exact g.2
    · intro x hx
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x, hx⟩)
      have : x = g.1 ^ z := by
        have := congrArg Subtype.val hz
        simpa using this.symm
      rw [this]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) z
