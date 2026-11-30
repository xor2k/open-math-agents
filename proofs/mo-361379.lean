import OMAStatements.S_mo_361379
import Mathlib

namespace H361
open MeasureTheory

lemma ballvol (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ) :
    volume {x : Fin n → ℝ | ∑ i, |x i| < ρ} =
      ENNReal.ofReal ρ ^ n * ENNReal.ofReal (2 ^ n / (n.factorial : ℝ)) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := MeasureTheory.volume_sum_rpow_lt (Fin n) (p := 1) le_rfl ρ
  simp only [Real.rpow_one, div_one, Fintype.card_fin] at this
  rw [this]
  congr 2
  rw [show (1:ℝ) + 1 = 2 by norm_num, Real.Gamma_two, mul_one,
    Real.Gamma_nat_eq_factorial]

end H361

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_361379.main := by
  intro n M C N r A b hn hM hN hr hC hdet
  set X := {v : Fin n → ℝ | (∀ i, N i < v i ∧ v i ≤ 2 * N i) ∧
        ∀ i, ∃ z : ℤ, ((A.map (Int.cast : ℤ → ℝ)).mulVec v + b) i = r i * z} with hX
  have hC1 : 1 ≤ C := by
    by_contra hcon
    push Not at hcon
    apply hdet
    have hA : A = 0 := by
      ext i j
      have h1 := hC i j
      have h2 : |A i j| < 1 := by
        have : (|A i j| : ℝ) < 1 := by
          have := lt_of_le_of_lt h1 hcon
          exact_mod_cast this
        exact_mod_cast this
      simp only [Matrix.zero_apply]
      have := abs_lt.mp h2
      omega
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [hA]; exact Matrix.det_zero
  have hC0 : 0 < C := by linarith
  have hNpos : ∀ i, 0 < N i := fun i => by linarith [hN i]
  have hRHS : 0 ≤ 2 ^ n * n.factorial * C ^ n * ∏ i, N i / M := by
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg (fun i _ => div_nonneg (hNpos i).le (by linarith))
  by_cases hfin : X.Finite
  swap
  · rw [Set.Infinite.ncard hfin]; simpa using hRHS

  -- the key separation property
  set ρ : ℝ := M / (2 * C) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρN : ∀ i, ρ ≤ N i / 2 := by
    intro i
    rw [hρ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hN i]
  have sep : ∀ v ∈ X, ∀ w ∈ X, (∑ j, |v j - w j|) < 2 * ρ → v = w := by
    intro v hv w hw hsum
    have hsum' : C * (∑ j, |v j - w j|) < M := by
      have : 2 * ρ * C = M := by rw [hρ]; field_simp
      nlinarith
    have hzero : (A.map (Int.cast : ℤ → ℝ)).mulVec (v - w) = 0 := by
      funext i
      obtain ⟨z, hz⟩ := hv.2 i
      obtain ⟨z', hz'⟩ := hw.2 i
      have hdiff : (A.map (Int.cast : ℤ → ℝ)).mulVec (v - w) i = r i * (z - z') := by
        rw [Matrix.mulVec_sub]
        simp only [Pi.add_apply] at hz hz'
        simp only [Pi.sub_apply]
        push_cast
        linarith
      have hbound : |(A.map (Int.cast : ℤ → ℝ)).mulVec (v - w) i| < M := by
        calc |(A.map (Int.cast : ℤ → ℝ)).mulVec (v - w) i|
            = |∑ j, (A i j : ℝ) * (v j - w j)| := by
              simp [Matrix.mulVec, dotProduct]
          _ ≤ ∑ j, |(A i j : ℝ) * (v j - w j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, C * |v j - w j| := by
              apply Finset.sum_le_sum; intro j _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC i j) (abs_nonneg _)
          _ = C * ∑ j, |v j - w j| := by rw [Finset.mul_sum]
          _ < M := hsum'
      rw [hdiff] at hbound
      have hri : M ≤ (r i : ℝ) := hr i
      have hzz : z - z' = 0 := by
        by_contra hne
        have h1 : (1:ℝ) ≤ |((z - z' : ℤ) : ℝ)| := by
          have : (1:ℤ) ≤ |z - z'| := Int.one_le_abs hne
          exact_mod_cast this
        rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < r i)] at hbound
        push_cast at h1
        nlinarith
      rw [hdiff]
      have : ((z:ℝ) - z') = 0 := by exact_mod_cast hzz
      rw [this, mul_zero]; rfl
    have hdet' : (A.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      rw [show (A.map (Int.cast : ℤ → ℝ)) = (Int.castRingHom ℝ).mapMatrix A from rfl,
        ← RingHom.map_det]
      simpa using hdet
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet' hzero
    exact sub_eq_zero.mp this
  -- the measure argument
  set F := hfin.toFinset with hF
  rw [Set.ncard_eq_toFinset_card X hfin]
  set T : (Fin n → ℝ) → Set (Fin n → ℝ) := fun v => {x | ∑ i, |x i - v i| < ρ} with hT
  set D : Set (Fin n → ℝ) := {x | ∑ i, |x i| < ρ} with hD
  have hTmeas : ∀ v, MeasurableSet (T v) := by
    intro v
    exact measurableSet_lt (by fun_prop) measurable_const
  have hTvol : ∀ v, volume (T v) = volume D := by
    intro v
    have : T v = (fun x => x + (-v)) ⁻¹' D := by
      ext x; simp [hT, hD, sub_eq_add_neg]
    rw [this, measure_preimage_add_right]
  have hdisj : (F : Set (Fin n → ℝ)).PairwiseDisjoint T := by
    intro v hv w hw hvw
    rw [Function.onFun, Set.disjoint_left]
    intro x hxv hxw
    apply hvw
    simp only [hF, Set.Finite.coe_toFinset] at hv hw
    apply sep v hv w hw
    have h1 : ∀ j, |v j - w j| ≤ |x j - v j| + |x j - w j| := by
      intro j
      calc |v j - w j| = |(x j - w j) - (x j - v j)| := by ring_nf
        _ ≤ |x j - w j| + |x j - v j| := abs_sub _ _
        _ = _ := by ring
    calc ∑ j, |v j - w j| ≤ ∑ j, (|x j - v j| + |x j - w j|) := Finset.sum_le_sum (fun j _ => h1 j)
      _ = (∑ j, |x j - v j|) + ∑ j, |x j - w j| := Finset.sum_add_distrib
      _ < ρ + ρ := add_lt_add hxv hxw
      _ = 2 * ρ := by ring
  set Bx : Set (Fin n → ℝ) := Set.pi Set.univ (fun i => Set.Ioo (N i / 2) (5 * N i / 2)) with hBx
  have hsub : (⋃ v ∈ F, T v) ⊆ Bx := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    simp only [hF, Set.Finite.mem_toFinset] at hv
    simp only [hBx, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies]
    intro i
    have h1 : |x i - v i| ≤ ∑ j, |x j - v j| :=
      Finset.single_le_sum (f := fun j => |x j - v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := hv.1 i
    have h3 := hρN i
    have h4 : |x i - v i| < ρ := lt_of_le_of_lt h1 hxv
    rw [abs_lt] at h4
    constructor <;> linarith [h2.1, h2.2]
  have hmain : (F.card : ENNReal) * volume D ≤ volume Bx := by
    calc (F.card : ENNReal) * volume D = ∑ v ∈ F, volume (T v) := by
          simp [hTvol]
      _ = volume (⋃ v ∈ F, T v) := (measure_biUnion_finset hdisj (fun v _ => hTmeas v)).symm
      _ ≤ volume Bx := measure_mono hsub
  rw [hD, H361.ballvol n hn ρ, hBx, Real.volume_pi_Ioo] at hmain
  have e1 : ∀ i, 5 * N i / 2 - N i / 2 = 2 * N i := fun i => by ring
  simp only [e1] at hmain
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hNpos i]),
    ← ENNReal.ofReal_pow hρ0.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg (fun i _ => by linarith [hNpos i]))] at hmain
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmain
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hρn : ρ ^ n * (2 ^ n / (n.factorial : ℝ)) = M ^ n / (C ^ n * n.factorial) := by
    rw [hρ, div_pow, mul_pow]; field_simp
  rw [hρn] at hmain
  have hM0 : 0 < M ^ n := by positivity
  have hf0 : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hCn : 0 < C ^ n := by positivity
  have e2 : (F.card : ℝ) = F.card * (M ^ n / (C ^ n * n.factorial)) * (C ^ n * n.factorial / M ^ n) := by
    field_simp
  rw [e2]
  calc (F.card : ℝ) * (M ^ n / (C ^ n * n.factorial)) * (C ^ n * n.factorial / M ^ n)
      ≤ (2 ^ n * ∏ x, N x) * (C ^ n * n.factorial / M ^ n) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = _ := by field_simp
