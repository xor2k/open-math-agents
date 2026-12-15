import OMAStatements.S_mo_484466
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

open OMA.S_mo_484466

namespace KawasakiProof

variable {n : ℕ}

private theorem sum_eq (m : ℕ) (f : ℕ → ℤ) :
    finSum m f = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Finset.sum_range_succ]

private noncomputable def proj (n : ℕ) (p : PowerSeries ℤ) : CohVec n :=
  fun i => PowerSeries.coeff i.val p

private theorem represent (u : CohVec n) : ∃ p, u = proj n p := by
  refine ⟨PowerSeries.mk (fun j => if h : j < n + 1 then u ⟨j, h⟩ else 0), ?_⟩
  funext i
  simp only [proj, PowerSeries.coeff_mk, dif_pos i.isLt]

private theorem proj_mul (n : ℕ) (p q : PowerSeries ℤ) :
    truncMul (proj n p) (proj n q) = proj n (p * q) := by
  funext k
  unfold truncMul proj
  rw [sum_eq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dif_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

private theorem proj_add (n : ℕ) (p q : PowerSeries ℤ) :
    vecAdd (proj n p) (proj n q) = proj n (p + q) := by
  funext i
  simp [vecAdd, proj]

private theorem proj_one (n : ℕ) : vecOne n = proj n 1 := by
  funext i
  simp only [vecOne, proj, PowerSeries.coeff_one]

private theorem emb_mul (L : KawasakiScale n) (u v : CohVec n) :
    kawasakiEmbed L (kawasakiMul L u v) =
      truncMul (kawasakiEmbed L u) (kawasakiEmbed L v) := by
  funext k
  simp only [kawasakiEmbed, kawasakiMul, truncMul, sum_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k.val := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hd := L.scale_dvd j (k.val - j) (by omega)
  rw [Nat.add_sub_of_le hjk] at hd
  simp only [dif_pos hjk, Int.ofNat_eq_natCast, ← mul_assoc]
  rw [← Nat.cast_mul, Nat.mul_div_cancel' hd, Nat.cast_mul]
  ac_rfl

private theorem emb_inj (L : KawasakiScale n) : Function.Injective (kawasakiEmbed L) := by
  intro u v h
  funext k
  have hk := congrFun h k
  simp only [kawasakiEmbed, Int.ofNat_eq_natCast] at hk
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (L.scale_pos k.val (by omega)).ne') hk

private theorem emb_one (L : KawasakiScale n) : kawasakiEmbed L (vecOne n) = vecOne n := by
  funext k
  by_cases h : k.val = 0 <;> simp [kawasakiEmbed, vecOne, h, L.scale_zero]

private theorem emb_add (L : KawasakiScale n) (u v : CohVec n) :
    kawasakiEmbed L (vecAdd u v) = vecAdd (kawasakiEmbed L u) (kawasakiEmbed L v) := by
  funext k
  exact mul_add _ _ _

private theorem shift_basis (c : CohVec n) (k : Fin (n + 1)) :
    iterShift c k.val (vecOne n) = vecBasis n k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    funext i
    simp only [iterShift, vecOne, vecBasis, Fin.ext_iff]
  | succ k ih =>
    have hkn : n ≠ k := by omega
    funext i
    simp only [iterShift, ih (by omega), chernShift, vecBasis, Fin.ext_iff,
      Fin.val_mk, if_neg hkn, mul_zero, sub_zero]
    split_ifs <;> omega

private theorem shift_relation (c : CohVec n) (i : Fin (n + 1)) :
    iterShift c (n + 1) (vecOne n) i + c i = 0 := by
  have h : iterShift c n (vecOne n) = vecBasis n ⟨n, by omega⟩ :=
    shift_basis c ⟨n, by omega⟩
  simp only [iterShift, h, chernShift, vecBasis, Fin.ext_iff, Fin.val_mk, if_true, mul_one]
  split_ifs <;> omega

private def plane (d : ℕ) (hd : 0 < d) : KawasakiScale 2 where
  scale k := if k = 0 then 1 else d
  scale_zero := rfl
  scale_pos k _ := by split <;> omega
  scale_dvd j k _ := by
    by_cases hj : j = 0
    · simp [hj]
    · have h : j + k ≠ 0 := by omega
      simp only [if_neg h, if_neg hj]
      exact dvd_mul_right _ _

private theorem plane_mul (d : ℕ) (hd : 0 < d) (u v : CohVec 2)
    (hu : u 0 = 0) (hv : v 0 = 0) :
    kawasakiMul (plane d hd) u v ⟨2, by omega⟩ = (d : ℤ) * (u 1 * v 1) := by
  have h : d * d / d = d := Nat.mul_div_cancel d hd
  simp [kawasakiMul, finSum, plane, h, hu, hv, mul_assoc]

private theorem plane_square (d : ℕ) (hd : 0 < d) :
    kawasakiMul (plane d hd) (vecBasis 2 1) (vecBasis 2 1) ⟨2, by omega⟩ = Int.ofNat d := by
  rw [plane_mul d hd _ _ (by decide) (by decide)]
  simp [vecBasis]

end KawasakiProof

open KawasakiProof

theorem OMA.solution : type_of% @OMA.S_mo_484466.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n L u v w
    refine ⟨emb_mul L u v, fun h => emb_inj L h, ?_⟩
    obtain ⟨p, hp⟩ := represent (kawasakiEmbed L u)
    obtain ⟨q, hq⟩ := represent (kawasakiEmbed L v)
    obtain ⟨r, hr⟩ := represent (kawasakiEmbed L w)
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply emb_inj L
      simp only [emb_mul, hp, hq, hr, proj_mul, mul_assoc]
    · apply emb_inj L
      simp only [emb_mul, hp, hq, proj_mul, mul_comm p q]
    · apply emb_inj L
      rw [emb_mul, emb_one, hp, proj_one, proj_mul, one_mul]
    · apply emb_inj L
      simp only [emb_mul, emb_add, hp, hq, hr, proj_add, proj_mul, mul_add]
  · intro n c
    exact ⟨shift_basis c, shift_relation c⟩
  · intro a b ha hb
    exact ⟨plane (a * b) (Nat.mul_pos ha hb), rfl, rfl, plane_square _ _⟩
  · refine ⟨plane 6 (by decide), plane_square 6 (by decide), ?_, by decide⟩
    intro u v hu hv
    exact ⟨u 1 * v 1, plane_mul 6 (by decide) u v hu hv⟩
