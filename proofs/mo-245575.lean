import OMAStatements.S_mo_245575
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_245575_helper

private lemma iff_of_sub_eq {K : Type*} [Ring K] {a b c d : K} (h : a - b = c - d) :
    a = b ↔ c = d := by
  rw [← sub_eq_zero (a := a), h, sub_eq_zero]

private lemma iff_of_mul_sub_eq {K : Type*} [CommRing K] [IsDomain K] {k a b c d : K}
    (hk : k ≠ 0) (h : k * (a - b) = c - d) : a = b ↔ c = d := by
  rw [← sub_eq_zero (a := a), ← sub_eq_zero (a := c), ← h, mul_eq_zero, or_iff_right hk]

private lemma phi_phiInv {K : Type*} [Field K] (h2 : (2 : K) = 0) (s : K) (hs : s ≠ 0)
    (p : K × K) : OMA.S_mo_245575.moPhi s (OMA.S_mo_245575.moPhiInv s p) = p := by
  rcases p with ⟨x, y⟩
  simp only [OMA.S_mo_245575.moPhi, OMA.S_mo_245575.moPhiInv]
  have ht : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hx : ((s ^ 2) ^ 2 * x + s + s) / (s ^ 2) ^ 2 = x := by
    field_simp
    rw [← sub_eq_zero]
    ring_nf
    simp only [h2]
  ext
  · exact hx
  · dsimp
    rw [hx]
    field_simp
    rw [← sub_eq_zero]
    ring_nf
    simp only [h2, mul_zero, add_zero]

private lemma phiInv_phi {K : Type*} [Field K] (h2 : (2 : K) = 0) (s : K) (hs : s ≠ 0)
    (p : K × K) : OMA.S_mo_245575.moPhiInv s (OMA.S_mo_245575.moPhi s p) = p := by
  rcases p with ⟨x2, y2⟩
  simp only [OMA.S_mo_245575.moPhi, OMA.S_mo_245575.moPhiInv]
  have ht : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  ext
  · dsimp
    field_simp
    rw [← sub_eq_zero]
    ring_nf
    simp only [h2, mul_zero]
  · dsimp
    generalize ((x2 + s) / (s ^ 2) ^ 2) = x
    field_simp
    rw [← sub_eq_zero]
    ring_nf
    simp only [h2, mul_zero, add_zero]

private lemma surfaceX_iff_surfaceJ {K : Type*} [Field K] (h2 : (2 : K) = 0) (s : K) (hs : s ≠ 0)
    (p : K × K) :
    OMA.S_mo_245575.moSurfaceX (s ^ 2) (OMA.S_mo_245575.moPhi s p) ↔
      OMA.S_mo_245575.moSurfaceJ (s ^ 2) p := by
  rcases p with ⟨x2, y2⟩
  simp only [OMA.S_mo_245575.moSurfaceX, OMA.S_mo_245575.moPhi, OMA.S_mo_245575.moSurfaceJ]
  have ht : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have ht4 : (s ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 ht
  have h4 : (4 : K) = 0 := by linear_combination 2 * h2
  refine iff_of_mul_sub_eq ht4 ?_
  field_simp
  rw [← sub_eq_zero]
  ring_nf
  simp only [h2, h4, mul_zero, add_zero, sub_zero]

private lemma surfaceJ_reduced {K : Type*} [Field K] (h2 : (2 : K) = 0) (t x y2 : K) :
    OMA.S_mo_245575.moSurfaceJ t (x + t ^ 3 + t, y2) ↔
      OMA.S_mo_245575.moSurfaceJReduced t (x, y2) := by
  simp only [OMA.S_mo_245575.moSurfaceJ, OMA.S_mo_245575.moSurfaceJReduced]
  have h4 : (4 : K) = 0 := by linear_combination 2 * h2
  have h6 : (6 : K) = 0 := by linear_combination 3 * h2
  have h8 : (8 : K) = 0 := by linear_combination 4 * h2
  have h10 : (10 : K) = 0 := by linear_combination 5 * h2
  refine iff_of_sub_eq ?_
  rw [← sub_eq_zero]
  ring_nf
  simp only [h2, h4, h6, h8, h10, mul_zero, sub_zero, neg_zero]

private lemma degree_obstruction {K : Type*} [Field K] (w : Polynomial K)
    (hw : w.natDegree ≤ 4) :
    9 ≤ (w ^ 2 + Polynomial.X ^ 2 * w + (Polynomial.X ^ 9 + Polynomial.X ^ 7)).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  have hw2 : (w ^ 2).coeff 9 = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (w ^ 2).natDegree ≤ 2 * w.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * 4 := Nat.mul_le_mul_left 2 hw
      _ < 9 := by decide
  have hx2w : (Polynomial.X ^ 2 * w).coeff 9 = 0 := by
    have h9 : (9 : ℕ) = 2 + 7 := rfl
    rw [h9, Polynomial.coeff_X_pow_mul]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  simp only [Polynomial.coeff_add, hw2, hx2w, zero_add]
  simp [Polynomial.coeff_X_pow]

private lemma no_weierstrass_iso {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (a b d : K) (ha : a ≠ 0) (hb : b ≠ 0) (hns : ∀ u : K, u ^ 2 ≠ d) :
    ¬ OMA.S_mo_245575.IsWeierstrassIso a b (a * d ^ 2) (b * d ^ 3) := by
  rintro ⟨u, r, s, w, hu, hxy⟩
  have hs_eq : 2 * s * u ^ 5 = 0 := by
    linear_combination (hxy 1 1) - (hxy 1 0) - (hxy 0 1) + (hxy 0 0)
  have hs0 : s = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hs_eq).resolve_right (pow_ne_zero 5 hu))).resolve_left h2
  rw [hs0] at hxy
  have hw_eq : 4 * w * u ^ 3 = 0 := by
    linear_combination (hxy 0 1) - (hxy 0 (-1))
  have h4 : (4 : K) ≠ 0 := by
    have h4eq : (4 : K) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have hw0 : w = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hw_eq).resolve_right (pow_ne_zero 3 hu))).resolve_left h4
  rw [hw0] at hxy
  have hr_eq : (-6 : K) * r * u ^ 4 = 0 := by
    linear_combination (hxy 1 0) + (hxy (-1) 0) - 2 * (hxy 0 0)
  have hm6 : (-6 : K) ≠ 0 := by
    have h6eq : (-6 : K) = -(2 * 3) := by norm_num
    rw [h6eq, neg_ne_zero]
    exact mul_ne_zero h2 h3
  have hr0 : r = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hr_eq).resolve_right (pow_ne_zero 4 hu))).resolve_left hm6
  rw [hr0] at hxy
  have hu6_clean : b * (u ^ 6 - d ^ 3) = 0 := by
    linear_combination hxy 0 0
  have hu6 : u ^ 6 = d ^ 3 := sub_eq_zero.mp ((mul_eq_zero.mp hu6_clean).resolve_left hb)
  have hu4_clean : a * u ^ 2 * (u ^ 4 - d ^ 2) = 0 := by
    linear_combination (hxy 1 0) - hu6_clean
  have hu4 : u ^ 4 = d ^ 2 := by
    have hau2 : a * u ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hu)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hu4_clean).resolve_left hau2)
  have hd : d ≠ 0 := by
    intro hd0
    exact hns 0 (by simp [hd0])
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hu2d2 : u ^ 2 * d ^ 2 = d * d ^ 2 := by
    calc u ^ 2 * d ^ 2 = u ^ 2 * u ^ 4 := by rw [hu4]
      _ = u ^ 6 := by ring
      _ = d ^ 3 := hu6
      _ = d * d ^ 2 := by ring
  exact hns u (mul_right_cancel₀ hd2 hu2d2)

end OMA.S_mo_245575_helper

theorem OMA.solution : type_of% @OMA.S_mo_245575.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 s hs
    refine ⟨?_, ?_, ?_⟩
    · exact OMA.S_mo_245575_helper.phi_phiInv h2 s hs
    · exact OMA.S_mo_245575_helper.phiInv_phi h2 s hs
    · exact OMA.S_mo_245575_helper.surfaceX_iff_surfaceJ h2 s hs
  · intro K _ h2
    refine ⟨?_, ?_⟩
    · exact OMA.S_mo_245575_helper.surfaceJ_reduced h2
    · exact OMA.S_mo_245575_helper.degree_obstruction
  · intro K _ h2 h3 a b d ha hb hns
    exact OMA.S_mo_245575_helper.no_weierstrass_iso h2 h3 a b d ha hb hns
  · intro L _ a b s hs x y
    simp only [OMA.S_mo_245575.weierstrassCurve]
    have hs6 : s ^ 6 ≠ 0 := pow_ne_zero 6 hs
    exact OMA.S_mo_245575_helper.iff_of_mul_sub_eq hs6 (by ring)
  · intro K _ a b d
    constructor <;> [dsimp [OMA.S_mo_245575.weierstrassDisc]; skip] <;> ring
