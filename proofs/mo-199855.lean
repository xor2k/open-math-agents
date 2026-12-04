import OMAStatements.S_mo_199855
import Mathlib
open OMA.S_mo_199855
open Polynomial
open scoped BigOperators ComplexConjugate

private lemma unit_ne_zero (z : ℂ) (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h
  simp [h] at hz

private lemma unit_mul_conj (z : ℂ) (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

private lemma eval_conjugate_numerator (D : ℕ) (p : Fin (2 * D + 1) → ℂ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    (conjugateNumerator D p).eval z = conj ((numerator D p).eval z) * z ^ (2 * D) := by
  unfold conjugateNumerator numerator
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_mul, map_pow]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val + (2 * D - i.val) = 2 * D := by omega
  have hp : (conj z) ^ i.val * z ^ i.val = 1 := by
    rw [← mul_pow, mul_comm (conj z) z, unit_mul_conj z hz, one_pow]
  calc
    _ = conj (p i) * ((conj z) ^ i.val * z ^ i.val) * z ^ (2 * D - i.val) := by
      rw [hp, mul_one]
    _ = _ := by
      rw [mul_assoc (conj (p i)), mul_assoc ((conj z) ^ i.val), ← pow_add, hi, ← mul_assoc]

private lemma conjugate_curve (D : ℕ) (p : Fin (2 * D + 1) → ℂ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    (conjugateNumerator D p).eval z / z ^ D = conj (curve D p z) := by
  have hz0 := unit_ne_zero z hz
  have hc0 : conj z ≠ 0 := by simpa using hz0
  rw [curve, map_div₀, map_pow, div_eq_div_iff (pow_ne_zero _ hz0) (pow_ne_zero _ hc0),
    eval_conjugate_numerator D p z hz, mul_comm 2 D, pow_mul, pow_two]
  calc
    _ = conj ((numerator D p).eval z) * (z ^ D * (z ^ D * (conj z) ^ D)) := by ring
    _ = _ := by rw [← mul_pow, unit_mul_conj z hz, one_pow, mul_one]

private lemma difference_factor (D : ℕ) (q : ℂ[X]) :
    (X - C X) * difference D q = C (X ^ D) * q.map C - C q * X ^ D := by
  let a : Polynomial (ℂ[X]) := C (X ^ D) * q.map C - C q * X ^ D
  let b : Polynomial (ℂ[X]) := X - C X
  have hroot : b ∣ a := by
    apply dvd_iff_isRoot.mpr
    change a.eval (X : ℂ[X]) = 0
    simp [a, eval_map]
    ring
  have hm : a %ₘ b = 0 := (modByMonic_eq_zero_iff_dvd (monic_X_sub_C X)).mpr hroot
  change b * (a /ₘ b) = a
  have h := modByMonic_add_div a b
  rwa [hm, zero_add] at h

private lemma difference_eval (D : ℕ) (q : ℂ[X]) (z w : ℂ) :
    (w - z) * (difference D q).eval₂ (evalRingHom z) w =
      z ^ D * q.eval w - q.eval z * w ^ D := by
  have hc : (evalRingHom z).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := by ext a; simp
  have h := congrArg (eval₂RingHom (evalRingHom z) w) (difference_factor D q)
  simp only [map_mul, map_sub, map_pow] at h
  change
    ((X : Polynomial (ℂ[X])).eval₂ (evalRingHom z) w -
        (C X).eval₂ (evalRingHom z) w) * (difference D q).eval₂ (evalRingHom z) w =
      ((C X).eval₂ (evalRingHom z) w) ^ D * (q.map C).eval₂ (evalRingHom z) w -
        (C q).eval₂ (evalRingHom z) w * ((X : Polynomial (ℂ[X])).eval₂ (evalRingHom z) w) ^ D at h
  simp only [eval₂_X, eval₂_C, eval₂_map, hc, eval₂_id, coe_evalRingHom, eval_X] at h
  exact h

private lemma difference_zero_iff (D : ℕ) (q : ℂ[X]) (z w : ℂ)
    (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z ≠ w) :
    (difference D q).eval₂ (evalRingHom z) w = 0 ↔
      q.eval z / z ^ D = q.eval w / w ^ D := by
  have h : w - z ≠ 0 := sub_ne_zero.mpr hzw.symm
  rw [div_eq_div_iff (pow_ne_zero _ hz) (pow_ne_zero _ hw)]
  constructor
  · intro he
    have hh := difference_eval D q z w
    rw [he, mul_zero] at hh
    linear_combination hh
  · intro he
    apply (mul_eq_zero.mp ?_).resolve_left h
    rw [difference_eval, mul_comm (z ^ D), he, sub_self]

private lemma shifted_eval_sum (q : ℂ[X]) (x : ℂ) (j l N : ℕ)
    (hj : j + l < N) (hq : q.natDegree ≤ l) :
    (∑ i : Fin N, x ^ i.val *
      (if i.val ∈ Set.Icc j (j + l) then q.coeff (i.val - j) else 0)) = x ^ j * q.eval x := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => x ^ i *
    (if i ∈ Set.Icc j (j + l) then q.coeff (i - j) else 0))]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hf : (Finset.range N).filter (fun i => i ∈ Set.Icc j (j + l)) =
      Finset.Ico j (j + l + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Icc, Finset.mem_Ico]
    omega
  rw [hf, Finset.sum_Ico_eq_sum_range]
  have ht : j + l + 1 - j = l + 1 := by omega
  rw [ht, eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_sub_cancel_left, pow_add]
  ring

private lemma resultant_at_common_root (f g : ℂ[X]) (m n : ℕ)
    (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n) (hpos : 0 < m + n)
    (x : ℂ) (hf : f.eval x = 0) (hg : g.eval x = 0) : f.resultant g m n = 0 := by
  classical
  let A := sylvester f g m n
  let v : Fin (m + n) → ℂ := fun i => x ^ i.val
  change A.det = 0
  have hv : Matrix.vecMul v A = 0 := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro k
      change (∑ i : Fin (m + n), x ^ i.val * sylvester f g m n i (Fin.castAdd n k)) = 0
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      rw [shifted_eval_sum g x k.val n (m + n) (by omega) hn, hg, mul_zero]
    · intro k
      change (∑ i : Fin (m + n), x ^ i.val * sylvester f g m n i (Fin.natAdd m k)) = 0
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      rw [shifted_eval_sum f x k.val m (m + n) (by omega) hm, hf, mul_zero]
  by_contra hA
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hv0 : v = 0 := by
    rw [← Matrix.vecMul_one v, ← Matrix.mul_nonsing_inv A hunit, ← Matrix.vecMul_vecMul,
      hv, Matrix.zero_vecMul]
  have h := congrFun hv0 (⟨0, hpos⟩ : Fin (m + n))
  change x ^ (0 : ℕ) = 0 at h
  exact one_ne_zero (by simpa only [pow_zero] using h)

private lemma eval_resultant_at_crossing (D : ℕ) (p : Fin (2 * D + 1) → ℂ) (z w : ℂ)
    (hf : (difference D (numerator D p)).eval₂ (evalRingHom z) w = 0)
    (hg : (difference D (conjugateNumerator D p)).eval₂ (evalRingHom z) w = 0) :
    (crossingResultant D p).eval z = 0 := by
  let f := difference D (numerator D p)
  let g := difference D (conjugateNumerator D p)
  let m := max 1 f.natDegree
  let n := max 1 g.natDegree
  change (evalRingHom z) (f.resultant g m n) = 0
  rw [← resultant_map_map]
  refine resultant_at_common_root _ _ m n ?_ ?_ ?_ w ?_ ?_
  · exact natDegree_map_le.trans (le_max_right _ _)
  · exact natDegree_map_le.trans (le_max_right _ _)
  · have hm : 1 ≤ m := le_max_left _ _
    omega
  · exact (eval_map (evalRingHom z) w).trans hf
  · exact (eval_map (evalRingHom z) w).trans hg

theorem OMA.solution : type_of% @OMA.S_mo_199855.main := by
  classical
  intro D p
  have heq : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → z ≠ w →
      (curve D p z = curve D p w ↔
        (difference D (numerator D p)).eval₂ (evalRingHom z) w = 0 ∧
        (difference D (conjugateNumerator D p)).eval₂ (evalRingHom z) w = 0) := by
    intro z w hz hw hzw
    rw [difference_zero_iff D _ z w (unit_ne_zero z hz) (unit_ne_zero w hw) hzw,
      difference_zero_iff D _ z w (unit_ne_zero z hz) (unit_ne_zero w hw) hzw,
      conjugate_curve D p z hz, conjugate_curve D p w hw]
    change curve D p z = curve D p w ↔
      curve D p z = curve D p w ∧ conj (curve D p z) = conj (curve D p w)
    exact ⟨fun h => ⟨h, congrArg _ h⟩, And.left⟩
  refine ⟨heq, ?_⟩
  let R := crossingResultant D p
  change (crossingValues D p).encard ≤ (if R = 0 then ⊤ else (R.natDegree : ℕ∞))
  by_cases hR : R = 0
  · simp [hR]
  · rw [if_neg hR]
    let s := R.roots.toFinset
    have hs : crossingValues D p ⊆ curve D p '' (↑s : Set ℂ) := by
      intro v hv
      rcases hv with ⟨z, w, hz, hw, hzw, hzv, hwv⟩
      have h := (heq z w hz hw hzw).mp (hzv.trans hwv.symm)
      refine ⟨z, ?_, hzv⟩
      change z ∈ R.roots.toFinset
      rw [Multiset.mem_toFinset, mem_roots hR]
      exact eval_resultant_at_crossing D p z w h.1 h.2
    calc
      (crossingValues D p).encard ≤ (curve D p '' (↑s : Set ℂ)).encard :=
        Set.encard_le_encard hs
      _ ≤ (↑s : Set ℂ).encard := Set.encard_image_le _ _
      _ = (s.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (R.natDegree : ℕ∞) :=
        ENat.natCast_le_natCast.mpr ((Multiset.toFinset_card_le _).trans (card_roots' R))
