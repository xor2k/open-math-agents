import OMAStatements.S_mo_320676
import Mathlib

open scoped BigOperators

namespace OMA.Mo320676Helper

open OMA.S_mo_320676

theorem sum_eq {n : ℕ} (f : Fin n → ℤ) :
    finSumInt f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => rw [finSumInt, ih, Fin.sum_univ_castSucc]

theorem pair_comm {n : ℕ} (u v : Fin n → ℤ) :
    dot u v = dot v u := by
  simp only [dot, mul_comm]

theorem pair_add {n : ℕ} (u v z : Fin n → ℤ) :
    dot (vecAdd u v) z = dot u z + dot v z := by
  simp only [dot, vecAdd, sum_eq, add_mul, Finset.sum_add_distrib]

theorem pair_sub {n : ℕ} (u v z : Fin n → ℤ) :
    dot (vecSub u v) z = dot u z - dot v z := by
  simp only [dot, vecSub, sum_eq, sub_mul, Finset.sum_sub_distrib]

theorem pair_scale {n : ℕ} (a : ℤ) (u v : Fin n → ℤ) :
    dot (vecScale a u) v = a * dot u v := by
  simp only [dot, vecScale, sum_eq, mul_assoc, Finset.mul_sum]

theorem pair_comb {k n : ℕ} (v : Fin k → Fin n → ℤ)
    (c : Fin k → ℤ) (z : Fin n → ℤ) :
    dot (linComb v c) z = ∑ i, c i * dot (v i) z := by
  simp only [dot, linComb, sum_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem pair_basis {n : ℕ} (i : Fin n) (v : Fin n → ℤ) :
    dot (stdBasis i) v = v i := by
  simp [dot, stdBasis, sum_eq, ite_mul]

theorem comb_basis {k n : ℕ} (v : Fin k → Fin n → ℤ) (i : Fin k) :
    linComb v (stdBasis i) = v i := by
  funext t
  exact pair_basis i (fun j => v j t)

theorem add_zero_vec {n : ℕ} (u : Fin n → ℤ) :
    vecAdd u (zeroVec n) = u := by
  funext i
  simp [vecAdd, zeroVec]

theorem sum_prod {k l : ℕ} (p : Fin k → ℤ) (A : Fin k → Fin l → ℤ)
    (q : Fin l → ℤ) :
    (∑ j, (∑ i, p i * A i j) * q j) = ∑ i, p i * (∑ j, A i j * q j) := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

def weights {n r : ℕ} (D : SplitRootDatum n r) (p : Fin r → ℤ) (i : Fin r) : ℤ :=
  finSumInt (fun j => p j * D.adj j i)

def pairings {n r : ℕ} (D : SplitRootDatum n r) (w : Fin n → ℤ) (j : Fin r) : ℤ :=
  dot w (D.coroot j)

theorem weights_comb {n r : ℕ} (D : SplitRootDatum n r) (c : Fin r → ℤ) (i : Fin r) :
    weights D (pairings D (linComb D.root c)) i = D.detC * c i := by
  simp only [weights, pairings, sum_eq, pair_comb, sum_prod]
  simp only [← sum_eq, D.cartan_mul_adj]
  rw [sum_eq]
  simp [mul_ite, mul_comm]

theorem pairings_weights {n r : ℕ} (D : SplitRootDatum n r) (p : Fin r → ℤ) (j : Fin r) :
    pairings D (linComb D.root (weights D p)) j = D.detC * p j := by
  simp only [weights, pairings, sum_eq, pair_comb, sum_prod]
  simp only [← sum_eq, D.adj_mul_cartan]
  rw [sum_eq]
  simp [mul_ite, mul_comm]

theorem char_inj {n r : ℕ} (D : SplitRootDatum n r) (c₁ c₂ : Fin r → ℤ)
    (χ₁ χ₂ : Fin n → ℤ) (h₁ : InAbChar D χ₁) (h₂ : InAbChar D χ₂)
    (h : isogenyCharMap D c₁ χ₁ = isogenyCharMap D c₂ χ₂) : c₁ = c₂ ∧ χ₁ = χ₂ := by
  have hp : pairings D (linComb D.root c₁) = pairings D (linComb D.root c₂) := by
    funext j
    have hj := congrArg (fun x => dot x (D.coroot j)) h
    simpa [isogenyCharMap, pair_add, h₁ j, h₂ j, pairings] using hj
  have hc : c₁ = c₂ := by
    funext i
    have hi := congrArg (fun p => weights D p i) hp
    rw [weights_comb, weights_comb] at hi
    exact mul_left_cancel₀ D.detC_ne_zero hi
  subst c₂
  exact ⟨rfl, funext (fun i => add_left_cancel (congrFun h i))⟩

theorem proj_ab {n r : ℕ} (D : SplitRootDatum n r) (w : Fin n → ℤ) :
    InAbChar D (centerPowerProj D w) := by
  intro j
  change dot (vecSub (vecScale D.detC w) (linComb D.root (weights D (pairings D w)))) _ = 0
  rw [pair_sub, pair_scale]
  change D.detC * pairings D w j - pairings D (linComb D.root (weights D (pairings D w))) j = 0
  rw [pairings_weights, sub_self]

theorem proj_comb {n r : ℕ} (D : SplitRootDatum n r) (c : Fin r → ℤ) :
    centerPowerProj D (linComb D.root c) = zeroVec n := by
  funext t
  change D.detC * linComb D.root c t -
    linComb D.root (weights D (pairings D (linComb D.root c))) t = 0
  simp only [linComb, sum_eq, weights_comb, Finset.mul_sum, mul_assoc, sub_self]

theorem proj_pair {n r : ℕ} (D : SplitRootDatum n r) (w μ : Fin n → ℤ)
    (h : InCenterCochar D μ) : dot (centerPowerProj D w) μ = D.detC * dot w μ := by
  simp [centerPowerProj, pair_sub, pair_scale, pair_comb, show ∀ i, dot (D.root i) μ = 0 from h]

theorem det_split {n r : ℕ} (D : SplitRootDatum n r) (w : Fin n → ℤ) :
    ∃ c χ, InAbChar D χ ∧ vecScale D.detC w = isogenyCharMap D c χ := by
  refine ⟨weights D (pairings D w), centerPowerProj D w, proj_ab D w, ?_⟩
  funext i
  change D.detC * w i = linComb D.root (weights D (pairings D w)) i +
    (D.detC * w i - linComb D.root (weights D (pairings D w)) i)
  omega

theorem abs_split {n r : ℕ} (D : SplitRootDatum n r) (w : Fin n → ℤ) :
    ∃ c χ, InAbChar D χ ∧ vecScale (Int.ofNat D.detC.natAbs) w = isogenyCharMap D c χ := by
  by_cases h : 0 ≤ D.detC
  · have he : Int.ofNat D.detC.natAbs = D.detC := Int.natAbs_of_nonneg h
    rw [he]
    exact det_split D w
  · obtain ⟨c, χ, hχ, he⟩ := det_split D (vecScale (-1) w)
    have hneg : Int.ofNat D.detC.natAbs = -D.detC := by
      rw [← Int.natAbs_neg]
      exact Int.natAbs_of_nonneg (by omega)
    refine ⟨c, χ, hχ, ?_⟩
    rw [← he, hneg]
    funext t
    simp [vecScale]

def dual {n r : ℕ} (D : SplitRootDatum n r) : SplitRootDatum n r where
  root := D.coroot
  coroot := D.root
  detC := D.detC
  detC_ne_zero := D.detC_ne_zero
  adj i j := D.adj j i
  pairing_diag i := (pair_comm _ _).trans (D.pairing_diag i)
  adj_mul_cartan j k := by
    simpa only [pair_comm (D.coroot _) (D.root _), mul_comm, eq_comm (a := j)] using
      D.cartan_mul_adj k j
  cartan_mul_adj i l := by
    simpa only [pair_comm (D.coroot _) (D.root _), mul_comm, eq_comm (a := i)] using
      D.adj_mul_cartan l i

theorem dual_ab {n r : ℕ} (D : SplitRootDatum n r) (μ : Fin n → ℤ) :
    InAbChar (dual D) μ ↔ InCenterCochar D μ := by
  simp only [InAbChar, InCenterCochar, dual]
  exact forall_congr' (fun i => by rw [pair_comm μ])

theorem basis_total {n : ℕ} (i : Fin n) : finSumInt (stdBasis i) = 1 := by
  simp [sum_eq, stdBasis]

theorem gl_cast {k : ℕ} (i : Fin k) (t : Fin (k + 1)) :
    glnRoot (k + 2) i.castSucc t.castSucc = glnRoot (k + 1) i t := rfl

theorem gl_last_cast {k : ℕ} (t : Fin (k + 1)) :
    glnRoot (k + 2) (Fin.last k) t.castSucc = stdBasis (Fin.last k) t := by
  have ht := t.isLt
  have h : t.val ≠ k + 1 := by omega
  simp [glnRoot, stdBasis, Fin.ext_iff, h]

theorem gl_comb_cast {k : ℕ} (c : Fin (k + 1) → ℤ) (t : Fin (k + 1)) :
    linComb (glnRoot (k + 2)) c t.castSucc =
      linComb (glnRoot (k + 1)) (fun i => c i.castSucc) t + c (Fin.last k) * stdBasis (Fin.last k) t := by
  change finSumInt (fun j : Fin (k + 1) => c j * glnRoot (k + 2) j t.castSucc) = _
  rw [finSumInt]
  simp only [gl_cast, gl_last_cast, linComb]
  rfl

theorem gl_comb_last {k : ℕ} (c : Fin (k + 1) → ℤ) :
    linComb (glnRoot (k + 2)) c (Fin.last (k + 1)) = -c (Fin.last k) := by
  have h (i : Fin k) : glnRoot (k + 2) i.castSucc (Fin.last (k + 1)) = 0 := by
    have hi := i.isLt
    have h₁ : k + 1 ≠ i.val := by omega
    have h₂ : k ≠ i.val := by omega
    simp [glnRoot, h₁, h₂]
  have hl : glnRoot (k + 2) (Fin.last k) (Fin.last (k + 1)) = -1 := by
    simp [glnRoot]
  change finSumInt (fun j : Fin (k + 1) => c j * glnRoot (k + 2) j (Fin.last (k + 1))) = _
  rw [finSumInt]
  simp [h, hl, sum_eq]

theorem gl_comb_total (k : ℕ) (c : Fin k → ℤ) :
    finSumInt (linComb (glnRoot (k + 1)) c) = 0 := by
  induction k with
  | zero => simp [sum_eq, linComb]
  | succ k ih =>
    rw [finSumInt]
    simp only [gl_comb_last, gl_comb_cast, sum_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← sum_eq, ih, ← sum_eq, basis_total]
    ring

theorem gl_comb_exists (k : ℕ) (w : Fin (k + 1) → ℤ) (h : finSumInt w = 0) :
    ∃ c : Fin k → ℤ, linComb (glnRoot (k + 1)) c = w := by
  induction k with
  | zero =>
    refine ⟨fun i => i.elim0, funext (Fin.lastCases ?_ (fun i => i.elim0))⟩
    simpa only [linComb, finSumInt, zero_add] using h.symm
  | succ k ih =>
    let a := -w (Fin.last (k + 1))
    let u : Fin (k + 1) → ℤ := fun t => w t.castSucc - a * stdBasis (Fin.last k) t
    have hu : finSumInt u = 0 := by
      rw [finSumInt] at h
      simp only [u, sum_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← sum_eq, ← sum_eq, basis_total]
      simp only [a, mul_one]
      omega
    obtain ⟨c, hc⟩ := ih u hu
    refine ⟨Fin.snoc c a, funext (Fin.lastCases ?_ (fun t => ?_))⟩
    · simp [gl_comb_last, a]
    · rw [gl_comb_cast]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hc]
      simp [u]

theorem gl_comb_inj (k : ℕ) : Function.Injective
    (fun c : Fin k → ℤ => linComb (glnRoot (k + 1)) c) := by
  induction k with
  | zero => exact fun _ _ _ => funext (fun i => i.elim0)
  | succ k ih =>
    intro c d h
    have hl := congrFun h (Fin.last (k + 1))
    simp only [gl_comb_last, neg_inj] at hl
    have hc : (fun i : Fin k => c i.castSucc) = (fun i : Fin k => d i.castSucc) := by
      apply ih
      funext t
      have ht := congrFun h t.castSucc
      simp only [gl_comb_cast, hl] at ht
      exact add_right_cancel ht
    exact funext (Fin.lastCases hl (congrFun hc))

theorem gl_total (k : ℕ) (c : Fin k → ℤ) (m : ℤ) :
    finSumInt (glnIsogenyCharMap (k + 1) c m) = Int.ofNat (k + 1) * m := by
  simp only [glnIsogenyCharMap, vecAdd, vecScale, glnDet, mul_one, sum_eq, Finset.sum_add_distrib]
  rw [← sum_eq, gl_comb_total]
  simp

theorem gl_image (k : ℕ) (w : Fin (k + 1) → ℤ) :
    (∃ (c : Fin k → ℤ) (m : ℤ), w = glnIsogenyCharMap (k + 1) c m) ↔
      (∃ q : ℤ, finSumInt w = Int.ofNat (k + 1) * q) := by
  constructor
  · rintro ⟨c, m, rfl⟩
    exact ⟨m, gl_total k c m⟩
  · rintro ⟨q, hq⟩
    let u := fun t : Fin (k + 1) => w t - q
    have hu : finSumInt u = 0 := by
      simp only [u, sum_eq, Finset.sum_sub_distrib]
      rw [← sum_eq, hq]
      simp
    obtain ⟨c, hc⟩ := gl_comb_exists k u hu
    refine ⟨c, q, ?_⟩
    funext t
    simp [glnIsogenyCharMap, vecAdd, vecScale, glnDet, hc, u]

theorem gl_inj (k : ℕ) (c d : Fin k → ℤ) (m l : ℤ)
    (h : glnIsogenyCharMap (k + 1) c m = glnIsogenyCharMap (k + 1) d l) :
    c = d ∧ m = l := by
  have ht := congrArg (fun w : Fin (k + 1) → ℤ => finSumInt w) h
  simp only [gl_total] at ht
  have hm : m = l := mul_left_cancel₀ (by change ((k + 1 : ℕ) : ℤ) ≠ 0; omega) ht
  subst l
  refine ⟨gl_comb_inj k ?_, rfl⟩
  funext t
  exact add_right_cancel (congrFun h t)

end OMA.Mo320676Helper

open OMA.S_mo_320676 OMA.Mo320676Helper in
theorem OMA.solution : type_of% @OMA.S_mo_320676.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n r D
    refine ⟨char_inj D, ⟨Int.natAbs_pos.mpr D.detC_ne_zero, abs_split D⟩,
      ?_, fun _ => rfl, ?_, ?_, ?_⟩
    · intro i
      rw [isogenyCharMap, add_zero_vec, comb_basis]
    · intro i j
      exact pair_basis i (adCoroot D j)
    · intro i
      exact (pair_basis i (adCoroot D i)).trans (D.pairing_diag i)
    · intro c v
      rw [isogenyCharMap, add_zero_vec, pair_comb]
      simp only [dot, sum_eq, isogenyAdCocharMap]
  · intro n r D
    constructor
    · intro c₁ c₂ μ₁ μ₂ h₁ h₂ h
      exact char_inj (dual D) c₁ c₂ μ₁ μ₂ ((dual_ab D μ₁).mpr h₁)
        ((dual_ab D μ₂).mpr h₂) h
    · intro v
      obtain ⟨c, μ, hμ, h⟩ := abs_split (dual D) v
      exact ⟨c, μ, (dual_ab D μ).mp hμ, h⟩
  · intro n r D
    exact ⟨proj_ab D, proj_comb D, proj_pair D⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ k =>
      refine ⟨gl_inj k, gl_image k, ?_, ?_, ?_⟩
      · intro w
        apply (gl_image k _).mpr
        exact ⟨finSumInt w, by simp only [sum_eq, vecScale, Finset.mul_sum]⟩
      · intro h
        obtain ⟨q, hq⟩ := (gl_image k _).mp h
        rw [basis_total] at hq
        have hd : ((k + 1 : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := ⟨q, hq⟩
        have he := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd)
        omega
      · simp [dot, glnDet, sum_eq]
