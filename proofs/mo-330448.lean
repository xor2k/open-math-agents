import OMAStatements.S_mo_330448
import Mathlib

/-!
Proof for mo-330448: the smallest nonzero Laplacian eigenvalue of the staircase graph `S_n`
(pairs `x < y` in the `n x n` grid) is `4 sin^2(pi / (2n))`.

Idea. Write `c k = cos((2k+1) pi / (2n))` (the first nonconstant eigenvector of the path).
* `u0 (x, y) = c x + c y` is an eigenvector of the Laplacian of `S_n` for `mu = 4 sin^2(pi/(2n))`.
* Lower bound: let `u` be an eigenvector for `t ≠ 0`. Its differences along the edges
  (`dA` along the first coordinate, `dB` along the second) satisfy a linear system whose
  off-diagonal coefficients are all nonpositive (edge Laplacian, simplified with the
  relation that the differences around every unit square sum to zero; at the staircase
  boundary the missing square leaves a coupling of the good sign). The edge differences of
  `-u0` are positive (`A k = c k - c (k+1) > 0`) and solve the same system with `mu`.
  Comparing at an edge where `|difference of u| / (difference of -u0)` is largest gives
  `mu ≤ t` (a discrete maximum principle).
-/

namespace OMA.P330448

open Matrix Finset OMA.S_mo_330448

/-- The vertex type of the staircase graph. -/
abbrev V (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- Extension of a function on the vertices to all pairs of naturals (zero outside). -/
noncomputable def ext {n : ℕ} (v : V n → ℝ) (x y : ℕ) : ℝ :=
  if h : x < y ∧ y < n then v ⟨(⟨x, lt_trans h.1 h.2⟩, ⟨y, h.2⟩), Fin.mk_lt_mk.mpr h.1⟩ else 0

lemma ext_mk {n : ℕ} (v : V n → ℝ) (x y : ℕ) (hx : x < y) (hy : y < n) :
    ext v x y = v ⟨(⟨x, lt_trans hx hy⟩, ⟨y, hy⟩), Fin.mk_lt_mk.mpr hx⟩ := by
  unfold ext
  rw [dif_pos ⟨hx, hy⟩]

lemma sum_pt {n : ℕ} [Fintype (V n)] (v : V n → ℝ) (c : ℝ) (P : V n → Prop) [DecidablePred P]
    (a b : ℕ) (hP : ∀ q : V n, P q ↔ ((q.1.1 : ℕ) = a ∧ (q.1.2 : ℕ) = b)) :
    ∑ q : V n, (if P q then c - v q else 0) = if a < b ∧ b < n then c - ext v a b else 0 := by
  by_cases h : a < b ∧ b < n
  · rw [if_pos h, ext_mk v a b h.1 h.2]
    rw [Finset.sum_eq_single (⟨(⟨a, lt_trans h.1 h.2⟩, ⟨b, h.2⟩), Fin.mk_lt_mk.mpr h.1⟩ : V n)]
    · rw [if_pos ((hP _).mpr ⟨rfl, rfl⟩)]
    · intro q _ hq
      rw [if_neg]
      intro hq'
      obtain ⟨h1, h2⟩ := (hP q).mp hq'
      exact hq (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg]
    intro hq'
    obtain ⟨h1, h2⟩ := (hP q).mp hq'
    have h3 : (q.1.1 : ℕ) < (q.1.2 : ℕ) := Fin.lt_def.mp q.2
    have h4 := q.1.2.isLt
    exact h ⟨by omega, by omega⟩

lemma adj_iff {n : ℕ} (p q : V n) : (staircase n).Adj p q ↔
    (((q.1.1 : ℕ) + 1 = p.1.1 ∧ (q.1.2 : ℕ) = p.1.2) ∨
     ((q.1.1 : ℕ) = p.1.1 + 1 ∧ (q.1.2 : ℕ) = p.1.2) ∨
     ((q.1.1 : ℕ) = p.1.1 ∧ (q.1.2 : ℕ) + 1 = p.1.2) ∨
     ((q.1.1 : ℕ) = p.1.1 ∧ (q.1.2 : ℕ) = p.1.2 + 1)) := by
  show ((SimpleGraph.pathGraph n) □ (SimpleGraph.pathGraph n)).Adj p.1 q.1 ↔ _
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  simp only [Fin.ext_iff]
  omega

lemma lap_sum {n : ℕ} [Fintype (V n)] [DecidableEq (V n)] [DecidableRel (staircase n).Adj]
    (v : V n → ℝ) (p : V n) :
    ((staircase n).lapMatrix ℝ *ᵥ v) p =
      ∑ q : V n, (if (staircase n).Adj p q then v p - v q else 0) := by
  have h1 : ((staircase n).degree p : ℝ) * v p = ∑ _q ∈ (staircase n).neighborFinset p, v p := by
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  rw [SimpleGraph.lapMatrix_mulVec_apply, h1, ← Finset.sum_sub_distrib,
    SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]

lemma lap_apply {n : ℕ} [Fintype (V n)] [DecidableEq (V n)] [DecidableRel (staircase n).Adj]
    (v : V n → ℝ) (x y : ℕ) (hx : x < y) (hy : y < n) :
    ((staircase n).lapMatrix ℝ *ᵥ v) ⟨(⟨x, lt_trans hx hy⟩, ⟨y, hy⟩), Fin.mk_lt_mk.mpr hx⟩ =
      (if 1 ≤ x then ext v x y - ext v (x - 1) y else 0)
      + (if x + 1 < y then ext v x y - ext v (x + 1) y else 0)
      + (if x + 1 < y then ext v x y - ext v x (y - 1) else 0)
      + (if y + 1 < n then ext v x y - ext v x (y + 1) else 0) := by
  have hvp := ext_mk v x y hx hy
  generalize hp : (⟨(⟨x, lt_trans hx hy⟩, ⟨y, hy⟩), Fin.mk_lt_mk.mpr hx⟩ : V n) = p at hvp ⊢
  have hp1 : (p.1.1 : ℕ) = x := by rw [← hp]
  have hp2 : (p.1.2 : ℕ) = y := by rw [← hp]
  rw [lap_sum, hvp]
  have hsplit : ∀ q : V n, (if (staircase n).Adj p q then v p - v q else 0) =
      (if ((q.1.1 : ℕ) + 1 = x ∧ (q.1.2 : ℕ) = y) then v p - v q else 0)
      + (if ((q.1.1 : ℕ) = x + 1 ∧ (q.1.2 : ℕ) = y) then v p - v q else 0)
      + (if ((q.1.1 : ℕ) = x ∧ (q.1.2 : ℕ) + 1 = y) then v p - v q else 0)
      + (if ((q.1.1 : ℕ) = x ∧ (q.1.2 : ℕ) = y + 1) then v p - v q else 0) := by
    intro q
    have hA := adj_iff p q
    rw [hp1, hp2] at hA
    rw [if_congr hA rfl rfl]
    split_ifs <;> first | (exfalso; omega) | simp
  simp only [hsplit, Finset.sum_add_distrib]
  have s1 : ∑ q : V n, (if ((q.1.1 : ℕ) + 1 = x ∧ (q.1.2 : ℕ) = y) then v p - v q else 0) =
      (if 1 ≤ x then v p - ext v (x - 1) y else 0) := by
    by_cases h : 1 ≤ x
    · rw [sum_pt v (v p) _ (x - 1) y (fun q => by omega), if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro q _
      rw [if_neg]
      omega
  have s2 : ∑ q : V n, (if ((q.1.1 : ℕ) = x + 1 ∧ (q.1.2 : ℕ) = y) then v p - v q else 0) =
      (if x + 1 < y then v p - ext v (x + 1) y else 0) := by
    rw [sum_pt v (v p) _ (x + 1) y (fun q => Iff.rfl)]
    exact if_congr (and_iff_left hy) rfl rfl
  have s3 : ∑ q : V n, (if ((q.1.1 : ℕ) = x ∧ (q.1.2 : ℕ) + 1 = y) then v p - v q else 0) =
      (if x + 1 < y then v p - ext v x (y - 1) else 0) := by
    rw [sum_pt v (v p) _ x (y - 1) (fun q => by omega)]
    exact if_congr (by omega) rfl rfl
  have s4 : ∑ q : V n, (if ((q.1.1 : ℕ) = x ∧ (q.1.2 : ℕ) = y + 1) then v p - v q else 0) =
      (if y + 1 < n then v p - ext v x (y + 1) else 0) := by
    rw [sum_pt v (v p) _ x (y + 1) (fun q => Iff.rfl)]
    exact if_congr (by omega) rfl rfl
  rw [s1, s2, s3, s4]

/-- The eigenvalue equation on the staircase, written for functions on pairs of naturals. -/
def IsEig (n : ℕ) (t : ℝ) (U : ℕ → ℕ → ℝ) : Prop :=
  ∀ x y, x < y → y < n → t * U x y =
      (if 1 ≤ x then U x y - U (x - 1) y else 0)
      + (if x + 1 < y then U x y - U (x + 1) y else 0)
      + (if x + 1 < y then U x y - U x (y - 1) else 0)
      + (if y + 1 < n then U x y - U x (y + 1) else 0)

lemma isEig_of {n : ℕ} [Fintype (V n)] [DecidableEq (V n)] [DecidableRel (staircase n).Adj]
    (v : V n → ℝ) (t : ℝ) (hv : (staircase n).lapMatrix ℝ *ᵥ v = t • v) : IsEig n t (ext v) := by
  intro x y hx hy
  have h := congrFun hv ⟨(⟨x, lt_trans hx hy⟩, ⟨y, hy⟩), Fin.mk_lt_mk.mpr hx⟩
  rw [lap_apply v x y hx hy, Pi.smul_apply, smul_eq_mul, ← ext_mk v x y hx hy] at h
  exact h.symm

/-- Difference along the first coordinate. -/
def dA (U : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ := U (x + 1) y - U x y

/-- Difference along the second coordinate. -/
def dB (U : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ := U x (y + 1) - U x y

lemma edgeA {n : ℕ} {t : ℝ} {U : ℕ → ℕ → ℝ} (hE : IsEig n t U) (x z : ℕ)
    (hx : x + 1 < z + 1) (hz : z + 1 < n) :
    t * dA U x (z + 1) = 2 * dA U x (z + 1)
      - (if x + 1 + 1 < z + 1 then dA U (x + 1) (z + 1) else dB U x z)
      - (if 1 ≤ x then dA U (x - 1) (z + 1) else 0)
      + (if z + 1 + 1 < n then dA U x (z + 1) - dA U x (z + 1 + 1) else 0)
      + (if x + 1 + 1 < z + 1 then dA U x (z + 1) - dA U x z else 0) := by
  have h1 := hE (x + 1) (z + 1) hx hz
  have h2 := hE x (z + 1) (by omega) hz
  rcases x with _ | x
  · simp only [dA, dB, Nat.add_sub_cancel] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> first | linarith | (exfalso; omega)
  · simp only [dA, dB, Nat.add_sub_cancel] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> first | linarith | (exfalso; omega)

lemma edgeB {n : ℕ} {t : ℝ} {U : ℕ → ℕ → ℝ} (hE : IsEig n t U) (x z : ℕ)
    (hx : x < z + 1) (hz : z + 1 + 1 < n) :
    t * dB U x (z + 1) = 2 * dB U x (z + 1)
      - (if z + 1 + 1 + 1 < n then dB U x (z + 1 + 1) else 0)
      - (if x + 1 < z + 1 then dB U x z else dA U x (z + 1 + 1))
      + (if 1 ≤ x then dB U x (z + 1) - dB U (x - 1) (z + 1) else 0)
      + (if x + 1 < z + 1 then dB U x (z + 1) - dB U (x + 1) (z + 1) else 0) := by
  have h1 := hE x (z + 1 + 1) (by omega) hz
  have h2 := hE x (z + 1) hx (by omega)
  rcases x with _ | x
  · simp only [dA, dB, Nat.add_sub_cancel] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> first | linarith | (exfalso; omega)
  · simp only [dA, dB, Nat.add_sub_cancel] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> first | linarith | (exfalso; omega)

/-- The comparison step of the maximum principle, at an edge where the ratio is largest. -/
lemma core (t μ a m φ P Q φP φQ R1 R2 : ℝ)
    (heq : t * a = 2 * a - P - Q + R1 + R2) (hφ : μ * φ = 2 * φ - φP - φQ)
    (ha : |a| = m * φ) (hP : |P| ≤ m * φP) (hQ : |Q| ≤ m * φQ)
    (hR1 : R1 = 0 ∨ ∃ r, R1 = a - r ∧ |r| ≤ m * φ)
    (hR2 : R2 = 0 ∨ ∃ r, R2 = a - r ∧ |r| ≤ m * φ) : μ * |a| ≤ t * |a| := by
  have h2 : m * (μ * φ) = 2 * (m * φ) - m * φP - m * φQ := by rw [hφ]; ring
  have hP' := abs_le.mp hP
  have hQ' := abs_le.mp hQ
  have e0 : μ * |a| = m * (μ * φ) := by rw [ha]; ring
  rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
  · have e1 : 0 ≤ R1 := by
      rcases hR1 with h0 | ⟨r, hr, hb⟩
      · rw [h0]
      · have := abs_le.mp hb
        rw [hr]; linarith
    have e2 : 0 ≤ R2 := by
      rcases hR2 with h0 | ⟨r, hr, hb⟩
      · rw [h0]
      · have := abs_le.mp hb
        rw [hr]; linarith
    have e3 : t * |a| = t * a := by rw [h]
    linarith
  · have e1 : R1 ≤ 0 := by
      rcases hR1 with h0 | ⟨r, hr, hb⟩
      · rw [h0]
      · have := abs_le.mp hb
        rw [hr]; linarith
    have e2 : R2 ≤ 0 := by
      rcases hR2 with h0 | ⟨r, hr, hb⟩
      · rw [h0]
      · have := abs_le.mp hb
        rw [hr]; linarith
    have e3 : t * |a| = -(t * a) := by rw [h]; ring
    linarith

/-- The angle `pi / (2n)`. -/
noncomputable def th (n : ℕ) : ℝ := Real.pi / (2 * (n : ℝ))

/-- `c k = cos((2k+1) pi / (2n))`. -/
noncomputable def c (n k : ℕ) : ℝ := Real.cos ((2 * (k : ℝ) + 1) * th n)

/-- The claimed eigenvalue. -/
noncomputable def mu (n : ℕ) : ℝ := 4 * Real.sin (th n) ^ 2

/-- The (positive) weights. -/
noncomputable def A (n k : ℕ) : ℝ := c n k - c n (k + 1)

lemma c_zero (n : ℕ) : mu n * c n 0 = c n 0 - c n (0 + 1) := by
  unfold mu c
  have h := Real.sin_sq_add_cos_sq (th n)
  have e0 : (2 * ((0 : ℕ) : ℝ) + 1) * th n = th n := by push_cast; ring
  have e1 : (2 * ((0 + 1 : ℕ) : ℝ) + 1) * th n = 3 * th n := by push_cast; ring
  rw [e0, e1, Real.cos_three_mul]
  linear_combination (4 * Real.cos (th n)) * h

lemma c_rec (n k : ℕ) : mu n * c n (k + 1) = 2 * c n (k + 1) - c n k - c n (k + 1 + 1) := by
  unfold mu c
  have h := Real.sin_sq_add_cos_sq (th n)
  have e0 : (2 * (k : ℝ) + 1) * th n = (2 * ((k + 1 : ℕ) : ℝ) + 1) * th n - 2 * th n := by
    push_cast; ring
  have e2 : (2 * ((k + 1 + 1 : ℕ) : ℝ) + 1) * th n
      = (2 * ((k + 1 : ℕ) : ℝ) + 1) * th n + 2 * th n := by
    push_cast; ring
  rw [e0, e2, Real.cos_sub, Real.cos_add, Real.cos_two_mul]
  linear_combination (4 * Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * th n)) * h

lemma c_last (m : ℕ) : c (m + 1) (m + 1) = c (m + 1) m := by
  unfold c th
  have hm : (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have e1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * (Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))
      = Real.pi / (2 * ((m + 1 : ℕ) : ℝ)) + Real.pi := by
    field_simp
    ring
  have e2 : (2 * (m : ℝ) + 1) * (Real.pi / (2 * ((m + 1 : ℕ) : ℝ)))
      = Real.pi - Real.pi / (2 * ((m + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp
    ring
  rw [e1, e2, Real.cos_add_pi, Real.cos_pi_sub]

lemma th_pos {n : ℕ} (hn : 1 ≤ n) : 0 < th n := by
  unfold th
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma A_pos {n k : ℕ} (hk : k + 1 < n) : 0 < A n k := by
  unfold A c
  have hth := th_pos (n := n) (by omega)
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk' : (k : ℝ) + 2 ≤ n := by exact_mod_cast hk
  rw [sub_pos]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · positivity
  · have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 2 * (n : ℝ) := by push_cast; linarith
    calc (2 * ((k + 1 : ℕ) : ℝ) + 1) * th n ≤ (2 * (n : ℝ)) * th n :=
          mul_le_mul_of_nonneg_right h1 hth.le
      _ = Real.pi := by unfold th; field_simp
  · apply mul_lt_mul_of_pos_right _ hth
    push_cast; linarith

lemma A_zero (n : ℕ) : mu n * A n 0 = 2 * A n 0 - A n (0 + 1) := by
  unfold A
  linarith [c_zero n, c_rec n 0]

lemma A_rec (n k : ℕ) : mu n * A n (k + 1) = 2 * A n (k + 1) - A n (k + 1 + 1) - A n k := by
  unfold A
  linarith [c_rec n k, c_rec n (k + 1)]

lemma A_last (m : ℕ) : A (m + 1) m = 0 := by
  unfold A
  rw [c_last]; ring

lemma A_eq (n x : ℕ) :
    mu n * A n x = 2 * A n x - A n (x + 1) - (if 1 ≤ x then A n (x - 1) else 0) := by
  rcases x with _ | x
  · rw [if_neg (by omega), sub_zero]
    exact A_zero n
  · rw [if_pos (by omega), Nat.add_sub_cancel]
    exact A_rec n x

lemma cx_eq (n x : ℕ) :
    mu n * c n x = (if 1 ≤ x then c n x - c n (x - 1) else 0) + (c n x - c n (x + 1)) := by
  rcases x with _ | x
  · rw [if_neg (by omega), zero_add]
    exact c_zero n
  · rw [if_pos (by omega), Nat.add_sub_cancel]
    linarith [c_rec n x]

lemma cy_eq (n z : ℕ) (hz : z + 1 < n) :
    mu n * c n (z + 1) = (c n (z + 1) - c n z)
      + (if z + 1 + 1 < n then c n (z + 1) - c n (z + 1 + 1) else 0) := by
  split_ifs with h
  · linarith [c_rec n z]
  · have hn : n = z + 1 + 1 := by omega
    subst hn
    linarith [c_rec (z + 1 + 1) z, c_last (z + 1)]

lemma eig_c (n : ℕ) : IsEig n (mu n) (fun x y => c n x + c n y) := by
  intro x y hx hy
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  have h1 := cx_eq n x
  have h2 := cy_eq n z hy
  simp only [Nat.add_sub_cancel]
  by_cases hxz : x + 1 < z + 1
  · rw [if_pos hxz, if_pos hxz]
    split_ifs at h1 h2 ⊢ <;> linarith
  · have hxz' : x = z := by omega
    subst hxz'
    rw [if_neg hxz, if_neg hxz]
    split_ifs at h1 h2 ⊢ <;> linarith

lemma mu_ne (n : ℕ) (hn : 1 ≤ n) : mu n ≠ 0 := by
  have hth := th_pos hn
  have hlt : th n < Real.pi := by
    unfold th
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hth hlt
  unfold mu
  positivity

lemma grad_zero {n : ℕ} {t : ℝ} {U : ℕ → ℕ → ℝ} (hE : IsEig n t U)
    (hA0 : ∀ x y, x + 1 < y → y < n → dA U x y = 0)
    (hB0 : ∀ x y, x < y → y + 1 < n → dB U x y = 0) :
    ∀ x y, x < y → y < n → t * U x y = 0 := by
  intro x y hx hy
  rw [hE x y hx hy]
  have e1 : (if 1 ≤ x then U x y - U (x - 1) y else 0) = 0 := by
    split_ifs with h
    · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      have := hA0 x' y hx hy
      simp only [dA, Nat.add_sub_cancel] at this ⊢
      linarith
    · rfl
  have e2 : (if x + 1 < y then U x y - U (x + 1) y else 0) = 0 := by
    split_ifs with h
    · have := hA0 x y h hy
      simp only [dA] at this
      linarith
    · rfl
  have e3 : (if x + 1 < y then U x y - U x (y - 1) else 0) = 0 := by
    split_ifs with h
    · obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      have := hB0 x z (by omega) hy
      simp only [dB, Nat.add_sub_cancel] at this ⊢
      linarith
    · rfl
  have e4 : (if y + 1 < n then U x y - U x (y + 1) else 0) = 0 := by
    split_ifs with h
    · have := hB0 x y hx h
      simp only [dB] at this
      linarith
    · rfl
  rw [e1, e2, e3, e4]
  ring

/-- The lower bound: every nonzero eigenvalue is at least `mu n`. -/
lemma lower {n : ℕ} (hn : 3 ≤ n) {t : ℝ} {U : ℕ → ℕ → ℝ} (hE : IsEig n t U) (ht : t ≠ 0)
    (hU : ∃ x y, x < y ∧ y < n ∧ U x y ≠ 0) : mu n ≤ t := by
  classical
  let E : Finset (Bool × ℕ × ℕ) :=
    ((Finset.univ : Finset Bool) ×ˢ (Finset.range n ×ˢ Finset.range n)).filter
      (fun e => (e.1 = true ∧ e.2.1 + 1 < e.2.2) ∨ (e.1 = false ∧ e.2.1 < e.2.2 ∧ e.2.2 + 1 < n))
  let w : Bool × ℕ × ℕ → ℝ := fun e => cond e.1 (dA U e.2.1 e.2.2) (dB U e.2.1 e.2.2)
  let φ : Bool × ℕ × ℕ → ℝ := fun e => cond e.1 (A n e.2.1) (A n e.2.2)
  have memA : ∀ x y, x + 1 < y → y < n → (true, x, y) ∈ E := by
    intro x y h1 h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by show x < n; omega),
        Finset.mem_range.mpr h2⟩⟩, Or.inl ⟨rfl, h1⟩⟩
  have memB : ∀ x y, x < y → y + 1 < n → (false, x, y) ∈ E := by
    intro x y h1 h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by show x < n; omega),
        Finset.mem_range.mpr (by show y < n; omega)⟩⟩, Or.inr ⟨rfl, h1, h2⟩⟩
  obtain ⟨⟨d, x, y⟩, he0, hmax⟩ := Finset.exists_max_image E (fun e => |w e| / φ e)
    ⟨(true, 0, 2), memA 0 2 (by omega) (by omega)⟩
  obtain ⟨m, hm⟩ : ∃ m, m = |w (d, x, y)| / φ (d, x, y) := ⟨_, rfl⟩
  have hmax' : ∀ e ∈ E, |w e| / φ e ≤ m := by
    intro e he
    rw [hm]
    exact hmax e he
  have hA : ∀ x y, x + 1 < y → y < n → |dA U x y| ≤ m * A n x := by
    intro x y h1 h2
    have h3 : |dA U x y| / A n x ≤ m := hmax' _ (memA x y h1 h2)
    exact (div_le_iff₀ (A_pos (by omega))).mp h3
  have hB : ∀ x y, x < y → y + 1 < n → |dB U x y| ≤ m * A n y := by
    intro x y h1 h2
    have h3 : |dB U x y| / A n y ≤ m := hmax' _ (memB x y h1 h2)
    exact (div_le_iff₀ (A_pos h2)).mp h3
  have hval := (Finset.mem_filter.mp he0).2
  -- the comparison at the maximal edge
  have key : ∃ a φ0 : ℝ, 0 < φ0 ∧ m = |a| / φ0 ∧ mu n * |a| ≤ t * |a| := by
    cases d with
    | true =>
      have hv : x + 1 < y := by
        rcases hval with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (by simp)
      have hy : y < n := by
        have := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp he0).1).2).2
        exact Finset.mem_range.mp this
      obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      have hφ0 : 0 < A n x := A_pos (by omega)
      have hm' : m = |dA U x (z + 1)| / A n x := hm
      refine ⟨dA U x (z + 1), A n x, hφ0, hm', ?_⟩
      have ha : |dA U x (z + 1)| = m * A n x := by
        rw [hm']; field_simp
      refine core t (mu n) _ m (A n x) _ _ (A n (x + 1)) (if 1 ≤ x then A n (x - 1) else 0) _ _
        (edgeA hE x z hv hy) (A_eq n x) ha ?_ ?_ ?_ ?_
      · split_ifs with h
        · exact hA (x + 1) (z + 1) h hy
        · have hxz : z = x + 1 := by omega
          subst hxz
          exact hB x (x + 1) (by omega) hy
      · split_ifs with h
        · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          exact hA x' (z + 1) (by omega) hy
        · simp
      · split_ifs with h
        · right
          exact ⟨_, rfl, hA x (z + 1 + 1) (by omega) h⟩
        · left; rfl
      · split_ifs with h
        · right
          exact ⟨_, rfl, hA x z (by omega) (by omega)⟩
        · left; rfl
    | false =>
      have hv : x < y ∧ y + 1 < n := by
        rcases hval with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (by simp)
        · exact h
      obtain ⟨hx, hy⟩ := hv
      obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      have hφ0 : 0 < A n (z + 1) := A_pos hy
      have hm' : m = |dB U x (z + 1)| / A n (z + 1) := hm
      refine ⟨dB U x (z + 1), A n (z + 1), hφ0, hm', ?_⟩
      have ha : |dB U x (z + 1)| = m * A n (z + 1) := by
        rw [hm']; field_simp
      refine core t (mu n) _ m (A n (z + 1)) _ _ (A n (z + 1 + 1)) (A n z) _ _
        (edgeB hE x z hx hy) (A_rec n z) ha ?_ ?_ ?_ ?_
      · split_ifs with h
        · exact hB x (z + 1 + 1) (by omega) h
        · have hn' : n = z + 1 + 1 + 1 := by omega
          subst hn'
          rw [A_last, mul_zero, abs_zero]
      · split_ifs with h
        · exact hB x z (by omega) (by omega)
        · have hxz : x = z := by omega
          subst hxz
          exact hA x (x + 1 + 1) (by omega) hy
      · split_ifs with h
        · right
          exact ⟨_, rfl, hB (x - 1) (z + 1) (by omega) hy⟩
        · left; rfl
      · split_ifs with h
        · right
          exact ⟨_, rfl, hB (x + 1) (z + 1) h hy⟩
        · left; rfl
  obtain ⟨a, φ0, hφ0, hma, hle⟩ := key
  by_cases ha0 : |a| = 0
  · -- all edge differences vanish, so `t * U = 0` on the staircase
    exfalso
    have hm0 : m = 0 := by rw [hma, ha0, zero_div]
    have hA0 : ∀ x y, x + 1 < y → y < n → dA U x y = 0 := by
      intro x y h1 h2
      have := hA x y h1 h2
      rw [hm0, zero_mul] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    have hB0 : ∀ x y, x < y → y + 1 < n → dB U x y = 0 := by
      intro x y h1 h2
      have := hB x y h1 h2
      rw [hm0, zero_mul] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    obtain ⟨x0, y0, h1, h2, h3⟩ := hU
    have := grad_zero hE hA0 hB0 x0 y0 h1 h2
    rcases mul_eq_zero.mp this with h | h
    · exact ht h
    · exact h3 h
  · have hpos : 0 < |a| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ha0)
    exact le_of_mul_le_mul_right hle hpos

end OMA.P330448

theorem OMA.solution : type_of% @OMA.S_mo_330448.main := by
  intro n hn
  classical
  refine ⟨⟨OMA.P330448.mu_ne n (by omega),
    fun p => OMA.P330448.c n p.1.1 + OMA.P330448.c n p.1.2, ?_, ?_⟩, ?_⟩
  · intro h0
    have h1 : OMA.P330448.c n 0 + OMA.P330448.c n 1 = 0 :=
      congrFun h0 ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩
    have h2 : OMA.P330448.c n 0 + OMA.P330448.c n (1 + 1) = 0 :=
      congrFun h0 ⟨(⟨0, by omega⟩, ⟨1 + 1, by omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩
    have h3 := OMA.P330448.A_pos (n := n) (k := 1) (by omega)
    unfold OMA.P330448.A at h3
    linarith
  · funext p
    obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hp⟩ := p
    have hxy : x < y := Fin.mk_lt_mk.mp hp
    have hl := OMA.P330448.lap_apply
      (fun p : OMA.P330448.V n => OMA.P330448.c n p.1.1 + OMA.P330448.c n p.1.2) x y hxy hy
    have key : ∀ a b, a < b → b < n →
        OMA.P330448.ext (fun p : OMA.P330448.V n => OMA.P330448.c n p.1.1 + OMA.P330448.c n p.1.2)
          a b = OMA.P330448.c n a + OMA.P330448.c n b :=
      fun a b ha hb => by rw [OMA.P330448.ext_mk _ a b ha hb]
    have he := OMA.P330448.eig_c n x y hxy hy
    refine hl.trans ?_
    show _ = OMA.P330448.mu n * (OMA.P330448.c n x + OMA.P330448.c n y)
    rw [he]
    congr 1
    · congr 1
      · congr 1
        · split_ifs with h
          · rw [key x y hxy hy, key (x - 1) y (by omega) hy]
          · rfl
        · split_ifs with h
          · rw [key x y hxy hy, key (x + 1) y h hy]
          · rfl
      · split_ifs with h
        · rw [key x y hxy hy, key x (y - 1) (by omega) (by omega)]
        · rfl
    · split_ifs with h
      · rw [key x y hxy hy, key x (y + 1) (by omega) h]
      · rfl
  · rintro t ⟨ht, v, hv0, hv⟩
    have hE := OMA.P330448.isEig_of v t hv
    refine OMA.P330448.lower hn hE ht ?_
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hv0
    refine ⟨p.1.1, p.1.2, Fin.lt_def.mp p.2, p.1.2.isLt, ?_⟩
    have e : OMA.P330448.ext v p.1.1 p.1.2 = v p :=
      OMA.P330448.ext_mk v _ _ (Fin.lt_def.mp p.2) p.1.2.isLt
    rw [e]
    exact hp
