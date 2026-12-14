import OMAStatements.S_mo_216368
import Mathlib

open Matrix OMA.S_mo_216368

namespace ConeProof

section Matrices

variable {R : Type} [Ring R] [StarRing R] {n : ℕ}

abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def PD (r : R →+ ℝ) (X : M n R) :=
  X.IsHermitian ∧ ∀ v : Fin n → R, v ≠ 0 → 0 < r (star v ⬝ᵥ (X *ᵥ v))

lemma pull (A X : M n R) (v : Fin n → R) :
    star v ⬝ᵥ ((A * X * Aᴴ) *ᵥ v) =
    star (Aᴴ *ᵥ v) ⬝ᵥ (X *ᵥ (Aᴴ *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
    conjTranspose_conjTranspose]

lemma forward (r : R →+ ℝ) (g : (M n R)ˣ) (X : M n R) (h : PD r X) :
    PD r (g.val * X * g.valᴴ) := by
  refine ⟨?_, fun v hv => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, h.1.eq, conjTranspose_conjTranspose, mul_assoc]
  rw [pull]
  apply h.2
  intro he
  have hh := congrArg (fun w => (g⁻¹).valᴴ *ᵥ w) he
  rw [mulVec_mulVec, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one, one_mulVec,
    mulVec_zero] at hh
  exact hv hh

lemma action (r : R →+ ℝ) (g : (M n R)ˣ) (X : M n R) :
    PD r X ↔ PD r (g.val * X * g.valᴴ) := by
  refine ⟨forward r g X, fun h => ?_⟩
  have h' := forward r g⁻¹ _ h
  rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, ← conjTranspose_mul,
    Units.inv_mul, conjTranspose_one, mul_one] at h'
  exact h'

variable (r : R →+ ℝ) (hr : ∀ a : R, a ≠ 0 → 0 < r (star a * a))

include hr in
lemma positive (v : Fin n → R) (hv : v ≠ 0) : 0 < r (star v ⬝ᵥ v) := by
  rw [dotProduct, map_sum]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, hr _ hi⟩
  change 0 ≤ r (star (v j) * v j)
  by_cases h : v j = 0
  · simp [h]
  exact (hr _ h).le

include hr in
lemma test (A : M n R) : PD r (1 + A * Aᴴ) := by
  refine ⟨?_, fun v hv => ?_⟩
  · simp [IsHermitian]
  have h : 0 ≤ r (star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v)) := by
    by_cases hz : Aᴴ *ᵥ v = 0
    · simp [hz]
    exact (positive r hr _ hz).le
  have e := pull A 1 v
  rw [mul_one, one_mulVec] at e
  rw [add_mulVec, one_mulVec, dotProduct_add, e, map_add]
  exact add_pos_of_pos_of_nonneg (positive r hr _ hv) h

def twist (b : Bool) (X : M n R) := if b then Xᵀ else X

omit [StarRing R] in
lemma twist_add (b : Bool) (X Y : M n R) :
    twist b (X + Y) = twist b X + twist b Y := by
  cases b <;> simp [twist]

include hr in
lemma kernel (b : Bool) (g : (M n R)ˣ)
    (hg : ∀ X, PD r X → g.val * X * g.valᴴ = twist b X) :
    ∃ c : R, g.val = c • (1 : M n R) ∧ c * star c = 1 ∧
      (2 ≤ n → ∀ q : R, c * q = (if b then star q else q) * c) := by
  have h1 : g.val * g.valᴴ = 1 := by
    have h := hg _ (test r hr (0 : M n R))
    cases b <;> simpa [twist] using h
  have hi : g.valᴴ = (g⁻¹).val := by
    calc
      _ = (g⁻¹).val * (g.val * g.valᴴ) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [h1, mul_one]
  have hc (A : M n R) : g.val * (A * Aᴴ) = twist b (A * Aᴴ) * g.val := by
    have h := congrArg (fun Z => Z * g.val) (hg _ (test r hr A))
    have ht : twist b (1 : M n R) = 1 := by cases b <;> simp [twist]
    simp only [hi, mul_assoc, Units.inv_mul, mul_one, twist_add, ht, mul_add,
      add_mul, one_mul, add_right_inj] at h
    simpa only [mul_assoc] using h
  have hs (A : M n R) : g.val * (A + Aᴴ) = twist b (A + Aᴴ) * g.val := by
    have h := hc (1 + A)
    rw [show (1 + A) * (1 + A)ᴴ = 1 + (A + Aᴴ) + A * Aᴴ by
      simp only [conjTranspose_add, conjTranspose_one, add_mul, mul_add, one_mul, mul_one]
      abel] at h
    have ht : twist b (1 : M n R) = 1 := by cases b <;> simp [twist]
    rw [twist_add, twist_add, ht, mul_add, mul_add, add_mul, add_mul, hc A, mul_one,
      one_mul, add_left_inj, add_right_inj] at h
    exact h
  have hd (i j : Fin n) (hij : i ≠ j) : g.val i j = 0 := by
    have h := hc (single j j 1)
    have ht : twist b (single j j (1 : R)) = single j j 1 := by
      cases b <;> simp [twist]
    rw [conjTranspose_single, star_one, single_mul_single_same, mul_one, ht] at h
    have e := congrArg (fun Z => Z i j) h
    simpa [single_mul_apply_of_ne _ _ _ _ _ hij] using e
  have hp (i j : Fin n) (hij : i ≠ j) (q : R) :
      g.val i i * q = (if b then star q else q) * g.val j j := by
    have h := hs (single i j q)
    rw [conjTranspose_single] at h
    have e := congrArg (fun Z => Z i j) h
    cases b <;> simpa [twist, mul_add, add_mul, mul_single_apply_of_ne _ _ _ _ _ hij.symm,
      single_mul_apply_of_ne _ _ _ _ _ hij] using e
  by_cases hn : n = 0
  · subst n
    exact ⟨1, Subsingleton.elim _ _, by simp, by omega⟩
  let k : Fin n := ⟨0, by omega⟩
  let c := g.val k k
  have he (i : Fin n) : g.val i i = c := by
    by_cases h : i = k
    · subst i
      rfl
    simpa [c] using hp i k h 1
  refine ⟨c, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst i
      simp [he]
    simp [hd i j h, h]
  · have e := congrArg (fun Z => Z k k) h1
    change (g.val * g.valᴴ) k k = (1 : M n R) k k at e
    rw [Matrix.mul_apply, Finset.sum_eq_single k] at e
    · simpa [c] using e
    · intro j _ hj
      rw [hd _ _ hj.symm, zero_mul]
    · simp
  · intro hn' q
    let l : Fin n := ⟨1, by omega⟩
    have hkl : k ≠ l := by simp [k, l, Fin.ext_iff]
    simpa only [he] using hp k l hkl q

end Matrices

variable {n : ℕ}

lemma realPD (X : M n ℝ) : X.PosDef ↔ PD (AddMonoidHom.id ℝ) X := by
  rw [posDef_iff_dotProduct_mulVec]
  exact and_congr_right fun _ => ⟨fun h v hv => h hv, fun h {_} hv => h _ hv⟩

lemma realAction (g : (M n ℝ)ˣ) (X : M n ℝ) :
    X.PosDef ↔ (g.val * X * g.valᵀ).PosDef := by
  rw [realPD, realPD, ← conjTranspose_eq_transpose_of_trivial]
  exact action _ _ _

lemma realKernel (g : (M n ℝ)ˣ) :
    (∀ X : M n ℝ, X.PosDef → g.val * X * g.valᵀ = X) ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have hr : ∀ a : ℝ, a ≠ 0 → 0 < (AddMonoidHom.id ℝ) (star a * a) := by
      intro a ha
      simpa [sq] using sq_pos_of_ne_zero ha
    obtain ⟨c, hc, he, _⟩ := kernel _ hr false g (fun X hX => by
      rw [conjTranspose_eq_transpose_of_trivial]
      exact h X ((realPD X).mpr hX))
    rw [star_trivial] at he
    rcases mul_self_eq_one_iff.mp he with h | h
    · left
      apply Units.ext
      simpa [h] using hc
    · right
      apply Units.ext
      simpa [h] using hc
  · rintro (rfl | rfl) X _ <;> simp

lemma complexPos (z : ℂ) (hz : z ≠ 0) : 0 < Complex.reAddGroupHom (star z * z) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]
  exact Complex.normSq_pos.mpr hz

lemma complexKernel (g : (M n ℂ)ˣ) :
    (∀ X : M n ℂ, IsHermPosDefC X → g.val * X * g.valᴴ = X) ↔
      ∃ c : ℂ, Complex.normSq c = 1 ∧ g.val = c • (1 : M n ℂ) := by
  constructor
  · intro h
    obtain ⟨c, hc, he, _⟩ := kernel _ complexPos false g h
    rw [Complex.star_def, Complex.mul_conj] at he
    exact ⟨c, by simpa using he, hc⟩
  · rintro ⟨c, he, hc⟩ X _
    rw [hc, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, one_mul, Matrix.mul_smul,
      mul_one, smul_smul, mul_comm, Complex.star_def, Complex.mul_conj, he, Complex.ofReal_one, one_smul]

lemma transPos (X : M n ℂ) (h : IsHermPosDefC X) : IsHermPosDefC Xᵀ := by
  refine ⟨isHermitian_transpose_iff.mpr h.1, fun v hv => ?_⟩
  have e := h.2 (star v) (by simpa using hv)
  rw [star_star, dotProduct_mulVec] at e
  rw [mulVec_transpose, dotProduct_comm]
  exact e

lemma outer (hn : 2 ≤ n) : ¬ ∃ g : (M n ℂ)ˣ,
    ∀ X : M n ℂ, IsHermPosDefC X → g.val * X * g.valᴴ = Xᵀ := by
  rintro ⟨g, h⟩
  obtain ⟨c, _, he, hc⟩ := kernel _ complexPos true g h
  have hne : c ≠ 0 := by
    intro hz
    simp [hz] at he
  have e : Complex.I = star Complex.I := mul_right_cancel₀ hne
    ((mul_comm _ _).trans (hc hn Complex.I))
  have := congrArg Complex.im e
  norm_num [Complex.star_def] at this

open scoped Quaternion

def qr : Quaternion ℝ →+ ℝ where
  toFun q := q.re
  map_zero' := rfl
  map_add' _ _ := rfl

lemma quatPos (q : Quaternion ℝ) (hq : q ≠ 0) : 0 < qr (star q * q) := by
  rw [Quaternion.star_mul_self]
  change 0 < Quaternion.normSq q
  exact lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hq).symm

lemma quatKernel (hn : 2 ≤ n) (g : (M n (Quaternion ℝ))ˣ) :
    (∀ X : M n (Quaternion ℝ), IsHermPosDefH X → g.val * X * g.valᴴ = X) ↔
      g = 1 ∨ g = -1 := by
  constructor
  · intro h
    obtain ⟨c, hc, he, hq⟩ := kernel _ quatPos false g h
    have comm (q : Quaternion ℝ) : c * q = q * c := hq hn q
    have ck (q : Quaternion ℝ) :
        c.re * q.imK + c.imI * q.imJ - c.imJ * q.imI + c.imK * q.re =
        q.re * c.imK + q.imI * c.imJ - q.imJ * c.imI + q.imK * c.re :=
      (Quaternion.imK_mul c q).symm.trans
        ((congrArg (fun x : Quaternion ℝ => x.imK) (comm q)).trans (Quaternion.imK_mul q c))
    have cj (q : Quaternion ℝ) :
        c.re * q.imJ - c.imI * q.imK + c.imJ * q.re + c.imK * q.imI =
        q.re * c.imJ - q.imI * c.imK + q.imJ * c.re + q.imK * c.imI :=
      (Quaternion.imJ_mul c q).symm.trans
        ((congrArg (fun x : Quaternion ℝ => x.imJ) (comm q)).trans (Quaternion.imJ_mul q c))
    have hI : c.imI = 0 := by linarith [ck ⟨0, 0, 1, 0⟩]
    have hJ : c.imJ = 0 := by linarith [ck ⟨0, 1, 0, 0⟩]
    have hK : c.imK = 0 := by linarith [cj ⟨0, 1, 0, 0⟩]
    have hreal : c.re * c.re = 1 := by
      simpa [hI, hJ, hK] using congrArg (fun x : Quaternion ℝ => x.re) he
    rcases mul_self_eq_one_iff.mp hreal with e | e
    · have eq : c = 1 := Quaternion.ext _ _ e hI hJ hK
      left
      apply Units.ext
      simpa [eq] using hc
    · have eq : c = -1 := by
        apply Quaternion.ext <;> simp [e, hI, hJ, hK]
      right
      apply Units.ext
      simpa [eq] using hc
  · rintro (rfl | rfl) X _ <;> simp

open Filter Topology

abbrev V (n : ℕ) := Fin (n + 1) → ℝ

def axis (n : ℕ) : V n := Pi.single 0 1

lemma axisQ : minkowskiForm n (axis n) = 1 := by
  simp [axis, minkowskiForm]

lemma time_ne {x : V n} (h : 0 < minkowskiForm n x) : x 0 ≠ 0 := by
  intro hx
  unfold minkowskiForm at h
  rw [hx, zero_pow (by decide), zero_sub] at h
  exact (not_lt_of_ge (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (neg_pos.mp h)

lemma scaleQ (x : V n) (a : ℝ) :
    minkowskiForm n (a • x) = a ^ 2 * minkowskiForm n x := by
  simp only [minkowskiForm, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sub, Finset.mul_sum]

def B (u v : V n) := u 0 * v 0 - ∑ i : Fin n, u i.succ * v i.succ

lemma expandQ (u v : V n) (t : ℝ) :
    minkowskiForm n (t • u + v) =
      t ^ 2 * minkowskiForm n u + 2 * t * B u v + minkowskiForm n v := by
  simp only [minkowskiForm, B, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sq, mul_pow,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

lemma axisAdd (x : V n) (t : ℝ) :
    minkowskiForm n (t • axis n + x) = t ^ 2 + 2 * t * x 0 + minkowskiForm n x := by
  rw [expandQ, axisQ]
  simp [B, axis]

lemma limitRight (f : ℝ → ℝ) (hf : Continuous f) (h : ∀ t, 0 < t → 0 < f t) :
    0 ≤ f 0 := by
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht => (h t ht).le)

lemma boundary (T : V n ≃ₗ[ℝ] V n)
    (hT : ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x))
    (x : V n) (hx : 0 ≤ x 0) (hz : minkowskiForm n x = 0) :
    minkowskiForm n (T x) = 0 := by
  have h (t : ℝ) (ht : 0 < t) : IsLorentzCone n (t • T (axis n) + T x) := by
    rw [← map_smul, ← map_add, ← hT]
    refine ⟨?_, ?_⟩
    · simpa [axis] using add_pos_of_pos_of_nonneg ht hx
    · rw [axisAdd, hz]
      positivity
  have ht : 0 ≤ T x 0 := by
    simpa using limitRight (fun t => (t • T (axis n) + T x) 0)
      (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop)
      (fun t h' => (h t h').1)
  have hq : 0 ≤ minkowskiForm n (T x) := by
    simpa using limitRight (fun t => minkowskiForm n (t • T (axis n) + T x))
      (by simp_rw [expandQ]; fun_prop) (fun t h' => (h t h').2)
  rcases hq.eq_or_lt with he | hp
  · exact he.symm
  have hc := (hT x).mpr ⟨lt_of_le_of_ne ht (time_ne hp).symm, hp⟩
  exact False.elim (hc.2.ne' hz)

lemma scales (T : V n ≃ₗ[ℝ] V n)
    (hT : ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) (x : V n) :
    minkowskiForm n (T x) = minkowskiForm n (T (axis n)) * minkowskiForm n x := by
  let v := x - x 0 • axis n
  have hv : v 0 = 0 := by simp [v, axis]
  have decomp : x 0 • axis n + v = x := add_sub_cancel _ _
  let s := ∑ i : Fin n, (v i.succ) ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : minkowskiForm n v = -s := by simp [minkowskiForm, hv, s]
  by_cases hz : s = 0
  · have hvz : v = 0 := by
      funext i
      refine Fin.cases hv (fun j => ?_) i
      have hh : (v j.succ) ^ 2 ≤ s :=
        Finset.single_le_sum (fun k _ => sq_nonneg (v k.succ)) (Finset.mem_univ j)
      change v j.succ = 0
      nlinarith
    rw [hvz, add_zero] at decomp
    calc
      _ = minkowskiForm n (T (x 0 • axis n)) := by rw [decomp]
      _ = minkowskiForm n (T (axis n)) * minkowskiForm n (x 0 • axis n) := by
        rw [map_smul, scaleQ, scaleQ, axisQ]
        ring
      _ = _ := by rw [decomp]
  let t := Real.sqrt s
  have ht : 0 < t := Real.sqrt_pos.mpr (lt_of_le_of_ne hs (Ne.symm hz))
  have ht2 : t ^ 2 = s := Real.sq_sqrt hs
  have edge (w : V n) (hw : w 0 = 0) (hwq : minkowskiForm n w = -s) :
      s * minkowskiForm n (T (axis n)) + 2 * t * B (T (axis n)) (T w) +
        minkowskiForm n (T w) = 0 := by
    have e := boundary T hT (t • axis n + w)
      (by simpa [axis, hw] using ht.le) (by rw [axisAdd, hw, hwq, ht2]; ring)
    rwa [map_add, map_smul, expandQ, ht2] at e
  have ep := edge v hv hq
  have em := edge (-v) (by simp [hv]) (by simpa [minkowskiForm] using hq)
  have negB (u w : V n) : B u (-w) = -B u w := by simp [B]; ring
  have negQ (w : V n) : minkowskiForm n (-w) = minkowskiForm n w := by simp [minkowskiForm]
  rw [map_neg, negB, negQ] at em
  have hB : B (T (axis n)) (T v) = 0 := by
    apply mul_left_cancel₀ ht.ne'
    rw [mul_zero]
    linarith
  rw [hB, mul_zero, add_zero] at ep
  have H (a : ℝ) : minkowskiForm n (T (a • axis n + v)) =
      minkowskiForm n (T (axis n)) * minkowskiForm n (a • axis n + v) := by
    rw [map_add, map_smul, expandQ, hB, axisAdd, hv, hq]
    linarith
  simpa only [decomp] using H (x 0)

lemma preserves (L : V n ≃ₗ[ℝ] V n) (hL : IsOrthochronousLorentz n L)
    (x : V n) (hx : IsLorentzCone n x) : IsLorentzCone n (L x) := by
  refine ⟨?_, by rw [hL.1]; exact hx.2⟩
  by_contra! h
  have he : 0 < L (axis n) 0 := hL.2
  let t := -(L x 0) / L (axis n) 0
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr h) he.le
  have hq : 0 < minkowskiForm n (L (t • axis n + x)) := by
    rw [hL.1, axisAdd]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) hx.1.le)) hx.2
  apply time_ne hq
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold t
  rw [div_mul_cancel₀ _ he.ne', neg_add_cancel]

lemma iffL (L : V n ≃ₗ[ℝ] V n) (hL : IsOrthochronousLorentz n L) (x : V n) :
    IsLorentzCone n x ↔ IsLorentzCone n (L x) := by
  refine ⟨preserves L hL x, fun h => ?_⟩
  have hp := h.2
  rw [hL.1] at hp
  refine ⟨?_, hp⟩
  rcases lt_or_gt_of_ne (time_ne hp) with hn | hh
  · have hn' : IsLorentzCone n (-x) := by
      exact ⟨neg_pos.mpr hn, by simpa [minkowskiForm] using hp⟩
    have e := (preserves L hL _ hn').1
    rw [map_neg, Pi.neg_apply] at e
    linarith [h.1]
  exact hh

lemma lorentz (T : V n ≃ₗ[ℝ] V n) :
    (∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) ↔
      ∃! p : ℝ × (V n ≃ₗ[ℝ] V n), 0 < p.1 ∧ IsOrthochronousLorentz n p.2 ∧
        ∀ x, T x = p.1 • p.2 x := by
  constructor
  · intro hT
    have he := (hT (axis n)).mp ⟨by simp [axis], by rw [axisQ]; exact one_pos⟩
    let a := Real.sqrt (minkowskiForm n (T (axis n)))
    have ha : 0 < a := Real.sqrt_pos.mpr he.2
    have ha2 : a ^ 2 = minkowskiForm n (T (axis n)) := Real.sq_sqrt he.2.le
    let L := T.trans (LinearEquiv.smulOfNeZero ℝ (V n) a⁻¹ (inv_ne_zero ha.ne'))
    have hl (x : V n) : L x = a⁻¹ • T x := rfl
    have hf (x : V n) : T x = a • L x := by
      rw [hl, smul_inv_smul₀ ha.ne']
    refine ⟨(a, L), ⟨ha, ⟨?_, ?_⟩, hf⟩, ?_⟩
    · change ∀ x, minkowskiForm n (L x) = minkowskiForm n x
      intro x
      rw [hl, scaleQ, scales T hT, ← ha2, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ ha.ne')]
    · change 0 < L (axis n) 0
      rw [hl, Pi.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr ha) he.1
    · rintro ⟨b, U⟩ ⟨hb, hU, h⟩
      change 0 < b at hb
      change ∀ x, T x = b • U x at h
      change IsOrthochronousLorentz n U at hU
      have eq : a = b := by
        rw [h, scaleQ, hU.1, axisQ, mul_one] at ha2
        nlinarith
      subst b
      congr 1
      apply LinearEquiv.ext
      intro x
      rw [hl, h, inv_smul_smul₀ ha.ne']
  · rintro ⟨⟨a, L⟩, ⟨ha, hL, h⟩, _⟩ x
    change 0 < a at ha
    change ∀ x, T x = a • L x at h
    rw [iffL L hL x, h]
    unfold IsLorentzCone
    rw [scaleQ, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left ha,
      mul_pos_iff_of_pos_left (pow_pos ha _)]

end ConeProof

open ConeProof

theorem OMA.solution : type_of% @OMA.S_mo_216368.main :=
  ⟨fun _ => lorentz,
   fun _ => ⟨realAction, realKernel⟩,
   fun _ => ⟨action Complex.reAddGroupHom, complexKernel,
     fun X => ⟨transPos X, fun h => by simpa using transPos Xᵀ h⟩, outer⟩,
   fun _ => ⟨action qr, quatKernel⟩⟩
