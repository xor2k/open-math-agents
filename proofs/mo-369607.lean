import OMAStatements.S_mo_369607

open OMA.S_mo_369607
open scoped BigOperators
namespace Elliptic369607

def idx (j : ℤ) : ℤ := 2*j+1

noncomputable def den (r : ℝ) (j : ℤ) : ℝ :=
  r ^ (2 * idx j) - r ^ (-(2 * idx j))

noncomputable def coef (r : ℝ) (j : ℤ) : ℝ := (den r j)⁻¹

noncomputable def term (r : ℝ) (w : ℂ) (j : ℤ) : ℂ :=
  (coef r j : ℂ) * w ^ idx j

lemma idx_nat (m : ℕ) : idx (m : ℤ) = ((2*m+1 : ℕ) : ℤ) := by
  simp [idx]

lemma idx_flip (j : ℤ) : idx (-j-1) = -idx j := by
  unfold idx
  omega

lemma den_flip (r : ℝ) (j : ℤ) : den r (-j-1) = -den r j := by
  simp only [den, idx_flip, mul_neg, neg_neg]
  ring

lemma coef_flip (r : ℝ) (j : ℤ) : coef r (-j-1) = -coef r j := by
  simp [coef, den_flip]

lemma den_ne {r : ℝ} (hr : 1 < r) (j : ℤ) : den r j ≠ 0 := by
  intro h
  have hh := (zpow_right_strictMono₀ hr).injective (sub_eq_zero.mp h)
  change 2 * idx j = -(2 * idx j) at hh
  unfold idx at hh
  omega

lemma coef_nat {r : ℝ} (hr : 1 < r) (m : ℕ) :
    coef r (m : ℤ) = r⁻¹ ^ (2*(2*m+1)) / (1 - r⁻¹ ^ (4*(2*m+1))) := by
  have hr0 : r ≠ 0 := by positivity
  let n : ℕ := 2*m+1
  have hp : r ^ (2*n) ≠ 0 := pow_ne_zero _ hr0
  rw [coef, den, idx_nat]
  change (r ^ (2 * (n : ℤ)) - r ^ (-(2 * (n : ℤ))))⁻¹ = _
  rw [show 2 * (n : ℤ) = ((2*n : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  change (r ^ (2*n) - (r ^ (2*n))⁻¹)⁻¹ =
    r⁻¹ ^ (2*n) / (1 - r⁻¹ ^ (4*n))
  rw [show 4*n = 2*n + 2*n by omega, pow_add]
  rw [show r⁻¹ ^ (2*n) = (r ^ (2*n))⁻¹ by rw [inv_pow]]
  have hd : r ^ (2*n) - (r ^ (2*n))⁻¹ ≠ 0 := by
    have hh := den_ne hr (m : ℤ)
    rw [den, idx_nat, show 2 * (n : ℤ) = ((2*n : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast] at hh
    exact hh
  have hx : 1 - (r ^ (2*n))⁻¹ * (r ^ (2*n))⁻¹ ≠ 0 := by
    intro he
    apply hd
    field_simp [hp] at he ⊢
    linarith
  field_simp [hp, hd, hx]
  <;> ring

lemma coef_c (r : ℝ) (m : ℕ) : coef r (m : ℤ) = c r m := by
  rw [coef, den, idx_nat, c, one_div]
  congr 2
  · rw [show 2 * ((2*m+1 : ℕ) : ℤ) = ((4*m+2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  · push_cast
    ring

lemma split_sum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℤ → E) (hp : Summable fun m : ℕ => f m)
    (hn : Summable fun m : ℕ => f (-(m : ℤ)-1)) :
    Summable f ∧ (∑' j, f j) = (∑' m : ℕ, f m) + ∑' m : ℕ, f (-(m : ℤ)-1) := by
  let e := Equiv.intEquivNatSumNat.symm
  have he₁ (m : ℕ) : e (Sum.inl m) = (m : ℤ) := rfl
  have he₂ (m : ℕ) : e (Sum.inr m) = -(m : ℤ)-1 := by
    change Int.negSucc m = _
    omega
  have hs : Summable (f ∘ e) := by
    apply Summable.sum
    · simpa only [Function.comp_def, he₁] using hp
    · simpa only [Function.comp_def, he₂] using hn
  refine ⟨e.summable_iff.mp hs, ?_⟩
  rw [← e.tsum_eq f, Summable.tsum_sum]
  · simp only [he₁, he₂]
  · simpa only [Function.comp_def, he₁] using hp
  · simpa only [Function.comp_def, he₂] using hn

lemma major_summable {r : ℝ} (hr : 1 < r) :
    Summable (fun m : ℕ => (r⁻¹) ^ (2*m+1) / (1 - (r⁻¹)^4)) := by
  have hq : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hq0 : 0 < r⁻¹ := by positivity
  apply (((summable_geometric_of_lt_one (show 0 ≤ (r⁻¹)^2 by positivity)
    (pow_lt_one₀ hq0.le hq (by decide : 2 ≠ 0))).mul_right r⁻¹).div_const _).congr
  intro m
  rw [pow_succ (r⁻¹) (2*m), pow_mul]

lemma major_term {r : ℝ} (hr : 1 < r) {w : ℂ} (hw : 1/r ≤ ‖w‖) (hw' : ‖w‖ ≤ r)
    (m : ℕ) :
    ‖term r w (m : ℤ)‖ ≤ r⁻¹ ^ (2*m+1) / (1-r⁻¹^4) ∧
    ‖term r w (-(m : ℤ)-1)‖ ≤ r⁻¹ ^ (2*m+1) / (1-r⁻¹^4) := by
  have hq : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hq0 : 0 < r⁻¹ := by positivity
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by simpa only [one_div] using hq0) hw
  let n : ℕ := 2*m+1
  have hd : 0 < 1-r⁻¹^4 := sub_pos.mpr (pow_lt_one₀ hq0.le hq (by decide))
  have hd' : 1-r⁻¹^4 ≤ 1-r⁻¹^(4*n) := by
    apply sub_le_sub_left
    exact pow_le_pow_of_le_one hq0.le hq.le (by dsimp [n]; omega)
  have hb (x : ℝ) (hx : 0 ≤ x) (hxr : x ≤ r) :
      r⁻¹ ^ (2*n) / (1-r⁻¹^(4*n)) * x^n ≤ r⁻¹^n / (1-r⁻¹^4) := by
    calc
      _ ≤ r⁻¹ ^ (2*n) / (1-r⁻¹^4) * r^n := by gcongr <;> positivity
      _ = _ := by
        have hn : r^n ≠ 0 := by positivity
        rw [show 2*n = n+n by omega, pow_add, inv_pow]
        field_simp [hn, hd.ne']
  have hc : 0 ≤ coef r (m : ℤ) := by
    rw [coef_nat hr]
    exact div_nonneg (by positivity) (hd.trans_le hd').le
  constructor
  · rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    simpa only [idx_nat, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
      norm_zpow, zpow_natCast, norm_pow, coef_nat hr] using hb ‖w‖ (norm_nonneg _) hw'
  · have hi : ‖w‖⁻¹ ≤ r := by
      apply (inv_le_comm₀ hw0 (by positivity)).2
      simpa only [one_div] using hw
    rw [term, coef_flip, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc]
    simpa only [idx_flip, idx_nat, norm_zpow, zpow_neg, zpow_natCast, norm_inv, norm_pow,
      ← inv_pow, coef_nat hr] using hb ‖w‖⁻¹ (by positivity) hi

lemma term_sums {r : ℝ} (hr : 1 < r) {w : ℂ} (hw : 1/r ≤ ‖w‖) (hw' : ‖w‖ ≤ r) :
    Summable (term r w) ∧
      (∑' j, term r w j) = (∑' m : ℕ, term r w m) + ∑' m : ℕ, term r w (-(m : ℤ)-1) :=
  split_sum _ ((major_summable hr).of_norm_bounded fun m => (major_term hr hw hw' m).1)
    ((major_summable hr).of_norm_bounded fun m => (major_term hr hw hw' m).2)

lemma coef_summable {r : ℝ} (hr : 1 < r) : Summable (coef r) := by
  have hs := (term_sums hr (w := 1) (by simpa [one_div] using (inv_lt_one_of_one_lt₀ hr).le)
    (by simpa using hr.le)).1
  have hh := Complex.reCLM.summable hs
  simpa [term] using hh

lemma coef_zero {r : ℝ} (hr : 1 < r) : (∑' j, coef r j) = 0 := by
  let e := (Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))
  have hh := e.tsum_eq (coef r)
  change (∑' j, coef r (-j + -1)) = _ at hh
  simp only [← sub_eq_add_neg, coef_flip, tsum_neg] at hh
  linarith

lemma convolution {r : ℝ} (hr : 1 < r) (w : ℂ) (hw : ‖w‖ = r) :
    Summable (fun j => r ^ (2*idx j) * coef r j ^ 2) ∧
    Complex.normSq (∑' j, term r w j) =
      ∑' j, r ^ (2*idx j) * coef r j ^ 2 := by
  have hr0 : 0 < r := by positivity
  have hw0 : w ≠ 0 := by
    intro he
    exact hr0.ne' (by simpa [he] using hw.symm)
  have hwr : 1/r ≤ ‖w‖ := by
    rw [hw, one_div]
    exact (inv_lt_one_of_one_lt₀ hr).le.trans hr.le
  let f := term r w
  have hf : Summable f := (term_sums hr hwr hw.le).1
  let g : ℤ → ℂ := fun j => starRingEnd ℂ (f j)
  have hg : Summable g := Complex.conjCLE.toContinuousLinearMap.summable hf
  have hcg : (∑' j, g j) = starRingEnd ℂ (∑' j, f j) :=
    (Complex.conjCLE.toContinuousLinearMap.map_tsum hf).symm
  let q : ℤ × ℤ ≃ ℤ × ℤ :=
    (Equiv.prodCongrRight fun k : ℤ => Equiv.addRight (-k)).trans
      ((Equiv.prodComm _ _).trans (Equiv.prodCongrRight fun j : ℤ => Equiv.addRight j))
  have hq (k j : ℤ) : q (k,j) = (j-k,j) := by
    change (j + -k, k + (j + -k)) = _
    congr 1 <;> omega
  let v : ℤ × ℤ → ℂ := fun x => f x.1 * g x.2
  have hv : Summable v := summable_mul_of_summable_norm hf.norm hg.norm
  have hu : Summable (v ∘ q) := q.summable_iff.mpr hv
  have hc : starRingEnd ℂ w = (r : ℂ)^2 / w := by
    apply (eq_div_iff hw0).2
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hw, Complex.ofReal_pow]
  have hprod (k j : ℤ) :
      v (q (k,j)) = w ^ (-2*k : ℤ) *
        ((r ^ (2*idx j) * coef r (j-k) * coef r j : ℝ) : ℂ) := by
    rw [hq]
    simp only [v, f, g, term, map_mul, map_zpow₀, Complex.conj_ofReal, hc, div_zpow,
      ← zpow_natCast (r : ℂ) 2, ← zpow_mul, Complex.ofReal_mul, Complex.ofReal_zpow]
    have he : idx (j-k) = -2*k + idx j := by unfold idx; omega
    rw [he, zpow_add₀ hw0]
    field_simp [zpow_ne_zero _ hw0]
    <;> ring
  have hcancel (k : ℤ) (hk : k ≠ 0) : (∑' j, v (q (k,j))) = 0 := by
    let a : ℝ := r ^ (4*k : ℤ)
    let b : ℝ := a - r ^ (-4*k : ℤ)
    have hb : b ≠ 0 := by
      intro hh
      have hh' := (zpow_right_strictMono₀ hr).injective (sub_eq_zero.mp hh)
      change 4*k = -4*k at hh'
      omega
    have hid (j : ℤ) :
        r ^ (2*idx j) * coef r (j-k) * coef r j = (a * coef r (j-k) - coef r j) / b := by
      have hd : den r (j-k) = r ^ (2*idx j) * r ^ (-4*k : ℤ) -
          r ^ (-(2*idx j)) * a := by
        unfold den a
        rw [show 2*idx (j-k) = 2*idx j + -4*k by unfold idx; omega,
          show -(2*idx j + -4*k) = -(2*idx j) + 4*k by omega,
          zpow_add₀ hr0.ne', zpow_add₀ hr0.ne']
      have h₁ := den_ne hr (j-k)
      have h₂ := den_ne hr j
      simp only [coef]
      field_simp [h₁, h₂, hb]
      rw [hd, den]
      dsimp [b]
      <;> ring
    let e := Equiv.addRight (-k)
    have hs : Summable fun j : ℤ => coef r (j-k) := by
      exact e.summable_iff.mpr (coef_summable hr)
    have hs0 : (∑' j : ℤ, coef r (j-k)) = 0 := by
      rw [← coef_zero hr]
      exact e.tsum_eq (coef r)
    have hs' := ((hs.mul_left a).sub (coef_summable hr)).div_const b
    have hsum : (∑' j : ℤ, (a * coef r (j-k) - coef r j) / b) = 0 := by
      rw [tsum_div_const, (hs.mul_left a).tsum_sub (coef_summable hr), tsum_mul_left,
        coef_zero hr, hs0]
      simp
    simp_rw [hprod, hid, tsum_mul_left]
    change w ^ (-2*k : ℤ) * (∑' j : ℤ, Complex.ofRealCLM ((a * coef r (j-k) - coef r j) / b)) = 0
    rw [← Complex.ofRealCLM.map_tsum hs']
    change w ^ (-2*k : ℤ) * ((∑' j : ℤ, (a * coef r (j-k) - coef r j) / b : ℝ) : ℂ) = 0
    rw [hsum]
    simp
  have hdiag : Summable fun j : ℤ => r ^ (2*idx j) * coef r j ^ 2 := by
    have hh := Complex.reCLM.summable (hu.prod_factor (0 : ℤ))
    apply hh.congr
    intro j
    change (v (q (0,j))).re = _
    rw [hprod]
    simp only [mul_zero, zpow_zero, one_mul, sub_zero, Complex.ofReal_re, pow_two, mul_assoc]
  have hx : ((Complex.normSq (∑' j, f j) : ℝ) : ℂ) =
      ((∑' j, r ^ (2*idx j) * coef r j ^ 2 : ℝ) : ℂ) := calc
    _ = (∑' j, f j) * (∑' j, g j) := by rw [hcg, Complex.mul_conj]
    _ = ∑' x, v x := hf.tsum_mul_tsum hg hv
    _ = ∑' x, v (q x) := (q.tsum_eq v).symm
    _ = ∑' k : ℤ, ∑' j : ℤ, v (q (k,j)) := hu.tsum_prod
    _ = ∑' j : ℤ, v (q (0,j)) := tsum_eq_single 0 hcancel
    _ = _ := by
      simp only [hprod, mul_zero, zpow_zero, one_mul, sub_zero, mul_assoc, ← pow_two]
      exact (Complex.ofRealCLM.map_tsum hdiag).symm
  exact ⟨hdiag, Complex.ofReal_injective hx⟩

lemma odd_geom {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    (∑' j : ℕ, x ^ (2*j+1)) = x / (1-x^2) := by
  have hh := (hasSum_geometric_of_lt_one (show 0 ≤ x^2 by positivity)
    (pow_lt_one₀ hx hx' (by decide : 2 ≠ 0))).mul_left x
  convert hh.tsum_eq using 1
  · congr 1
    ext j
    rw [pow_succ, pow_mul, mul_comm]
  · rw [div_eq_mul_inv]

lemma odd_weighted {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    (∑' j : ℕ, (2*(j : ℝ)+1) * x ^ (2*j+1)) = (x+x^3) / (1-x^2)^2 := by
  have hq : x^2 < 1 := pow_lt_one₀ hx hx' (by decide)
  have hh := hasSum_coe_mul_geometric_of_norm_lt_one
    (r := x^2) (by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)])
  have h := (((hh.mul_left 2).add (hasSum_geometric_of_lt_one (sq_nonneg x) hq)).mul_left x)
  convert h.tsum_eq using 1
  · congr 1
    ext j
    rw [pow_succ, pow_mul]
    ring
  · have hd : 1 - x^2 ≠ 0 := (sub_pos.mpr hq).ne'
    field_simp [hd]
    <;> ring

lemma lambert {r : ℝ} (hr : 1 < r)
    (hs : Summable fun j : ℤ => r ^ (2*idx j) * coef r j ^ 2) :
    (∑' j : ℤ, r ^ (2*idx j) * coef r j ^ 2) =
      ∑' m : ℕ, (2*(m : ℝ)+1) * c r m := by
  let q : ℝ := r⁻¹ ^ 2
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq : q < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hr) (by decide)
  let L : ℕ → ℕ → ℝ := fun i j => (2*(i : ℝ)+1) * q ^ ((2*i+1)*(2*j+1))
  have hg := summable_geometric_of_lt_one hq0.le hq
  have hg' := (hasSum_coe_mul_geometric_of_norm_lt_one
    (r := q) (by rwa [Real.norm_eq_abs, abs_of_pos hq0])).summable
  have hg'' : Summable fun i : ℕ => (2*(i : ℝ)+1) * q^i :=
    ((hg'.mul_left 2).add hg).congr (by intro i; ring)
  have hL : Summable (Function.uncurry L) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
      (hg''.mul_of_nonneg hg (fun i => by positivity) (fun i => by positivity))
    · dsimp [L, Function.uncurry]; positivity
    · rcases p with ⟨i,j⟩
      change (2*(i : ℝ)+1) * q ^ ((2*i+1)*(2*j+1)) ≤ ((2*(i : ℝ)+1)*q^i)*q^j
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq.le
        (by nlinarith : i+j ≤ (2*i+1)*(2*j+1))) (by positivity)
  have hrow (i : ℕ) : (∑' j, L i j) = (2*(i : ℝ)+1)*c r i := by
    let n : ℕ := 2*i+1
    have hx : q^n < 1 := pow_lt_one₀ hq0.le hq (by dsimp [n]; omega)
    change (∑' j : ℕ, (2*(i : ℝ)+1) * q^(n*(2*j+1))) = _
    simp_rw [pow_mul q n, tsum_mul_left]
    change (2*(i : ℝ)+1) * (∑' j : ℕ, (q^n)^(2*j+1)) = _
    rw [odd_geom (by positivity) hx, ← coef_c, coef_nat hr]
    have hx1 : q^n = r⁻¹^(2*n) := (pow_mul _ _ _).symm
    have hx2 : (q^n)^2 = r⁻¹^(4*n) := by
      rw [hx1, ← pow_mul]
      congr 1
      omega
    rw [hx2, hx1]
  let f : ℤ → ℝ := fun j => r ^ (2*idx j) * coef r j ^ 2
  have hpos : Summable fun m : ℕ => f m := hs.comp_injective Int.ofNat_injective
  have hneg : Summable fun m : ℕ => f (-(m : ℤ)-1) :=
    hs.comp_injective (i := fun m : ℕ => -(m : ℤ)-1) (by intro i j h; change -(i : ℤ)-1 = -(j : ℤ)-1 at h; omega)
  rw [(split_sum f hpos hneg).2, ← hpos.tsum_add hneg]
  have hcol (j : ℕ) : (∑' i, L i j) = f j + f (-(j : ℤ)-1) := by
    let n : ℕ := 2*j+1
    let x := q^n
    have hx : x < 1 := pow_lt_one₀ hq0.le hq (by dsimp [n]; omega)
    have hx0 : 0 < x := by dsimp [x]; positivity
    have hh : ∀ i : ℕ, L i j = (2*(i : ℝ)+1) * x^(2*i+1) := by
      intro i
      simp only [L, x, ← pow_mul]
      rw [mul_comm (2*i+1)]
    simp_rw [hh]
    rw [odd_weighted hx0.le hx]
    simp only [f, idx_flip, coef_flip, neg_sq, mul_neg, idx_nat]
    have hn : 2 * (n : ℤ) = ((2*n : ℕ) : ℤ) := by push_cast; ring
    change (x+x^3)/(1-x^2)^2 =
      r^(2*(n : ℤ)) * coef r j ^ 2 + r^(-(2*(n : ℤ))) * coef r j ^ 2
    rw [hn, zpow_neg, zpow_natCast, coef_nat hr]
    have hx1 : x = (r^(2*n))⁻¹ := by simp [x, q, ← pow_mul, inv_pow]
    have hx2 : r⁻¹^(4*n) = x^2 := by
      dsimp [x,q]
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    change (x+x^3)/(1-x^2)^2 = r^(2*n) * (r⁻¹^(2*n)/(1-r⁻¹^(4*n)))^2 +
      (r^(2*n))⁻¹ * (r⁻¹^(2*n)/(1-r⁻¹^(4*n)))^2
    rw [hx2, inv_pow, ← hx1]
    have hp : r^(2*n) = x⁻¹ := by rw [hx1, inv_inv]
    rw [hp]
    have hd : 1-x^2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hx0.le hx (by decide))).ne'
    field_simp [hx0.ne', hd]
    <;> ring
  simp_rw [← hcol, ← hrow]
  exact hL.tsum_comm

lemma cheb_eval {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    2 * (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((w+w⁻¹)/2) =
      w^n + (w⁻¹)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Polynomial.Chebyshev.T_zero]; ring
  | one => simp [Polynomial.Chebyshev.T_one]; ring
  | more n h₁ h₂ =>
    rw [show ((n+2 : ℕ) : ℤ) = (n : ℤ)+2 by push_cast; ring,
      Polynomial.Chebyshev.T_add_two]
    push_cast at h₂
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    have he : 2 * ((w+w⁻¹)/2) = w+w⁻¹ := by ring
    rw [he]
    calc
      _ = (w+w⁻¹)*(2*(Polynomial.Chebyshev.T ℂ ((n : ℤ)+1)).eval ((w+w⁻¹)/2)) -
            2*(Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((w+w⁻¹)/2) := by ring
      _ = _ := by
        rw [h₁, h₂]
        repeat rw [pow_succ]
        have hh : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
        linear_combination (w^n+(w⁻¹)^n)*hh

lemma rotate (w : ℂ) (m : ℕ) :
    (w / Complex.I) ^ (2*m+1) = ((-1 : ℂ)^m) * (-Complex.I) * w^(2*m+1) := by
  have hi : Complex.I⁻¹ = -Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [div_pow, div_eq_mul_inv, ← inv_pow, hi, pow_succ (-Complex.I), pow_mul]
  rw [neg_sq, Complex.I_sq]
  ring

lemma series_laurent {r : ℝ} (hr : 1 < r) {w : ℂ}
    (hw : 1 ≤ ‖w‖) (hw' : ‖w‖ ≤ r) :
    (∑' j, term r (w / Complex.I) j) = (-2*Complex.I) * series r ((w+w⁻¹)/2) := by
  have hw0 : w ≠ 0 := by intro h; norm_num [h] at hw
  have hn : ‖w / Complex.I‖ = ‖w‖ := by simp [norm_div]
  have hv : 1/r ≤ ‖w / Complex.I‖ := by
    rw [hn, one_div]
    exact (inv_lt_one_of_one_lt₀ hr).le.trans hw
  have hv' : ‖w / Complex.I‖ ≤ r := hn ▸ hw'
  have hp := (major_summable hr).of_norm_bounded fun m => (major_term hr hv hv' m).1
  have hm := (major_summable hr).of_norm_bounded fun m => (major_term hr hv hv' m).2
  rw [(term_sums hr hv hv').2, ← hp.tsum_add hm, series, ← tsum_mul_left]
  congr 1
  ext m
  have hi : Complex.I⁻¹ = -Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have he : (w / Complex.I)⁻¹ = -(w⁻¹ / Complex.I) := by
    rw [div_eq_mul_inv, mul_inv_rev, inv_inv, div_eq_mul_inv, hi]
    ring
  have ho : (-(w⁻¹ / Complex.I))^(2*m+1) = -(w⁻¹ / Complex.I)^(2*m+1) :=
    (show Odd (2*m+1) from ⟨m, by omega⟩).neg_pow _
  simp only [term, idx_flip, coef_flip, idx_nat, zpow_neg, zpow_natCast,
    coef_c, Complex.ofReal_neg, Complex.ofReal_one]
  rw [← inv_pow, he, ho, rotate, rotate]
  have hh := cheb_eval hw0 (2*m+1)
  push_cast at hh
  linear_combination Complex.I * ((-1 : ℂ)^m) * (c r m : ℂ) * hh

noncomputable def axisA (r : ℝ) : ℝ := (r+r⁻¹)/2
noncomputable def axisB (r : ℝ) : ℝ := (r-r⁻¹)/2
noncomputable def level (a b : ℝ) (z : ℂ) : ℝ := (z.re/a)^2 + (z.im/b)^2
noncomputable def jouk (w : ℂ) : ℂ := (w+w⁻¹)/2

lemma axis_cmp {s t : ℝ} (hs : 1 ≤ s) (hst : s < t) :
    axisA s < axisA t ∧ axisB s < axisB t := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hp : 1 < t*s := by nlinarith
  have hi : 0 < 1 - (t*s)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  constructor
  · have he : axisA t - axisA s = (t-s)*(1-(t*s)⁻¹)/2 := by
      unfold axisA
      field_simp
      <;> ring
    rw [← sub_pos, he]
    positivity
  · have hh : t⁻¹ < s⁻¹ := (inv_lt_inv₀ ht0 hs0).2 hst
    unfold axisB
    linarith

lemma jouk_exists (z : ℂ) : ∃ w : ℂ, 1 ≤ ‖w‖ ∧ jouk w = z := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-1) (n := 2) (by decide)
  let w := z+u
  have hwu : w * (z-u) = 1 := by dsimp [w]; linear_combination -hu
  have hw : w ≠ 0 := by intro h; norm_num [h] at hwu
  have hi : w⁻¹ = z-u := inv_eq_of_mul_eq_one_right hwu
  have hz : jouk w = z := by unfold jouk; rw [hi]; dsimp [w]; ring
  by_cases hn : 1 ≤ ‖w‖
  · exact ⟨w, hn, hz⟩
  · refine ⟨w⁻¹, ?_, ?_⟩
    · rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hw)).2 (lt_of_not_ge hn) |>.le
    · simpa [jouk, add_comm] using hz

set_option maxHeartbeats 1500000 in
lemma jouk_level {r : ℝ} (hr : 1 < r) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    (level (axisA r) (axisB r) (jouk w) ≤ 1 → ‖w‖ ≤ r) ∧
    (level (axisA r) (axisB r) (jouk w) = 1 → ‖w‖ = r) := by
  let s := ‖w‖
  let u := w.re / s
  let v := w.im / s
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hrs : 0 < r := by positivity
  have hrinv := inv_lt_one_of_one_lt₀ hr
  have hA : 0 < axisA r := by unfold axisA; positivity
  have hB : 0 < axisB r := by unfold axisB; linarith
  have hsA : 0 ≤ axisA s := by unfold axisA; positivity
  have hsB : 0 ≤ axisB s := by
    have hh : s⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hs0]
      exact hw
    unfold axisB
    change 1 ≤ s at hw
    linarith
  have hn : s^2 = w.re^2 + w.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have huv : u^2+v^2 = 1 := by
    dsimp [u,v]
    field_simp [hs0.ne']
    linarith
  have hre : (jouk w).re = axisA s * u := by
    simp [jouk, div_eq_mul_inv, Complex.add_re, Complex.inv_re, Complex.mul_re]
    change (w.re + w.re / Complex.normSq w) * (2⁻¹ : ℝ) = _
    rw [← Complex.sq_norm]
    unfold axisA u
    change (w.re + w.re / s^2) * (2⁻¹ : ℝ) = _
    field_simp [hs0.ne']
    <;> ring
  have him : (jouk w).im = axisB s * v := by
    simp [jouk, div_eq_mul_inv, Complex.add_im, Complex.inv_im, Complex.mul_im]
    change (w.im + -(w.im * (Complex.normSq w)⁻¹)) * (2⁻¹ : ℝ) = _
    rw [← Complex.sq_norm]
    unfold axisB v
    change (w.im + -(w.im * (s^2)⁻¹)) * (2⁻¹ : ℝ) = _
    field_simp [hs0.ne']
    <;> ring
  have hlev : level (axisA r) (axisB r) (jouk w) =
      (axisA s / axisA r)^2*u^2 + (axisB s / axisB r)^2*v^2 := by
    unfold level
    rw [hre, him]
    ring
  have hgt : r < s → 1 < level (axisA r) (axisB r) (jouk w) := by
    intro h
    obtain ⟨ha,hb⟩ := axis_cmp hr.le h
    have ha' : 1 < axisA s / axisA r := (lt_div_iff₀ hA).2 (by simpa using ha)
    have hb' : 1 < axisB s / axisB r := (lt_div_iff₀ hB).2 (by simpa using hb)
    rw [hlev]
    have ha'' : 0 < (axisA s / axisA r)^2-1 := by nlinarith
    have hb'' : 0 < (axisB s / axisB r)^2-1 := by nlinarith
    by_cases hz : u = 0
    · have hp : 0 < v^2 := by nlinarith
      nlinarith [mul_pos hb'' hp, mul_nonneg ha''.le (sq_nonneg u)]
    · nlinarith [mul_pos ha'' (sq_pos_of_ne_zero hz), mul_nonneg hb''.le (sq_nonneg v)]
  have hlt : s < r → level (axisA r) (axisB r) (jouk w) < 1 := by
    intro h
    obtain ⟨ha,hb⟩ := axis_cmp hw h
    have ha' : axisA s / axisA r < 1 := (div_lt_iff₀ hA).2 (by simpa using ha)
    have hb' : axisB s / axisB r < 1 := (div_lt_iff₀ hB).2 (by simpa using hb)
    rw [hlev]
    have ha'' : 0 < 1-(axisA s / axisA r)^2 := by
      nlinarith [div_nonneg hsA hA.le]
    have hb'' : 0 < 1-(axisB s / axisB r)^2 := by
      nlinarith [div_nonneg hsB hB.le]
    by_cases hz : u = 0
    · have hp : 0 < v^2 := by nlinarith
      nlinarith [mul_pos hb'' hp, mul_nonneg ha''.le (sq_nonneg u)]
    · nlinarith [mul_pos ha'' (sq_pos_of_ne_zero hz), mul_nonneg hb''.le (sq_nonneg v)]
  exact ⟨fun h => le_of_not_gt fun hh => (not_lt_of_ge h) (hgt hh),
    fun h => le_antisymm (le_of_not_gt fun hh => (hgt hh).ne' h)
      (le_of_not_gt fun hh => (hlt hh).ne h)⟩

noncomputable def summand (r : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  ((-1 : ℝ)^m * c r m : ℂ) * (Polynomial.Chebyshev.T ℂ (2*m+1)).eval z

lemma summand_bound {r : ℝ} (hr : 1 < r) {z : ℂ}
    (hz : level (axisA r) (axisB r) z ≤ 1) (m : ℕ) :
    ‖summand r m z‖ ≤ r⁻¹ ^ (2*m+1) / (1-r⁻¹^4) := by
  obtain ⟨w, hw, rfl⟩ := jouk_exists z
  have hw' := (jouk_level hr hw).1 hz
  have hw0 : w ≠ 0 := by intro h; norm_num [h] at hw
  have hv : 1/r ≤ ‖w‖ := by
    rw [one_div]
    exact (inv_lt_one_of_one_lt₀ hr).le.trans hw
  have hc : ‖(Polynomial.Chebyshev.T ℂ (2*m+1)).eval (jouk w)‖ ≤ r^(2*m+1) := by
    have h := cheb_eval hw0 (2*m+1)
    push_cast at h
    change 2 * (Polynomial.Chebyshev.T ℂ (2*(m : ℤ)+1)).eval (jouk w) = _ at h
    have hh := congrArg norm h
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hh
    have hi : ‖w⁻¹‖ ≤ r := by
      rw [norm_inv]
      exact (inv_le_one₀ (by linarith : 0 < ‖w‖)).2 hw |>.trans hr.le
    have hh' := norm_add_le (w^(2*m+1)) ((w⁻¹)^(2*m+1))
    rw [norm_pow, norm_pow] at hh'
    have h₁ := pow_le_pow_left₀ (norm_nonneg w) hw' (2*m+1)
    have h₂ := pow_le_pow_left₀ (norm_nonneg w⁻¹) hi (2*m+1)
    linarith
  have hh := (major_term hr (w := (r : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r), one_div]
    exact (inv_lt_one_of_one_lt₀ hr).le.trans hr.le)
    (by simp [abs_of_pos (by positivity : 0 < r)]) m).1
  simp only [term, idx_nat, zpow_natCast, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r), coef_c] at hh
  refine le_trans ?_ hh
  simp [summand, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

lemma series_zero {r : ℝ} (hr : 1 < r) : series r 0 = 0 := by
  have hh := series_laurent hr (w := Complex.I) (by simp) (by simpa using hr.le)
  have hi : Complex.I⁻¹ = -Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  simp only [div_self Complex.I_ne_zero, hi, add_neg_cancel, zero_div, term,
    one_zpow, mul_one] at hh
  have hc : (∑' j, (coef r j : ℂ)) = 0 := by
    change (∑' j, Complex.ofRealCLM (coef r j)) = 0
    rw [← Complex.ofRealCLM.map_tsum (coef_summable hr), coef_zero hr, map_zero]
  rw [hc, eq_comm, mul_eq_zero] at hh
  exact hh.resolve_left (by simp [Complex.I_ne_zero])

lemma boundary_norm {r : ℝ} (hr : 1 < r) {z : ℂ}
    (hz : level (axisA r) (axisB r) z = 1) :
    0 < hprime r ∧ ‖series r z‖ = hprime r / 4 := by
  obtain ⟨w, hw, rfl⟩ := jouk_exists z
  have hw' := (jouk_level hr hw).2 hz
  have hc := convolution hr (w / Complex.I) (by simpa using hw')
  have hp := hc.1.tsum_pos (fun j => by positivity) 0 (by
    exact mul_pos (by positivity) (sq_pos_of_ne_zero (inv_ne_zero (den_ne hr 0))))
  rw [lambert hr hc.1] at hp
  have hh : 0 < hprime r := Real.sqrt_pos.2 (mul_pos (by norm_num) hp)
  have he := hc.2
  rw [lambert hr hc.1, series_laurent hr hw hw'.le] at he
  rw [← Complex.sq_norm, norm_mul, show ‖(-2*Complex.I : ℂ)‖ = 2 by simp [norm_mul]] at he
  change (2 * ‖series r (jouk w)‖)^2 = _ at he
  have hsq : hprime r ^ 2 = 4 * ∑' m : ℕ, (2*(m : ℝ)+1)*c r m :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hp.le)
  exact ⟨hh, by nlinarith [norm_nonneg (series r (jouk w))]⟩

lemma level_cont (a b : ℝ) : Continuous (level a b) := by
  unfold level
  fun_prop

noncomputable def scale (a b : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨z.re/a,z.im/b⟩
  map_add' x y := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, add_div]
  map_smul' t z := by
    apply Complex.ext <;> simp [Complex.smul_re, Complex.smul_im] <;> ring

lemma ellipse_convex (a b : ℝ) : Convex ℝ (Ellipse a b) := by
  suffices hh : Ellipse a b = scale a b ⁻¹' Metric.ball 0 1 by
    rw [hh]
    exact (convex_ball (0 : ℂ) 1).linear_preimage (scale a b)
  ext z
  have hh : ‖scale a b z‖^2 = level a b z := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (z.re/a)*(z.re/a)+(z.im/b)*(z.im/b) = _
    unfold level
    ring
  change level a b z < 1 ↔ scale a b z ∈ Metric.ball 0 1
  rw [Metric.mem_ball, dist_zero_right, ← hh]
  constructor <;> intro h <;> nlinarith [norm_nonneg (scale a b z)]

lemma ellipse_bounded {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Bornology.IsBounded (Ellipse a b) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := a+b)).subset ?_
  intro z hz
  change level a b z < 1 at hz
  unfold level at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx : |z.re / a| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (z.im/b)]
  have hy : |z.im / b| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (z.re/a)]
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul] at hx
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb, one_mul] at hy
  have hsq := Complex.sq_norm z
  rw [Complex.normSq_apply] at hsq
  have hp := mul_nonneg (abs_nonneg z.re) (abs_nonneg z.im)
  have hh : ‖z‖ ≤ |z.re| + |z.im| := by
    by_contra! h
    have H := mul_pos (sub_pos.mpr h)
      (show 0 < ‖z‖ + (|z.re| + |z.im|) by
        linarith only [h, abs_nonneg z.re, abs_nonneg z.im])
    nlinarith only [H, hp, hsq, sq_abs z.re, sq_abs z.im]
  exact hh.trans (add_le_add hx hy)

end Elliptic369607

open Elliptic369607

theorem OMA.solution : type_of% @OMA.S_mo_369607.main := by
  intro a b ha hb hab r hr hra z hz
  have hra' : axisA r = a := by unfold axisA; linarith
  have hrinv := inv_lt_one_of_one_lt₀ hr
  have hB : 0 < axisB r := by unfold axisB; linarith
  have hAB : axisA r ^ 2 - axisB r ^ 2 = 1 := by
    unfold axisA axisB
    field_simp [show r ≠ 0 by positivity]
    <;> ring
  have hrb : axisB r = b := by rw [hra'] at hAB; nlinarith
  subst a
  subst b
  let U := Ellipse (axisA r) (axisB r)
  let K := {z : ℂ | level (axisA r) (axisB r) z ≤ 1}
  have ho : IsOpen U := isOpen_lt (level_cont _ _) continuous_const
  have hc : IsClosed K := isClosed_le (level_cont _ _) continuous_const
  have hUK : closure U ⊆ K := closure_minimal (fun x hx => (show level _ _ x < 1 from hx).le) hc
  have hbd (x : ℂ) (hx : x ∈ frontier U) : level (axisA r) (axisB r) x = 1 := by
    rw [frontier, ho.interior_eq] at hx
    exact le_antisymm (hUK hx.1) (le_of_not_gt hx.2)
  have hu := tendstoUniformlyOn_tsum (major_summable hr)
    (fun m x (hx : x ∈ K) => summand_bound hr hx m)
  have hdiff (s : Finset ℕ) : Differentiable ℂ (fun x => ∑ m ∈ s, summand r m x) := by
    apply Differentiable.fun_sum
    intro m hm
    exact (differentiable_const _).mul (Polynomial.differentiable _)
  have hcont : ContinuousOn (series r) K :=
    hu.continuousOn (Filter.Eventually.of_forall (fun s => (hdiff s).continuous.continuousOn)).frequently
  have hd : DifferentiableOn ℂ (series r) U :=
    (hu.mono (subset_closure.trans hUK)).tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun s => (hdiff s).differentiableOn) ho
  have hC : ∀ x ∈ closure U, ‖series r x‖ ≤ hprime r / 4 :=
    fun x hx => Complex.norm_le_of_forall_mem_frontier_norm_le
      (ellipse_bounded ha hb) ⟨hd, hcont.mono hUK⟩
      (fun y hy => (boundary_norm hr (hbd y hy)).2.le) hx
  have hone : level (axisA r) (axisB r) (axisA r : ℂ) = 1 := by
    simp [level, div_self ha.ne']
  have hp := (boundary_norm hr hone).1
  have hlt : ‖series r z‖ < hprime r / 4 := by
    apply lt_of_le_of_ne (hC z (subset_closure hz))
    intro he
    have hm : IsMaxOn (norm ∘ series r) U z :=
      fun x hx => (hC x (subset_closure hx)).trans_eq he.symm
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (ellipse_convex _ _).isPreconnected ho hd hz hm
    have hzero : (0 : ℂ) ∈ U := by change level _ _ _ < 1; simp [level]
    have hh := hconst hzero
    change series r 0 = series r z at hh
    rw [series_zero hr] at hh
    rw [← hh, norm_zero] at he
    linarith
  unfold h
  rw [norm_mul]
  have hnorm : ‖(4 / (hprime r : ℂ))‖ = 4 / hprime r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    norm_num
  rw [hnorm]
  calc
    _ < (4 / hprime r) * (hprime r / 4) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = 1 := by field_simp [hp.ne']
