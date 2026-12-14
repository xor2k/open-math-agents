import OMAStatements.S_mo_507425
import Mathlib

open OMA.S_mo_507425 PowerSeries
namespace Formal507425

abbrev S := PowerSeries ℤ

lemma fixed (f : S → S)
    (hf : ∀ u v, ∃ t, f u - f v = X * (u - v) * t) :
    ∃! u, u = f u := by
  have step (k : ℕ) (u v : S) (h : X ^ k ∣ u - v) :
      X ^ (k+1) ∣ f u - f v := by
    obtain ⟨t, ht⟩ := hf u v
    rw [ht, pow_succ']
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ h) _
  let g (n : ℕ) := f^[n] (0 : S)
  have gs (n : ℕ) : g (n+1) = f (g n) := Function.iterate_succ_apply' _ _ _
  have close (k m n : ℕ) (hm : k ≤ m) (hn : k ≤ n) :
      X ^ k ∣ g m - g n := by
    induction k generalizing m n with
    | zero => simp
    | succ k ih =>
      cases m <;> cases n <;> try omega
      rw [gs, gs]
      exact step _ _ _ (ih _ _ (by omega) (by omega))
  let u : S := mk fun i => coeff i (g (i+1))
  have approx (n : ℕ) : X ^ n ∣ u - g n := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub, show coeff i u = _ from coeff_mk i _]
    simpa only [map_sub] using X_pow_dvd_iff.mp
      (close (i+1) (i+1) n le_rfl hi) i (by omega)
  have hu : u = f u := by
    ext i
    change coeff i (mk _) = _
    rw [coeff_mk, gs]
    exact (sub_eq_zero.mp (by simpa only [map_sub] using X_pow_dvd_iff.mp (step i _ _ (approx i)) i (by omega))).symm
  refine ⟨u, hu, ?_⟩
  intro v hv
  have allk (k : ℕ) : X ^ k ∣ v - u := by
    induction k with
    | zero => simp
    | succ k ih => rw [hv, hu]; exact step k _ _ ih
  ext i
  exact sub_eq_zero.mp (by simpa only [map_sub] using X_pow_dvd_iff.mp (allk (i+1)) i (by omega))

set_option maxHeartbeats 1600000 in
lemma diff (a b c d e s : ℤ) (x y : S)
    (w : WeierstrassRel a b c d e x y)
    (hx : constantCoeff x = 1) (hy : constantCoeff y = -s)
    (hs : s ^ 2 = 1) :
    ∃ F, constantCoeff F = s ∧ PullbackDiffRel a c x y F := by
  let A := 3*x^2 + 2*C b*X^2*x + C d*X^4 - C a*X*y
  let B := 2*y + C a*X*x + C c*X^3
  let P := X * derivative ℤ x - 2*x
  let Q := X * derivative ℤ y - 3*y
  have h : A * P = B * Q := by
    unfold WeierstrassRel at w
    have dw := congrArg (derivative ℤ) w
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow,
      derivative_X, derivative_C, smul_eq_mul, nsmul_eq_mul] at dw
    norm_num only at dw
    dsimp [A, B, P, Q]
    linear_combination 6 * w - X * dw
  have unit : IsUnit (A + C s * B) := by
    apply isUnit_iff_constantCoeff.mpr
    convert isUnit_one using 1
    norm_num [map_ofNat,A,B,hx,hy]
    nlinarith
  obtain ⟨r, hr⟩ := unit.exists_right_inv
  refine ⟨(Q + C s * P) * r, ?_, ?_⟩
  · have cr := congrArg constantCoeff hr
    norm_num [map_ofNat,A,B,hx,hy] at cr
    norm_num [map_ofNat,Q,P,hx,hy]
    linear_combination s * cr + 2 * s * constantCoeff r * hs
  · change P = (Q + C s * P) * r * B
    linear_combination r * h - P * hr

noncomputable def phi (a b c d e : ℤ) (z u : S) : S :=
  z^3 + C a*X*z*u + C b*X^2*z^2*u + C c*X^3*u^2 +
    C d*X^4*z*u^2 + C e*X^6*u^3

set_option maxHeartbeats 1000000 in
lemma build (a b c d e : ℤ) (z : S)
    (hz : constantCoeff z = 1 ∨ constantCoeff z = -1) :
    ∃ u v : S, constantCoeff u = constantCoeff z ∧ u = phi a b c d e z u ∧
      (∀ t, t = phi a b c d e z t → t = u) ∧ v*u = 1 ∧
      constantCoeff v = constantCoeff z ∧
      WeierstrassRel a b c d e (z*v) (-v) := by
  obtain ⟨u, hu, uniq⟩ := fixed (phi a b c d e z) (by
    intro u v
    refine ⟨C a*z + C b*X*z^2 + C c*X^2*(u+v) + C d*X^3*z*(u+v) +
      C e*X^5*(u^2+u*v+v^2), ?_⟩
    unfold phi
    ring)
  have cu : constantCoeff u = constantCoeff z := by
    conv_lhs => rw [hu]
    rcases hz with h|h <;> norm_num [phi,h]
  have iu : IsUnit u := by
    rw [isUnit_iff_constantCoeff, cu]
    rcases hz with h|h <;> simp [h]
  obtain ⟨v,hv⟩ := iu.exists_left_inv
  refine ⟨u,v,cu,hu,fun t ht => uniq t ht,hv,?_,?_⟩
  · have cv := congrArg constantCoeff hv
    rcases hz with h|h <;> simp [cu,h] at cv ⊢ <;> linarith
  · unfold WeierstrassRel
    apply (iu.pow 3).mul_left_cancel
    unfold phi at hu
    ring_nf
    grind [show v*u = 1 from hv]

lemma rational (x y f : ℚ) (w : y^2 = x^3) (p : - (2*x) = f*(2*y))
    (hx : x ≠ 0) : f ≠ 0 ∧ f^2*x = 1 ∧ f^3*y = -1 := by
  have h : f*y = -x := by linarith
  have h2 : f^2*x = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hx)
    calc
      _ = f^2*x^3 := by ring
      _ = (-x)^2 := by rw [← w, ← mul_pow, h]
      _ = _ := by ring
  refine ⟨fun hf => hx (by rw [hf] at h; linarith), h2, ?_⟩
  linear_combination f^2 * h - h2

lemma first (x y : PowerSeries ℚ)
    (w : WeierstrassRel 0 0 0 (-1) 0 x y)
    (p : PullbackDiffRel 0 0 x y (1 + X))
    (hx : constantCoeff x = 1) (hy : constantCoeff y = -1) :
    coeff 1 x = -1 ∧ coeff 1 y = 3/2 := by
  unfold WeierstrassRel at w
  unfold PullbackDiffRel at p
  have dw := congrArg constantCoeff (congrArg (derivative ℚ) w)
  have dp := congrArg constantCoeff (congrArg (derivative ℚ) p)
  have dc (t : PowerSeries ℚ) : constantCoeff (derivative ℚ t) = coeff 1 t := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simp
  norm_num [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    map_ofNat, dc, hx, hy] at dw dp
  constructor <;> linarith

end Formal507425
open Formal507425

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_507425.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro a b c d e
    obtain ⟨u,v,cu,hu,uniq,hv,cv,w⟩ := build a b c d e 1 (by simp)
    simp only [map_one, one_mul] at cu cv w
    obtain ⟨f,cf,p⟩ := diff a b c d e 1 v (-v) w cv (by simp [cv]) rfl
    refine ⟨u,cu,?_,?_,v,-v,f,hv,rfl,cf,w,p⟩
    · simpa only [phi, one_pow, mul_one] using hu
    · intro t _ ht
      apply uniq
      simpa only [phi, one_pow, mul_one] using ht
  · intro a b c d e z hz
    obtain ⟨u,v,_,_,_,_,cv,w⟩ := build a b c d e z hz
    have hs : constantCoeff z ^ 2 = 1 := by
      rcases hz with h|h <;> norm_num [h]
    have hx : constantCoeff (z*v) = 1 := by rw [map_mul,cv,← sq,hs]
    have hy : constantCoeff (-v) = -constantCoeff z := by rw [map_neg,cv]
    obtain ⟨f,cf,p⟩ := diff a b c d e _ _ _ w hx hy hs
    exact ⟨_,_,f,hx,hy,cf,w,p,mul_neg _ _⟩
  · intro a b c d e x y f w p hx _
    unfold WeierstrassRel at w
    unfold PullbackDiffRel at p
    have cw := congrArg constantCoeff w
    have cp := congrArg constantCoeff p
    simp [map_ofNat] at cw cp
    obtain ⟨hf,h2,h3⟩ := rational _ _ _ cw cp hx
    refine ⟨hf,h2,h3,?_⟩
    rintro ⟨t,rfl⟩ ⟨m,hm⟩
    rw [← hm, ← coeff_zero_eq_constantCoeff_apply, coeff_map] at h2
    simp only [Int.coe_castRingHom] at h2
    have hi : m^2 * coeff 0 t = 1 := by exact_mod_cast h2
    have hd : m ∣ 1 := ⟨m * coeff 0 t, by linear_combination -hi⟩
    rw [← hm]
    rw [← isUnit_iff_dvd_one, Int.isUnit_iff] at hd
    rcases hd with h|h <;> simp [h]
  · intro a b c d e x y w hx hy
    obtain ⟨f,cf,p⟩ := diff a b c d e 1 x y w hx hy rfl
    have iy : IsUnit y := by simp [isUnit_iff_constantCoeff, hy]
    obtain ⟨r,hr⟩ := iy.exists_left_inv
    have cr := congrArg constantCoeff hr
    simp [hy] at cr
    exact ⟨-x*r,f,by simp [hx,cr],cf,by rw [mul_assoc,hr,mul_one],p⟩
  · intro x y w p hx hy
    obtain ⟨h,k⟩ := first x y w p hx hy
    refine ⟨h,k,?_⟩
    rintro ⟨t,rfl⟩
    rw [coeff_map, Int.coe_castRingHom] at k
    have hh : (2 : ℚ) * ((coeff 1 t : ℤ) : ℚ) = 3 := by linarith
    have hi : 2 * coeff 1 t = 3 := by exact_mod_cast hh
    omega
