import OMAStatements.S_mo_103533
import Mathlib

open OMA.S_mo_103533
namespace FlagProof
open Polynomial
variable {n : ℕ} {R : Type} [CommRing R]

lemma bin (i : Fin n) (a b : R[X]) :
    ∑ k : Fin n, C (i.val.choose k.val : R) * (a ^ k.val * b ^ (n-1-k.val)) =
    (a+b)^i.val * b^(n-1-i.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => C (i.val.choose k : R) * (a^k * b^(n-1-k))),
    add_pow, Finset.sum_mul]
  trans ∑ k ∈ Finset.range (i.val+1), C (i.val.choose k : R) * (a^k * b^(n-1-k))
  · symm
    apply Finset.sum_subset (Finset.range_mono i.isLt)
    intro k _ h
    simp at h
    simp [Nat.choose_eq_zero_of_lt (show i.val < k by omega)]
  · apply Finset.sum_congr rfl
    intro k hk
    simp at hk
    rw [show n-1-k = (i.val-k)+(n-1-i.val) by omega, pow_add]
    rw [map_natCast]
    ring

lemma pe (i j : Fin n) : pascalLower n R i j = (i.val.choose j.val : R) := by
  by_cases h : j ≤ i
  · simp [pascalLower,h]
  · simp [pascalLower,h,Nat.choose_eq_zero_of_lt (show i.val < j.val by omega)]

lemma pinv (n : ℕ) (R : Type) [CommRing R] :
    pascalLower n R * pascalLowerInv n R = 1 := by
  ext i j
  have h := congrArg (fun p : R[X] => p.coeff j.val) (bin i (X + C (-1 : R)) 1)
  simp only [one_pow, mul_one, map_neg, map_one, add_assoc, neg_add_cancel, add_zero,
    finsetSum_coeff, coeff_C_mul, coeff_X_pow] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [pe]
  convert h using 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [← map_one (C : R →+* R[X]), ← map_neg, coeff_X_add_C_pow]
    by_cases hj : j ≤ k
    · simp [pascalLowerInv,hj]
    · simp [pascalLowerInv,hj,Nat.choose_eq_zero_of_lt (show k.val < j.val by omega)]
  · simp [Fin.ext_iff, eq_comm]

lemma wl (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (longestWeyl n R * M) i j = M i.rev j := by
  have e (k : Fin n) : i.val + k.val + 1 = n ↔ k = i.rev := by
    simp only [Fin.ext_iff, Fin.val_rev]
    omega
  simp [Matrix.mul_apply, longestWeyl, e]

lemma wr (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (M * longestWeyl n R) i j = M i j.rev := by
  have e (k : Fin n) : k.val + j.val + 1 = n ↔ k = j.rev := by
    simp only [Fin.ext_iff, Fin.val_rev]
    omega
  simp [Matrix.mul_apply, longestWeyl, e]

lemma pb (n : ℕ) (R : Type) [CommRing R] :
    pascalLower n R * bruhatB2 n R = longestWeyl n R * pascalLower n R := by
  ext i j
  have h := congrArg (fun p : R[X] => p.coeff j.val) (bin i (C (-1 : R) * X) (X+1))
  have ee : C (-1 : R) * X + (X+1) = 1 := by simp
  rw [ee, one_pow, one_mul] at h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_add_one_pow] at h
  rw [Matrix.mul_apply, wl, pe, Fin.val_rev, show n-(i.val+1) = n-1-i.val by omega]
  simp_rw [pe]
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, mul_assoc (C (-1 : R) ^ _), ← map_pow, coeff_C_mul,
    mul_comm (X ^ k.val), coeff_mul_X_pow', coeff_X_add_one_pow]
  simp only [bruhatB2, Matrix.of_apply, Fin.le_def]
  split_ifs <;> first | rfl | simp only [mul_zero]

lemma ww (n : ℕ) (R : Type) [CommRing R] :
    longestWeyl n R * longestWeyl n R = 1 := by
  ext i j
  rw [wl, Matrix.one_apply]
  have e : i.rev.val + j.val + 1 = n ↔ i = j := by
    rw [Fin.val_rev, Fin.ext_iff]
    omega
  simp only [longestWeyl, Matrix.of_apply, e]

lemma b1 (n : ℕ) (R : Type) [CommRing R] :
    bruhatB1 n R = longestWeyl n R * pascalLower n R * longestWeyl n R := by
  ext i j
  rw [wr, wl, pe]
  by_cases h : i ≤ j
  · have e : j.rev.val = i.rev.val - (j.val-i.val) := by
      simp only [Fin.val_rev]
      omega
    rw [e, Nat.choose_symm (show j.val-i.val ≤ i.rev.val by rw [Fin.val_rev]; omega)]
    simp [bruhatB1,h,Fin.val_rev, show n-(i.val+1) = n-1-i.val by omega]
  · rw [Nat.choose_eq_zero_of_lt (show i.rev.val < j.rev.val by simp only [Fin.val_rev]; omega)]
    simp [bruhatB1,h]

lemma ip (n : ℕ) (R : Type) [CommRing R] :
    pascalLowerInv n R * pascalLower n R = 1 :=
  mul_eq_one_comm.mp (pinv n R)

lemma bb (n : ℕ) (R : Type) [CommRing R] :
    bruhatB2 n R * bruhatB2 n R = 1 := by
  calc
    _ = pascalLowerInv n R * (pascalLower n R * bruhatB2 n R * bruhatB2 n R) := by
      rw [← mul_assoc, ← mul_assoc, ip, one_mul]
    _ = 1 := by
      rw [pb, mul_assoc (longestWeyl n R), pb, ← mul_assoc (longestWeyl n R), ww, one_mul, ip]

lemma fac (n : ℕ) (R : Type) [CommRing R] :
    pascalLower n R = bruhatB1 n R * longestWeyl n R * bruhatB2 n R := by
  rw [b1, mul_assoc _ (longestWeyl n R) (longestWeyl n R), ww, mul_one, ← pb,
    mul_assoc, bb, mul_one]

lemma unitP (n : ℕ) (R : Type) [CommRing R] : IsUnitLower (pascalLower n R) := by
  constructor
  · intro i
    simp [pascalLower]
  · intro i j h
    simp [pascalLower,not_le.mpr h]

lemma ua (n : ℕ) (R : Type) [CommRing R] : IsUpperTri (bruhatB1 n R) := by
  intro i j h
  simp [bruhatB1,not_le.mpr h]

lemma ub (n : ℕ) (R : Type) [CommRing R] : IsUpperTri (bruhatB2 n R) := by
  intro i j h
  simp [bruhatB2,not_le.mpr h]

variable {A B : Matrix (Fin n) (Fin n) R}

lemma up (ha : IsUpperTri A) (hb : IsUpperTri B) : IsUpperTri (A*B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge k i with e|e
  · rw [ha i k e, zero_mul]
  · rw [hb k j (h.trans_le e), mul_zero]

lemma strict (ha : IsUpperTri A) (hb : IsStrictUpper B) :
    IsStrictUpper (A*B*A) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge j k with e|e
  · rw [ha k j e, mul_zero]
  rw [Matrix.mul_apply]
  suffices (∑ l, A i l * B l k) = 0 by rw [this, zero_mul]
  apply Finset.sum_eq_zero
  intro l _
  rcases lt_or_ge l i with f|f
  · rw [ha i l f, zero_mul]
  · rw [hb l k (e.trans (h.trans f)), mul_zero]

lemma surj (Z : Matrix (Fin n) (Fin n) R) (hz : IsStrictLower Z) :
    ∃ X, IsStrictUpper X ∧ cotangentMap (pascalLower n R) (pascalLowerInv n R) X = Z := by
  let W := longestWeyl n R
  let U := bruhatB1 n R
  let V := bruhatB2 n R
  let H := W * pascalLowerInv n R * W
  have hw : W * W = 1 := ww n R
  have hv : V * V = 1 := bb n R
  have hu : U * H = 1 := by
    unfold U H
    rw [b1]
    change W * pascalLower n R * W * (W * pascalLowerInv n R * W) = 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ W W, hw, mul_one,
      mul_assoc W, pinv, mul_one, hw]
  have ht : IsUpperTri H := by
    intro i j h
    unfold H W
    rw [wr,wl]
    have e : ¬ j.rev ≤ i.rev := by simp only [Fin.le_def,Fin.val_rev]; omega
    simp only [pascalLowerInv,Matrix.of_apply,if_neg e]
  have he : pascalLowerInv n R = V * W * H := by
    have t : pascalLower n R * (V * W * H) = 1 := by
      rw [fac]
      change U * W * V * (V * W * H) = 1
      rw [← mul_assoc, ← mul_assoc _ V W, mul_assoc _ V V, hv, mul_one,
        mul_assoc _ W W, hw, mul_one, hu]
    exact left_inv_eq_right_inv (ip n R) t
  let M := H * Z * U
  let Y := projStrictLower M
  refine ⟨V * (W * Y * W) * V, strict (ub n R) ?_, ?_⟩
  · intro i j h
    unfold W
    rw [wr,wl]
    have e : ¬ j.rev < i.rev := by simp only [Fin.lt_def,Fin.val_rev]; omega
    simp only [Y,projStrictLower,Matrix.of_apply,if_neg e]
  · unfold cotangentMap
    rw [fac,he]
    change projStrictLower (U * W * V * (V * (W * Y * W) * V) * (V * W * H)) = Z
    have cancelV (T : Matrix (Fin n) (Fin n) R) : V * (V * T) = T := by
      rw [← mul_assoc,hv,one_mul]
    have cancelW (T : Matrix (Fin n) (Fin n) R) : W * (W * T) = T := by
      rw [← mul_assoc,hw,one_mul]
    simp only [mul_assoc,cancelV,cancelW]
    have hm : IsUpperTri (M-Y) := by
      intro i j h
      simp [Y,projStrictLower,h]
    have hq : IsUpperTri (Z - U * (Y * H)) := by
      have q := up (up (ua n R) hm) ht
      change IsUpperTri (U * (H * Z * U - Y) * H) at q
      rwa [mul_sub, sub_mul, ← mul_assoc U (H * Z), ← mul_assoc U H,
        hu, one_mul, mul_assoc Z, hu, mul_one, mul_assoc U Y] at q
    ext i j
    by_cases h : j < i
    · simpa [projStrictLower,h] using
        (sub_eq_zero.mp (show Z i j - (U * (Y * H)) i j = 0 from hq i j h)).symm
    · simp [projStrictLower,h,hz i j (le_of_not_gt h)]

end FlagProof
namespace FlagProof
open MvPolynomial
variable {R : Type} [CommRing R]

lemma inj (R : Type) [CommRing R] : Function.Injective (sl2Comorphism R) := by
  let g := eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then -Polynomial.X else (1 : Polynomial R))
  have h : g.comp (sl2Comorphism R) = RingHom.id (Polynomial R) := by
    ext r
    · simp [sl2Comorphism,g]
    · simp [sl2Comorphism,g]
  exact Function.LeftInverse.injective (f := sl2Comorphism R) (g := g)
    (fun p => DFunLike.congr_fun h p)

noncomputable def deg (k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (2*k)

lemma imageTerm (a : R) (k : ℕ) :
    sl2Comorphism R (Polynomial.C a * (-Polynomial.X)^k) = monomial (deg k) a := by
  rw [map_mul,map_pow,map_neg]
  have hc : sl2Comorphism R (Polynomial.C a) = C a := by simp [sl2Comorphism]
  have hx : -sl2Comorphism R Polynomial.X = X 0 * X 1 ^ 2 := by simp [sl2Comorphism]
  rw [hc,hx,mul_pow,← pow_mul,X_pow_eq_monomial,X_pow_eq_monomial,
    monomial_mul,C_mul_monomial,mul_one,mul_one]
  rfl

lemma rangeIff (P : MvPolynomial (Fin 2) R) :
    P ∈ Set.range (sl2Comorphism R) ↔
      ∀ d : Fin 2 →₀ ℕ, coeff d P ≠ 0 → d 1 = 2 * d 0 := by
  constructor
  · rintro ⟨p,rfl⟩ d
    contrapose!
    intro h
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,coeff_add,hp,hq,add_zero]
    | monomial k a =>
      have he : deg k ≠ d := by
        rintro rfl
        simp [deg] at h
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have t : Polynomial.C a * Polynomial.X^k =
          Polynomial.C (a * (-1)^k) * (-Polynomial.X)^k := by
        rw [map_mul,map_pow,map_neg,map_one,mul_assoc,← mul_pow]
        simp
      rw [t,imageTerm,coeff_monomial]
      simp [he]
  · intro h
    refine ⟨∑ d ∈ P.support, Polynomial.C (coeff d P) * (-Polynomial.X)^(d 0), ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ (as_sum P).symm
    apply Finset.sum_congr rfl
    intro d hd
    have e : deg (d 0) = d := by
      ext i
      fin_cases i <;> simp [deg,h d (mem_support_iff.mp hd)]
    rw [imageTerm,e]

lemma outside (R : Type) [CommRing R] [Nontrivial R] (i : Fin 2) :
    X i ∉ Set.range (sl2Comorphism R) := by
  intro hi
  have h := (rangeIff _).mp hi (Finsupp.single i 1) (by simp)
  fin_cases i <;> norm_num [Finsupp.single_apply] at h

lemma torus {n : ℕ} (d e : Fin n → R) (hd : ∀ i, d i * e i = 1)
    (u v x : Matrix (Fin n) (Fin n) R) :
    let D := Matrix.diagonal d
    let E := Matrix.diagonal e
    cotangentMap (D*u*E) (D*v*E) (D*x*E) = D * cotangentMap u v x * E := by
  intro D E
  have he : E * D = 1 := by
    unfold E D
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i => e i * d i) = fun _ => 1 := funext fun i => (mul_comm _ _).trans (hd i)
    rw [h,Matrix.diagonal_one]
  have cancel (T : Matrix (Fin n) (Fin n) R) : E * (D * T) = T := by
    rw [← mul_assoc,he,one_mul]
  unfold cotangentMap
  simp only [mul_assoc,cancel]
  ext i j
  simp only [projStrictLower,Matrix.of_apply]
  by_cases h : j < i <;>
    simp [← mul_assoc,D,E,Matrix.diagonal_mul,Matrix.mul_diagonal,projStrictLower,h]

end FlagProof
open FlagProof

theorem OMA.solution : type_of% @OMA.S_mo_103533.main := by
  refine ⟨fun n R _ => ⟨unitP n R, ua n R, ub n R, pinv n R, ip n R, fac n R⟩,
    fun _ _ _ Z => surj Z, ?_, ?_, ?_, fun R _ => ⟨inj R, rangeIff⟩,
    fun R _ _ => ⟨outside R 0, outside R 1⟩, ?_⟩
  · intro n R _ α f g h Z hz
    obtain ⟨X,hx,he⟩ := surj Z hz
    rw [← he]
    exact h _ _ _ (unitP n R) (pinv n R) (ip n R) hx
  · intro n R _ d e hd u v x D E
    refine ⟨torus d e hd u v x, ?_⟩
    intro i j _
    unfold D E
    rw [torus d e hd u v x, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  · intro R _ x y
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2U,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
    · norm_num [cotangentMap,projStrictLower,sl2U,sl2X,Matrix.mul_apply,Fin.sum_univ_succ]
      <;> ring
  · intro R _ a b c x y w
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl3U,sl3UInv,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> ring
    · norm_num [cotangentMap,projStrictLower,sl3U,sl3UInv,sl3X,Matrix.mul_apply,Fin.sum_univ_succ]
      simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        show (1 : Fin 3) < ⟨2, by decide⟩ by decide,
        show (0 : Fin 3) < ⟨2, by decide⟩ by decide, if_true, if_false]
      refine ⟨?_, ?_, ?_⟩ <;> ring
