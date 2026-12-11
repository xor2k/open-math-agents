import OMAStatements.S_mo_481569
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

open scoped BigOperators
open OMA.S_mo_481569

namespace OMA.SiegelProof

private theorem halfInt_scale {p a b c : ℤ} (hp : 0 < p) :
    IsHalfIntSym2 (p * a, p * b, p * c) ↔ IsHalfIntSym2 (a, b, c) := by
  change (0 ≤ p * a ∧ 0 ≤ p * c ∧ (p * b) * (p * b) ≤ 4 * (p * a) * (p * c)) ↔
    (0 ≤ a ∧ 0 ≤ c ∧ b * b ≤ 4 * a * c)
  have he : p * p * (4 * a * c - b * b) = 4 * (p * a) * (p * c) - (p * b) * (p * b) := by ring
  constructor
  · rintro ⟨ha, hc, h⟩
    refine ⟨nonneg_of_mul_nonneg_right ha hp, nonneg_of_mul_nonneg_right hc hp, ?_⟩
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (mul_pos hp hp)
    rw [he]
    exact sub_nonneg.mpr h
  · rintro ⟨ha, hc, h⟩
    refine ⟨mul_nonneg hp.le ha, mul_nonneg hp.le hc, sub_nonneg.mp ?_⟩
    rw [← he]
    exact mul_nonneg (mul_nonneg hp.le hp.le) (sub_nonneg.mpr h)

private theorem halfInt_inf {p a b c : ℤ} (hp : 0 < p) (hd : p ∣ c)
    (h : IsHalfIntSym2 (p * a, b, c / p)) : IsHalfIntSym2 (a, b, c) := by
  have he : c / p * p = c := Int.ediv_mul_cancel hd
  obtain ⟨ha, hc, hh⟩ := h
  change 0 ≤ p * a at ha
  change 0 ≤ c / p at hc
  change b * b ≤ 4 * (p * a) * (c/p) at hh
  refine ⟨nonneg_of_mul_nonneg_right ha hp, he ▸ mul_nonneg hc hp.le, ?_⟩
  change b * b ≤ 4 * a * c
  rw [← he]
  nlinarith only [hh]

private theorem halfInt_j {p a b c j : ℤ} (hp : 0 < p)
    (hd : p ∣ a + b * j + c * j * j)
    (h : IsHalfIntSym2 ((a + b * j + c * j * j)/p, b + 2 * c * j, p * c)) :
    IsHalfIntSym2 (a, b, c) := by
  let u := (a + b * j + c * j * j)/p
  have he : u * p = a + b * j + c * j * j := Int.ediv_mul_cancel hd
  obtain ⟨hu, hc, hh⟩ := h
  change 0 ≤ u at hu
  change 0 ≤ p * c at hc
  change (b + 2 * c * j) * (b + 2 * c * j) ≤ 4 * u * (p * c) at hh
  have hc' := nonneg_of_mul_nonneg_right hc hp
  have hb : b * b ≤ 4 * a * c := by
    have hh' : (b + 2 * c * j) * (b + 2 * c * j) ≤ 4 * (u * p) * c := by nlinarith only [hh]
    rw [he] at hh'
    nlinarith only [hh']
  refine ⟨?_, hc', hb⟩
  change 0 ≤ a
  rcases hc'.eq_or_lt with hc0 | hcpos
  · have hb0 : b = 0 := by
      rw [← hc0] at hb
      nlinarith only [hb]
    rw [← hc0, hb0] at he
    simp only [zero_mul, add_zero] at he
    exact he ▸ mul_nonneg hu hp.le
  · apply nonneg_of_mul_nonneg_left _ hcpos
    nlinarith only [hb, sq_nonneg b]

private theorem hecke_support (k p : ℕ) (hp : 2 ≤ p) (R : Type) [CommRing R]
    (f : SiegelQExp R) (hf : SupportedOnHalfInt f) : SupportedOnHalfInt (siegelHeckeP k p f) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  rintro ⟨a, b, c⟩ h
  have hs : f ((p : ℤ) * a, (p : ℤ) * b, (p : ℤ) * c) = 0 :=
    hf _ (fun ht => h ((halfInt_scale hpz).mp ht))
  have hi : (if (p : ℤ) ∣ c then f ((p : ℤ) * a, b, c/(p : ℤ)) else 0) = 0 := by
    split_ifs with hd <;> try rfl
    exact hf _ (fun ht => h (halfInt_inf hpz hd ht))
  have hj : (∑ j : Fin p, if (p : ℤ) ∣ a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ) then
      f ((a + b * (j.val : ℤ) + c * (j.val : ℤ) * (j.val : ℤ))/(p : ℤ), b + 2 * c * (j.val : ℤ), (p : ℤ) * c)
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hd <;> try rfl
    exact hf _ (fun ht => h (halfInt_j hpz hd ht))
  have hd : (if (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c then
      f (a/(p : ℤ), b/(p : ℤ), c/(p : ℤ)) else 0) = 0 := by
    split_ifs with hh <;> try rfl
    obtain ⟨ha, hb, hc⟩ := hh
    apply hf
    intro ht
    apply h
    have hs' := (halfInt_scale hpz).mpr ht
    simpa only [mul_comm (p : ℤ), Int.ediv_mul_cancel ha, Int.ediv_mul_cancel hb,
      Int.ediv_mul_cancel hc] using hs'
  simp only [siegelHeckeP, hs, hi, hj, hd, add_zero, mul_zero]

private theorem hecke_map (k p : ℕ) (R S : Type) [CommRing R] [CommRing S]
    (φ : R →+* S) (f : SiegelQExp R) :
    siegelHeckeP k p (mapQExp φ f) = mapQExp φ (siegelHeckeP k p f) := by
  funext t
  simp only [siegelHeckeP, mapQExp, map_add, map_mul, map_pow, map_natCast, map_sum,
    apply_ite φ, map_zero]

private theorem hecke_linear (k p : ℕ) : IsCLinearOp (siegelHeckeP (R := ℂ) k p) := by
  constructor
  · intro f g
    have hadd (q : Prop) [Decidable q] (x y : ℂ) :
        (if q then x + y else 0) = (if q then x else 0) + (if q then y else 0) := by
      split <;> simp_all
    funext t
    simp only [siegelHeckeP, Pi.add_apply, hadd, Finset.sum_add_distrib, mul_add]
    ring
  · intro α f
    have hmul (q : Prop) [Decidable q] (x : ℂ) :
        (if q then α * x else 0) = α * (if q then x else 0) := by
      split <;> simp_all
    funext t
    simp only [siegelHeckeP, Pi.smul_apply, smul_eq_mul, hmul, ← Finset.mul_sum]
    ring

private theorem hecke_mix (k : ℕ) (f : SiegelQExp ℂ) :
    siegelHeckeP k 2 f (1, 0, 1) = f (2, 0, 2) + (2 : ℂ) ^ (k - 2) * f (1, 2, 2) := by
  norm_num [siegelHeckeP, Fin.sum_univ_two]

private def operatorLinearMap (T : SiegelQExp ℂ → SiegelQExp ℂ) (h : IsCLinearOp T) :
    SiegelQExp ℂ →ₗ[ℂ] SiegelQExp ℂ where
  toFun := T
  map_add' := h.1
  map_smul' := h.2

private def combine {d : ℕ} (B : Fin d → SiegelQExp ℂ) :
    (Fin d → ℂ) →ₗ[ℂ] SiegelQExp ℂ where
  toFun := linCombC B
  map_add' x y := by
    funext t
    simp [linCombC, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    funext t
    simp [linCombC, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem combine_sum {d : ℕ} (B : Fin d → SiegelQExp ℂ) (c : Fin d → ℂ) :
    combine B c = ∑ i, c i • B i := by
  funext t
  simp [combine, linCombC, Finset.sum_apply, smul_eq_mul]

private theorem charpoly_of_eigenvector {R : Type} [CommRing R] [Nontrivial R]
    (φ : R →+* ℂ) {d : ℕ} (A : Matrix (Fin d) (Fin d) R) (c : Fin d → ℂ) (lam : ℂ)
    (hc : c ≠ 0) (he : (A.map φ).mulVec c = lam • c) :
    A.charpoly.Monic ∧ A.charpoly.natDegree = d ∧ Polynomial.eval₂ φ lam A.charpoly = 0 := by
  refine ⟨A.charpoly_monic, by simp, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c, hc, ?_⟩
  rw [Matrix.sub_mulVec, he, sub_eq_zero]
  ext i
  simp [Matrix.mulVec_apply_eq_sum, Matrix.scalar_apply, Matrix.diagonal, smul_eq_mul, ite_mul]

private theorem represented_eigenvalue {R : Type} [CommRing R] [Nontrivial R]
    (φ : R →+* ℂ) {d : ℕ} (B : Fin d → SiegelQExp ℂ)
    (hB : ∀ c, linCombC B c = 0 → ∀ i, c i = 0)
    (T : SiegelQExp ℂ → SiegelQExp ℂ) (hT : IsCLinearOp T)
    (A : Matrix (Fin d) (Fin d) R)
    (hA : ∀ i, T (B i) = linCombC B (fun j => φ (A j i)))
    (c : Fin d → ℂ) (lam : ℂ) (hc : linCombC B c ≠ 0)
    (he : T (linCombC B c) = lam • linCombC B c) :
    A.charpoly.Monic ∧ A.charpoly.natDegree = d ∧ Polynomial.eval₂ φ lam A.charpoly = 0 := by
  have hinj : Function.Injective (combine B) := by
    apply (injective_iff_map_eq_zero (combine B)).mpr
    exact fun x hx => funext (hB x hx)
  have hcomm : T (combine B c) = combine B ((A.map φ).mulVec c) := by
    calc
      T (combine B c) = ∑ i, c i • T (B i) := by
        change operatorLinearMap T hT (combine B c) = _
        rw [combine_sum, map_sum]
        simp only [map_smul]
        rfl
      _ = combine B ((A.map φ).mulVec c) := by
        funext t
        simp only [hA, combine, LinearMap.coe_mk, AddHom.coe_mk, linCombC, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum, Matrix.map_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  apply charpoly_of_eigenvector φ A c lam
  · intro h
    apply hc
    change combine B c = 0
    rw [h, map_zero]
  · apply hinj
    rw [← hcomm, map_smul]
    exact he

private theorem rat_coordinates {d : ℕ} (basis : Fin d → SiegelQExp ℚ)
    (c : Fin d → ℂ) (g : SiegelQExp ℚ)
    (h : linCombC (fun i => mapQExp (Rat.castHom ℂ) (basis i)) c = mapQExp (Rat.castHom ℂ) g) :
    ∃ r : Fin d → ℚ, linCombC (fun i => mapQExp (Rat.castHom ℂ) (basis i))
      (fun i => (r i : ℂ)) = mapQExp (Rat.castHom ℂ) g := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℂ) ≠ 0)
  have hcast (q : ℚ) : l (q : ℂ) = q := by
    rw [← Rat.smul_one_eq_cast ℂ q, map_smul, hl, smul_eq_mul, mul_one]
  have hmul (z : ℂ) (q : ℚ) : l (z * (q : ℂ)) = l z * q := by
    rw [mul_comm z, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun i => l (c i), ?_⟩
  funext t
  have ht := congrArg (fun z : SiegelQExp ℂ => l (z t)) h
  change l (∑ i, c i * (basis i t : ℂ)) = l (g t : ℂ) at ht
  simp only [map_sum, hcast, hmul] at ht
  change (∑ i, (l (c i) : ℂ) * (basis i t : ℂ)) = (g t : ℂ)
  exact_mod_cast ht

private theorem rat_operator (d : ℕ) (basis : Fin d → SiegelQExp ℚ) (V : SiegelQExp ℂ → Prop)
    (hB : HasRatBasis d basis V) (T : SiegelQExp ℂ → SiegelQExp ℂ)
    (hT : IsCLinearOp T) (hV : ∀ f, V f → V (T f))
    (hR : ∀ f, V f → HasRatCoeffs f → HasRatCoeffs (T f)) :
    ∃ A : Matrix (Fin d) (Fin d) ℚ,
      (∀ i, T (mapQExp (Rat.castHom ℂ) (basis i)) =
        linCombC (fun j => mapQExp (Rat.castHom ℂ) (basis j)) (fun j => (A j i : ℂ))) ∧
      (∀ (F : SiegelQExp ℂ) (lam : ℂ),
        V F → F ≠ 0 → T F = lam • F →
        A.charpoly.Monic ∧ A.charpoly.natDegree = d ∧
        Polynomial.eval₂ (Rat.castHom ℂ) lam A.charpoly = 0) := by
  classical
  let B := fun i => mapQExp (Rat.castHom ℂ) (basis i)
  have hb (i : Fin d) : V (B i) := by
    apply (hB.1 _).mpr
    refine ⟨fun j => if i = j then 1 else 0, ?_⟩
    funext t
    change B i t = ∑ j, (if i = j then 1 else 0) * B j t
    simp [ite_mul]
  have hcols (i : Fin d) : ∃ r : Fin d → ℚ, T (B i) =
      linCombC B (fun j => (r j : ℂ)) := by
    obtain ⟨c, hc⟩ := (hB.1 _).mp (hV _ (hb i))
    obtain ⟨g, hg⟩ := hR _ (hb i) ⟨basis i, rfl⟩
    obtain ⟨r, hr⟩ := rat_coordinates basis c g (hc.symm.trans hg)
    exact ⟨r, hg.trans hr.symm⟩
  choose r hr using hcols
  let A : Matrix (Fin d) (Fin d) ℚ := fun j i => r i j
  refine ⟨A, hr, ?_⟩
  intro F lam hVF hF he
  obtain ⟨c, rfl⟩ := (hB.1 _).mp hVF
  exact represented_eigenvalue (Rat.castHom ℂ) B hB.2 T hT A hr c lam hF he

private theorem real_eigenvalue {V : SiegelQExp ℂ → Prop} (H : HermitianInnerProd V)
    (T : SiegelQExp ℂ → SiegelQExp ℂ) (F : SiegelQExp ℂ) (lam : ℂ)
    (hVF : V F) (hF : F ≠ 0) (hTF : V (T F)) (he : T F = lam • F)
    (hself : H.ip (T F) F = H.ip F (T F)) : lam.im = 0 := by
  have hnorm : starRingEnd ℂ (H.ip F F) = H.ip F F :=
    (H.conj_symm F F hVF hVF).symm
  have hfixed : starRingEnd ℂ (H.ip (T F) F) = H.ip (T F) F :=
    (H.conj_symm (T F) F hTF hVF).symm.trans hself.symm
  have hprod : H.ip (T F) F = lam * H.ip F F := by
    rw [he, H.map_smul_left lam F F hVF hVF]
  rw [hprod, map_mul, hnorm] at hfixed
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ (H.pos_def F hVF hF) hfixed)

end OMA.SiegelProof

open OMA.SiegelProof

theorem OMA.solution : type_of% @OMA.S_mo_481569.main := by
  refine ⟨?_, hecke_mix, ?_, ?_, ?_⟩
  · intro k p hp
    exact ⟨hecke_support k p hp, hecke_map k p, hecke_linear k p⟩
  · intro d basis V hB
    refine ⟨rat_operator d basis V hB, ?_⟩
    intro k p _ hV F lam hVF hF he
    have hR : ∀ f, V f → HasRatCoeffs f → HasRatCoeffs (siegelHeckeP k p f) := by
      intro f _ hf
      obtain ⟨g, rfl⟩ := hf
      exact ⟨siegelHeckeP k p g, hecke_map k p ℚ ℂ (Rat.castHom ℂ) g⟩
    obtain ⟨A, _, hA⟩ := rat_operator d basis V hB _ (hecke_linear k p) hV hR
    exact ⟨A.charpoly, hA F lam hVF hF he⟩
  · intro d basis V hB T hT hcols F lam hVF hF he
    classical
    choose cols hcols using hcols
    let A : Matrix (Fin d) (Fin d) ℤ := fun j i => cols i j
    obtain ⟨c, rfl⟩ := (hB.1 _).mp hVF
    exact ⟨A.charpoly, represented_eigenvalue (Int.castRingHom ℂ)
      (fun i => mapQExp (Int.castRingHom ℂ) (basis i)) hB.2 T hT A hcols c lam hF he⟩
  · intro d basis V H Ts F lams hB hVF hF hT hV hR hself he n
    refine ⟨real_eigenvalue H (Ts n) F (lams n) hVF hF (hV n F hVF) (he n)
      (hself n F F hVF hVF), ?_⟩
    obtain ⟨A, _, hA⟩ := rat_operator d basis V hB (Ts n) (hT n) (hV n) (hR n)
    exact ⟨A.charpoly, hA F (lams n) hVF hF (he n)⟩
