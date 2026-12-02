import OMAStatements.S_mo_510731
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_510731

namespace MO510731

open Polynomial
open scoped Polynomial PowerSeries

private abbrev L := LaurentSeries ℂ

noncomputable section

/-- The Euler derivation on Laurent series. -/
private def eulerFun (f : L) : L :=
  ⟨fun i => (i : ℂ) * f.coeff i, f.isPWO_support.mono fun i hi => by
    intro h
    exact hi (by simp [h])⟩

private theorem eulerFun_support (f : L) : (eulerFun f).support ⊆ f.support := by
  intro i hi
  rw [HahnSeries.mem_support] at hi ⊢
  intro h
  exact hi (by simp [eulerFun, h])

private theorem eulerFun_mul (f g : L) :
    eulerFun (f * g) = f * eulerFun g + g * eulerFun f := by
  rw [mul_comm g]
  apply HahnSeries.ext
  funext i
  change (i : ℂ) * (f * g).coeff i =
    (f * eulerFun g).coeff i + (eulerFun f * g).coeff i
  rw [HahnSeries.coeff_mul (x := f) (y := g),
    HahnSeries.coeff_mul_right' g.isPWO_support (eulerFun_support g),
    HahnSeries.coeff_mul_left' f.isPWO_support (eulerFun_support f),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have he : (ij.1 : ℂ) + (ij.2 : ℂ) = (i : ℂ) := by
    exact_mod_cast (Finset.mem_antidiagonal.mp hij).2.2
  change (i : ℂ) * (f.coeff ij.1 * g.coeff ij.2) =
    f.coeff ij.1 * ((ij.2 : ℂ) * g.coeff ij.2) + ((ij.1 : ℂ) * f.coeff ij.1) * g.coeff ij.2
  rw [← he]
  ring

private def euler : Derivation ℂ L L where
  toFun := eulerFun
  map_add' f g := by
    apply HahnSeries.ext
    funext i
    change (i : ℂ) * (f.coeff i + g.coeff i) = (i : ℂ) * f.coeff i + (i : ℂ) * g.coeff i
    exact mul_add _ _ _
  map_smul' c f := by
    apply HahnSeries.ext
    funext i
    rw [Algebra.smul_def]
    have hc : algebraMap ℂ L c = HahnSeries.C c := HahnSeries.ofPowerSeries_C c
    simp only [hc, HahnSeries.C_apply, eulerFun, HahnSeries.coeff_single_zero_mul,
      HahnSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
    exact mul_left_comm (i : ℂ) c (f.coeff i)
  map_one_eq_zero' := by
    apply HahnSeries.ext
    funext i
    change (i : ℂ) * (1 : L).coeff i = 0
    by_cases h : i = 0 <;> simp [HahnSeries.coeff_one, h]
  leibniz' f g := by
    change eulerFun (f * g) = f • eulerFun g + g • eulerFun f
    rw [smul_eq_mul, smul_eq_mul]
    exact eulerFun_mul f g

@[simp] private theorem coeff_euler (f : L) (i : ℤ) :
    (euler f).coeff i = (i : ℂ) * f.coeff i := rfl

private theorem differentialClosure {S : Set L}
    (hS : ∀ x ∈ S, euler x ∈ Subfield.closure S) (x : L) (hx : x ∈ Subfield.closure S) :
    euler x ∈ Subfield.closure S := by
  refine Subfield.closure_induction (p := fun y _ => euler y ∈ Subfield.closure S)
    hS ?_ ?_ ?_ ?_ ?_ hx
  · rw [euler.map_one_eq_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a _ ha
    rw [map_neg]
    exact neg_mem ha
  · intro a ha hda
    rw [euler.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem ha) _)) hda
  · intro a b ha hb hda hdb
    rw [euler.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha hdb) (mul_mem hb hda)

private theorem algebraic_of_le {K F : Subfield L} (hKF : K ≤ F) {x : L}
    (hx : IsAlgebraic K x) : IsAlgebraic F x := by
  let : Algebra K F := (Subfield.inclusion hKF).toAlgebra
  let : IsScalarTower K F L := ⟨fun a b z => by
    change ((a : L) * (b : L)) * z = (a : L) * ((b : L) * z)
    exact mul_assoc _ _ _⟩
  exact hx.tower_top F

private theorem simpleAdjoin_toSubfield (F : Subfield L) (y : L) :
    (IntermediateField.adjoin F {y}).toSubfield = F ⊔ Subfield.closure {y} := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union]
  rw [show Set.range (algebraMap F L) = (F : Set L) from Subtype.range_coe, Subfield.closure_eq]

/-- A simple transcendental extension has no new algebraic elements. -/
private theorem mem_of_isAlgebraic_of_transcendental (F : Subfield L) {x y : L}
    (hy : Transcendental F y) (hx : x ∈ F ⊔ Subfield.closure {y})
    (ha : IsAlgebraic F x) : x ∈ F := by
  rw [← simpleAdjoin_toSubfield] at hx
  let a : IntermediateField.adjoin F {y} := ⟨x, hx⟩
  let e := RatFunc.algEquivOfTranscendental y hy
  have ha' : IsAlgebraic F (e.symm a) := by
    apply (isAlgebraic_algHom_iff e.toAlgHom e.injective).mp
    simpa [e.apply_symm_apply] using
      (IntermediateField.isAlgebraic_iff.mpr ha : IsAlgebraic F a)
  have hc : ∃ c, e.symm a = RatFunc.C c := by
    by_contra h
    exact RatFunc.transcendental_of_ne_C _ h ha'
  obtain ⟨c, hc⟩ := hc
  have he : a = algebraMap F (IntermediateField.adjoin F {y}) c := by
    rw [← e.apply_symm_apply a, hc]
    exact e.commutes c
  rw [show x = (c : L) from congrArg Subtype.val he]
  exact c.property

private def Stable (F : Subfield L) : Prop :=
  ∀ x ∈ F, euler x ∈ F

private def eulerRestrict (F : Subfield L) (hF : Stable F) : F →+ F where
  toFun a := ⟨euler a, hF a a.property⟩
  map_zero' := Subtype.ext euler.map_zero
  map_add' a b := Subtype.ext (euler.map_add a b)

private def eulerCoeffs (F : Subfield L) (hF : Stable F) : F[X] →+ F[X] where
  toFun p := Polynomial.ofFinsupp (AddMonoidAlgebra.map (eulerRestrict F hF) p.toFinsupp)
  map_zero' := by simp
  map_add' p q := by
    simp [Polynomial.toFinsupp_add, Polynomial.ofFinsupp_add, AddMonoidAlgebra.map_add]

@[simp] private theorem coeff_eulerCoeffs (F : Subfield L) (hF : Stable F)
    (p : F[X]) (n : ℕ) :
    (eulerCoeffs F hF p).coeff n = eulerRestrict F hF (p.coeff n) := by
  change (p.toFinsupp.coeff.mapRange (eulerRestrict F hF) (map_zero _)) n = _
  exact Finsupp.mapRange_apply

private theorem eulerCoeffs_monomial (F : Subfield L) (hF : Stable F) (n : ℕ) (a : F) :
    eulerCoeffs F hF (monomial n a) = monomial n (eulerRestrict F hF a) := by
  apply Polynomial.ext
  intro i
  by_cases h : n = i <;> simp [Polynomial.coeff_monomial, h]

private theorem euler_aeval (F : Subfield L) (hF : Stable F)
    (y : L) (b : F) (hb : euler y = (b : L)) (p : F[X]) :
    euler (aeval y p) = aeval y (eulerCoeffs F hF p + C b * derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add] at *
    rw [hp, hq]
    ring
  | monomial n a =>
    simp only [eulerCoeffs_monomial, derivative_monomial, map_add, aeval_monomial, map_mul,
      aeval_C, euler.leibniz, euler.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hb, map_natCast]
    change (a : L) * ((n : L) * (y ^ (n - 1) * (b : L))) + y ^ n * euler (a : L) =
      euler (a : L) * y ^ n + (b : L) * (((a : L) * (n : L)) * y ^ (n - 1))
    ring

private theorem zero_euler_mem (x : L) (hx : euler x = 0) : x ∈ ratFuncSubfield := by
  have he : x = HahnSeries.C (x.coeff 0) := by
    apply HahnSeries.ext
    funext i
    by_cases hi : i = 0
    · subst i
      simp [HahnSeries.C]
    · have h := congrArg (fun f : L => f.coeff i) hx
      simp only [coeff_euler, HahnSeries.coeff_zero] at h
      simpa [HahnSeries.C, HahnSeries.coeff_single, hi] using
        (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hi)
  rw [he]
  apply Subfield.subset_closure
  exact ⟨C (x.coeff 0), by simp⟩

/-- An algebraic antiderivative lies in the original differential field if all
constants of the ambient field already lie there. -/
private theorem mem_of_isAlgebraic_of_euler_mem (F : Subfield L) (hF : Stable F)
    (hbase : ratFuncSubfield ≤ F) (y : L) (hy : euler y ∈ F) (ha : IsAlgebraic F y) :
    y ∈ F := by
  let p := minpoly F y
  let b : F := ⟨euler y, hy⟩
  let q := eulerCoeffs F hF p + C b * derivative p
  have hp : p.Monic := minpoly.monic ha.isIntegral
  have hd : 0 < p.natDegree := minpoly.natDegree_pos ha.isIntegral
  have hq_eval : aeval y q = 0 := by
    rw [← euler_aeval F hF y b rfl, show aeval y p = 0 from minpoly.aeval F y, map_zero]
  have hq_deg : q.natDegree ≤ p.natDegree - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hle : p.natDegree ≤ i := by omega
    have hnext : p.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [show q = eulerCoeffs F hF p + C b * derivative p from rfl, coeff_add, coeff_eulerCoeffs,
      coeff_C_mul, coeff_derivative, hnext, zero_mul, mul_zero, add_zero]
    rcases eq_or_lt_of_le hle with he | hlt
    · rw [← he, hp.coeff_natDegree]
      exact Subtype.ext euler.map_one_eq_zero
    · rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero]
  have hq_zero : q = 0 := by
    by_contra hn
    have hlt : q.natDegree < p.natDegree := by omega
    exact (minpoly.degree_le_of_ne_zero F y hn hq_eval).not_gt (degree_lt_degree hlt)
  let i := p.natDegree - 1
  have hi : i + 1 = p.natDegree := by dsimp [i]; omega
  have hc : euler (p.coeff i : L) + (p.natDegree : L) * euler y = 0 := by
    have h := congrArg (fun r : F[X] => r.coeff i) hq_zero
    rw [show q = eulerCoeffs F hF p + C b * derivative p from rfl, coeff_add, coeff_eulerCoeffs,
      coeff_C_mul, coeff_derivative, hi, hp.coeff_natDegree, one_mul, ← Nat.cast_succ, show i.succ = p.natDegree from hi,
      coeff_zero] at h
    simpa [eulerRestrict, b, mul_comm] using congrArg (fun a : F => (a : L)) h
  let w : L := (p.natDegree : L) * y + (p.coeff i : L)
  have hw : w ∈ F := hbase (zero_euler_mem w (by
    simp only [w, map_add, euler.leibniz, euler.map_natCast, smul_eq_mul, mul_zero, add_zero]
    rw [add_comm]
    exact hc))
  have hd' : (p.natDegree : L) ≠ 0 := by
    intro hz
    exact (Nat.cast_ne_zero.mpr hd.ne' : (p.natDegree : ℂ) ≠ 0)
      ((algebraMap ℂ L).injective (by simpa using hz))
  have hy_eq : y = (w - (p.coeff i : L)) / (p.natDegree : L) := by
    rw [eq_div_iff hd']
    simp [w, mul_comm]
  rw [hy_eq]
  exact div_mem (sub_mem hw (p.coeff i).property) (natCast_mem _ _)

private abbrev embedPS := HahnSeries.ofPowerSeries ℤ ℂ

private theorem coeff_X_mul_derivative (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative ℂ f) =
      (n : ℂ) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]

private theorem euler_ofPowerSeries (f : PowerSeries ℂ) :
    euler (embedPS f) = embedPS (PowerSeries.X * PowerSeries.derivative ℂ f) := by
  apply HahnSeries.ext
  funext i
  rw [coeff_euler]
  cases i with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, Int.cast_natCast,
      coeff_X_mul_derivative]
  | negSucc n =>
    change (Int.negSucc n : ℂ) * (f : L).coeff (Int.negSucc n) =
      ((PowerSeries.X * PowerSeries.derivative ℂ f : PowerSeries ℂ) : L).coeff (Int.negSucc n)
    simp only [PowerSeries.coeff_coe, Int.negSucc_lt_zero, if_true, mul_zero]

private theorem ratFunc_stable : Stable ratFuncSubfield := by
  apply differentialClosure
  rintro _ ⟨p, rfl⟩
  apply Subfield.subset_closure
  refine ⟨X * derivative p, ?_⟩
  change embedPS ((X * derivative p : ℂ[X]) : PowerSeries ℂ) =
    euler (embedPS (p : PowerSeries ℂ))
  rw [euler_ofPowerSeries, Polynomial.coe_mul, Polynomial.coe_X, PowerSeries.derivative_coe]

private abbrev z : L := embedPS PowerSeries.X

private theorem z_mem : z ∈ ratFuncSubfield :=
  Subfield.subset_closure ⟨X, by simp⟩

private theorem one_sub_z_ne_zero : 1 - z ≠ 0 := by
  intro h
  have hc := congrArg (fun f : L => f.coeff 0) h
  simp [HahnSeries.coeff_sub, HahnSeries.coeff_one] at hc

private theorem mpl_nil : mpl [] = 1 := by
  rw [← map_one embedPS]
  change embedPS (PowerSeries.mk (mplCoeff [])) = embedPS 1
  congr 1
  apply PowerSeries.ext
  intro n
  cases n <;> simp [mplCoeff, PowerSeries.coeff_one]

private theorem euler_mpl_succ (k : ℕ) (s : List ℕ+) :
    euler (mpl (k.succ.succPNat :: s)) = mpl (k.succPNat :: s) := by
  simp only [mpl, euler_ofPowerSeries]
  congr 1
  apply PowerSeries.ext
  intro n
  rw [coeff_X_mul_derivative]
  cases n with
  | zero => simp [mplCoeff]
  | succ n =>
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    simp only [PowerSeries.coeff_mk, mplCoeff, Nat.succPNat_coe, Nat.cast_succ]
    rw [← mul_assoc, pow_succ, mul_inv]
    congr 1
    rw [mul_comm ((((n : ℂ) + 1) ^ (k + 1))⁻¹), ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

private theorem euler_mpl_one (s : List ℕ+) :
    (1 - z) * euler (mpl (1 :: s)) = z * mpl s := by
  simp only [mpl, euler_ofPowerSeries, ← map_one embedPS, ← map_sub, ← map_mul]
  congr 1
  have hsum (n : ℕ) :
      PowerSeries.coeff n
          (PowerSeries.X * PowerSeries.derivative ℂ (PowerSeries.mk (mplCoeff (1 :: s)))) =
        ∑ m ∈ Finset.range n, mplCoeff s m := by
    rw [coeff_X_mul_derivative, PowerSeries.coeff_mk]
    cases n with
    | zero => simp
    | succ n =>
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      simp only [Nat.cast_succ, mplCoeff, show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one]
      rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  apply PowerSeries.ext
  intro n
  simp only [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [hsum]
  | succ n =>
    rw [hsum (n + 1), PowerSeries.coeff_succ_X_mul, hsum, PowerSeries.coeff_succ_X_mul,
      Finset.sum_range_succ, PowerSeries.coeff_mk, add_sub_cancel_left]

private structure RegularDifferential (F : Subfield L) : Prop where
  base_le : ratFuncSubfield ≤ F
  stable : Stable F
  closed : ∀ x ∈ F, IsAlgebraic ratFuncSubfield x → x ∈ ratFuncSubfield

/-- Adjoining an antiderivative preserves relative algebraic closedness of the base. -/
private theorem regular_adjoin (F : Subfield L) (hF : RegularDifferential F)
    {y : L} (hy : euler y ∈ F) : RegularDifferential (F ⊔ Subfield.closure {y}) := by
  refine ⟨hF.base_le.trans le_sup_left, ?_, ?_⟩
  · have hEq : Subfield.closure ((F : Set L) ∪ {y}) = F ⊔ Subfield.closure {y} := by
      rw [Subfield.closure_union, Subfield.closure_eq]
    rw [← hEq]
    apply differentialClosure
    intro x hx
    rw [hEq]
    apply le_sup_left (b := Subfield.closure {y})
    rcases hx with hx | hx
    · exact hF.stable x hx
    · rw [Set.mem_singleton_iff.mp hx]
      exact hy
  · intro x hx ha
    apply hF.closed x _ ha
    by_cases hya : IsAlgebraic F y
    · have hmem := mem_of_isAlgebraic_of_euler_mem F hF.stable hF.base_le y hy hya
      exact (sup_le le_rfl (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hmem))) hx
    · exact mem_of_isAlgebraic_of_transcendental F hya hx (algebraic_of_le hF.base_le ha)

private theorem extendWithAntiderivative (F : Subfield L) (hF : RegularDifferential F)
    {y : L} (hy : euler y ∈ F) :
    ∃ E : Subfield L, F ≤ E ∧ RegularDifferential E ∧ y ∈ E := by
  have hle : Subfield.closure ({y} : Set L) ≤ F ⊔ Subfield.closure {y} := le_sup_right
  exact ⟨F ⊔ Subfield.closure {y}, le_sup_left, regular_adjoin F hF hy,
    hle (Subfield.subset_closure (Set.mem_singleton y))⟩

private theorem extendWithMpl (s : List ℕ+) (F : Subfield L) (hF : RegularDifferential F) :
    ∃ E : Subfield L, F ≤ E ∧ RegularDifferential E ∧ mpl s ∈ E := by
  induction s generalizing F with
  | nil => exact ⟨F, le_rfl, hF, mpl_nil ▸ one_mem F⟩
  | cons a t ih =>
    obtain ⟨E, hFE, hE, ht⟩ := ih F hF
    have hex (k : ℕ) :
        ∃ G : Subfield L, E ≤ G ∧ RegularDifferential G ∧ mpl (k.succPNat :: t) ∈ G := by
      induction k with
      | zero =>
        apply extendWithAntiderivative E hE
        change euler (mpl (1 :: t)) ∈ E
        have hquot : euler (mpl (1 :: t)) = z * mpl t / (1 - z) :=
          (eq_div_iff one_sub_z_ne_zero).2 (by simpa [mul_comm] using euler_mpl_one t)
        rw [hquot]
        exact div_mem (mul_mem (hE.base_le z_mem) ht) (sub_mem (one_mem E) (hE.base_le z_mem))
      | succ k hk =>
        obtain ⟨G, hEG, hG, hm⟩ := hk
        have hdy : euler (mpl (k.succ.succPNat :: t)) ∈ G := by
          rw [euler_mpl_succ]
          exact hm
        obtain ⟨H, hGH, hH, hy⟩ := extendWithAntiderivative G hG hdy
        exact ⟨H, hEG.trans hGH, hH, hy⟩
    obtain ⟨G, hEG, hG, hy⟩ := hex a.natPred
    exact ⟨G, hFE.trans hEG, hG, by simpa using hy⟩

theorem regular_mplExtension (n : ℕ) (s : Fin n → List ℕ+) (x : L)
    (hx : x ∈ mplExtension s) (ha : IsAlgebraic ratFuncSubfield x) :
    x ∈ ratFuncSubfield := by
  classical
  have hfinite (T : Finset (Fin n)) :
      ∃ F : Subfield L, RegularDifferential F ∧ ∀ i ∈ T, mpl (s i) ∈ F := by
    induction T using Finset.induction_on with
    | empty => exact ⟨ratFuncSubfield, ⟨le_rfl, ratFunc_stable, fun _ h _ => h⟩, by simp⟩
    | @insert j T hj ih =>
      obtain ⟨F, hF, hT⟩ := ih
      obtain ⟨E, hFE, hE, hjE⟩ := extendWithMpl (s j) F hF
      refine ⟨E, hE, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hjE
      · exact hFE (hT i hi)
  obtain ⟨F, hF, hmem⟩ := hfinite Finset.univ
  have hsub : mplExtension s ≤ F := by
    apply sup_le hF.base_le
    exact Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact hmem i (Finset.mem_univ _))
  exact hF.closed x (hsub hx) ha

end

end MO510731

theorem OMA.solution : type_of% @OMA.S_mo_510731.main := MO510731.regular_mplExtension
