import OMAStatements.S_mo_417079
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_417079_Proof

open OMA.S_mo_417079
open scoped BigOperators

private abbrev R := PowerSeries ℚ
private abbrev ps (f : ℕ → ℚ) : R := PowerSeries.mk f

private lemma ps_inj {f g : ℕ → ℚ} : ps f = ps g ↔ f = g := by
  constructor
  · intro h
    funext n
    simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) h
  · exact congrArg ps

private lemma section_eq {a b : (ℕ → ℚ) × (ℕ → ℚ)} :
    a = b ↔ ps a.1 = ps b.1 ∧ ps a.2 = ps b.2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext (ps_inj.mp h₁) (ps_inj.mp h₂)

private lemma sum_range (n : ℕ) (f : ℕ → ℚ) :
    sumUpTo n f = ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, Finset.sum_range_succ, ih]

private lemma ps_mul (f g : ℕ → ℚ) : ps (serMul f g) = ps f * ps g := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk, serMul, sum_range, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]

private lemma ps_add (f g : ℕ → ℚ) : ps (serAdd f g) = ps f + ps g := by
  ext n
  simp [serAdd]

private lemma ps_sub (f g : ℕ → ℚ) : ps (serSub f g) = ps f - ps g := by
  ext n
  simp [serSub]

private lemma ps_neg (f : ℕ → ℚ) : ps (serNeg f) = -ps f := by
  ext n
  simp [serNeg]

private lemma ps_zero : ps serZero = 0 := by
  ext n
  simp [serZero]

private lemma ps_one : ps serOne = 1 := by
  ext n
  simp [serOne, PowerSeries.coeff_one]

private lemma ps_x : ps serX = PowerSeries.X := by
  ext n
  simp [serX, PowerSeries.coeff_X]

private lemma ps_smul (q : ℚ) (f : ℕ → ℚ) : ps (serSmul q f) = q • ps f := by
  ext n
  simp [serSmul, smul_eq_mul]

private lemma ps_deriv (f : ℕ → ℚ) :
    ps (serDeriv f) = PowerSeries.derivative ℚ (ps f) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  simp [serDeriv, mul_comm]

end OMA.S_mo_417079_Proof

open OMA.S_mo_417079 OMA.S_mo_417079_Proof

theorem OMA.solution : type_of% @OMA.S_mo_417079.main := by
  have dict (a b : (ℕ → ℚ) × (ℕ → ℚ)) :
      dorfman a b = secAdd (courant a b) (diffD (pair a b)) ∧
      courant a b = secNeg (courant b a) ∧
      secAdd (dorfman a b) (dorfman b a) = secQSmul 2 (diffD (pair a b)) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [section_eq] <;> constructor <;>
      simp only [dorfman, courant, diffD, pair, secAdd, secSub, secNeg, secQSmul,
        ps_add, ps_sub, ps_neg, ps_mul, ps_smul, ps_zero, ps_deriv,
        map_add, Derivation.map_smul] <;> algebra with ℚ
  have metric (a b c : (ℕ → ℚ) × (ℕ → ℚ)) :
      anchor a (pair b c) = serAdd (pair (dorfman a b) c) (pair b (dorfman a c)) := by
    apply ps_inj.mp
    simp only [anchor, pair, dorfman, ps_add, ps_sub, ps_mul, ps_smul, ps_deriv,
      map_add, Derivation.map_smul, Derivation.leibniz, smul_eq_mul]
    algebra with ℚ
  have jac (a b c : (ℕ → ℚ) × (ℕ → ℚ)) :
      secAdd (secAdd (courant (courant a b) c) (courant (courant b c) a))
        (courant (courant c a) b) = diffD (nijenhuisT a b c) := by
    rw [section_eq]
    constructor <;>
      simp only [nijenhuisT, pair, diffD, courant, dorfman, secAdd, secSub, secQSmul,
        ps_add, ps_sub, ps_mul, ps_smul, ps_zero, ps_deriv, map_add, map_sub,
        Derivation.map_smul, Derivation.leibniz, smul_eq_mul] <;> algebra with ℚ
  refine ⟨dict, ?adj, ?leib, metric, jac, ?anchor, ?rule, ?iso, ?metricC, ?nd, ?ex, ?univ⟩
  case metricC =>
    intro a b c
    rw [← (dict a b).1, ← (dict a c).1]
    exact metric a b c
  case nd =>
    intro a h
    have h₁ := ps_inj.mpr (h (serZero, serOne))
    have h₂ := ps_inj.mpr (h (serOne, serZero))
    simp only [pair, ps_smul, ps_add, ps_mul, ps_zero, ps_one, mul_one, zero_mul,
      add_zero, one_mul, mul_zero, zero_add] at h₁ h₂
    apply section_eq.mpr
    constructor
    · simpa [ps_zero, smul_smul] using congrArg (fun y : R => (2 : ℚ) • y) h₁
    · simpa [ps_zero, smul_smul] using congrArg (fun y : R => (2 : ℚ) • y) h₂
  case ex =>
    intro a b c
    have hT : nijenhuisT a b c = serSmul (1 / 4) serX := by
      apply ps_inj.mp
      simp only [a, b, c, nijenhuisT, pair, courant, dorfman, secSub, secQSmul,
        ps_add, ps_sub, ps_mul, ps_smul, ps_deriv, ps_zero, ps_one, ps_x,
        zero_mul, mul_zero, one_mul, mul_one, map_zero, PowerSeries.derivative_one,
        PowerSeries.derivative_X, Derivation.leibniz, smul_eq_mul]
      algebra with ℚ
    have hcoeff : (secAdd (secAdd (courant (courant a b) c) (courant (courant b c) a))
        (courant (courant c a) b)).2 0 = 1 / 4 := by
      rw [jac, hT]
      norm_num [diffD, serDeriv, serSmul, serX]
    refine ⟨hT, hcoeff, ?_⟩
    intro h
    have hh := congrArg (fun p : (ℕ → ℚ) × (ℕ → ℚ) => p.2 0) h
    change _ = serZero 0 at hh
    rw [hcoeff] at hh
    norm_num [serZero] at hh
  case univ =>
    intro n dorf symm har hal hsr hsl hl hsym _ br u v w
    have hsub (x y : Fin n → ℚ) : vecSub x y = vecAdd x (vecSmul (-1) y) := by
      funext i
      simp only [vecSub, vecAdd, vecSmul]
      ring
    have hsubL (x y z : Fin n → ℚ) :
        dorf (vecSub x y) z = vecSub (dorf x z) (dorf y z) := by
      rw [hsub, hal, hsl, ← hsub]
    have hsubR (x y z : Fin n → ℚ) :
        dorf x (vecSub y z) = vecSub (dorf x y) (dorf x z) := by
      rw [hsub, har, hsr, ← hsub]
    have hleft (x y z : Fin n → ℚ) : dorf (br x y) z = dorf (dorf x y) z := by
      change dorf (vecSmul (1 / 2) (vecSub (dorf x y) (dorf y x))) z = _
      rw [hsl, hsubL]
      funext i
      have hxy := congrFun (hl x y z) i
      have hyx := congrFun (hl y x z) i
      simp only [vecAdd] at hxy hyx
      simp only [vecSmul, vecSub]
      linear_combination (1 / 2 : ℚ) * (hxy + hyx)
    have hright (x y z : Fin n → ℚ) :
        dorf x (br y z) =
          vecSmul (1 / 2) (vecSub (dorf x (dorf y z)) (dorf x (dorf z y))) := by
      change dorf x (vecSmul (1 / 2) (vecSub (dorf y z) (dorf z y))) = _
      rw [hsr, hsubR]
    funext i
    have hcyc :
        dorf (dorf u v) w i + dorf (dorf v w) u i + dorf (dorf w u) v i =
          2 * (dorf w (br u v) i + dorf u (br v w) i + dorf v (br w u) i) := by
      rw [hright w u v, hright u v w, hright v w u]
      have h₁ := congrFun (hl u v w) i
      have h₂ := congrFun (hl v w u) i
      have h₃ := congrFun (hl w u v) i
      simp only [vecAdd] at h₁ h₂ h₃
      simp only [vecSmul, vecSub]
      linear_combination -h₁ - h₂ - h₃
    have hb (x y z : Fin n → ℚ) :
        br (br x y) z i = (1 / 2) * (dorf (dorf x y) z i - dorf z (br x y) i) := by
      change (1 / 2) * (dorf (br x y) z i - dorf z (br x y) i) = _
      rw [hleft]
    have hs (x y z : Fin n → ℚ) :
        dorf (dorf x y) z i + dorf z (br x y) i = 2 * symm (br x y) z i := by
      simpa only [vecAdd, vecSmul, hleft] using congrFun (hsym (br x y) z) i
    simp only [vecAdd, vecSmul, hb]
    linear_combination (1 / 3 : ℚ) * hcyc +
      (1 / 6 : ℚ) * (hs u v w + hs v w u + hs w u v)
  case' adj =>
    intro f a
    apply ps_inj.mp
  case' leib =>
    intro a b c
    rw [section_eq]
    constructor
  case' anchor =>
    intro a b f
    apply ps_inj.mp
  case' rule =>
    intro a b f
    rw [section_eq]
    constructor
  case' iso =>
    intro f g a
    refine ⟨ps_inj.mp ?_, ps_inj.mp ?_, section_eq.mpr ⟨?_, ?_⟩⟩
  all_goals
    simp only [anchor, pair, diffD, dorfman, courant, secASmul, secAdd, secSub, secQSmul,
      ps_add, ps_sub, ps_mul, ps_deriv, ps_smul, ps_zero, map_zero, map_add, map_sub,
      Derivation.leibniz, smul_eq_mul] <;> algebra with ℚ
