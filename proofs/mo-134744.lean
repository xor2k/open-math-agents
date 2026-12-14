import OMAStatements.S_mo_134744
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

open OMA.S_mo_134744 QuadraticMap
namespace QuadHelper
variable {K : Type*} [Field K]

lemma eval2 (w : Fin 2 → Kˣ) (u : Fin 2 → K) :
    weightedSumSquares K w u = (w 0 : K) * u 0 ^ 2 + (w 1 : K) * u 1 ^ 2 := by
  simp [weightedSumSquares_apply, Fin.sum_univ_two, Units.smul_def, pow_two]

lemma iso2 (w : Fin 2 → Kˣ) :
    ¬ (weightedSumSquares K w).Anisotropic ↔
      ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧
        (w 0 : K) * x ^ 2 + (w 1 : K) * y ^ 2 = 0 := by
  rw [not_anisotropic_iff_exists]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [eval2] at h
    refine ⟨u 0, u 1, ?_, h⟩
    by_contra! hz
    apply hu
    funext i
    fin_cases i <;> simp_all
  · rintro ⟨x, y, hn, h⟩
    refine ⟨![x, y], ?_, by rw [eval2]; exact h⟩
    intro he
    rcases hn with hn | hn
    · exact hn (congrFun he 0)
    · exact hn (congrFun he 1)

lemma eval3 (w : Fin 3 → Kˣ) (u : Fin 3 → K) :
    weightedSumSquares K w u = (w 0 : K) * u 0 ^ 2 + (w 1 : K) * u 1 ^ 2 + (w 2 : K) * u 2 ^ 2 := by
  simp [weightedSumSquares_apply, Fin.sum_univ_three, Units.smul_def, pow_two]

lemma iso3 (w : Fin 3 → Kˣ) :
    ¬ (weightedSumSquares K w).Anisotropic ↔
      ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (w 0 : K) * x ^ 2 + (w 1 : K) * y ^ 2 + (w 2 : K) * z ^ 2 = 0 := by
  rw [not_anisotropic_iff_exists]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [eval3] at h
    refine ⟨u 0, u 1, u 2, ?_, h⟩
    by_contra! hz
    apply hu
    funext i
    fin_cases i <;> simp_all
  · rintro ⟨x, y, z, hn, h⟩
    refine ⟨![x, y, z], ?_, by rw [eval3]; exact h⟩
    intro he
    rcases hn with hn | hn | hn
    · exact hn (congrFun he 0)
    · exact hn (congrFun he 1)
    · exact hn (congrFun he 2)

lemma eval4 (w : Fin 4 → Kˣ) (u : Fin 4 → K) :
    weightedSumSquares K w u = (w 0 : K) * u 0 ^ 2 + (w 1 : K) * u 1 ^ 2 + (w 2 : K) * u 2 ^ 2 + (w 3 : K) * u 3 ^ 2 := by
  simp [weightedSumSquares_apply, Fin.sum_univ_four, Units.smul_def, pow_two]

lemma iso4 (w : Fin 4 → Kˣ) :
    ¬ (weightedSumSquares K w).Anisotropic ↔
      ∃ x y z s : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ s ≠ 0) ∧
        (w 0 : K) * x ^ 2 + (w 1 : K) * y ^ 2 + (w 2 : K) * z ^ 2 + (w 3 : K) * s ^ 2 = 0 := by
  rw [not_anisotropic_iff_exists]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [eval4] at h
    refine ⟨u 0, u 1, u 2, u 3, ?_, h⟩
    by_contra! hz
    apply hu
    funext i
    fin_cases i <;> simp_all
  · rintro ⟨x, y, z, s, hn, h⟩
    refine ⟨![x, y, z, s], ?_, by rw [eval4]; exact h⟩
    intro he
    rcases hn with hn | hn | hn | hn
    · exact hn (congrFun he 0)
    · exact hn (congrFun he 1)
    · exact hn (congrFun he 2)
    · exact hn (congrFun he 3)

lemma glue [DecidableEq K] (w : Fin 4 → Kˣ) (t : Kˣ) (x y : Fin 3 → K)
    (nx : x ≠ 0) (hx : weightedSumSquares K (ternLeft w t) x = 0)
    (ny : y ≠ 0) (hy : weightedSumSquares K (ternRight w t) y = 0) :
    glueTernarySolutions x y ≠ 0 ∧ weightedSumSquares K w (glueTernarySolutions x y) = 0 := by
  rw [eval3] at hx hy
  simp [ternLeft, ternRight] at hx hy
  rw [eval4]
  unfold glueTernarySolutions
  split
  · rename_i h
    constructor
    · intro e
      have a : x 0 = 0 := congrFun e 0
      have b : x 1 = 0 := congrFun e 1
      apply nx
      funext i
      fin_cases i <;> simp [a, b, h]
    · simpa [h] using hx
  · rename_i h
    split
    · rename_i g
      constructor
      · intro e
        have a : y 0 = 0 := congrFun e 2
        have b : y 1 = 0 := congrFun e 3
        apply ny
        funext i
        fin_cases i <;> simp [a, b, g]
      · simpa [g] using hy
    · rename_i g
      constructor
      · intro e
        have a : y 2 * x 0 = 0 := congrFun e 0
        have b : y 2 * x 1 = 0 := congrFun e 1
        rw [(mul_eq_zero.mp a).resolve_left g, (mul_eq_zero.mp b).resolve_left g] at hx
        simp [h] at hx
      · dsimp
        linear_combination (y 2)^2 * hx + (x 2)^2 * hy

lemma binary (w : Fin 2 → Kˣ) :
    ¬ (weightedSumSquares K w).Anisotropic ↔
      ∃ c : K, c ^ 2 = -((w 0 : K) * (w 1 : K)) := by
  rw [iso2]
  constructor
  · rintro ⟨x, y, hn, h⟩
    have hy : y ≠ 0 := by
      intro e
      simp [e] at h
      simp [e, h] at hn
    refine ⟨(w 0 : K) * x / y, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hy)]
    linear_combination (w 0 : K) * h
  · rintro ⟨c, h⟩
    refine ⟨c, w 0, Or.inr (w 0).ne_zero, ?_⟩
    linear_combination (w 0 : K) * h

lemma splitting (w : Fin 4 → Kˣ) :
    ¬ (weightedSumSquares K w).Anisotropic ↔
      ¬ (weightedSumSquares K (binLeft w)).Anisotropic ∨
      ¬ (weightedSumSquares K (binRight w)).Anisotropic ∨
      ∃ t : Kˣ, ¬ (weightedSumSquares K (ternLeft w t)).Anisotropic ∧
        ¬ (weightedSumSquares K (ternRight w t)).Anisotropic := by
  classical
  rw [iso2, iso2]
  simp only [binLeft, binRight]
  constructor
  · intro H
    obtain ⟨x, y, z, s, hn, h⟩ := (iso4 w).mp H
    by_cases e : (w 0 : K) * x ^ 2 + (w 1 : K) * y ^ 2 = 0
    · by_cases f : x ≠ 0 ∨ y ≠ 0
      · exact Or.inl ⟨x, y, f, e⟩
      · rw [e, zero_add] at h
        exact Or.inr (Or.inl ⟨z, s, by tauto, h⟩)
    · let t := Units.mk0 _ e
      refine Or.inr (Or.inr ⟨t, (iso3 _).mpr ⟨x, y, 1, by simp, ?_⟩,
        (iso3 _).mpr ⟨z, s, 1, by simp, ?_⟩⟩)
      · simp [ternLeft, t]
      · simp [ternRight, t]
        linear_combination h
  · rintro (⟨x, y, hn, h⟩ | ⟨z, s, hn, h⟩ | ⟨t, hx, hy⟩)
    · exact (iso4 w).mpr ⟨x, y, 0, 0, by tauto, by simpa using h⟩
    · exact (iso4 w).mpr ⟨0, 0, z, s, by tauto, by simpa using h⟩
    · obtain ⟨x, nx, ex⟩ := (not_anisotropic_iff_exists _).mp hx
      obtain ⟨y, ny, ey⟩ := (not_anisotropic_iff_exists _).mp hy
      exact (not_anisotropic_iff_exists _).mpr ⟨_, glue w t x y nx ex ny ey⟩

lemma compose (a b d x y z r : K) (ha : a ≠ 0)
    (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ r ≠ 0)
    (h : a * x ^ 2 + b * y ^ 2 + d * (z ^ 2 + b / a * r ^ 2) = 0) :
    ∃ u v q : K, (u ≠ 0 ∨ v ≠ 0 ∨ q ≠ 0) ∧
      a * u ^ 2 + b * v ^ 2 + d * q ^ 2 = 0 := by
  let p := b / a
  have hp : a * p = b := mul_div_cancel₀ _ ha
  change a * x ^ 2 + b * y ^ 2 + d * (z ^ 2 + p * r ^ 2) = 0 at h
  rw [← hp] at h ⊢
  by_cases e : z ^ 2 + p * r ^ 2 = 0
  · by_cases f : z ≠ 0 ∨ r ≠ 0
    · refine ⟨z, r, 0, by tauto, ?_⟩
      linear_combination a * e
    · exact ⟨x, y, 0, by tauto, by simpa [e] using h⟩
  · refine ⟨x*z - p*y*r, x*r + y*z, z ^ 2 + p * r ^ 2, Or.inr (Or.inr e), ?_⟩
    linear_combination (z ^ 2 + p * r ^ 2) * h

lemma drop (w : Fin 4 → Kˣ) (c : Kˣ)
    (hc : (w 0 : K) * (w 1 : K) * (w 2 : K) * (w 3 : K) = (c : K) ^ 2) :
    ¬ (weightedSumSquares K w).Anisotropic ↔
      ¬ (weightedSumSquares K (ternDrop3 w)).Anisotropic := by
  rw [iso4, iso3]
  simp only [ternDrop3]
  constructor
  · rintro ⟨x, y, z, s, hn, h⟩
    let r := (c : K) * s / ((w 1 : K) * (w 2 : K))
    have hr : (w 2 : K) * ((w 1 : K) / (w 0 : K) * r ^ 2) = (w 3 : K) * s ^ 2 := by
      unfold r
      field_simp
      rw [← hc]
      ring
    apply compose _ _ _ x y z r (w 0).ne_zero
    · simpa [r] using hn
    · rw [mul_add, hr, ← add_assoc]
      exact h
  · rintro ⟨x, y, z, hn, h⟩
    exact ⟨x, y, z, 0, by tauto, by simpa using h⟩

lemma transport {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q : QuadraticForm K V} {P : QuadraticForm K W} (f : Q.IsometryEquiv P)
    (h : ¬ Q.Anisotropic) : ¬ P.Anisotropic := by
  obtain ⟨x, nx, hx⟩ := (not_anisotropic_iff_exists _).mp h
  refine (not_anisotropic_iff_exists _).mpr ⟨f x, ?_, (f.map_app x).trans hx⟩
  intro e
  apply nx
  apply f.toLinearEquiv.injective
  rw [map_zero]
  exact e

end QuadHelper

open QuadHelper

theorem OMA.solution : type_of% @OMA.S_mo_134744.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ _ Q h ha
    apply h
    intro x hx
    apply ha
    exact (associated_eq_self_apply K Q x).symm.trans (hx x)
  · intro K V _ _ _ _ _ Q hd h
    obtain ⟨w, ⟨f⟩⟩ := Q.equivalent_weightedSumSquares_units_of_nondegenerate' h
    rw [← hd]
    exact ⟨w, ⟨f⟩, transport f, transport f.symm⟩
  · intro K _ w
    exact binary w
  · intro K _ w
    exact splitting w
  · intro K _ _ w t x y
    exact glue w t x y
  · intro K _ w c
    exact QuadHelper.drop w c
  · intro K V _ _ _ Q v hv
    constructor
    · intro u
      let p := polar Q v u
      have e : Q (Q u • v + (-p) • u) - Q (Q u • v) - Q ((-p) • u) =
          Q u * (-p * p) := by
        change polar Q (Q u • v) ((-p) • u) = _
        rw [polar_smul_left, polar_smul_right]
        rfl
      rw [Q.map_smul, Q.map_smul, hv, smul_zero, smul_eq_mul] at e
      unfold secantParam
      rw [sub_eq_add_neg, ← neg_smul]
      change Q (Q u • v + (-p) • u) = 0
      linear_combination e
    · intro u hu hp
      exact ⟨-polar Q v u, neg_ne_zero.mpr hp, by simp [secantParam, hu]⟩
