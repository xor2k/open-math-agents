import OMAStatements.S_mo_406128
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.NormNum

open OMA.S_mo_406128

namespace OMA.DisproofHelper

open MvPolynomial

private lemma odd_degree {p q u : MvPolynomial (Fin 2) ℚ}
    (hu : u.totalDegree = 1) (h : p ^ 2 = u * q ^ 2) : p = 0 ∧ q = 0 := by
  have hu0 : u ≠ 0 := by
    intro he
    simp [he] at hu
  by_cases hq : q = 0
  · subst q
    exact ⟨by simpa using h, rfl⟩
  have hq2 := pow_ne_zero 2 hq
  have hp : p ≠ 0 := by
    intro he
    exact mul_ne_zero hu0 hq2 (h.symm.trans (by simp [he]))
  have hd := congrArg totalDegree h
  rw [totalDegree_mul_of_isDomain hu0 hq2, pow_two, pow_two,
    totalDegree_mul_of_isDomain hp hp, totalDegree_mul_of_isDomain hq hq, hu] at hd
  omega

private lemma localize {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [IsDomain R] {h u : R} [IsLocalization.Away h A] (hh : h ≠ 0)
    (hu : ∀ p q : R, p ^ 2 = u * q ^ 2 → p = 0 ∧ q = 0)
    (a b : A) (hab : a ^ 2 = algebraMap R A u * b ^ 2) : a = 0 ∧ b = 0 := by
  obtain ⟨p, q, d, ha, hb⟩ := IsLocalization.surj₂ (Submonoid.powers h) A a b
  have he : p ^ 2 = u * q ^ 2 := by
    apply IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hh)
    rw [map_pow, map_mul, map_pow, ← ha, ← hb, mul_pow, mul_pow, hab, mul_assoc]
  obtain ⟨rfl, rfl⟩ := hu p q he
  rw [map_zero] at ha hb
  have hd := IsLocalization.map_units A d
  exact ⟨hd.mul_left_eq_zero.mp ha, hd.mul_left_eq_zero.mp hb⟩

private lemma cover_domain {A : Type} [CommRing A] [IsDomain A] {f : A}
    (hf : ∀ a b : A, a ^ 2 = f * b ^ 2 → a = 0 ∧ b = 0) :
    IsDomain (QuadCover A f) := by
  have : Nontrivial (QuadCover A f) :=
    ⟨⟨1, 0, fun h => (one_ne_zero : (1 : A) ≠ 0) (congrArg QuadCover.re h)⟩⟩
  let N (x : QuadCover A f) := x.re ^ 2 - f * x.im ^ 2
  have hn (x : QuadCover A f) (hx : N x = 0) : x = 0 := by
    obtain ⟨a, b⟩ := x
    obtain ⟨rfl, rfl⟩ := hf a b (sub_eq_zero.mp hx)
    rfl
  have : NoZeroDivisors (QuadCover A f) := by
    refine ⟨fun {x y} hxy => ?_⟩
    have hm : N x * N y = N (x * y) := by
      change (x.re ^ 2 - f * x.im ^ 2) * (y.re ^ 2 - f * y.im ^ 2) =
        (x.re * y.re + f * x.im * y.im) ^ 2 - f * (x.re * y.im + x.im * y.re) ^ 2
      ring
    have hz : N 0 = 0 := by
      change (0 : A) ^ 2 - f * 0 ^ 2 = 0
      ring
    rw [hxy, hz] at hm
    exact (mul_eq_zero.mp hm).imp (hn x) (hn y)
  exact NoZeroDivisors.to_isDomain _

end OMA.DisproofHelper

open OMA.DisproofHelper MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406128.main) := by
  intro H
  obtain ⟨g, hg, hbad⟩ := H ℚ (by norm_num) 2 le_rfl
  let u : MvPolynomial (Fin 2) ℚ := 1 + X 0
  have hu : u.totalDegree = 1 := by
    unfold u
    rw [totalDegree_add_eq_right_of_totalDegree_lt (by simp), totalDegree_X]
  let h := g * u
  have hev : eval 0 h ≠ 0 := by simpa [h, u] using hg
  have hh : h ≠ 0 := fun e => hev (by rw [e, map_zero])
  let A := Localization.Away h
  let f := algebraMap (MvPolynomial (Fin 2) ℚ) A u
  have hf : IsUnit f := by
    apply (IsLocalization.algebraMap_isUnit_iff (Submonoid.powers h)).mpr
    exact ⟨h, Submonoid.mem_powers h, dvd_mul_left u g⟩
  have : IsDomain A := Localization.Away.isDomain hh
  apply hbad h hev (dvd_mul_right g u) f hf
  exact cover_domain (localize hh (fun _ _ => odd_degree hu))
