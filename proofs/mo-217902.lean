import OMAStatements.S_mo_217902
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_217902.Proof

private lemma conductor_le {R : Type} [CommRing R] (O : Subring R) (I : Ideal R) :
    I ≤ orderConductor O ↔ ∀ x ∈ I, x ∈ O := by
  constructor
  · intro h x hx
    simpa using h hx 1
  · intro h x hx r
    exact h _ (I.mul_mem_right r hx)

private lemma one_ideal {R : Type} [CommRing R] :
    principalIdeal (1 : R) = ⊤ := by
  ext x
  exact iff_of_true ⟨x, (mul_one x).symm⟩ (by simp)

private lemma conductor_top {R : Type} [CommRing R] (O : Subring R) :
    orderConductor O = principalIdeal (1 : R) ↔ ∀ r : R, r ∈ O := by
  rw [one_ideal, eq_top_iff, conductor_le]
  simp

private lemma same_residue {R : Type} [CommRing R] (O : Subring R) (x y : R)
    (h : Ideal.Quotient.mk (orderConductor O) x = Ideal.Quotient.mk (orderConductor O) y) :
    (∃ u : Rˣ, (u : R) * x ∈ O) ↔ (∃ u : Rˣ, (u : R) * y ∈ O) := by
  have move (a b : R) (hab : a - b ∈ orderConductor O)
      (ha : ∃ u : Rˣ, (u : R) * a ∈ O) : ∃ u : Rˣ, (u : R) * b ∈ O := by
    obtain ⟨u, hu⟩ := ha
    refine ⟨u, ?_⟩
    convert O.sub_mem hu (hab (u : R)) using 1
    ring
  exact ⟨move x y (Ideal.Quotient.eq.mp h), move y x (Ideal.Quotient.eq.mp h.symm)⟩

private lemma residue_one {R : Type} [CommRing R] (I : Ideal R) (x : R) :
    Ideal.Quotient.mk I x = 1 ↔ x - 1 ∈ I := by
  simpa only [map_one] using (Ideal.Quotient.eq (I := I) (x := x) (y := 1))

private lemma conductor_modulus {R : Type} [CommRing R] (O : Subring R) :
    IsDefiningModulus O (orderConductor O) := by
  intro x _ hx
  have hd := (residue_one _ _).mp hx
  have hm : x - 1 ∈ O := (conductor_le O _).mp le_rfl _ hd
  refine ⟨1, ?_⟩
  simpa using O.add_mem hm O.one_mem

private lemma modulus_mono {R : Type} [CommRing R] (O : Subring R)
    (M₁ M₂ : Ideal R) (hle : M₂ ≤ M₁) (h : IsDefiningModulus O M₁) :
    IsDefiningModulus O M₂ := by
  intro x hx hr
  exact h x hx ((residue_one _ _).mpr (hle ((residue_one _ _).mp hr)))

private lemma one_modulus {R : Type} [CommRing R] (O : Subring R) :
    IsDefiningModulus O (principalIdeal (1 : R)) ↔
      ∀ x : R, IsUnit (Ideal.Quotient.mk (orderConductor O) x) →
        ∃ u : Rˣ, (u : R) * x ∈ O := by
  constructor
  · intro h x hx
    exact h x hx ((residue_one _ _).mpr ⟨x - 1, (mul_one _).symm⟩)
  · intro h x hx _
    exact h x hx

private lemma gauss_ext {a b : GaussInt} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a
  cases b
  exact congrArg₂ GaussInt.mk hr hi

private lemma mul_re (a b : GaussInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
private lemma mul_im (a b : GaussInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
private lemma sub_re (a b : GaussInt) : (a - b).re = a.re - b.re := rfl
private lemma sub_im (a b : GaussInt) : (a - b).im = a.im - b.im := rfl
private lemma one_re : (1 : GaussInt).re = 1 := rfl
private lemma one_im : (1 : GaussInt).im = 0 := rfl

private lemma principal_mem (n : Int) (z : GaussInt) :
    z ∈ principalIdeal (⟨n, 0⟩ : GaussInt) ↔ n ∣ z.re ∧ n ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w.re, by change w.re * n - w.im * 0 = n * w.re; ring⟩,
      ⟨w.im, by change w.re * 0 + w.im * n = n * w.im; ring⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, gauss_ext ?_ ?_⟩
    · change z.re = a * n - b * 0
      rw [ha]
      ring
    · change z.im = a * 0 + b * n
      rw [hb]
      ring

private lemma gauss_conductor (f : Nat) :
    orderConductor (gaussOrder f) = principalIdeal (⟨(f : Int), 0⟩ : GaussInt) := by
  ext z
  rw [principal_mem]
  constructor
  · intro hz
    have hr := hz (⟨0, 1⟩ : GaussInt)
    change (f : Int) ∣ (z * ⟨0, 1⟩).im at hr
    have hi := hz 1
    rw [mul_one] at hi
    exact ⟨by simpa [mul_im] using hr, hi⟩
  · intro hz w
    change (f : Int) ∣ (z * w).im
    rw [mul_im]
    exact dvd_add (dvd_mul_of_dvd_left hz.1 _) (dvd_mul_of_dvd_left hz.2 _)

private lemma unit_coords (u : GaussIntˣ) :
    ((u : GaussInt).re = 1 ∧ (u : GaussInt).im = 0) ∨
    ((u : GaussInt).re = -1 ∧ (u : GaussInt).im = 0) ∨
    ((u : GaussInt).re = 0 ∧ (u : GaussInt).im = 1) ∨
    ((u : GaussInt).re = 0 ∧ (u : GaussInt).im = -1) := by
  set a := (u : GaussInt).re
  set b := (u : GaussInt).im
  set c := ((u⁻¹ : GaussIntˣ) : GaussInt).re
  set d := ((u⁻¹ : GaussIntˣ) : GaussInt).im
  have hm : (u : GaussInt) * ((u⁻¹ : GaussIntˣ) : GaussInt) = 1 := u.mul_inv
  have hr : a * c - b * d = 1 := congrArg GaussInt.re hm
  have hi : a * d + b * c = 0 := congrArg GaussInt.im hm
  have hn : (a * a + b * b) * (c * c + d * d) = 1 := by
    calc
      _ = (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) := by ring
      _ = 1 := by rw [hr, hi]; norm_num
  have ha : a * a + b * b = 1 := by
    have lower (x y : Int) (hx : 0 ≤ x) (hxy : x * y = 1) : 1 ≤ x := by
      by_contra! hlt
      have hx0 : x = 0 := by omega
      simp [hx0] at hxy
    have hx : 0 ≤ a * a + b * b := by nlinarith
    have hy : 0 ≤ c * c + d * d := by nlinarith
    have hy' := lower _ _ hy (by simpa only [mul_comm] using hn)
    have hle := mul_le_mul_of_nonneg_left hy' hx
    rw [mul_one, hn] at hle
    exact le_antisymm hle (lower _ _ hx hn)
  have ha_le : a * a ≤ 1 := by nlinarith
  have ha_cases : a = -1 ∨ a = 0 ∨ a = 1 := by
    by_contra h
    have : a ≥ 2 ∨ a ≤ -2 := by omega
    rcases this with h2 | h2 <;> nlinarith
  rcases ha_cases with ha' | ha' | ha'
  · exact Or.inr (Or.inl ⟨ha', by rw [ha'] at ha; nlinarith⟩)
  · have hb : b * b = 1 := by rw [ha'] at ha; linarith
    have hb_cases : b = -1 ∨ b = 1 := by
      by_contra h
      have : b ≥ 2 ∨ b ≤ -2 ∨ b = 0 := by omega
      rcases this with h2 | h2 | h2 <;> nlinarith
    rcases hb_cases with hb' | hb'
    · exact Or.inr (Or.inr (Or.inr ⟨ha', hb'⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨ha', hb'⟩))
  · exact Or.inl ⟨ha', by rw [ha'] at ha; nlinarith⟩

private lemma unit_mul_mem (f : Nat) (z : GaussInt) :
    (∃ u : GaussIntˣ, (u : GaussInt) * z ∈ gaussOrder f) ↔
      ((f : Int) ∣ z.re ∨ (f : Int) ∣ z.im) := by
  constructor
  · rintro ⟨u, hu⟩
    change (f : Int) ∣ ((u : GaussInt) * z).im at hu
    rcases unit_coords u with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
    · exact Or.inr (by simpa [mul_im, hr, hi] using hu)
    · exact Or.inr (by simpa [mul_im, hr, hi, Int.dvd_neg] using hu)
    · exact Or.inl (by simpa [mul_im, hr, hi] using hu)
    · exact Or.inl (by simpa [mul_im, hr, hi, Int.dvd_neg] using hu)
  · rintro (hr | hi)
    · let i : GaussIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, gauss_ext rfl rfl, gauss_ext rfl rfl⟩
      refine ⟨i, ?_⟩
      change (f : Int) ∣ ((⟨0, 1⟩ : GaussInt) * z).im
      simpa [mul_im] using hr
    · refine ⟨1, ?_⟩
      change ((1 : GaussInt) * z) ∈ gaussOrder f
      rwa [one_mul]

private lemma quotient_unit {R : Type} [CommRing R] (I : Ideal R) (z : R) :
    IsUnit (Ideal.Quotient.mk I z) ↔ ∃ w : R, z * w - 1 ∈ I := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨w, (residue_one I _).mp (by rwa [map_mul])⟩
  · rintro ⟨w, hw⟩
    exact ⟨Ideal.Quotient.mk I w, by rw [← map_mul]; exact (residue_one I _).mpr hw⟩

private def norm (z : GaussInt) : Int := z.re * z.re + z.im * z.im

private lemma unit_of_bezout (f : Nat) (z : GaussInt) (a b : Int)
    (h : norm z * a + (f : Int) * b = 1) :
    IsUnit (Ideal.Quotient.mk (orderConductor (gaussOrder f)) z) := by
  rw [quotient_unit, gauss_conductor]
  refine ⟨⟨z.re * a, -z.im * a⟩, ⟨⟨-b, 0⟩, gauss_ext ?_ ?_⟩⟩
  · change z.re * (z.re * a) - z.im * (-z.im * a) - 1 = -b * (f : Int) - 0 * 0
    unfold norm at h
    linear_combination h
  · change z.re * (-z.im * a) + z.im * (z.re * a) - 0 = -b * 0 + 0 * (f : Int)
    ring

private lemma obstruction (f : Nat) (hf : 3 ≤ f) :
    ∃ z : GaussInt, IsUnit (Ideal.Quotient.mk (orderConductor (gaussOrder f)) z) ∧
      ¬ ((f : Int) ∣ z.re ∨ (f : Int) ∣ z.im) := by
  have hsmall (n : Int) (hn : 0 < n) (hnf : n < f) : ¬ (f : Int) ∣ n :=
    fun h => (not_le_of_gt hnf) (Int.le_of_dvd hn h)
  by_cases hodd : (f : Int) % 2 = 1
  · refine ⟨⟨1, 1⟩, unit_of_bezout f ⟨1, 1⟩ (((f : Int) + 1) / 2) (-1) ?_, ?_⟩
    · change (1 * 1 + 1 * 1 : Int) * (((f : Int) + 1) / 2) + (f : Int) * (-1) = 1
      omega
    · change ¬ ((f : Int) ∣ 1 ∨ (f : Int) ∣ 1)
      exact fun h => (h.elim (hsmall 1 (by omega) (by omega)) (hsmall 1 (by omega) (by omega)))
  · let b : Int := (f : Int) / 2
    have hfb : (f : Int) = 2 * b := by dsimp [b]; omega
    refine ⟨⟨1 - b, b⟩, unit_of_bezout f ⟨1 - b, b⟩ 1 (1 - b) ?_, ?_⟩
    · change ((1 - b) * (1 - b) + b * b) * 1 + (f : Int) * (1 - b) = 1
      rw [hfb]
      ring
    · change ¬ ((f : Int) ∣ (1 - b) ∨ (f : Int) ∣ b)
      rintro (hr | hi)
      · exact hsmall (-(1 - b)) (by omega) (by omega) (Int.dvd_neg.mpr hr)
      · exact hsmall b (by omega) (by omega) hi

private lemma two_coords (z : GaussInt)
    (hz : IsUnit (Ideal.Quotient.mk (orderConductor (gaussOrder 2)) z)) :
    (2 : Int) ∣ z.re ∨ (2 : Int) ∣ z.im := by
  rw [quotient_unit, gauss_conductor] at hz
  obtain ⟨w, hw⟩ := hz
  obtain ⟨hr, hi⟩ := (principal_mem 2 _).mp hw
  change (2 : Int) ∣ z.re * w.re - z.im * w.im - 1 at hr
  change (2 : Int) ∣ z.re * w.im + z.im * w.re - 0 at hi
  rw [sub_zero] at hi
  have htwice : (2 : Int) ∣ 2 * (z.im * w.im) := ⟨_, rfl⟩
  have hs : (2 : Int) ∣ (z.re + z.im) * (w.re + w.im) - 1 := by
    have heq : (z.re + z.im) * (w.re + w.im) - 1 =
        (z.re * w.re - z.im * w.im - 1) + (z.re * w.im + z.im * w.re) +
          2 * (z.im * w.im) := by ring
    rw [heq]
    exact dvd_add (dvd_add hr hi) htwice
  by_contra hn
  have he : (z.re + z.im) % 2 = 0 := by omega
  have hp : ((z.re + z.im) * (w.re + w.im)) % 2 = 0 := by
    rw [Int.mul_emod, he, zero_mul]
    rfl
  omega

private lemma gauss_moduli (f : Nat) (hf : 1 ≤ f) :
    IsDefiningModulus (gaussOrder f) (principalIdeal (1 : GaussInt)) ↔ (f = 1 ∨ f = 2) := by
  rw [one_modulus]
  constructor
  · intro h
    by_contra hn
    obtain ⟨z, hz, hz'⟩ := obstruction f (by omega)
    exact hz' ((unit_mul_mem f z).mp (h z hz))
  · rintro (rfl | rfl) z hz
    · exact (unit_mul_mem 1 z).mpr (Or.inl (Int.one_dvd _))
    · exact (unit_mul_mem 2 z).mpr (two_coords z hz)

private lemma three_norm (z : GaussInt) (h : norm z % 3 = 0) :
    (3 : Int) ∣ z.re ∧ (3 : Int) ∣ z.im := by
  have hs : ((z.re % 3) * (z.re % 3) + (z.im % 3) * (z.im % 3)) % 3 = 0 := by
    calc
      _ = norm z % 3 := by
        unfold norm
        rw [Int.add_emod ((z.re % 3) * (z.re % 3)), ← Int.mul_emod z.re z.re,
          ← Int.mul_emod z.im z.im, ← Int.add_emod]
      _ = 0 := h
  have hc : z.re % 3 = 0 ∧ z.im % 3 = 0 := by
    rcases (by omega : z.re % 3 = 0 ∨ z.re % 3 = 1 ∨ z.re % 3 = 2) with ha | ha | ha <;>
      rcases (by omega : z.im % 3 = 0 ∨ z.im % 3 = 1 ∨ z.im % 3 = 2) with hb | hb | hb <;>
      first | exact ⟨ha, hb⟩ | norm_num [ha, hb] at hs
  omega

private lemma three_quotient_unit (z : GaussInt)
    (hz : z ∉ principalIdeal (⟨3, 0⟩ : GaussInt)) :
    IsUnit (Ideal.Quotient.mk (orderConductor (gaussOrder 3)) z) := by
  have hn : norm z % 3 ≠ 0 := fun h => hz ((principal_mem 3 z).mpr (three_norm z h))
  rcases (by omega : norm z % 3 = 1 ∨ norm z % 3 = 2) with h | h
  · apply unit_of_bezout 3 z 1 (-(norm z / 3))
    change norm z * 1 + 3 * -(norm z / 3) = 1
    omega
  · apply unit_of_bezout 3 z (-1) (norm z / 3 + 1)
    change norm z * (-1) + 3 * (norm z / 3 + 1) = 1
    omega

private lemma three_maximal : IsMaximalIdeal (principalIdeal (⟨3, 0⟩ : GaussInt)) := by
  constructor
  · rw [one_ideal]
    intro h
    have hm : (1 : GaussInt) ∈ principalIdeal (⟨3, 0⟩ : GaussInt) := by rw [h]; simp
    have hd := ((principal_mem 3 _).mp hm).1
    change (3 : Int) ∣ 1 at hd
    omega
  · intro J hle
    by_cases hJ : J = principalIdeal (⟨3, 0⟩ : GaussInt)
    · exact Or.inl hJ
    · right
      rw [one_ideal]
      apply (Ideal.eq_top_iff_one (I := J)).mpr
      have hns : ¬ J ≤ principalIdeal (⟨3, 0⟩ : GaussInt) :=
        fun hj => hJ (le_antisymm hj hle)
      obtain ⟨z, hzJ, hz⟩ := Set.not_subset.mp hns
      have hu := three_quotient_unit z hz
      rw [quotient_unit, gauss_conductor] at hu
      obtain ⟨w, hw⟩ := hu
      simpa using J.sub_mem (J.mul_mem_right w hzJ) (hle hw)

end OMA.S_mo_217902.Proof

open OMA.S_mo_217902 OMA.S_mo_217902.Proof

theorem OMA.solution : type_of% @OMA.S_mo_217902.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ O
    exact ⟨conductor_le O, conductor_top O, same_residue O⟩
  · intro R _ O
    exact ⟨conductor_modulus O, modulus_mono O, one_modulus O⟩
  · intro f hf
    exact ⟨gauss_conductor f, unit_mul_mem f, gauss_moduli f hf⟩
  · refine ⟨?_, (gauss_moduli 2 (by omega)).mpr (Or.inr rfl)⟩
    intro h
    have hi := (conductor_top (gaussOrder 2)).mp h ⟨0, 1⟩
    change (2 : Int) ∣ 1 at hi
    omega
  · refine ⟨three_maximal, ?_⟩
    intro M hM
    constructor
    · intro h
      have hEq : orderConductor (gaussOrder 3) = principalIdeal (⟨3, 0⟩ : GaussInt) := by
        simpa using gauss_conductor 3
      have hle : principalIdeal (⟨3, 0⟩ : GaussInt) ≤ M := hEq ▸ hM
      rcases three_maximal.2 M hle with he | he
      · exact he.trans hEq.symm
      · rw [he] at h
        have hf := (gauss_moduli 3 (by omega)).mp h
        omega
    · rintro rfl
      exact conductor_modulus _
