import OMAStatements.S_mo_304233
import Mathlib

open OMA.S_mo_304233
open scoped CStarAlgebra

namespace MO304233

section Algebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma unit_of_bounds {a : A} (hl : 1 ≤ star a * a) (hr : 1 ≤ a * star a) :
    IsUnit a := by
  obtain ⟨l, hl⟩ := (isStrictlyPositive_one.of_le hl).isUnit
  obtain ⟨r, hr⟩ := (isStrictlyPositive_one.of_le hr).isUnit
  let b : A := (↑l⁻¹ : A) * star a
  let c : A := star a * (↑r⁻¹ : A)
  have hb : b * a = 1 := by
    dsimp [b]
    rw [mul_assoc, ← hl, Units.inv_mul]
  have hc : a * c = 1 := by
    dsimp [c]
    rw [← mul_assoc, ← hr, Units.mul_inv]
  have hbc : b = c := by
    calc
      b = b * (a * c) := by rw [hc, mul_one]
      _ = c := by rw [← mul_assoc, hb, one_mul]
  exact ⟨⟨a, b, by rw [hbc, hc], hb⟩, rfl⟩

lemma accretive_unit {x : A} (hx : 0 ≤ x + star x) : IsUnit (1 + x) := by
  apply unit_of_bounds
  · have h := add_nonneg hx (star_mul_self_nonneg x)
    apply sub_nonneg.mp
    convert h using 1
    rw [star_add, star_one]
    noncomm_ring
  · have h := add_nonneg hx (mul_star_self_nonneg x)
    apply sub_nonneg.mp
    convert h using 1
    rw [star_add, star_one]
    noncomm_ring

lemma normalize {a p : A} (ha : IsUnit a) (h : Commute (star a * a) p) :
    ∃ (u : A) (d : Aˣ), star u * u = 1 ∧ u * star u = 1 ∧
      Commute (d : A) p ∧ u * (d : A) = a := by
  have hn := star_mul_self_nonneg a
  let s := CFC.sqrt (star a * a)
  have hs : s * s = star a * a := CFC.sqrt_mul_sqrt_self _ hn
  have hss : star s = s := (CFC.sqrt_nonneg (star a * a)).star_eq
  have hsp : Commute s p := by
    dsimp [s, CFC.sqrt]
    exact h.cfcₙ_nnreal _
  have hsu : IsUnit s := (CFC.isUnit_sqrt_iff _ hn).2 (ha.star.mul ha)
  obtain ⟨d, hd⟩ := hsu
  let u := a * (↑d⁻¹ : A)
  have hud : u * (d : A) = a := by simp [u, mul_assoc]
  have hsd : star (↑d : A) = (d : A) := by rw [hd, hss]
  have hu : star u * u = 1 := by
    calc
      star u * u = star (↑d⁻¹ : A) * (star a * a) * (↑d⁻¹ : A) := by
        simp only [u, star_mul, mul_assoc]
      _ = star (↑d⁻¹ : A) * ((d : A) * d) * (↑d⁻¹ : A) := by rw [hd, hs]
      _ = 1 := by
        have hdi : star (↑d⁻¹ : A) * (d : A) = 1 := by
          simpa only [star_mul, hsd, star_one] using
            congrArg star (Units.mul_inv d)
        rw [← mul_assoc (star (↑d⁻¹ : A)), hdi, one_mul, Units.mul_inv]
  have huu : IsUnit u := ha.mul (Units.isUnit _)
  obtain ⟨uu, huu⟩ := huu
  rw [← huu] at hu hud
  have hleft : star (uu : A) = (↑uu⁻¹ : A) := by
    calc
      star (uu : A) = (star (uu : A) * (uu : A)) * (↑uu⁻¹ : A) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (↑uu⁻¹ : A) := by rw [hu, one_mul]
  exact ⟨uu, d, hu, by rw [hleft, Units.mul_inv], hd.symm ▸ hsp, hud⟩

lemma midpoint {p w : A} (hp : p * p = p) (hps : star p = p) (hw : w * p = w)
    (hn : 0 ≤ p * w * p + star (p * w * p)) :
    ∃ (u : A) (b : Aˣ), star u * u = 1 ∧ u * star u = 1 ∧
      p + w = u * p * (b : A) := by
  obtain ⟨b, hb⟩ := accretive_unit hn
  have hc : Commute p (b : A) := by
    change p * (b : A) = (b : A) * p
    rw [hb, mul_add, add_mul, mul_one, one_mul, ← mul_assoc, ← mul_assoc, hp]
    simp [mul_assoc, hp]
  let k := (1 - p) * w * (↑b⁻¹ : A)
  have hkp : k * p = k := by
    dsimp [k]
    rw [mul_assoc, ← hc.units_inv_right.eq, ← mul_assoc, mul_assoc (1 - p), hw]
  have hpk : p * k = 0 := by
    dsimp [k]
    rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, hp, sub_self, zero_mul, zero_mul]
  have hskp : star k * p = 0 := by
    simpa only [star_mul, hps, star_zero] using congrArg star hpk
  have hpsk : p * star k = star k := by
    simpa only [star_mul, hps] using congrArg star hkp
  let s := k - star k
  have hss : star s = -s := by simp [s, star_sub, neg_sub]
  have hsp : s * p = s - p * s := by
    simp [s, sub_mul, mul_sub, hkp, hskp, hpk, hpsk]
  have hsq : Commute (s * s) p := by
    change (s * s) * p = p * (s * s)
    calc
      (s * s) * p = s * (s * p) := mul_assoc _ _ _
      _ = s * (s - p * s) := by rw [hsp]
      _ = s * s - (s * p) * s := by rw [mul_sub, mul_assoc]
      _ = p * (s * s) := by rw [hsp, sub_mul s (p * s) s, sub_sub_cancel, mul_assoc]
  have hua : IsUnit (1 + s) := accretive_unit (by rw [hss, add_neg_cancel])
  have hac : Commute (star (1 + s) * (1 + s)) p := by
    have hh : star (1 + s) * (1 + s) = 1 - s * s := by
      rw [star_add, star_one, hss]
      noncomm_ring
    rw [hh]
    exact (Commute.one_left p).sub_left hsq
  obtain ⟨u, d, hu, huu, hd, hud⟩ := normalize hua hac
  refine ⟨u, d * b, hu, huu, ?_⟩
  have ha : (1 + s) * p = p + k := by
    simp [s, add_mul, sub_mul, hkp, hskp]
  have hk : k * (b : A) = (1 - p) * w := by simp [k, mul_assoc]
  calc
    p + w = (p + k) * (b : A) := by
      rw [add_mul, hk, hb, mul_add, mul_one, ← mul_assoc, ← mul_assoc, hp, mul_assoc p w p, hw, sub_mul, one_mul]
      abel
    _ = (1 + s) * p * (b : A) := by rw [ha]
    _ = u * p * (↑(d * b) : A) := by
      rw [← hud, mul_assoc u, hd.eq, ← mul_assoc u]
      simp only [Units.val_mul, mul_assoc]

lemma cancel_unit_zero (x : A) (b : Aˣ) : x * (b : A) = 0 ↔ x = 0 := by
  constructor
  · intro h
    calc
      x = (x * (b : A)) * (↑b⁻¹ : A) := by simp [mul_assoc]
      _ = 0 := by rw [h, zero_mul]
  · rintro rfl
    simp

lemma support_right {w p : A} (hp : p * p = p) (hs : star p = p)
    (he : star w * w = p) : w * p = w := by
  have hz : star (w * (1 - p)) * (w * (1 - p)) = 0 := by
    rw [star_mul, star_sub, star_one, hs, mul_assoc, ← mul_assoc (star w), he,
      mul_sub p, mul_one, hp, sub_self, mul_zero]
  have hh : w * (1 - p) = 0 := by
    exact (CStarRing.star_mul_self_eq_zero_iff _).mp hz
  simpa [mul_sub, sub_eq_zero, eq_comm] using hh

lemma accretive_conjugate {p q w : A}
    (hp : p * p = p) (hps : star p = p) (hq : q * q = q) (hqs : star q = q)
    (hw : star w * w = p) (hww : w * star w = q)
    (hn : 0 ≤ p * w * p + star (p * w * p)) :
    ∃ u : A, star u * u = 1 ∧ u * star u = 1 ∧ star u * p * u = q := by
  have hwp := support_right hp hps hw
  have hwq : star w * q = star w := support_right hq hqs (by simpa using hww)
  have hqw : q * w = w := by simpa [star_mul, hqs] using congrArg star hwq
  have hpw : p * star w = star w := by simpa [star_mul, hps] using congrArg star hwp
  have haux : q * star w * q = w * (star (p * w * p)) * star w := by
    simp only [star_mul, hps]
    simp only [mul_assoc, hwq, hpw]
    rw [← mul_assoc p (star w), hpw, ← mul_assoc w, hww]
  have hnn : 0 ≤ q * star w * q + star (q * star w * q) := by
    have h := star_right_conjugate_nonneg hn w
    rw [haux]
    simp only [star_mul, star_star, mul_add, add_mul, mul_assoc] at h ⊢
    simpa only [add_comm] using h
  obtain ⟨u, b, hu, huu, hub⟩ := midpoint hp hps hwp hn
  obtain ⟨z, c, hz, hzz, hzc⟩ := midpoint hq hqs hwq hnn
  have ha : ∀ x : A, x * (u * p * star u) = 0 ↔ x * (z * q * star z) = 0 := by
    intro x
    have hfst : x * (u * p * star u) = 0 ↔ x * (p + w) = 0 := by
      have hh : x * (p + w) = (x * (u * p * star u)) * (u * (b : A)) := by
        rw [hub]
        simp only [mul_assoc]
        rw [← mul_assoc (star u), hu, one_mul]
      obtain ⟨uu, huu'⟩ := (show IsUnit u from ⟨⟨u, star u, huu, hu⟩, rfl⟩)
      rw [hh, ← huu', ← Units.val_mul, cancel_unit_zero]
    have hsnd : x * (z * q * star z) = 0 ↔ x * (q + star w) = 0 := by
      have hh : x * (q + star w) = (x * (z * q * star z)) * (z * (c : A)) := by
        rw [hzc]
        simp only [mul_assoc]
        rw [← mul_assoc (star z), hz, one_mul]
      obtain ⟨zz, hzz'⟩ := (show IsUnit z from ⟨⟨z, star z, hzz, hz⟩, rfl⟩)
      rw [hh, ← hzz', ← Units.val_mul, cancel_unit_zero]
    rw [hfst, hsnd]
    have h₁ : (p + w) * star w = q + star w := by rw [add_mul, hpw, hww, add_comm]
    have h₂ : (q + star w) * w = p + w := by rw [add_mul, hqw, hw, add_comm]
    exact ⟨fun h => by rw [← h₁, ← mul_assoc, h, zero_mul],
      fun h => by rw [← h₂, ← mul_assoc, h, zero_mul]⟩
  let r := u * p * star u
  let t := z * q * star z
  have hr : r * r = r := by
    dsimp [r]
    simp only [mul_assoc]
    rw [← mul_assoc (star u) u, hu, one_mul, ← mul_assoc p p, hp]
  have ht : t * t = t := by
    dsimp [t]
    simp only [mul_assoc]
    rw [← mul_assoc (star z) z, hz, one_mul, ← mul_assoc q q, hq]
  have hrs : star r = r := by simp [r, star_mul, hps, mul_assoc]
  have hts : star t = t := by simp [t, star_mul, hqs, mul_assoc]
  have het : r = t := by
    have h₁ : (1 - r) * t = 0 := (ha (1 - r)).1 (by rw [sub_mul, one_mul, hr, sub_self])
    have h₂ : (1 - t) * r = 0 := (ha (1 - t)).2 (by rw [sub_mul, one_mul, ht, sub_self])
    have h₁' : t = r * t := by simpa [sub_mul, sub_eq_zero] using h₁
    have h₂' : r = t * r := by simpa [sub_mul, sub_eq_zero] using h₂
    exact (by simpa [star_mul, hrs, hts] using congrArg star h₂' : r = r * t).trans h₁'.symm
  refine ⟨star u * z, ?_, ?_, ?_⟩
  · simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc u (star u), huu, one_mul, hz]
  · simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc z (star z), hzz, one_mul, hu]
  · have hh := congrArg (fun x : A => star z * x * z) het
    dsimp [r, t] at hh
    simp only [star_mul, star_star, mul_assoc] at hh ⊢
    rw [← mul_assoc (star z) z, hz, one_mul] at hh
    simpa only [mul_one] using hh

lemma conjugate_piece {e v p : A} (he : star v * v = e)
    (hpp : p * p = p) (hps : star p = p) (hep : e * p = p)
    (hn : 0 ≤ p * (v + star v) * p ∨ 0 ≤ -(p * (v + star v) * p)) :
    (IsSelfAdjoint (v * p * star v) ∧ IsIdempotentElem (v * p * star v)) ∧
      ∃ u : A, u ∈ unitary A ∧ star u * p * u = v * p * star v := by
  let w := v * p
  let q := v * p * star v
  have hw : star w * w = p := by
    simp only [w, star_mul, hps, mul_assoc]
    rw [← mul_assoc (star v) v, he, hep, hpp]
  have hww : w * star w = q := by
    simp only [w, q, star_mul, hps, mul_assoc]
    rw [← mul_assoc p p, hpp]
  have hq : q * q = q := by
    simp only [q, mul_assoc]
    rw [← mul_assoc (star v) v, he, ← mul_assoc e p, hep, ← mul_assoc p p, hpp]
  have hqs : star q = q := by simp [q, star_mul, hps, mul_assoc]
  refine ⟨⟨hqs, hq⟩, ?_⟩
  have hc : p * w * p + star (p * w * p) = p * (v + star v) * p := by
    simp only [w, star_mul, hps, mul_assoc, mul_add, add_mul, hpp]
  rcases hn with hn | hn
  · obtain ⟨u, hu, huu, hcj⟩ := accretive_conjugate hpp hps hq hqs hw hww (hc ▸ by exact hn)
    exact ⟨u, Unitary.mem_iff.mpr ⟨hu, huu⟩, hcj⟩
  · have hn' : 0 ≤ p * (-w) * p + star (p * (-w) * p) := by
      simpa only [mul_neg, neg_mul, star_neg, ← neg_add, hc] using hn
    obtain ⟨u, hu, huu, hcj⟩ := accretive_conjugate hpp hps hq hqs
      (w := -w) (by simpa using hw) (by simpa using hww) hn'
    exact ⟨u, Unitary.mem_iff.mpr ⟨hu, huu⟩, hcj⟩

end Algebra

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma closed_algebra (M : VonNeumannAlgebra H) :
    IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  rw [VonNeumannAlgebra.coe_toStarSubalgebra, ← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

lemma ordered_algebra (M : VonNeumannAlgebra H) : StarOrderedRing ↥M.toStarSubalgebra := by
  letI : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := closed_algebra M
  apply StarOrderedRing.of_nonneg_iff'
  · intro x y h z
    change (z : H →L[ℂ] H) + x ≤ (z : H →L[ℂ] H) + y
    exact add_le_add_right (show (x : H →L[ℂ] H) ≤ y from h) _
  · intro x
    constructor
    · intro hx
      have hh : 0 ≤ (x : H →L[ℂ] H) := hx
      have hm : CFC.sqrt (x : H →L[ℂ] H) ∈ M.toStarSubalgebra := by
        change CFC.sqrt (x : H →L[ℂ] H) ∈ M
        apply Eq.mp (congrArg (fun N : VonNeumannAlgebra H =>
          CFC.sqrt (x : H →L[ℂ] H) ∈ N) M.commutant_commutant)
        apply M.commutant.mem_commutant_iff.mpr
        intro g hg
        have h : Commute (x : H →L[ℂ] H) g :=
          M.mem_commutant_iff.mp hg _ x.property
        exact (h.cfcₙ_nnreal _).eq.symm
      refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
      change (x : H →L[ℂ] H) = star (CFC.sqrt (x : H →L[ℂ] H)) * CFC.sqrt (x : H →L[ℂ] H)
      rw [(CFC.sqrt_nonneg (x : H →L[ℂ] H)).star_eq, CFC.sqrt_mul_sqrt_self _ hh]
    · rintro ⟨s, rfl⟩
      exact star_mul_self_nonneg (s : H →L[ℂ] H)

lemma support_projection (M : VonNeumannAlgebra H) (a : ↥M.toStarSubalgebra) :
    ∃ p : ↥M.toStarSubalgebra, IsSelfAdjoint p ∧ p * p = p ∧
      ∀ b : ↥M.toStarSubalgebra, b * a = 0 ↔ b * p = 0 := by
  let K := ((a : H →L[ℂ] H).toLinearMap.range).topologicalClosure
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let p := K.starProjection
  have hp : IsStarProjection p := by
    exact isStarProjection_starProjection
  have hpa : p * (a : H →L[ℂ] H) = a := by
    ext x
    exact Submodule.starProjection_mem_subspace_eq_self
      (⟨a.val x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ : K)
  have han (b : H →L[ℂ] H) : b * (a : H →L[ℂ] H) = 0 ↔ b * p = 0 := by
    constructor
    · intro h
      have hle : (a : H →L[ℂ] H).toLinearMap.range ≤ b.toLinearMap.ker := by
        rintro _ ⟨x, rfl⟩
        exact DFunLike.congr_fun h x
      have hK : K ≤ b.toLinearMap.ker :=
        Submodule.topologicalClosure_minimal _ hle b.isClosed_ker
      ext x
      exact hK (K.starProjection_apply_mem x)
    · intro h
      rw [← hpa, ← mul_assoc, h, zero_mul]
  have hpm : p ∈ M := by
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    have hh (g : H →L[ℂ] H) (hg : g ∈ M.commutant) : (1 - p) * g * p = 0 := by
      have hga := (M.mem_commutant_iff.mp hg) _ (show (a : H →L[ℂ] H) ∈ M from a.property)
      apply (han ((1 - p) * g)).mp
      rw [mul_assoc, ← hga, ← mul_assoc, sub_mul, one_mul, hpa, sub_self, zero_mul]
    have h₁ : g * p = p * g * p := by simpa [sub_mul, sub_eq_zero] using hh g hg
    have h₂ : star g * p = p * star g * p := by
      simpa [sub_mul, sub_eq_zero] using hh (star g) (star_mem hg)
    have h₃ : p * g = p * g * p := by
      simpa [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc] using congrArg star h₂
    exact h₁.trans h₃.symm
  let q : ↥M.toStarSubalgebra := ⟨p, hpm⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · exact Subtype.ext hp.isSelfAdjoint.star_eq
  · exact Subtype.ext hp.isIdempotentElem
  · intro b
    exact ⟨fun h => Subtype.ext ((han b).1 (congrArg Subtype.val h)),
      fun h => Subtype.ext ((han b).2 (congrArg Subtype.val h))⟩

end Hilbert

end MO304233

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_304233.main := by
  intro H _ _ _ M e f he hf hv
  obtain ⟨v, hve, hvf⟩ := hv
  letI : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := MO304233.closed_algebra M
  letI : CStarAlgebra ↥M.toStarSubalgebra := StarSubalgebra.cstarAlgebra _
  letI : StarOrderedRing ↥M.toStarSubalgebra := MO304233.ordered_algebra M
  have hee : e * e = e := he.2
  have hes : star e = e := he.1
  let a := e * (v + star v) * e
  have has : IsSelfAdjoint a := by
    change star a = a
    simp [a, star_mul, star_add, hes, add_comm, mul_assoc]
  have hac : Commute a e := by
    change (e * (v + star v) * e) * e = e * (e * (v + star v) * e)
    rw [mul_assoc (e * (v + star v)), hee, ← mul_assoc e (e * (v + star v)),
      ← mul_assoc e e, hee]
  have hap : Commute a⁺ e := by
    rw [CFC.posPart_def]
    exact hac.cfcₙ_real _
  let b := e * a⁺ * e
  let c := e * a⁻ * e
  have hb : 0 ≤ b := by simpa only [b, hes] using star_left_conjugate_nonneg (CFC.posPart_nonneg a) e
  have hc : 0 ≤ c := by simpa only [c, hes] using star_left_conjugate_nonneg (CFC.negPart_nonneg a) e
  have hab : a = b - c := by
    dsimp [b, c]
    rw [← sub_mul, ← mul_sub, CFC.posPart_sub_negPart a has]
    simp only [a, mul_assoc]
    rw [← mul_assoc e e, hee]
  have hcb : c * b = 0 := by
    dsimp [c, b]
    simp only [mul_assoc]
    rw [← mul_assoc e e, hee, ← mul_assoc e a⁺ e, ← hap.eq, mul_assoc a⁺ e e,
      hee, ← mul_assoc a⁻ a⁺, CFC.negPart_mul_posPart, zero_mul, mul_zero]
  obtain ⟨p, hps, hpp, hsupport⟩ := MO304233.support_projection M b
  have hps' : star p = p := hps
  have heb : (1 - e) * b = 0 := by
    dsimp [b]
    rw [← mul_assoc, ← mul_assoc, sub_mul, one_mul, hee, sub_self, zero_mul, zero_mul]
  have hep : e * p = p := by
    have hh := (hsupport (1 - e)).mp heb
    rw [sub_mul, one_mul, sub_eq_zero] at hh
    exact hh.symm
  have hpe : p * e = p := by
    simpa only [star_mul, hes, hps'] using congrArg star hep
  have hcp : c * p = 0 := (hsupport c).mp hcb
  have hpb : p * b = b := by
    have hh := (hsupport (1 - p)).mpr (by rw [sub_mul, one_mul, hpp, sub_self])
    rw [sub_mul, one_mul, sub_eq_zero] at hh
    exact hh.symm
  let r := e - p
  have hrs : star r = r := by simp only [r, star_sub, hes, hps']
  have hrr : r * r = r := by
    dsimp [r]
    rw [sub_mul, mul_sub, mul_sub, hee, hep, hpe, hpp, sub_self, sub_zero]
  have hpr : p * r = 0 := by simp [r, mul_sub, hpe, hpp]
  have her : e * r = r := by simp [r, mul_sub, hee, hep]
  have hre : r * e = r := by simp [r, sub_mul, hee, hpe]
  have hrb : r * b = 0 := by
    dsimp [r]
    rw [sub_mul, hpb]
    have h : e * b = b := by
      dsimp [b]
      rw [← mul_assoc, ← mul_assoc e e, hee]
    rw [h, sub_self]
  have hpn : 0 ≤ p * (v + star v) * p := by
    have h : p * a * p = p * (v + star v) * p := by
      dsimp [a]
      rw [← mul_assoc p (e * (v + star v)), ← mul_assoc p e, hpe, mul_assoc _ e p, hep]
    rw [← h, hab, mul_sub, sub_mul, mul_assoc p c p, hcp, mul_zero, sub_zero]
    simpa only [hps'] using star_left_conjugate_nonneg hb p
  have hrn : 0 ≤ -(r * (v + star v) * r) := by
    have h : r * a * r = r * (v + star v) * r := by
      dsimp [a]
      rw [← mul_assoc r (e * (v + star v)), ← mul_assoc r e, hre, mul_assoc _ e r, her]
    rw [← h, hab, mul_sub r b c, sub_mul (r * b) (r * c) r, hrb, zero_mul, zero_sub, neg_neg]
    simpa only [hrs] using star_left_conjugate_nonneg hc r
  obtain ⟨h₁, u₁, hu₁, hu₁'⟩ :=
    MO304233.conjugate_piece hve hpp hps' hep (Or.inl hpn)
  obtain ⟨h₂, u₂, hu₂, hu₂'⟩ :=
    MO304233.conjugate_piece hve hrr hrs her (Or.inr hrn)
  refine ⟨p, r, v * p * star v, v * r * star v, u₁, u₂, ⟨hps, hpp⟩, ⟨hrs, hrr⟩,
    h₁, h₂, hpr, ?_, ?_, ?_, hu₁, hu₂, hu₁', hu₂'⟩
  · simp only [mul_assoc]
    rw [← mul_assoc (star v) v, hve, ← mul_assoc e r, her, ← mul_assoc p r, hpr, zero_mul, mul_zero]
  · dsimp [r]
    abel
  · rw [← add_mul, ← mul_add, show p + r = e by dsimp [r]; abel,
      MO304233.support_right hee hes hve, hvf]
