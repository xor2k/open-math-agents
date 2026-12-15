import OMAStatements.S_mo_417529
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_417529

namespace QuantumAux

variable {K : Type} [Field K] {q : K}

private lemma properties (hq : q ≠ 0) :
    IsBilinear (qBracket q) ∧ IsUqEquivariant q (qBracket q) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [qBracket, vSmul, vAdd, Prod.mk.injEq] <;>
      refine ⟨?_, ?_, ?_⟩ <;> ring
  · refine ⟨?_, ?_, ?_⟩ <;> intros <;>
      simp only [qBracket, vAdd, actE, actF, actK, actKInv, Prod.mk.injEq] <;>
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

private lemma smul_zero_iff {t : K} (ht : t ≠ 0) (v : Vec3 K) :
    vSmul t v = vZero ↔ v = vZero := by
  rcases v with ⟨a,b,c⟩
  simp [vSmul, vZero, ht]

private lemma vanishing {D : Vec3 K → Vec3 K → Vec3 K}
    (hs : q + q⁻¹ ≠ 0) (hd : IsBilinear D) (he : IsUqEquivariant q D)
    (hm : D ePlus eMinus = vZero) : ∀ x y, D x y = vZero := by
  have zl (y : Vec3 K) : D vZero y = vZero := by
    simpa [vSmul, vZero] using hd.2.1 0 ePlus y
  have ep : actE q ePlus = vZero := by simp [actE, ePlus, vZero]
  have step (y : Vec3 K) (hy : D ePlus y = vZero) : D ePlus (actE q y) = vZero := by
    have h := he.2.1 ePlus y
    rw [ep, zl, hy] at h
    simpa [vAdd, actE, vZero] using h
  have hc : D ePlus eCartan = vZero := by
    simpa [show actE q eMinus = eCartan by simp [actE, eMinus, eCartan]] using
      step eMinus hm
  have hp : D ePlus ePlus = vZero := by
    have h := step eCartan hc
    rw [show actE q eCartan = vSmul (q + q⁻¹) ePlus by
          simp [actE, eCartan, vSmul, ePlus], hd.2.2.2] at h
    exact (smul_zero_iff hs _).mp h
  have dec (x : Vec3 K) :
      x = vAdd (vAdd (vSmul x.1 ePlus) (vSmul x.2.1 eCartan)) (vSmul x.2.2 eMinus) := by
    simp [vAdd, vSmul, ePlus, eCartan, eMinus]
  have row (y : Vec3 K) : D ePlus y = vZero := by
    rw [dec y]
    simp only [hd.2.2.1, hd.2.2.2, hp, hc, hm]
    simp [vSmul, vAdd, vZero]
  have mid (y : Vec3 K) : D eCartan y = vZero := by
    have h := he.2.2 ePlus y
    rw [show actF q ePlus = eCartan by simp [actF, ePlus, eCartan],
        show actKInv q ePlus = vSmul (q ^ 2)⁻¹ ePlus by
          simp [actKInv, ePlus, vSmul], hd.2.1, row, row] at h
    simpa [vAdd, vSmul, actF, vZero] using h
  have bot (y : Vec3 K) : D eMinus y = vZero := by
    have h := he.2.2 eCartan y
    rw [show actF q eCartan = vSmul (q + q⁻¹) eMinus by
          simp [actF, eCartan, eMinus, vSmul],
        show actKInv q eCartan = eCartan by simp [actKInv, eCartan],
        hd.2.1, mid, mid] at h
    apply (smul_zero_iff hs _).mp
    simpa [vAdd, vSmul, actF, vZero] using h
  intro x y
  rw [dec x]
  simp only [hd.1, hd.2.1, row, mid, bot]
  simp [vSmul, vAdd, vZero]

private lemma unique (B : Vec3 K → Vec3 K → Vec3 K)
    (hq : q ≠ 0) (hs : q ^ 2 + 1 ≠ 0) (hn : q ^ 2 ≠ 1)
    (hb : IsBilinear B) (he : IsUqEquivariant q B) :
    ∃ t : K, ∀ x y, B x y = vSmul t (qBracket q x y) := by
  have hq2 := pow_ne_zero 2 hq
  have hsum : q + q⁻¹ ≠ 0 := by
    intro h
    apply hs
    rw [sq, ← mul_inv_cancel₀ hq, ← mul_add, h, mul_zero]
  have h := he.1 ePlus eMinus
  rw [show actK q ePlus = vSmul (q ^ 2) ePlus by simp [actK, ePlus, vSmul],
      show actK q eMinus = vSmul (q ^ 2)⁻¹ eMinus by simp [actK, eMinus, vSmul],
      hb.2.1, hb.2.2.2] at h
  simp only [actK, vSmul, Prod.mk.injEq, ← mul_assoc, mul_inv_cancel₀ hq2, one_mul] at h
  have h1 : (B ePlus eMinus).1 = 0 := by
    by_contra hnz
    exact hn ((mul_eq_right₀ hnz).mp h.1.symm)
  have h3 : (B ePlus eMinus).2.2 = 0 := by
    by_contra hnz
    exact hn (inv_eq_one.mp ((mul_eq_right₀ hnz).mp h.2.2.symm))
  let t := (B ePlus eMinus).2.1 / (-(q ^ 3))
  let D := fun x y => vAdd (B x y) (vSmul (-t) (qBracket q x y))
  obtain ⟨bl, eqv⟩ := properties hq
  have db : IsBilinear D := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [D, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, bl.1, bl.2.1, bl.2.2.1, bl.2.2.2] <;>
      simp only [vAdd, vSmul, Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> ring
  have de : IsUqEquivariant q D := by
    refine ⟨?_, ?_, ?_⟩ <;> intro x y
    · simp only [D, he.1, eqv.1]
      simp only [vAdd, vSmul, actK, Prod.mk.injEq]
      exact ⟨by ring, trivial, by ring⟩
    · have hB := he.2.1 x y
      have hQ := eqv.2.1 x y
      simp only [D, vAdd, vSmul, actE, Prod.mk.injEq] at hB hQ ⊢
      refine ⟨?_, ?_, ?_⟩
      · linear_combination hB.1 - t * hQ.1
      · linear_combination hB.2.1 - t * hQ.2.1
      · linear_combination hB.2.2 - t * hQ.2.2
    · have hB := he.2.2 x y
      have hQ := eqv.2.2 x y
      simp only [D, vAdd, vSmul, actF, Prod.mk.injEq] at hB hQ ⊢
      refine ⟨?_, ?_, ?_⟩
      · linear_combination hB.1 - t * hQ.1
      · linear_combination hB.2.1 - t * hQ.2.1
      · linear_combination hB.2.2 - t * hQ.2.2
  have dm : D ePlus eMinus = vZero := by
    have ht : t * -(q ^ 3) = (B ePlus eMinus).2.1 :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr (pow_ne_zero 3 hq))
    simp only [D, vAdd, vSmul, h1, h3, qBracket, vZero, Prod.mk.injEq]
    simp only [ePlus, eMinus] at ht ⊢
    refine ⟨by ring, ?_, by ring⟩
    linear_combination -ht
  refine ⟨t, fun x y => ?_⟩
  have dz := vanishing hsum db de dm x y
  simpa [D, vAdd, vSmul, vZero, ← sub_eq_add_neg, sub_eq_zero, Prod.ext_iff] using dz

private lemma self_eq (q : K) (x : Vec3 K) :
    qBracket q x x = vSmul (-(q ^ 4 - 1) * x.2.1) x := by
  simp only [qBracket, vSmul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma twist_eq (q : K) (x : Vec3 K) :
    qBracket q x (twistedKerGen q x) =
      (0, q ^ 2 * (q ^ 4 - 1) * (x.1 * x.2.2 * q - x.2.1 ^ 2), 0) := by
  simp only [qBracket, twistedKerGen, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma flat {x v : Vec3 K} (hq : q ≠ 0) (hs : q ^ 2 + 1 ≠ 0)
    (hx : x ≠ vZero) (hb : x.2.1 = 0) (hv : qBracket q x v = vZero) :
    ∃ t : K, v = vSmul t x := by
  rcases x with ⟨a,b,c⟩
  rcases v with ⟨r,s,t⟩
  change b = 0 at hb
  subst b
  simp only [qBracket, vZero, Prod.mk.injEq, mul_zero, zero_mul, add_zero,
    zero_sub, neg_eq_zero, sub_zero, sub_eq_zero] at hv
  obtain ⟨h1,h2,h3⟩ := hv
  have hc : c * r = a * t := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hq)
    linear_combination h2
  by_cases ha : a = 0
  · subst a
    have hn : c ≠ 0 := by
      intro h
      exact hx (by simp [vZero, h])
    have hr : r = 0 := by simpa [hn] using hc
    have ht : s = 0 := (mul_eq_zero_iff_left (mul_ne_zero hs hn)).mp h3
    exact ⟨t / c, by simp [vSmul, hr, ht, div_mul_cancel₀ _ hn]⟩
  · have ht : s = 0 :=
      (mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hs) ha)).mp h1
    refine ⟨r / a, ?_⟩
    simp only [vSmul, Prod.mk.injEq, div_mul_cancel₀ _ ha, mul_zero]
    refine ⟨trivial, ht, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    linear_combination -hc

private lemma tilted {x v : Vec3 K} (hq : q ≠ 0) (hs : q ^ 2 + 1 ≠ 0)
    (hb : x.2.1 ≠ 0) (hv : qBracket q x v = vZero) :
    ∃ t : K, v = vSmul t (twistedKerGen q x) := by
  simp only [qBracket, vZero, Prod.mk.injEq] at hv
  have hn := mul_ne_zero hb (pow_ne_zero 2 hq)
  refine ⟨v.2.1 / (x.2.1 * q ^ 2), ?_⟩
  simp only [vSmul, twistedKerGen, Prod.ext_iff]
  refine ⟨?_, (div_mul_cancel₀ _ hn).symm, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hn]
    apply mul_left_cancel₀ hs
    linear_combination q ^ 2 * hv.1
  · rw [div_mul_eq_mul_div, eq_div_iff hn]
    apply mul_left_cancel₀ hs
    linear_combination -hv.2.2

private lemma wedge_mul (x : Vec3 K) (s t : K) :
    WedgeZero (vSmul s x) (vSmul t x) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vSmul] <;> ring

private lemma wedge {x u v : Vec3 K} (hq : q ≠ 0) (hs : q ^ 2 + 1 ≠ 0)
    (hx : x ≠ vZero) (hu : qBracket q x u = vZero) (hv : qBracket q x v = vZero) :
    WedgeZero u v := by
  by_cases hb : x.2.1 = 0
  · obtain ⟨s,rfl⟩ := flat hq hs hx hb hu
    obtain ⟨t,rfl⟩ := flat hq hs hx hb hv
    exact wedge_mul x s t
  · obtain ⟨s,rfl⟩ := tilted hq hs hb hu
    obtain ⟨t,rfl⟩ := tilted hq hs hb hv
    exact wedge_mul _ s t

private lemma line {x g : Vec3 K} (hq : q ≠ 0)
    (sub : ∀ v, qBracket q x v = vZero → ∃ t : K, v = vSmul t g)
    (hg : qBracket q x g = vZero) (v : Vec3 K) :
    qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t g := by
  refine ⟨sub v, ?_⟩
  rintro ⟨t,rfl⟩
  rw [(properties hq).1.2.2.2, hg]
  simp [vSmul, vZero]

private lemma plane {x : Vec3 K} (hq : q ≠ 0) (hs : q ^ 2 + 1 ≠ 0)
    (hx : x ≠ vZero) (hb : x.2.1 = 0) (v : Vec3 K) :
    qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t x := by
  apply line hq (fun _ => flat hq hs hx hb) _ v
  rw [self_eq, hb]
  simp [vSmul, vZero]

private lemma cone {x : Vec3 K} (hq : q ≠ 0) (hs : q ^ 2 + 1 ≠ 0)
    (hn : q ^ 4 - 1 ≠ 0) (hb : x.2.1 ≠ 0) (hc : x.1 * x.2.2 * q = x.2.1 ^ 2) :
    twistedKerGen q x ≠ vZero ∧ qBracket q x x ≠ vZero ∧
    ∀ v, qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t (twistedKerGen q x) := by
  refine ⟨?_, ?_, line hq (fun _ => tilted hq hs hb) ?_⟩
  · intro h
    exact mul_ne_zero hb (pow_ne_zero 2 hq) (congrArg (fun w => w.2.1) h)
  · rw [self_eq]
    intro h
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn) hb) hb
      (congrArg (fun w => w.2.1) h)
  · simp [twist_eq, hc, vZero]

private lemma trivial_ker (hq : q ≠ 0) (hs : q ^ 2 + 1 ≠ 0)
    (hn : q ^ 4 - 1 ≠ 0) (x : Vec3 K) :
    (∀ v, qBracket q x v = vZero → v = vZero) ↔
      x.2.1 ≠ 0 ∧ x.1 * x.2.2 * q ≠ x.2.1 ^ 2 := by
  constructor
  · intro h
    have hb : x.2.1 ≠ 0 := by
      intro hz
      have hx := h x (by rw [self_eq, hz]; simp [vSmul, vZero])
      have hp := h ePlus (by rw [hx]; simp [vZero, qBracket])
      exact one_ne_zero (congrArg Prod.fst hp)
    refine ⟨hb, fun hc => ?_⟩
    exact (cone hq hs hn hb hc).1 (h _ (by simp [twist_eq, hc, vZero]))
  · rintro ⟨hb,hc⟩ v hv
    obtain ⟨t,rfl⟩ := tilted hq hs hb hv
    rw [(properties hq).1.2.2.2, twist_eq] at hv
    have ht : t = 0 :=
      (mul_eq_zero_iff_right (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hn)
        (sub_ne_zero.mpr hc))).mp (congrArg (fun w => w.2.1) hv)
    simp [ht, vSmul, vZero]

end QuantumAux

open QuantumAux

theorem OMA.solution : type_of% @OMA.S_mo_417529.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ q hq
    exact properties hq
  · intro K _ q B hq hs hn _ _ hb he
    exact QuantumAux.unique B hq hs hn hb he
  · intro K _ q x
    unfold detAd
    ring
  · intro K _ q x u v hq hs hx hu hv
    exact wedge hq hs hx hu hv
  · intro K _ htwo
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [vAdd, qBracket, vZero, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · intro x y z
      simp only [vAdd, qBracket, vZero, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · intro x
      unfold detAd
      ring
    · intro x hx v
      have hs : (1 : K) ^ 2 + 1 ≠ 0 := by rwa [one_pow, one_add_one_eq_two]
      by_cases hb : x.2.1 = 0
      · exact plane one_ne_zero hs hx hb v
      refine line one_ne_zero ?_ ?_ v
      · intro w hw
        simpa [twistedKerGen] using tilted one_ne_zero hs hb hw
      · simp [self_eq, vSmul, vZero]
  · intro K _ q hq hne hs
    have hn : q ^ 4 - 1 ≠ 0 := by
      rw [show q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hne) hs
    refine ⟨self_eq q, ?_, trivial_ker hq hs hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro h
        by_contra hx
        have hw := wedge hq hs hx (h ePlus) (h eCartan)
        simpa [ePlus, eCartan] using hw.1
      · rintro rfl v
        simp [qBracket, vZero]
    · intro x hx hb
      exact plane hq hs hx hb
    · intro x hb hc
      exact cone hq hs hn hb hc
    · exact (trivial_ker hq hs hn eCartan).mpr ⟨one_ne_zero, by simp [eCartan]⟩
    · exact plane hq hs (by simp [ePlus, vZero]) rfl
    · exact (cone (x := (1, q, q)) hq hs hn hq (by dsimp; ring)).2
    · exact plane hq hs (by simp [eMinus, vZero]) rfl
