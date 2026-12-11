import OMAStatements.S_mo_401542
import Mathlib

namespace OMA401542

open OMA.S_mo_401542

private abbrev C := ℝ × ℝ
private abbrev H := C × C
private abbrev O := H × H
private abbrev S := O × O
private abbrev D := ℝ × ℝ × ℝ × ℝ

private theorem mulR (x y : ℝ) : algR.mul x y = x * y := rfl
private theorem mulC (x y : C) :
    algC.mul x y = (x.1 * y.1 - y.2 * x.2, y.2 * x.1 + x.2 * y.1) := rfl
private theorem mulCD {A : Type*} [AddCommGroup A] [Module ℝ A]
    (B : RealAlg A) (c : A →ₗ[ℝ] A) (x y : A × A) :
    (cdDouble B c).mul x y =
      (B.mul x.1 y.1 - B.mul (c y.2) x.2, B.mul y.2 x.1 + B.mul x.2 (c y.1)) := rfl
private theorem conjCD {A : Type*} [AddCommGroup A] [Module ℝ A]
    (c : A →ₗ[ℝ] A) (x : A × A) : cdConj c x = (c x.1, -x.2) := rfl

private theorem mulConj (x y : C) :
    algCConj.mul x y = (x.1 * y.1 - x.2 * y.2, -(x.1 * y.2 + x.2 * y.1)) := rfl

private theorem unitR : HasUnit algR 1 :=
  ⟨one_ne_zero, one_mul, mul_one⟩

private theorem unitC : HasUnit algC (1, 0) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.fst h), ?_, ?_⟩ <;>
    intro x <;> apply Prod.ext <;> simp [mulC]

private theorem unitH : HasUnit algH ((1, 0), (0, 0)) := by
  refine ⟨fun h => one_ne_zero (congrArg (fun x : H => x.1.1) h), ?_, ?_⟩ <;>
    intro x <;> (repeat' apply Prod.ext) <;>
    simp [algH, mulCD, conjC, conjCD, conjR, mulC]

private theorem unitO : HasUnit algO (((1, 0), (0, 0)), ((0, 0), (0, 0))) := by
  refine ⟨fun h => one_ne_zero (congrArg (fun x : O => x.1.1.1) h), ?_, ?_⟩ <;>
    intro x <;> (repeat' apply Prod.ext) <;>
    simp [algO, algH, mulCD, conjH, conjC, conjCD, conjR, mulC]

private theorem normR (x y : ℝ) :
    normSqR (algR.mul x y) = normSqR x * normSqR y := by
  simp only [mulR, normSqR]
  ring

private theorem normC (x y : C) :
    normSqC (algC.mul x y) = normSqC x * normSqC y := by
  simp only [mulC, normSqC, cdNormSq, normSqR]
  ring

private theorem normH (x y : H) :
    normSqH (algH.mul x y) = normSqH x * normSqH y := by
  simp only [algH, mulCD, conjC, conjCD, conjR, LinearMap.id_apply, mulC,
    normSqH, normSqC, cdNormSq, normSqR, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub]
  ring

set_option maxHeartbeats 0 in
private theorem normO (x y : O) :
    normSqO (algO.mul x y) = normSqO x * normSqO y := by
  simp only [algO, algH, mulCD, conjH, conjC, conjCD, conjR, LinearMap.id_apply, mulC,
    normSqO, normSqH, normSqC, cdNormSq, normSqR, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  ring

private theorem normConj (x y : C) :
    normSqC (algCConj.mul x y) = normSqC x * normSqC y := by
  simp only [mulConj, normSqC, cdNormSq, normSqR]
  ring

private theorem zeroCD {A : Type*} [Zero A] {N : A → ℝ}
    (hn : ∀ x, 0 ≤ N x) (hz : ∀ x, N x = 0 ↔ x = 0) (p : A × A) :
    cdNormSq N p = 0 ↔ p = 0 := by
  constructor
  · intro h
    change N p.1 + N p.2 = 0 at h
    exact Prod.ext ((hz _).1 (by linarith [hn p.1, hn p.2]))
      ((hz _).1 (by linarith [hn p.1, hn p.2]))
  · rintro rfl
    simp [cdNormSq, (hz 0).2 rfl]

private theorem zeroR (x : ℝ) : normSqR x = 0 ↔ x = 0 := by simp [normSqR]
private theorem zeroC : ∀ x, normSqC x = 0 ↔ x = 0 :=
  zeroCD (fun x => sq_nonneg x) zeroR
private theorem zeroH : ∀ x, normSqH x = 0 ↔ x = 0 :=
  zeroCD (fun x => by unfold normSqC cdNormSq normSqR; positivity) zeroC
private theorem zeroO : ∀ x, normSqO x = 0 ↔ x = 0 :=
  zeroCD (fun x => by unfold normSqH normSqC cdNormSq normSqR; positivity) zeroH

private theorem divNorm {A : Type*} [AddCommGroup A] [Module ℝ A]
    {B : RealAlg A} {N : A → ℝ} (hz : ∀ x, N x = 0 ↔ x = 0)
    (hm : ∀ x y, N (B.mul x y) = N x * N y) : IsDivision B := by
  intro x y h
  have hh := hm x y
  rw [h, (hz 0).2 rfl] at hh
  simpa only [hz] using mul_eq_zero.mp hh.symm

private theorem altAssoc {A : Type*} [AddCommGroup A] [Module ℝ A]
    {B : RealAlg A} (h : IsAssociative B) : IsAlternative B :=
  ⟨fun x y => h x x y, fun x y => h x y y⟩

private theorem assocR : IsAssociative algR := mul_assoc

private theorem assocC : IsAssociative algC := by
  intro x y z
  apply Prod.ext <;> simp only [mulC] <;> ring

private theorem assocH : IsAssociative algH := by
  intro x y z
  (repeat' apply Prod.ext) <;>
    simp only [algH, mulCD, conjC, conjCD, conjR, LinearMap.id_apply, mulC,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

private theorem commR : IsCommutative algR := mul_comm

private theorem commC : IsCommutative algC := by
  intro x y
  apply Prod.ext <;> simp only [mulC] <;> ring

private theorem ncommH : ¬ IsCommutative algH := by
  intro h
  have hh := congrArg (fun x : H => x.2.2) (h ((0, 1), (0, 0)) ((0, 0), (1, 0)))
  norm_num [algH, mulCD, conjC, conjCD, conjR, mulC] at hh

private theorem nassocO : ¬ IsAssociative algO := by
  intro h
  have hh := congrArg (fun x : O => x.2.2.2)
    (h (((0, 1), (0, 0)), 0) (((0, 0), (1, 0)), 0) (0, ((1, 0), (0, 0))))
  norm_num [algO, algH, mulCD, conjH, conjC, conjCD, conjR, mulC] at hh

set_option maxHeartbeats 0 in
private theorem altO : IsAlternative algO := by
  constructor <;> intro x y <;> (repeat' apply Prod.ext) <;>
    simp only [algO, algH, mulCD, conjH, conjC, conjCD, conjR, LinearMap.id_apply, mulC,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_neg, Prod.snd_neg] <;> ring

set_option maxHeartbeats 0 in
private theorem ndivS : ¬ IsDivision algS := by
  intro h
  let x : S := ((((0, 1), (0, 0)), 0), (((0, 0), (1, 0)), 0))
  let y : S := ((0, ((1, 0), (0, 0))), (0, ((0, 0), (0, -1))))
  have hxy : algS.mul x y = 0 := by
    (repeat' apply Prod.ext) <;>
      norm_num [x, y, algS, algO, algH, mulCD, conjO, conjH, conjC, conjCD, conjR, mulC]
  rcases h x y hxy with hx | hy
  · have hh := congrArg (fun p : S => p.1.1.1.2) hx
    norm_num [x] at hh
  · have hh := congrArg (fun p : S => p.1.2.1.1) hy
    norm_num [y] at hh

private theorem commConj : IsCommutative algCConj := by
  intro x y
  apply Prod.ext <;> simp only [mulConj] <;> ring

private theorem noUnitConj (e : C) : ¬ HasUnit algCConj e := by
  intro h
  have h₁ := h.2.1 (1, 0)
  have he : e = (1, 0) := by
    apply Prod.ext
    · simpa [mulConj] using congrArg Prod.fst h₁
    · simpa [mulConj] using congrArg Prod.snd h₁
  have h₂ := congrArg Prod.snd (h.2.1 (0, 1))
  norm_num [he, mulConj] at h₂

private theorem noIsoConj : ¬ RealAlgIso algCConj algC := by
  rintro ⟨f, hf⟩
  let e := f.symm (1, 0)
  have he : f e = (1, 0) := f.apply_symm_apply _
  apply noUnitConj e
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h, map_zero] at he
    exact unitC.1 he.symm
  · intro x
    apply f.injective
    rw [hf, he, unitC.2.1]
  · intro x
    apply f.injective
    rw [hf, he, unitC.2.2]

private theorem isoOf {A V : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {B : RealAlg A} {E : RealAlg V} (hd : IsDivision E) (g : V →ₗ[ℝ] A)
    (hs : Function.Surjective g) (hn : ∃ v, g v ≠ 0)
    (hm : ∀ x y, g (E.mul x y) = B.mul (g x) (g y)) : RealAlgIso B E := by
  have hg : ∀ x, g x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have hl : Function.Injective (E.mul x) := by
      intro y z hyz
      have hh : E.mul x (y - z) = 0 := by rw [map_sub, hyz, sub_self]
      exact sub_eq_zero.mp ((hd _ _ hh).resolve_left hne)
    obtain ⟨v, hv⟩ := hn
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hl v
    exact hv (by rw [← hw, hm, hx, map_zero, LinearMap.zero_apply])
  have hi : Function.Injective g := by
    intro x y he
    exact sub_eq_zero.mp (hg _ (by rw [map_sub, he, sub_self]))
  let f := LinearEquiv.ofBijective g ⟨hi, hs⟩
  refine ⟨f.symm, fun x y => f.injective ?_⟩
  rw [f.apply_symm_apply]
  change B.mul x y = g (E.mul (f.symm x) (f.symm y))
  rw [hm]
  exact congrArg₂ (B.mul · ·) (f.apply_symm_apply x).symm (f.apply_symm_apply y).symm

private theorem isoUnit {A V : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup V] [Module ℝ V] {B : RealAlg A} {E : RealAlg V} {e : A} {v : V}
    (hu : HasUnit B e) (hv : HasUnit E v) (f : A ≃ₗ[ℝ] V)
    (hf : ∀ x y, f (B.mul x y) = E.mul (f x) (f y)) : f e = v := by
  have h := hf e (f.symm v)
  rw [hu.2.1, f.apply_symm_apply, hv.2.2] at h
  exact h.symm

private theorem isoAlt {A V : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup V] [Module ℝ V] {B : RealAlg A} {E : RealAlg V}
    (h : RealAlgIso B E) (hE : IsAlternative E) : IsAlternative B := by
  rcases h with ⟨f, hf⟩
  constructor
  · intro x y
    apply f.injective
    simp only [hf, hE.1]
  · intro x y
    apply f.injective
    simp only [hf, hE.2]

private theorem isoC {A : Type} [AddCommGroup A] [Module ℝ A]
    {B : RealAlg A} {e i : A} (hu : HasUnit B e) (hi : B.mul i i = -e)
    (hs : ∀ x : A, ∃ a b : ℝ, x = a • e + b • i) : RealAlgIso B algC := by
  let g : C →ₗ[ℝ] A :=
    { toFun := fun p => p.1 • e + p.2 • i
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add]; module
      map_smul' := fun r p => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; module }
  apply isoOf (divNorm zeroC normC) g
  · intro x
    obtain ⟨a, b, hab⟩ := hs x
    exact ⟨(a, b), hab.symm⟩
  · refine ⟨(1, 0), ?_⟩
    simpa [g] using hu.1
  · intro x y
    simp only [g, mulC, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, hu.2.1, hu.2.2, hi]
    module

private theorem negative {A : Type} [AddCommGroup A] [Module ℝ A]
    {B : RealAlg A} {e w : A} (hu : HasUnit B e) (hd : IsDivision B)
    (hw : ∀ a : ℝ, w ≠ a • e) {d : ℝ} (hsq : B.mul w w = d • e) : d < 0 := by
  by_contra! h
  let b := √d
  have hb : b * b = d := Real.mul_self_sqrt h
  have hz : B.mul (w - b • e) (w + b • e) = 0 := by
    simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hu.2.1, hu.2.2, hsq]
    rw [← hb]
    module
  rcases hd _ _ hz with h₁ | h₂
  · exact hw b (sub_eq_zero.mp h₁)
  · apply hw (-b)
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_left h₂

private theorem scaleSquare {A : Type} [AddCommGroup A] [Module ℝ A]
    {B : RealAlg A} {e w : A} {d : ℝ} (hsq : B.mul w w = d • e) (hd : d < 0) :
    ∃ b : ℝ, b ≠ 0 ∧ B.mul (b⁻¹ • w) (b⁻¹ • w) = -e := by
  let b := √(-d)
  have hb : b ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (neg_pos.mpr hd))
  have hb₂ : b * b = -d := Real.mul_self_sqrt (neg_nonneg.mpr hd.le)
  refine ⟨b, hb, ?_⟩
  have hd' : d = -(b * b) := by linarith
  simp only [map_smul, LinearMap.smul_apply, hsq, smul_smul]
  rw [hd', show b⁻¹ * (b⁻¹ * -(b * b)) = -1 by field_simp]
  exact neg_one_smul ℝ e

private theorem normalize {A : Type} [AddCommGroup A] [Module ℝ A]
    {B : RealAlg A} {e x : A} (hu : HasUnit B e) (hd : IsDivision B)
    (hx : ∀ a : ℝ, x ≠ a • e) {t n : ℝ} (hq : B.mul x x = t • x + n • e) :
    ∃ (i : A) (a b : ℝ), b ≠ 0 ∧ B.mul i i = -e ∧ x = a • e + b • i := by
  let a := t / 2
  let w := x - a • e
  have hw : ∀ r : ℝ, w ≠ r • e := by
    intro r hr
    apply hx (r + a)
    have h := congrArg (· + a • e) hr
    simpa only [w, sub_add_cancel, add_smul] using h
  have hsq : B.mul w w = (n + a ^ 2) • e := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hu.2.1, hu.2.2, hq]
    dsimp [a]
    module
  obtain ⟨b, hb, hi⟩ := scaleSquare hsq (negative hu hd hw hsq)
  refine ⟨b⁻¹ • w, a, b, hb, hi, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
  dsimp [w]
  module

private theorem part2 (A : Type) [AddCommGroup A] [Module ℝ A]
    (B : RealAlg A) (e v : A) (hu : HasUnit B e) (hd : IsDivision B)
    (hb : ∀ x : A, ∃! p : C, x = p.1 • e + p.2 • v) : RealAlgIso B algC := by
  have hv : ∀ a : ℝ, v ≠ a • e := by
    intro a ha
    obtain ⟨q, _, hq⟩ := hb 0
    have h0 := hq (0, 0) (by simp)
    have h1 := hq (-a, 1) (by simp [ha])
    have hh := congrArg Prod.snd (h1.trans h0.symm)
    norm_num at hh
  obtain ⟨q, hq, _⟩ := hb (B.mul v v)
  obtain ⟨i, a, b, _, hi, hv'⟩ := normalize hu hd hv (hq.trans (add_comm _ _))
  apply isoC hu hi
  intro x
  obtain ⟨p, hp, _⟩ := hb x
  refine ⟨p.1 + p.2 * a, p.2 * b, ?_⟩
  rw [hp, hv']
  module

private abbrev dOne : D := (1, 0, 0, 0)
private abbrev dI : D := (0, 1, 0, 0)
private abbrev dJ : D := (0, 0, 1, 0)

private def imagDot (p q : D) : ℝ :=
  p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2

private def dot (p q : D) : ℝ := p.1 * q.1 + imagDot p q

private theorem mulD (l : ℝ) (p q : D) :
    (algHDeform l).mul p q =
      (p.1 * q.1 - imagDot p q,
       p.1 * q.2.1 + q.1 * p.2.1 + l * (p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1),
       p.1 * q.2.2.1 + q.1 * p.2.2.1 + l * (p.2.2.2 * q.2.1 - p.2.1 * q.2.2.2),
       p.1 * q.2.2.2 + q.1 * p.2.2.2 + l * (p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1)) := rfl

private theorem unitD (l : ℝ) : HasUnit (algHDeform l) dOne := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.fst h), ?_, ?_⟩ <;>
    intro x <;> (repeat' apply Prod.ext) <;> simp [mulD, imagDot, dOne]

private theorem dotZero {p : D} (h : dot p p = 0) : p = 0 := by
  have ha := sq_nonneg p.1
  have hb := sq_nonneg p.2.1
  have hc := sq_nonneg p.2.2.1
  have hd := sq_nonneg p.2.2.2
  simp only [dot, imagDot, ← sq] at h
  have h₁ : p.1 ^ 2 = 0 := by linarith
  have h₂ : p.2.1 ^ 2 = 0 := by linarith
  have h₃ : p.2.2.1 ^ 2 = 0 := by linarith
  have h₄ : p.2.2.2 ^ 2 = 0 := by linarith
  exact Prod.ext (by simpa using h₁) (Prod.ext (by simpa using h₂)
    (Prod.ext (by simpa using h₃) (by simpa using h₄)))

private theorem pureNorm (l : ℝ) (p q : D) (hp : p.1 = 0) (hq : q.1 = 0) :
    imagDot ((algHDeform l).mul p q) ((algHDeform l).mul p q) =
      l ^ 2 * (imagDot p p * imagDot q q - imagDot p q ^ 2) := by
  simp only [mulD, imagDot, hp, hq]
  ring

private theorem divD (l : ℝ) (hl : l ≠ 0) : IsDivision (algHDeform l) := by
  intro p q hz
  by_contra! h
  have hp : dot p p ≠ 0 := fun h' => h.1 (dotZero h')
  have hq : dot q q ≠ 0 := fun h' => h.2 (dotZero h')
  have h₁ : dot p ((algHDeform l).mul p q) = dot p p * q.1 := by
    simp only [mulD, dot, imagDot]
    ring
  have h₂ : dot q ((algHDeform l).mul p q) = dot q q * p.1 := by
    simp only [mulD, dot, imagDot]
    ring
  rw [hz] at h₁ h₂
  have pa : p.1 = 0 := (mul_eq_zero.mp (by simpa [dot, imagDot] using h₂.symm)).resolve_left hq
  have qa : q.1 = 0 := (mul_eq_zero.mp (by simpa [dot, imagDot] using h₁.symm)).resolve_left hp
  have hs : imagDot p q = 0 := by
    have hh := congrArg Prod.fst hz
    simpa [mulD, pa, qa] using hh
  have hn := pureNorm l p q pa qa
  rw [hz, hs] at hn
  have hh : l ^ 2 * (dot p p * dot q q) = 0 := by
    simpa [dot, pa, qa, imagDot] using hn.symm
  exact (mul_ne_zero (pow_ne_zero _ hl) (mul_ne_zero hp hq)) hh

private theorem squareD (l : ℝ) (p : D) :
    (algHDeform l).mul p p = (2 * p.1) • p + (-dot p p) • dOne := by
  (repeat' apply Prod.ext) <;>
    simp only [mulD, dot, imagDot, dOne, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private theorem flexD (l : ℝ) : IsFlexible (algHDeform l) := by
  intro x y
  (repeat' apply Prod.ext) <;> simp only [mulD, imagDot] <;> ring

private theorem isoD : RealAlgIso (algHDeform 1) algH := by
  let f : D ≃ₗ[ℝ] H :=
    { toFun := fun p => ((p.1, p.2.1), (p.2.2.1, p.2.2.2))
      invFun := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, fun x y => ?_⟩
  change (((algHDeform 1).mul x y |>.1, (algHDeform 1).mul x y |>.2.1),
    ((algHDeform 1).mul x y |>.2.2.1, (algHDeform 1).mul x y |>.2.2.2)) =
    algH.mul ((x.1, x.2.1), (x.2.2.1, x.2.2.2)) ((y.1, y.2.1), (y.2.2.1, y.2.2.2))
  (repeat' apply Prod.ext) <;>
    simp only [mulD, imagDot, algH, mulCD, conjC, conjCD, conjR, LinearMap.id_apply, mulC,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

private theorem noAltD (l : ℝ) (h₁ : l ≠ 1) (h₂ : l ≠ -1) :
    ¬ IsAlternative (algHDeform l) := by
  intro h
  have he := congrArg (fun p : D => p.2.2.1) (h.1 dI dJ)
  have he' : (l - 1) * (l + 1) = 0 := by
    norm_num [mulD, imagDot, dI, dJ] at he
    linear_combination -he
  rcases mul_eq_zero.mp he' with h | h <;> [apply h₁; apply h₂] <;> linarith

private theorem squareData (l : ℝ) (p : D) (h : (algHDeform l).mul p p = -dOne) :
    p.1 = 0 ∧ imagDot p p = 1 := by
  have ha : p.1 * p.1 - imagDot p p = -1 := congrArg Prod.fst h
  have hb : (2 * p.1) * p.2.1 = 0 := by
    simpa [squareD, dOne, smul_eq_mul] using congrArg (fun q : D => q.2.1) h
  have hc : (2 * p.1) * p.2.2.1 = 0 := by
    simpa [squareD, dOne, smul_eq_mul] using congrArg (fun q : D => q.2.2.1) h
  have hd : (2 * p.1) * p.2.2.2 = 0 := by
    simpa [squareD, dOne, smul_eq_mul] using congrArg (fun q : D => q.2.2.2) h
  have hp : p.1 = 0 := by
    by_contra hne
    have hh := mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hne
    simp [imagDot, (mul_eq_zero.mp hb).resolve_left hh, (mul_eq_zero.mp hc).resolve_left hh,
      (mul_eq_zero.mp hd).resolve_left hh] at ha
    nlinarith
  exact ⟨hp, by linarith [show p.1 * p.1 = 0 by rw [hp, zero_mul]]⟩

private theorem parameter (l : ℝ) (p q : D)
    (hp : (algHDeform l).mul p p = -dOne) (hq : (algHDeform l).mul q q = -dOne)
    (ha : (algHDeform l).mul p q = -(algHDeform l).mul q p) :
    (algHDeform l).mul ((algHDeform l).mul p q) ((algHDeform l).mul p q) =
      (-(l ^ 2)) • dOne := by
  obtain ⟨hp₀, hp₁⟩ := squareData l p hp
  obtain ⟨hq₀, hq₁⟩ := squareData l q hq
  have hdot : imagDot p q = 0 := by
    have hh := congrArg Prod.fst ha
    simp only [mulD, Prod.fst_neg, hp₀, hq₀, zero_mul, zero_sub, imagDot] at hh ⊢
    linarith only [hh, show q.2.1 * p.2.1 + q.2.2.1 * p.2.2.1 + q.2.2.2 * p.2.2.2 =
      p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2 by ring]
  have hr : ((algHDeform l).mul p q).1 = 0 := by simp [mulD, hp₀, hdot]
  have hn : imagDot ((algHDeform l).mul p q) ((algHDeform l).mul p q) = l ^ 2 := by
    simpa [hp₁, hq₁, hdot] using pureNorm l p q hp₀ hq₀
  simp [squareD, hr, dot, hn]

private theorem distinctD (l m : ℝ) (hl : 0 < l) (hm : 0 < m) (hne : l ≠ m) :
    ¬ RealAlgIso (algHDeform l) (algHDeform m) := by
  rintro ⟨f, hf⟩
  have h1 := isoUnit (unitD l) (unitD m) f hf
  have hi : (algHDeform l).mul dI dI = -dOne := by norm_num [mulD, imagDot, dI, dOne]
  have hj : (algHDeform l).mul dJ dJ = -dOne := by norm_num [mulD, imagDot, dJ, dOne]
  have hij : (algHDeform l).mul dI dJ = -(algHDeform l).mul dJ dI := by
    norm_num [mulD, imagDot, dI, dJ]
  have hi' : (algHDeform m).mul (f dI) (f dI) = -dOne := by
    simpa only [hf, map_neg, h1] using congrArg f hi
  have hj' : (algHDeform m).mul (f dJ) (f dJ) = -dOne := by
    simpa only [hf, map_neg, h1] using congrArg f hj
  have hij' : (algHDeform m).mul (f dI) (f dJ) = -(algHDeform m).mul (f dJ) (f dI) := by
    simpa only [hf, map_neg] using congrArg f hij
  have he := congrArg f (parameter l dI dJ hi hj hij)
  simp only [hf, map_smul, h1, parameter m _ _ hi' hj' hij'] at he
  have hh := congrArg Prod.fst he
  change -(m ^ 2) * 1 = -(l ^ 2) * 1 at hh
  have hmul : (l - m) * (l + m) = 0 := by nlinarith
  exact (mul_ne_zero (sub_ne_zero.mpr hne) (by positivity)) hmul

private theorem isoR {A : Type} [AddCommGroup A] [Module ℝ A]
    {B : RealAlg A} {e : A} (hu : HasUnit B e)
    (hs : ∀ x : A, ∃ r : ℝ, x = r • e) : RealAlgIso B algR := by
  let g : ℝ →ₗ[ℝ] A :=
    { toFun := fun r => r • e
      map_add' := fun r s => add_smul r s e
      map_smul' := fun r s => mul_smul r s e }
  apply isoOf (divNorm zeroR normR) g
  · intro x
    obtain ⟨r, hr⟩ := hs x
    exact ⟨r, hr.symm⟩
  · exact ⟨1, by simpa [g] using hu.1⟩
  · intro x y
    simp only [g, mulR, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
      LinearMap.smul_apply, hu.2.1, smul_smul, mul_comm x y]

private theorem isoH {A : Type} [AddCommGroup A] [Module ℝ A]
    {B : RealAlg A} {e i j : A} (hu : HasUnit B e) (hass : IsAssociative B)
    (hi : B.mul i i = -e) (hj : B.mul j j = -e) (hji : B.mul j i = -B.mul i j)
    (hs : ∀ x : A, ∃ a b c d : ℝ, x = a • e + b • i + c • j + d • B.mul i j) :
    RealAlgIso B algH := by
  let k := B.mul i j
  have hik : B.mul i k = -j := by
    simp only [k, ← hass i i j, hi, map_neg, LinearMap.neg_apply, hu.2.1]
  have hkj : B.mul k j = -i := by
    simp only [k, hass i j j, hj, map_neg, hu.2.2]
  have hki : B.mul k i = j := by
    simp only [k, hass i j i, hji, map_neg, ← hass i i j, hi,
      LinearMap.neg_apply, hu.2.1, neg_neg]
  have hjk : B.mul j k = i := by
    simp only [k, ← hass j i j, hji, map_neg, LinearMap.neg_apply,
      hass i j j, hj, hu.2.2, neg_neg]
  have hk : B.mul k k = -e := by
    rw [show B.mul k k = B.mul i (B.mul j k) from hass i j k, hjk, hi]
  let g : H →ₗ[ℝ] A :=
    { toFun := fun p => p.1.1 • e + p.1.2 • i + p.2.1 • j + p.2.2 • k
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add]; module
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        module }
  apply isoOf (divNorm zeroH normH) g
  · intro x
    obtain ⟨a, b, c, d, habcd⟩ := hs x
    exact ⟨((a, b), (c, d)), habcd.symm⟩
  · exact ⟨((1, 0), (0, 0)), by simpa [g] using hu.1⟩
  · intro x y
    have hij : B.mul i j = k := rfl
    simp only [g, algH, mulCD, conjC, conjCD, conjR, LinearMap.id_apply, mulC,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, LinearMap.coe_mk,
      AddHom.coe_mk, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hu.2.1, hu.2.2, hi, hj, hk, hji, hij, hik, hki, hjk, hkj]
    module

private theorem eqZeroOfEqNeg {A : Type} [AddCommGroup A] [Module ℝ A]
    {x : A} (h : x = -x) : x = 0 := by
  have hh : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    exact (congrArg (x + ·) h).trans (add_neg_cancel x)
  exact (smul_eq_zero.mp hh).resolve_left two_ne_zero

private theorem part5 (A : Type) [AddCommGroup A] [Module ℝ A] (B : RealAlg A) (e : A)
    (hu : HasUnit B e) (hd : IsDivision B) (hass : IsAssociative B)
    (hq : IsQuadratic B e) : RealAlgIso B algR ∨ RealAlgIso B algC ∨ RealAlgIso B algH := by
  classical
  by_cases hn : ∃ x : A, ∀ a : ℝ, x ≠ a • e
  swap
  · push Not at hn
    exact Or.inl (isoR hu hn)
  obtain ⟨x, hx⟩ := hn
  obtain ⟨t, n, hxn⟩ := hq x
  obtain ⟨i, _, _, _, hi, _⟩ := normalize hu hd hx hxn
  have hine : i ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hi
    exact hu.1 (neg_eq_zero.mp hi.symm)
  have hc : ∀ x : A, B.mul i x = B.mul x i → ∃ a b : ℝ, x = a • e + b • i := by
    intro x h
    by_cases hs : ∃ a : ℝ, x = a • e
    · obtain ⟨a, rfl⟩ := hs
      exact ⟨a, 0, by simp⟩
    · push Not at hs
      obtain ⟨t, n, hxn⟩ := hq x
      obtain ⟨j, a, b, hb, hj, hxj⟩ := normalize hu hd hs hxn
      have hh : b • (B.mul i j - B.mul j i) = 0 := by
        rw [hxj] at h
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          hu.2.1, hu.2.2, add_right_inj] at h
        rw [smul_sub, h, sub_self]
      have hcomm := sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hb)
      have hz : B.mul (j - i) (j + i) = 0 := by
        simp only [map_sub, map_add, LinearMap.sub_apply, hcomm, hi, hj]
        abel
      rcases hd _ _ hz with h₁ | h₂
      · exact ⟨a, b, by rwa [sub_eq_zero.mp h₁] at hxj⟩
      · exact ⟨a, -b, by simpa [eq_neg_of_add_eq_zero_left h₂] using hxj⟩
  have split : ∀ x : A, ∃ u v : A, x = u + v ∧
      B.mul i u = B.mul u i ∧ B.mul i v = -B.mul v i := by
    intro x
    let y := B.mul (B.mul i x) i
    have hL : B.mul i y = -B.mul x i := by
      simp only [y, ← hass i (B.mul i x) i, ← hass i i x, hi,
        map_neg, LinearMap.neg_apply, hu.2.1]
    have hR : B.mul y i = -B.mul i x := by
      simp only [y, hass (B.mul i x) i i, hi, map_neg, hu.2.2]
    refine ⟨(1 / 2 : ℝ) • (x - y), (1 / 2 : ℝ) • (x + y), ?_, ?_, ?_⟩
    · module
    · simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hL, hR]
      module
    · simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hL, hR]
      module
  by_cases ha : ∃ j : A, B.mul i j = -B.mul j i ∧ j ≠ 0
  swap
  · push Not at ha
    refine Or.inr (Or.inl (isoC hu hi ?_))
    intro x
    obtain ⟨u, v, rfl, huc, hva⟩ := split x
    simpa [ha v hva] using hc u huc
  have antiProd : ∀ u v : A, B.mul i u = -B.mul u i → B.mul i v = -B.mul v i →
      B.mul i (B.mul u v) = B.mul (B.mul u v) i := by
    intro u v h₁ h₂
    simp only [← hass i u v, h₁, map_neg, LinearMap.neg_apply, hass u i v, h₂,
      neg_neg, hass u v i]
  obtain ⟨w, hw, hwne⟩ := ha
  have hwsc : ∀ r : ℝ, w ≠ r • e := by
    intro r hr
    have hh : B.mul i w = B.mul w i := by
      simp only [hr, map_smul, LinearMap.smul_apply, hu.2.1, hu.2.2]
    exact hwne ((hd w i (eqZeroOfEqNeg (hh.symm.trans hw))).resolve_right hine)
  obtain ⟨t, n, hwq⟩ := hq w
  have hwc := antiProd w w hw hw
  simp only [hwq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hu.2.1, hu.2.2, hw] at hwc
  have ht : t = 0 := by
    have hz : t • B.mul w i = 0 := eqZeroOfEqNeg (by simpa only [smul_neg] using add_right_cancel hwc.symm)
    exact (smul_eq_zero.mp hz).resolve_right (fun hz' => hwne ((hd _ _ hz').resolve_right hine))
  have hsq : B.mul w w = n • e := by simpa [ht] using hwq
  obtain ⟨b, _, hjs⟩ := scaleSquare hsq (negative hu hd hwsc hsq)
  let j := b⁻¹ • w
  have hja : B.mul i j = -B.mul j i := by
    simp only [j, map_smul, LinearMap.smul_apply, hw, smul_neg]
  have hji : B.mul j i = -B.mul i j := by
    rw [hja, neg_neg]
  refine Or.inr (Or.inr (isoH hu hass hi hjs hji ?_))
  intro x
  obtain ⟨u, v, rfl, huc, hva⟩ := split x
  obtain ⟨r, s, hu'⟩ := hc u huc
  obtain ⟨p, q, hv'⟩ := hc (B.mul v j) (antiProd v j hva hja)
  have hv : v = (-p) • j + (-q) • B.mul i j := by
    calc
      v = -B.mul (B.mul v j) j := by
        simp only [hass v j j, show B.mul j j = -e from hjs, map_neg, hu.2.2, neg_neg]
      _ = _ := by
        simp only [hv', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hu.2.1]
        module
  exact ⟨r, s, -p, -q, by rw [hu', hv]; abel⟩

end OMA401542

open OMA401542 in
theorem OMA.solution : type_of% @OMA.S_mo_401542.main := by
  refine ⟨?_, ?_, ?_, ?_, ndivS, part2, ?_, ?_, part5⟩
  · exact ⟨unitR, divNorm zeroR normR, commR, assocR, altAssoc assocR, normR⟩
  · exact ⟨unitC, divNorm zeroC normC, commC, assocC, altAssoc assocC, normC⟩
  · exact ⟨unitH, divNorm zeroH normH, ncommH, assocH, altAssoc assocH, normH⟩
  · exact ⟨unitO, divNorm zeroO normO, nassocO, altO, normO⟩
  · exact ⟨divNorm zeroC normConj, commConj, normConj, noUnitConj, noIsoConj⟩
  · refine ⟨fun l hl => ⟨unitD l, divD l hl, fun p => ⟨_, _, squareD l p⟩, flexD l⟩,
      isoD, ?_, distinctD⟩
    intro l h₁ h₂
    exact ⟨noAltD l h₁ h₂, fun h => noAltD l h₁ h₂ (isoAlt h (altAssoc assocH))⟩
