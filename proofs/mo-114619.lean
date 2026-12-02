import OMAStatements.S_mo_114619
import Mathlib

/-!
The counterexample is an order of rank three over a polynomial ring with real-analytic
coefficients on punctured three-space. In its free coordinates the identity is the
position vector divided by its squared length. Completing that vector to a basis
would give a nowhere-zero tangent field on the unit sphere.
-/

open scoped Polynomial Topology
open Polynomial Set Filter Complex

namespace OMA.Proof_mo_114619

noncomputable section

private def dot {A : Type} [CommRing A] (x v : Fin 3 → A) : A :=
  x 0 * v 0 + x 1 * v 1 + x 2 * v 2

private lemma dot_add {A : Type} [CommRing A] (x v w : Fin 3 → A) :
    dot x (v + w) = dot x v + dot x w := by
  simp only [dot, Pi.add_apply]
  ring

private lemma dot_smul {A : Type} [CommRing A] (x v : Fin 3 → A) (a : A) :
    dot x (a • v) = a * dot x v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  ring

private lemma dot_sub {A : Type} [CommRing A] (x v w : Fin 3 → A) :
    dot x (v - w) = dot x v - dot x w := by
  simp only [dot, Pi.sub_apply]
  ring

private lemma dot_zero {A : Type} [CommRing A] (x : Fin 3 → A) :
    dot x 0 = 0 := by simp [dot]

section PolynomialOrder

variable {R : Type} [CommRing R]

/-- Encode a scalar and a vector perpendicular to `x` in the three residue classes
of polynomial degrees modulo three. -/
private def encode (x : Fin 3 → R[X]) (a : R[X]) (v : Fin 3 → R[X]) : R[X] :=
  (expand R 3) a * X ^ 0 + (expand R 3) (x 2 * v 0) * X ^ 1 + (expand R 3) (x 2 * v 1) * X ^ 2

private lemma encode_add (x : Fin 3 → R[X]) (a b : R[X]) (v w : Fin 3 → R[X]) :
    encode x (a + b) (v + w) = encode x a v + encode x b w := by
  simp only [encode, Pi.add_apply, mul_add, map_add]
  ring

private lemma encode_smul (x : Fin 3 → R[X]) (a b : R[X]) (v : Fin 3 → R[X]) :
    encode x (a * b) (a • v) = (expand R 3) a * encode x b v := by
  simp only [encode, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private lemma encode_zero (x : Fin 3 → R[X]) (a : R[X]) :
    encode x a 0 = (expand R 3) a := by simp [encode]

private lemma encode_mul (x : Fin 3 → R[X]) (a b : R[X]) (v w : Fin 3 → R[X])
    (hv : dot x v = 0) (hw : dot x w = 0) :
    ∃ c u, dot x u = 0 ∧ encode x a v * encode x b w = encode x c u := by
  let d := x 2
  let p := X * (v 1 * w 1)
  let q := v 0 * w 0
  let t : Fin 3 → R[X] := ![d * p, d * q, -(x 0 * p + x 1 * q)]
  have ht : dot x t = 0 := by
    simp [dot, t, d]
    ring
  refine ⟨a * b + X * ((d * v 0) * (d * w 1) + (d * v 1) * (d * w 0)),
    a • w + b • v + t, by simp [dot_add, dot_smul, hv, hw, ht], ?_⟩
  simp [encode, t, p, q, d, mul_add, map_add, map_mul, expand_X]
  ring

/-- An order in `R[X]` over the scalar subring with variable `X³`. -/
private def polynomialOrder (x : Fin 3 → R[X]) : Subring R[X] where
  carrier := {f | ∃ a v, dot x v = 0 ∧ f = encode x a v}
  zero_mem' := ⟨0, 0, dot_zero x, by simp [encode_zero]⟩
  one_mem' := ⟨1, 0, dot_zero x, by simp [encode_zero]⟩
  add_mem' := by
    rintro _ _ ⟨a, v, hv, rfl⟩ ⟨b, w, hw, rfl⟩
    exact ⟨a + b, v + w, by simp [dot_add, hv, hw], (encode_add x a b v w).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, v, hv, rfl⟩ ⟨b, w, hw, rfl⟩
    exact encode_mul x a b v w hv hw
  neg_mem' := by
    rintro _ ⟨a, v, hv, rfl⟩
    refine ⟨(-1) * a, (-1 : R[X]) • v, by rw [dot_smul, hv, mul_zero], ?_⟩
    rw [encode_smul]
    simp

private def orderMap (x : Fin 3 → R[X]) : R[X] →+* polynomialOrder x :=
  (expand R 3).toRingHom.codRestrict (polynomialOrder x)
    (fun a => ⟨a, 0, dot_zero x, (encode_zero x a).symm⟩)

local instance orderAlgebra (x : Fin 3 → R[X]) : Algebra R[X] (polynomialOrder x) :=
  (orderMap x).toAlgebra

private lemma orderMap_injective (x : Fin 3 → R[X]) : Function.Injective (orderMap x) :=
  fun _ _ h => expand_injective (by decide : 0 < 3) (congrArg Subtype.val h)

private lemma expanded_coeff (f : R[X]) (j r n : ℕ) (hj : j < 3) (hr : r < 3) :
    ((expand R 3) f * X ^ j).coeff (3 * n + r) = if r = j then f.coeff n else 0 := by
  rw [coeff_mul_X_pow']
  split
  · rw [coeff_expand (by decide : 0 < 3)]
    split
    · have heq : r = j := by omega
      subst r
      simp [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    · split <;> first | rfl | omega
  · split <;> first | rfl | omega

private lemma encode_eq_zero [IsDomain R] (x : Fin 3 → R[X]) (a : R[X]) (v : Fin 3 → R[X])
    (hz : x 2 ≠ 0) (hv : dot x v = 0) (he : encode x a v = 0) :
    a = 0 ∧ v = 0 := by
  have hc (r n : ℕ) (hr : r < 3) :
      (if r = 0 then a.coeff n else 0) +
      (if r = 1 then (x 2 * v 0).coeff n else 0) +
      (if r = 2 then (x 2 * v 1).coeff n else 0) = 0 := by
    simpa only [encode, coeff_add, coeff_zero, expanded_coeff _ 0 r n (by decide) hr,
      expanded_coeff _ 1 r n (by decide) hr, expanded_coeff _ 2 r n (by decide) hr]
      using congrArg (fun f : R[X] => f.coeff (3 * n + r)) he
  have h0 : a = 0 := by
    ext n
    simpa using hc 0 n (by decide)
  have h1 : x 2 * v 0 = 0 := by
    ext n
    simpa using hc 1 n (by decide)
  have h2 : x 2 * v 1 = 0 := by
    ext n
    simpa using hc 2 n (by decide)
  have h1' := (mul_eq_zero.mp h1).resolve_left hz
  have h2' := (mul_eq_zero.mp h2).resolve_left hz
  have h3' : v 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hz
    simpa [dot, h1', h2'] using hv
  refine ⟨h0, ?_⟩
  funext k
  fin_cases k <;> assumption

private def splitPart (x y v : Fin 3 → R[X]) : Fin 3 → R[X] := v - dot x v • y

private lemma splitPart_tangent (x y v : Fin 3 → R[X]) (hxy : dot x y = 1) :
    dot x (splitPart x y v) = 0 := by
  simp [splitPart, dot_sub, dot_smul, hxy]

private def orderLinear (x y : Fin 3 → R[X]) (hx : dot x y = 1) :
    (Fin 3 → R[X]) →ₗ[R[X]] polynomialOrder x where
  toFun v := ⟨encode x (dot x v) (splitPart x y v), dot x v, splitPart x y v,
    splitPart_tangent x y v hx, rfl⟩
  map_add' v w := by
    have hh : splitPart x y (v + w) = splitPart x y v + splitPart x y w := by
      simp only [splitPart, dot_add, add_smul]
      abel
    apply Subtype.ext
    change encode x (dot x (v + w)) (splitPart x y (v + w)) = _
    rw [dot_add, hh, encode_add]
    rfl
  map_smul' a v := by
    have hh : splitPart x y (a • v) = a • splitPart x y v := by
      simp [splitPart, dot_smul, smul_sub, mul_smul]
    apply Subtype.ext
    rw [RingHom.id_apply, Algebra.smul_def]
    change encode x (dot x (a • v)) (splitPart x y (a • v)) =
      (expand R 3) a * encode x (dot x v) (splitPart x y v)
    rw [dot_smul, hh, encode_smul]

variable [IsDomain R]

private def orderEquiv (x y : Fin 3 → R[X]) (hx : dot x y = 1) (hz : x 2 ≠ 0) :
    (Fin 3 → R[X]) ≃ₗ[R[X]] polynomialOrder x :=
  LinearEquiv.ofBijective (orderLinear x y hx) (by
    constructor
    · apply (injective_iff_map_eq_zero (orderLinear x y hx)).mpr
      intro v hv
      have hh : encode x (dot x v) (splitPart x y v) = 0 := congrArg Subtype.val hv
      obtain ⟨h₁, h₂⟩ := encode_eq_zero x _ _ hz (splitPart_tangent x y v hx) hh
      simpa [splitPart, h₁] using h₂
    · rintro ⟨f, a, v, hv, rfl⟩
      have hh : dot x (v + a • y) = a := by simp [dot_add, dot_smul, hv, hx]
      refine ⟨v + a • y, Subtype.ext ?_⟩
      change encode x (dot x (v + a • y)) (splitPart x y (v + a • y)) = encode x a v
      simp [splitPart, hh])

private lemma orderEquiv_self (x y : Fin 3 → R[X]) (hx : dot x y = 1) (hz : x 2 ≠ 0) :
    orderEquiv x y hx hz y = 1 := by
  apply Subtype.ext
  change encode x (dot x y) (splitPart x y y) = 1
  simp [hx, splitPart, encode_zero]

private lemma completion_consequence (hyp : type_of% @OMA.S_mo_114619.main)
    (x y : Fin 3 → R[X]) (hx : dot x y = 1) (hz : x 2 ≠ 0) :
    ∃ v : Fin 3 → R[X], ∃ l : (Fin 3 → R[X]) →ₗ[R[X]] R[X], l y = 0 ∧ l v = 1 := by
  classical
  let F := polynomialOrder x
  let S := (orderMap x).range
  let e : R[X] ≃+* S := RingEquiv.ofBijective (orderMap x).rangeRestrict
    ⟨fun _ _ h => orderMap_injective x (congrArg Subtype.val h), by
      rintro ⟨y, a, rfl⟩
      exact ⟨a, rfl⟩⟩
  have he (a : R[X]) (f : F) : e a • f = a • f := rfl
  let E := orderEquiv x y hx hz
  let b₀ := (Pi.basisFun R[X] (Fin 3)).map E
  let bS := b₀.mapCoeffs e he
  let : Module.Free S F := Module.Free.of_basis bS
  let : Module.Finite S F := Module.Finite.of_basis bS
  obtain ⟨ι, hι, b, i, hu⟩ := hyp F S
  let _ := hι
  have he' (s : S) (f : F) : e.symm s • f = s • f := by
    rw [← he, e.apply_symm_apply]
  let bA := b.mapCoeffs e.symm he'
  have hc : Fintype.card ι = 3 := by
    rw [← Module.finrank_eq_card_basis bA, Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  obtain ⟨j, hj⟩ : ∃ j : ι, j ≠ i := by
    by_contra! h
    let : Subsingleton ι := ⟨fun j k => (h j).trans (h k).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton ι)
    omega
  let u := hu.unit
  let L : F ≃ₗ[R[X]] F := (LinearEquiv.smulOfUnit (M := F) u⁻¹).restrictScalars R[X]
  let B := (bA.map L).map E.symm
  have hB : B i = y := by
    apply E.injective
    have hEy : E y = 1 := orderEquiv_self x y hx hz
    rw [hEy]
    simp only [B, Module.Basis.map_apply, E.apply_symm_apply, bA,
      Module.Basis.mapCoeffs_apply, L, LinearEquiv.restrictScalars_apply]
    change (↑(u⁻¹) : F) * b i = 1
    rw [← hu.unit_spec, Units.inv_mul]
  refine ⟨B j, B.coord j, ?_, ?_⟩
  · rw [← hB, Module.Basis.coord_apply, Module.Basis.repr_self_apply, if_neg (Ne.symm hj)]
  · rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, if_pos rfl]

end PolynomialOrder

private abbrev E := Fin 3 → ℝ
private abbrev Punctured := {p : E // p ≠ 0}

private def extend (f : Punctured → ℝ) (p : E) : ℝ :=
  if h : p ≠ 0 then f ⟨p, h⟩ else 0

private lemma eventually_extend_eq (f : Punctured → ℝ) (g : E → ℝ) (p : Punctured)
    (h : ∀ q : Punctured, g q = f q) : g =ᶠ[𝓝 (p : E)] extend f := by
  filter_upwards [isOpen_compl_singleton.mem_nhds p.property] with q hq
  have hq' : q ≠ 0 := hq
  simpa [extend, hq'] using h ⟨q, hq'⟩

private lemma extend_add (f g : Punctured → ℝ) :
    extend (f + g) = extend f + extend g := by
  funext p
  by_cases h : p = 0 <;> simp [extend, h]

private lemma extend_mul (f g : Punctured → ℝ) :
    extend (f * g) = extend f * extend g := by
  funext p
  by_cases h : p = 0 <;> simp [extend, h]

private lemma extend_neg (f : Punctured → ℝ) :
    extend (-f) = -extend f := by
  funext p
  by_cases h : p = 0 <;> simp [extend, h]

/-- Real-valued functions analytic on punctured three-space. -/
private def analyticRing : Subring (Punctured → ℝ) where
  carrier := {f | ∀ p : Punctured, AnalyticAt ℝ (extend f) p.val}
  zero_mem' := fun p => (analyticAt_const (v := (0 : ℝ))).congr (eventually_extend_eq 0 (fun _ => 0) p
    (by intro; rfl))
  one_mem' := fun p => (analyticAt_const (v := (1 : ℝ))).congr (eventually_extend_eq 1 (fun _ => 1) p
    (by intro; rfl))
  add_mem' := by
    intro f g hf hg p
    rw [extend_add]
    exact (hf p).add (hg p)
  mul_mem' := by
    intro f g hf hg p
    rw [extend_mul]
    exact (hf p).mul (hg p)
  neg_mem' := by
    intro f hf p
    rw [extend_neg]
    exact (hf p).neg

private abbrev R := ↥analyticRing

private lemma analyticRing_analytic (f : R) (p : Punctured) :
    AnalyticAt ℝ (extend f.val) p.val := by
  have hf := f.property
  change ∀ q : Punctured, AnalyticAt ℝ (extend f.val) q.val at hf
  exact hf p

private instance : Nonempty Punctured := ⟨⟨![1, 0, 0], by
  intro h
  have hh := congrFun h (0 : Fin 3)
  norm_num at hh⟩⟩

private instance : IsDomain R := by
  have : NoZeroDivisors R := ⟨by
    intro f g h
    by_cases hf : f = 0
    · exact Or.inl hf
    right
    have hex : ∃ p : Punctured, f.val p ≠ 0 := by
      by_contra! hh
      exact hf (Subtype.ext (funext hh))
    obtain ⟨p, hp⟩ := hex
    have hfa : AnalyticAt ℝ (extend f.val) p.val := analyticRing_analytic f p
    have hga : AnalyticOnNhd ℝ (extend g.val) ({0}ᶜ : Set E) :=
      fun q hq => analyticRing_analytic g ⟨q, hq⟩
    have hne : extend f.val p.val ≠ 0 := by simpa [extend, p.property] using hp
    have hp' : ∀ᶠ q in 𝓝 p.val, extend f.val q ≠ 0 :=
      hfa.continuousAt.eventually_ne hne
    have hm : extend f.val * extend g.val = 0 := by
      rw [← extend_mul]
      change extend ((f * g : R).val) = 0
      rw [h]
      funext q
      simp [extend]
    have hg' : extend g.val =ᶠ[𝓝 p.val] 0 := by
      filter_upwards [hp'] with q hq
      exact (mul_eq_zero.mp (congrFun hm q)).resolve_left hq
    have hconn : IsPreconnected ({0}ᶜ : Set E) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp : 1 < Module.rank ℝ E) 0).isPreconnected
    apply Subtype.ext
    funext q
    simpa [extend, q.property] using hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn (show p.val ∈ ({0}ᶜ : Set E) from p.property) hg'
      (show q.val ∈ ({0}ᶜ : Set E) from q.property)⟩
  exact NoZeroDivisors.to_isDomain R

private lemma analyticRing_continuous (f : R) : Continuous f.val := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hh := (analyticRing_analytic f p).continuousAt
  have hcomp := hh.comp (continuous_subtype_val.continuousAt (x := p))
  simpa only [Function.comp_def, extend, dif_pos p.property] using
    (show ContinuousAt (fun q : Punctured => extend f.val q.val) p from hcomp).congr
      (Filter.Eventually.of_forall (fun q => by simp [extend, q.property]))

private lemma selfDot_pos (p : Punctured) : 0 < dot p.val p.val := by
  by_contra! h
  simp only [dot] at h
  have hz (i : Fin 3) : p.val i * p.val i = 0 := by
    have h₀ := mul_self_nonneg (p.val 0)
    have h₁ := mul_self_nonneg (p.val 1)
    have h₂ := mul_self_nonneg (p.val 2)
    fin_cases i
    · change p.val 0 * p.val 0 = 0
      linarith
    · change p.val 1 * p.val 1 = 0
      linarith
    · change p.val 2 * p.val 2 = 0
      linarith
  apply p.property
  funext i
  exact (mul_self_eq_zero.mp (hz i))

private lemma analyticAt_coord (p : E) (i : Fin 3) : AnalyticAt ℝ (fun q : E => q i) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt p

private def coord (i : Fin 3) : R :=
  ⟨fun p => p.val i, by
    change ∀ p : Punctured, AnalyticAt ℝ (extend _) p.val
    intro p
    exact (analyticAt_coord p.val i).congr (eventually_extend_eq _ _ p (by intro; rfl))⟩

/-- Dividing the position vector by its squared length gives a dual vector. -/
private def dualCoord (i : Fin 3) : R :=
  ⟨fun p => p.val i / dot p.val p.val, by
    change ∀ p : Punctured, AnalyticAt ℝ (extend _) p.val
    intro p
    have hc := analyticAt_coord p.val
    have hd : AnalyticAt ℝ (fun q : E => dot q q) p.val :=
      (((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2))
    exact ((hc i).div hd (ne_of_gt (selfDot_pos p))).congr
      (eventually_extend_eq _ _ p (by intro; rfl))⟩

private lemma dualCoord_dot : dot coord dualCoord = 1 := by
  apply Subtype.ext
  funext p
  have hd : dot p.val p.val ≠ 0 := ne_of_gt (selfDot_pos p)
  change p.val 0 * (p.val 0 / dot p.val p.val) +
    p.val 1 * (p.val 1 / dot p.val p.val) +
    p.val 2 * (p.val 2 / dot p.val p.val) = (1 : ℝ)
  field_simp
  simp [dot, pow_two]

private lemma coord_ne_zero : coord 2 ≠ 0 := by
  intro h
  let p : Punctured := ⟨![0, 0, 1], by
    intro h
    have hh := congrFun h (2 : Fin 3)
    change (1 : ℝ) = 0 at hh
    exact one_ne_zero hh⟩
  have hh := congrArg (fun f : R => f.val p) h
  change (1 : ℝ) = 0 at hh
  exact one_ne_zero hh

private def evalAt (p : Punctured) : R[X] →+* ℝ :=
  ((Pi.evalRingHom (fun _ : Punctured => ℝ) p).comp analyticRing.subtype).comp
    (Polynomial.evalRingHom 0)

private lemma evalAt_continuous (a : R[X]) : Continuous fun p => evalAt p a :=
  analyticRing_continuous (a.eval 0)

private lemma evalAt_C_coord (p : Punctured) (i : Fin 3) :
    evalAt p (C (coord i)) = p.val i := by
  change (Polynomial.eval 0 (C (coord i))).val p = _
  rw [eval_C]
  rfl

@[simp] private lemma vec_zero (a b c : ℝ) : (![a, b, c] : E) 0 = a := rfl
@[simp] private lemma vec_one (a b c : ℝ) : (![a, b, c] : E) 1 = b := rfl
@[simp] private lemma vec_two (a b c : ℝ) : (![a, b, c] : E) 2 = c := rfl

private def denom (w : ℂ) : ℝ := 1 + w.re ^ 2 + w.im ^ 2

private lemma denom_ne (w : ℂ) : denom w ≠ 0 := by
  unfold denom
  positivity

private lemma denom_continuous : Continuous denom := by unfold denom; fun_prop

private def chartCoords (s : ℝ) (w : ℂ) : E :=
  ![2 * w.re / denom w, 2 * w.im / denom w, s * (2 / denom w - 1)]

private lemma chart_dot (s : ℝ) (hs : s ^ 2 = 1) (w : ℂ) :
    dot (chartCoords s w) (chartCoords s w) = 1 := by
  simp only [chartCoords, dot, vec_zero, vec_one, vec_two]
  field_simp [denom_ne]
  unfold denom
  linear_combination (2 - (1 + w.re ^ 2 + w.im ^ 2)) ^ 2 * hs

private def chart (s : ℝ) (hs : s ^ 2 = 1) (w : ℂ) : Punctured :=
  ⟨chartCoords s w, fun h => by simpa [h, dot] using chart_dot s hs w⟩

private lemma chart_continuous (s : ℝ) (hs : s ^ 2 = 1) : Continuous (chart s hs) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hd := denom_continuous
  have hn := denom_ne
  fin_cases i
  · change Continuous fun w : ℂ => 2 * w.re / denom w
    fun_prop (discharger := exact hn _)
  · change Continuous fun w : ℂ => 2 * w.im / denom w
    fun_prop (discharger := exact hn _)
  · change Continuous fun w : ℂ => s * (2 / denom w - 1)
    fun_prop (discharger := exact hn _)

private def frameFactor (s : ℝ) (w : ℂ) (v : E) : ℝ :=
  2 * (w.re * v 0 + w.im * v 1 + s * v 2) / denom w

private def frame (s : ℝ) (w : ℂ) (v : E) : ℂ :=
  ⟨v 0 - frameFactor s w v * w.re, v 1 - frameFactor s w v * w.im⟩

private lemma frame_nonzero (s : ℝ) (hs : s ^ 2 = 1) (w : ℂ) (v : E)
    (ht : dot (chartCoords s w) v = 0) (hv : v ≠ 0) :
    frame s w v ≠ 0 := by
  let k := frameFactor s w v
  have hk : k * denom w = 2 * (w.re * v 0 + w.im * v 1 + s * v 2) :=
    (div_mul_cancel₀ _ (denom_ne w))
  have hsC : s * v 2 = k := by
    simp only [dot, chartCoords, vec_zero, vec_one, vec_two] at ht
    field_simp [denom_ne] at ht
    apply (eq_of_sub_eq_zero)
    apply (mul_eq_zero.mp ?_).resolve_right (denom_ne w)
    linear_combination -ht - hk
  intro h
  have h₀ : v 0 = k * w.re := sub_eq_zero.mp (congrArg Complex.re h)
  have h₁ : v 1 = k * w.im := sub_eq_zero.mp (congrArg Complex.im h)
  have he : k * denom w = 0 := by
    rw [h₀, h₁, hsC] at hk
    unfold denom at hk ⊢
    linear_combination -hk
  have hk₀ := (mul_eq_zero.mp he).resolve_right (denom_ne w)
  have hs₀ : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  have h₂ : v 2 = 0 := (mul_eq_zero.mp (hsC.trans hk₀)).resolve_left hs₀
  apply hv
  funext i
  fin_cases i
  · change v 0 = 0
    simp [h₀, hk₀]
  · change v 1 = 0
    simp [h₁, hk₀]
  · exact h₂

private lemma frame_continuous (s : ℝ) {v : ℂ → E} (hv : Continuous v) :
    Continuous (fun w => frame s w (v w)) := by
  have h (i : Fin 3) : Continuous (fun w => v w i) := (continuous_apply i).comp hv
  have hd := denom_continuous
  have hn := denom_ne
  have hpair : Continuous (fun w : ℂ =>
      (v w 0 - frameFactor s w (v w) * w.re, v w 1 - frameFactor s w (v w) * w.im)) := by
    unfold frameFactor
    fun_prop (discharger := exact hn _)
  exact Complex.equivRealProdCLM.symm.continuous.comp hpair

private lemma circle_coordinates (w : Circle) : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe w

private lemma denom_circle (w : Circle) : denom w = 2 := by
  unfold denom
  linarith [circle_coordinates w]

private lemma chart_circle (s : ℝ) (w : Circle) :
    chartCoords s w = ![(w : ℂ).re, (w : ℂ).im, 0] := by
  unfold chartCoords
  rw [denom_circle]
  congr 1
  · ring
  · congr 1
    · ring
    · norm_num

private lemma frame_on_circle (s : ℝ) (w : Circle) (v : E)
    (ht : (w : ℂ).re * v 0 + (w : ℂ).im * v 1 = 0) :
    frame s w v =
      ⟨v 0 - s * v 2 * (w : ℂ).re, v 1 - s * v 2 * (w : ℂ).im⟩ := by
  simp only [frame, frameFactor, denom_circle, ht, zero_add]
  apply Complex.ext <;> ring

private lemma frame_transition (w : Circle) (v : E)
    (ht : (w : ℂ).re * v 0 + (w : ℂ).im * v 1 = 0) :
    ∃ r : ℝ, frame 1 w v * frame (-1) w v = (w : ℂ) ^ 2 * (r : ℂ) := by
  let a := (w : ℂ).re
  let b := (w : ℂ).im
  let t := a * v 1 - b * v 0
  have hn : a ^ 2 + b ^ 2 = 1 := circle_coordinates w
  have h₀ : v 0 = -b * t := by
    dsimp [t]
    change a * v 0 + b * v 1 = 0 at ht
    linear_combination a * ht - v 0 * hn
  have h₁ : v 1 = a * t := by
    dsimp [t]
    change a * v 0 + b * v 1 = 0 at ht
    linear_combination b * ht - v 1 * hn
  have hform (s : ℝ) : frame s w v = (w : ℂ) * ⟨-(s * v 2), t⟩ := by
    rw [frame_on_circle _ _ _ ht]
    apply Complex.ext
    · change v 0 - s * v 2 * a = a * (-(s * v 2)) - b * t
      rw [h₀]
      ring
    · change v 1 - s * v 2 * b = a * t + b * (-(s * v 2))
      rw [h₁]
      ring
  refine ⟨-(v 2 ^ 2 + t ^ 2), ?_⟩
  rw [hform, hform]
  have hh : (⟨-(1 * v 2), t⟩ : ℂ) * (⟨-(-1 * v 2), t⟩ : ℂ) =
      ((-(v 2 ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring
  calc
    _ = (w : ℂ) ^ 2 * ((⟨-(1 * v 2), t⟩ : ℂ) * (⟨-(-1 * v 2), t⟩ : ℂ)) := by ring
    _ = _ := by rw [hh]

private def phase {g : ℂ → ℂ} (hg : Continuous g) (hn : ∀ w, g w ≠ 0) :
    C(ℂ, Circle) where
  toFun w := Circle.ofConjDivSelf (g w) (hn w)
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous fun w => star (g w) / g w
    exact (continuous_star.comp hg).div hg hn

private lemma phase_mul_of_transition (w : Circle) {g h : ℂ} (hg : g ≠ 0) (hh : h ≠ 0)
    (he : ∃ r : ℝ, g * h = (w : ℂ) ^ 2 * (r : ℂ)) :
    Circle.ofConjDivSelf g hg * Circle.ofConjDivSelf h hh = (w⁻¹)^4 := by
  obtain ⟨r, hr⟩ := he
  have hn : (r : ℂ) ≠ 0 := by
    intro h
    exact mul_ne_zero hg hh (by simpa [h] using hr)
  apply Circle.ext
  change (star g / g) * (star h / h) = _
  calc
    _ = star (g * h) / (g * h) := by rw [star_mul, div_mul_div_comm, mul_comm (star h)]
    _ = (star (w : ℂ)) ^ 2 / (w : ℂ) ^ 2 := by
      rw [hr, star_mul, star_pow]
      rw [show star (r : ℂ) = r from Complex.conj_ofReal r, mul_comm (r : ℂ),
        mul_div_mul_right _ _ hn]
    _ = _ := by
      rw [show star (w : ℂ) = ((w⁻¹ : Circle) : ℂ) from (Circle.coe_inv_eq_conj w).symm]
      have hpow : (w⁻¹)^2 / w^2 = (w⁻¹)^4 := by
        calc
          _ = (w⁻¹)^2 * (w⁻¹)^2 := by simp only [div_eq_mul_inv, inv_pow]
          _ = _ := (pow_add w⁻¹ 2 2).symm
      exact congrArg (fun z : Circle => (z : ℂ)) hpow

private lemma lift_phase (f : C(ℂ, Circle)) :
    ∃ L : C(ℂ, ℝ), ∀ w, Circle.exp (L w) = f w := by
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f 0 _ (Circle.exp_arg (f 0))
  exact ⟨L, congrFun hL⟩

private lemma no_winding_pair (f g : C(ℂ, Circle))
    (h : ∀ w : Circle, f w * g w = (w⁻¹)^4) : False := by
  obtain ⟨L, hL⟩ := lift_phase f
  obtain ⟨M, hM⟩ := lift_phase g
  let w (t : ℝ) : ℂ := Circle.exp t
  let k (t : ℝ) : ℝ := L (w t) + M (w t) + 4 * t
  have hw : Continuous w := continuous_subtype_val.comp Circle.exp.continuous
  have hk : Continuous k := by
    unfold k
    fun_prop
  have he (t : ℝ) : Circle.exp (k t) = 1 := by
    unfold k w
    rw [Circle.exp_add, Circle.exp_add, hL, hM, h]
    have hpow : Circle.exp (4 * t) = (Circle.exp t)^4 := by
      exact_mod_cast (Circle.exp_natCast_mul t 4)
    rw [hpow, inv_pow, inv_mul_cancel]
  have hk' := Circle.isCoveringMap_exp.const_of_comp hk
    (fun t u => (he t).trans (he u).symm) (2 * Real.pi) 0
  have hper : w (2 * Real.pi) = w 0 := by simp [w]
  dsimp only [k] at hk'
  rw [hper] at hk'
  linarith [Real.pi_pos]

/-- A nonzero tangent field would induce circle-valued maps whose boundary phases have
total winding number minus four. -/
private lemma no_tangent_field (V : Punctured → E) (hc : Continuous V)
    (ht : ∀ p : Punctured, dot p.val p.val = 1 → dot p.val (V p) = 0)
    (hn : ∀ p : Punctured, dot p.val p.val = 1 → V p ≠ 0) : False := by
  let gp (w : ℂ) := frame 1 w (V (chart 1 (by norm_num) w))
  let gm (w : ℂ) := frame (-1) w (V (chart (-1) (by norm_num) w))
  have hcp : Continuous gp := frame_continuous 1 (hc.comp (chart_continuous 1 (by norm_num)))
  have hcm : Continuous gm := frame_continuous (-1) (hc.comp (chart_continuous (-1) (by norm_num)))
  have hnp (w : ℂ) : gp w ≠ 0 :=
    frame_nonzero 1 (by norm_num) w _
      (ht (chart 1 (by norm_num) w) (chart_dot 1 (by norm_num) w))
      (hn (chart 1 (by norm_num) w) (chart_dot 1 (by norm_num) w))
  have hnm (w : ℂ) : gm w ≠ 0 :=
    frame_nonzero (-1) (by norm_num) w _
      (ht (chart (-1) (by norm_num) w) (chart_dot (-1) (by norm_num) w))
      (hn (chart (-1) (by norm_num) w) (chart_dot (-1) (by norm_num) w))
  apply no_winding_pair (phase hcp hnp) (phase hcm hnm)
  intro w
  let p := chart 1 (by norm_num) (w : ℂ)
  have hp : chart (-1) (by norm_num) (w : ℂ) = p :=
    Subtype.ext ((chart_circle (-1) w).trans (chart_circle 1 w).symm)
  have htan : dot p.val (V p) = 0 := ht p (chart_dot 1 (by norm_num) _)
  have htan' : (w : ℂ).re * V p 0 + (w : ℂ).im * V p 1 = 0 := by
    simpa [p, chart, chart_circle, dot] using htan
  apply phase_mul_of_transition _ (hnp w) (hnm w)
  change ∃ r : ℝ, frame 1 w (V p) *
    frame (-1) w (V (chart (-1) (by norm_num) w)) = _
  rw [hp]
  exact frame_transition w (V p) htan'

private lemma linear_eval_eq_zero (l : (Fin 3 → R[X]) →ₗ[R[X]] R[X])
    (u : Fin 3 → R[X]) (p : Punctured) (hu : ∀ i, evalAt p (u i) = 0) :
    evalAt p (l u) = 0 := by
  classical
  let b := Pi.basisFun R[X] (Fin 3)
  have he : u = ∑ i, u i • b i := by
    simpa only [b, Pi.basisFun_equivFun, LinearEquiv.refl_apply] using (b.sum_equivFun u).symm
  have hl : l u = ∑ i, u i * l (b i) := by
    conv_lhs => rw [he]
    simp
  rw [hl, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hu i, zero_mul]

end

end OMA.Proof_mo_114619

open OMA.Proof_mo_114619 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114619.main) := by
  intro hyp
  let x (i : Fin 3) : R[X] := C (coord i)
  let y (i : Fin 3) : R[X] := C (dualCoord i)
  have hxy : dot x y = 1 := by
    simpa only [dot, x, y, map_add, map_mul, map_one] using
      congrArg (C : R →+* R[X]) dualCoord_dot
  have hz : x 2 ≠ 0 := fun h => coord_ne_zero (by simpa [x] using h)
  obtain ⟨v, l, hy, hv⟩ := completion_consequence hyp x y hxy hz
  let u := splitPart x y v
  have hu : l u = 1 := by simp [u, splitPart, hv, hy]
  let V (p : Punctured) : E := fun i => evalAt p (u i)
  refine no_tangent_field V (continuous_pi fun i => evalAt_continuous (u i)) ?_ ?_
  · intro p _
    change dot p.val (fun i => evalAt p (u i)) = 0
    simpa only [dot, map_add, map_mul, map_zero, x, evalAt_C_coord] using
      congrArg (evalAt p) (splitPart_tangent x y v hxy)
  · intro p _ h
    have h₀ : evalAt p (l u) = 0 := linear_eval_eq_zero l u p (congrFun h)
    rw [hu, map_one] at h₀
    exact one_ne_zero h₀
