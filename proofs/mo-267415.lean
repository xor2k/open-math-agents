import OMAStatements.S_mo_267415

namespace OMA.Mo267415

open OMA.S_mo_267415

private theorem qext {R : Type*} {x : R} {a b : QuadExt R x}
    (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a
  cases b
  cases hr
  cases hi
  rfl

section
variable {R : Type*} [CommRing R] {x : R}

private theorem qmul (a b : QuadExt R x) :
    a * b = ⟨a.re * b.re + x * a.im * b.im, a.re * b.im + a.im * b.re⟩ := rfl
private theorem qadd (a b : QuadExt R x) : a + b = ⟨a.re + b.re, a.im + b.im⟩ := rfl
private theorem qneg (a : QuadExt R x) : -a = ⟨-a.re, -a.im⟩ := rfl

end

variable {R : Type*} [CommRing R] {x₁ x₂ x₃ : R}

omit [CommRing R] in
private theorem bext {a b : BidoubleCover R x₁ x₂ x₃} (h0 : a.a0 = b.a0) (h1 : a.a1 = b.a1)
    (h2 : a.a2 = b.a2) (h3 : a.a3 = b.a3) : a = b := by
  cases a
  cases b
  cases h0
  cases h1
  cases h2
  cases h3
  rfl

omit [CommRing R] in
private theorem oext {u v : OddPart R x₁ x₂ x₃} (h0 : u.u0 = v.u0) (h1 : u.u1 = v.u1)
    (h2 : u.u2 = v.u2) (h3 : u.u3 = v.u3) : u = v := by
  cases u
  cases v
  cases h0
  cases h1
  cases h2
  cases h3
  rfl

private theorem badd (a b : BidoubleCover R x₁ x₂ x₃) :
    a + b = ⟨a.a0 + b.a0, a.a1 + b.a1, a.a2 + b.a2, a.a3 + b.a3⟩ := rfl
private theorem bone : (1 : BidoubleCover R x₁ x₂ x₃) = ⟨1, 0, 0, 0⟩ := rfl
private theorem bmul (a b : BidoubleCover R x₁ x₂ x₃) :
    a * b =
      ⟨a.a0 * b.a0 + x₂ * x₃ * a.a1 * b.a1 + x₃ * x₁ * a.a2 * b.a2 +
          x₁ * x₂ * a.a3 * b.a3,
        a.a0 * b.a1 + a.a1 * b.a0 + x₁ * (a.a2 * b.a3 + a.a3 * b.a2),
        a.a0 * b.a2 + a.a2 * b.a0 + x₂ * (a.a3 * b.a1 + a.a1 * b.a3),
        a.a0 * b.a3 + a.a3 * b.a0 + x₃ * (a.a1 * b.a2 + a.a2 * b.a1)⟩ := rfl
private theorem bsmul (r : R) (a : BidoubleCover R x₁ x₂ x₃) :
    r • a = ⟨r * a.a0, r * a.a1, r * a.a2, r * a.a3⟩ := rfl
private theorem oadd (u v : OddPart R x₁ x₂ x₃) :
    u + v = ⟨u.u0 + v.u0, u.u1 + v.u1, u.u2 + v.u2, u.u3 + v.u3⟩ := rfl
private theorem oneg (u : OddPart R x₁ x₂ x₃) : -u = ⟨-u.u0, -u.u1, -u.u2, -u.u3⟩ := rfl
private theorem osmul (a : BidoubleCover R x₁ x₂ x₃) (u : OddPart R x₁ x₂ x₃) :
    a • u =
      ⟨a.a0 * u.u0 + a.a1 * u.u1 + a.a2 * u.u2 + a.a3 * u.u3,
        a.a0 * u.u1 + x₂ * x₃ * a.a1 * u.u0 + x₃ * a.a2 * u.u3 + x₂ * a.a3 * u.u2,
        a.a0 * u.u2 + x₃ * x₁ * a.a2 * u.u0 + x₁ * a.a3 * u.u1 + x₃ * a.a1 * u.u3,
        a.a0 * u.u3 + x₁ * x₂ * a.a3 * u.u0 + x₂ * a.a1 * u.u2 + x₁ * a.a2 * u.u1⟩ := rfl

private theorem cmap (r : R) : algebraMap R (CubeCover R x₁ x₂ x₃) r = mkCube r 0 0 0 0 0 0 0 := rfl
private theorem bmap (r : R) : algebraMap R (BidoubleCover R x₁ x₂ x₃) r = ⟨r, 0, 0, 0⟩ := rfl
private theorem csmul (r : R) (z : CubeCover R x₁ x₂ x₃) :
    r • z = mkCube (r * z.re.re.re) (r * z.re.re.im) (r * z.re.im.re)
      (r * z.im.re.re) (r * z.im.im.re) (r * z.im.re.im) (r * z.re.im.im)
      (r * z.im.im.im) := rfl

private def cubeEquiv (s : CubeCover R x₁ x₂ x₃ → CubeCover R x₁ x₂ x₃) (hi : Function.Involutive s)
    (hm : ∀ a b, s (a * b) = s a * s b) (ha : ∀ a b, s (a + b) = s a + s b)
    (hc : ∀ r, s (algebraMap R (CubeCover R x₁ x₂ x₃) r) = algebraMap R (CubeCover R x₁ x₂ x₃) r) : CubeCover R x₁ x₂ x₃ ≃ₐ[R] CubeCover R x₁ x₂ x₃ where
  toFun := s
  invFun := s
  left_inv := hi
  right_inv := hi
  map_mul' := hm
  map_add' := ha
  commutes' := hc

private theorem cube_injective : Function.Injective (toCube : BidoubleCover R x₁ x₂ x₃ → CubeCover R x₁ x₂ x₃) := by
  intro a b h
  exact bext (congrArg (fun z : CubeCover R x₁ x₂ x₃ => z.re.re.re) h)
    (congrArg (fun z : CubeCover R x₁ x₂ x₃ => z.im.im.re) h) (congrArg (fun z : CubeCover R x₁ x₂ x₃ => z.im.re.im) h)
    (congrArg (fun z : CubeCover R x₁ x₂ x₃ => z.re.im.im) h)

private theorem cube_mul (a b : BidoubleCover R x₁ x₂ x₃) : toCube (a * b) = toCube a * toCube b := by
  apply qext <;> apply qext <;> apply qext <;>
    simp only [toCube, mkCube, bmul, qmul, qadd, mul_zero, zero_mul, add_zero, zero_add] <;> ring

private theorem odd_smul (a : BidoubleCover R x₁ x₂ x₃) (u : OddPart R x₁ x₂ x₃) :
    oddToCube (a • u) = toCube a * oddToCube u := by
  apply qext <;> apply qext <;> apply qext <;>
    simp only [toCube, oddToCube, mkCube, osmul, qmul, qadd, mul_zero, zero_mul, add_zero,
      zero_add] <;> ring

private theorem tau_form (z : CubeCover R x₁ x₂ x₃) :
    τ z = mkCube z.re.re.re (-z.re.re.im) (-z.re.im.re) (-z.im.re.re)
      z.im.im.re z.im.re.im z.re.im.im (-z.im.im.im) := by
  simp only [τ, σ₁, σ₂, σ₃, mkCube, neg_neg]

private theorem coord_zero (h : IsUnit (2 : R)) {r : R} (hr : -r = r) : r = 0 := by
  apply h.mul_right_inj.mp
  rw [mul_zero, two_mul, ← neg_add_cancel r, hr]

private theorem even_space (h : IsUnit (2 : R)) (z : CubeCover R x₁ x₂ x₃) :
    τ z = z ↔ ∃ a : BidoubleCover R x₁ x₂ x₃, toCube a = z := by
  constructor
  · intro hz
    rw [tau_form] at hz
    have h1 := coord_zero h (congrArg (fun v : CubeCover R x₁ x₂ x₃ => v.re.re.im) hz)
    have h2 := coord_zero h (congrArg (fun v : CubeCover R x₁ x₂ x₃ => v.re.im.re) hz)
    have h3 := coord_zero h (congrArg (fun v : CubeCover R x₁ x₂ x₃ => v.im.re.re) hz)
    have h0 := coord_zero h (congrArg (fun v : CubeCover R x₁ x₂ x₃ => v.im.im.im) hz)
    refine ⟨⟨z.re.re.re, z.im.im.re, z.im.re.im, z.re.im.im⟩, ?_⟩
    apply qext <;> apply qext <;> apply qext <;>
      simp only [toCube, mkCube, h0, h1, h2, h3]
  · rintro ⟨a, rfl⟩
    simp only [tau_form, toCube, mkCube, neg_zero]

private theorem odd_space (h : IsUnit (2 : R)) (z : CubeCover R x₁ x₂ x₃) :
    τ z = -z ↔ ∃ u : OddPart R x₁ x₂ x₃, oddToCube u = z := by
  constructor
  · intro hz
    rw [tau_form] at hz
    have h0 := coord_zero h (congrArg (fun v : CubeCover R x₁ x₂ x₃ => v.re.re.re) hz).symm
    have h1 := coord_zero h (congrArg (fun v : CubeCover R x₁ x₂ x₃ => v.im.im.re) hz).symm
    have h2 := coord_zero h (congrArg (fun v : CubeCover R x₁ x₂ x₃ => v.im.re.im) hz).symm
    have h3 := coord_zero h (congrArg (fun v : CubeCover R x₁ x₂ x₃ => v.re.im.im) hz).symm
    refine ⟨⟨z.im.im.im, z.re.re.im, z.re.im.re, z.im.re.re⟩, ?_⟩
    apply qext <;> apply qext <;> apply qext <;>
      simp only [oddToCube, mkCube, h0, h1, h2, h3]
  · rintro ⟨u, rfl⟩
    simp only [tau_form, oddToCube, mkCube, qneg, neg_zero]

private def pair (u : OddPart R x₁ x₂ x₃) : DualModule R x₁ x₂ x₃ where
  toFun := fun a => u.u0 * a.a0 + u.u1 * a.a1 + u.u2 * a.a2 + u.u3 * a.a3
  map_add' a b := by simp only [badd]; ring
  map_smul' r a := by simp only [bsmul, RingHom.id_apply, smul_eq_mul]; ring

private theorem pair_apply (u : OddPart R x₁ x₂ x₃) (a : BidoubleCover R x₁ x₂ x₃) :
    pair u a = u.u0 * a.a0 + u.u1 * a.a1 + u.u2 * a.a2 + u.u3 * a.a3 := rfl

private theorem pair_coeff (u : OddPart R x₁ x₂ x₃) (a : BidoubleCover R x₁ x₂ x₃) :
    pair u a = coeff123 (oddToCube u * toCube a) := by
  simp only [pair_apply, coeff123, oddToCube, toCube, mkCube, qmul, qadd,
    zero_mul, mul_zero, zero_add, add_zero]
  ring

private def dualInv (φ : DualModule R x₁ x₂ x₃) : OddPart R x₁ x₂ x₃ :=
  ⟨φ 1, φ (w₁ R x₁ x₂ x₃), φ (w₂ R x₁ x₂ x₃), φ (w₃ R x₁ x₂ x₃)⟩

private theorem basis_decomp (a : BidoubleCover R x₁ x₂ x₃) :
    a = a.a0 • (1 : BidoubleCover R x₁ x₂ x₃) + a.a1 • w₁ R x₁ x₂ x₃ +
      a.a2 • w₂ R x₁ x₂ x₃ + a.a3 • w₃ R x₁ x₂ x₃ := by
  apply bext <;> simp only [badd, bsmul, bone, w₁, w₂, w₃, mul_zero, mul_one,
    add_zero, zero_add]

private def dualIso : OddPart R x₁ x₂ x₃ ≃ₗ[BidoubleCover R x₁ x₂ x₃] DualModule R x₁ x₂ x₃ where
  toFun := pair
  invFun := dualInv
  left_inv u := by
    apply oext <;> simp only [dualInv, pair_apply, bone, w₁, w₂, w₃, mul_zero,
      mul_one, add_zero, zero_add]
  right_inv φ := by
    apply LinearMap.ext
    intro a
    let f : BidoubleCover R x₁ x₂ x₃ →ₗ[R] R := φ
    have h := congrArg (fun b => f b) (basis_decomp a)
    change f a = f _ at h
    simp only [map_add, LinearMap.map_smul, smul_eq_mul] at h
    change f 1 * a.a0 + f (w₁ R x₁ x₂ x₃) * a.a1 +
      f (w₂ R x₁ x₂ x₃) * a.a2 + f (w₃ R x₁ x₂ x₃) * a.a3 = f a
    rw [h]
    ring
  map_add' u v := by
    apply LinearMap.ext
    intro a
    change pair (u + v) a = pair u a + pair v a
    simp only [pair_apply, oadd]
    ring
  map_smul' a u := by
    apply LinearMap.ext
    intro b
    change pair (a • u) b = pair u (a * b)
    simp only [pair_apply, osmul, bmul]
    ring

private theorem dualIso_apply (u : OddPart R x₁ x₂ x₃) (a : BidoubleCover R x₁ x₂ x₃) : dualIso u a = pair u a := rfl

private theorem sq₁ :
    y₁ R x₁ x₂ x₃ * y₁ R x₁ x₂ x₃ = algebraMap R (CubeCover R x₁ x₂ x₃) x₁ := by
  apply qext <;> apply qext <;> apply qext <;>
    simp [y₁, cmap, mkCube, qmul, qadd]

private theorem sq₂ :
    y₂ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ = algebraMap R (CubeCover R x₁ x₂ x₃) x₂ := by
  apply qext <;> apply qext <;> apply qext <;>
    simp [y₂, cmap, mkCube, qmul, qadd]

private theorem sq₃ :
    y₃ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃ = algebraMap R (CubeCover R x₁ x₂ x₃) x₃ := by
  apply qext <;> apply qext <;> apply qext <;>
    simp [y₃, cmap, mkCube, qmul, qadd]

private theorem top_four :
    (4 : R) • (y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃) =
      oddToCube (⟨4, 0, 0, 0⟩ : OddPart R x₁ x₂ x₃) := by
  apply qext <;> apply qext <;> apply qext <;>
    simp [y₁, y₂, y₃, csmul, oddToCube, mkCube, qmul, qadd]

private theorem trace_coeff (a : BidoubleCover R x₁ x₂ x₃) :
    galoisTrace a = coeff123 (toCube a * oddToCube (⟨4, 0, 0, 0⟩ : OddPart R x₁ x₂ x₃)) := by
  simp only [galoisTrace, badd, barσ₁, barσ₂, barσ₃, coeff123, toCube, oddToCube,
    mkCube, qmul, qadd, zero_mul, mul_zero, zero_add, add_zero]
  ring

private noncomputable def unscale {d : R} (h : IsUnit d) (r : R) : R := r * ↑h.unit⁻¹

private theorem unscale_mul {d : R} (h : IsUnit d) (r : R) :
    unscale h r * d = r := by
  rw [unscale, mul_assoc, h.val_inv_mul, mul_one]

private theorem smul_top (a : BidoubleCover R x₁ x₂ x₃) (d : R) :
    a • (⟨d, 0, 0, 0⟩ : OddPart R x₁ x₂ x₃) =
      ⟨a.a0 * d, a.a1 * (x₂ * x₃ * d), a.a2 * (x₃ * x₁ * d),
        a.a3 * (x₁ * x₂ * d)⟩ := by
  apply oext <;> simp only [osmul, mul_zero, add_zero, zero_add] <;> ring

private theorem unit_of_square (y : CubeCover R x₁ x₂ x₃) {x : R}
    (hy : y * y = algebraMap R (CubeCover R x₁ x₂ x₃) x) (hx : IsUnit x) : IsUnit y := by
  apply isUnit_of_mul_isUnit_left (y := y)
  rw [hy]
  exact hx.map (algebraMap R (CubeCover R x₁ x₂ x₃))

private theorem trace_inverse (h : IsUnit (2 : R)) (h₁ : IsUnit x₁)
    (h₂ : IsUnit x₂) (h₃ : IsUnit x₃) (u : OddPart R x₁ x₂ x₃) :
    ∃! α : BidoubleCover R x₁ x₂ x₃,
      toCube α * ((4 : R) • (y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃)) =
        oddToCube u ∧ ∀ a : BidoubleCover R x₁ x₂ x₃, galoisTrace (α * a) = pair u a := by
  have h₄ : IsUnit (4 : R) := by
    convert h.mul h using 1 <;> ring
  let α : BidoubleCover R x₁ x₂ x₃ := ⟨unscale h₄ u.u0, unscale ((h₂.mul h₃).mul h₄) u.u1,
    unscale ((h₃.mul h₁).mul h₄) u.u2, unscale ((h₁.mul h₂).mul h₄) u.u3⟩
  have ht : toCube α * oddToCube (⟨4, 0, 0, 0⟩ : OddPart R x₁ x₂ x₃) = oddToCube u := by
    rw [← odd_smul, smul_top]
    have heq : (⟨α.a0 * 4, α.a1 * (x₂ * x₃ * 4), α.a2 * (x₃ * x₁ * 4),
        α.a3 * (x₁ * x₂ * 4)⟩ : OddPart R x₁ x₂ x₃) = u := by
      apply oext <;> exact unscale_mul _ _
    rw [heq]
  have hα : toCube α * ((4 : R) • (y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃)) =
      oddToCube u := by
    rw [top_four]
    exact ht
  refine ⟨α, ⟨hα, ?_⟩, ?_⟩
  · intro a
    rw [trace_coeff, cube_mul, mul_comm (toCube α) (toCube a), mul_assoc, ht,
      mul_comm (toCube a), pair_coeff]
  · intro β hβ
    have hu₁ := unit_of_square (y₁ R x₁ x₂ x₃) sq₁ h₁
    have hu₂ := unit_of_square (y₂ R x₁ x₂ x₃) sq₂ h₂
    have hu₃ := unit_of_square (y₃ R x₁ x₂ x₃) sq₃ h₃
    have hd : IsUnit ((4 : R) • (y₁ R x₁ x₂ x₃ * y₂ R x₁ x₂ x₃ * y₃ R x₁ x₂ x₃)) := by
      rw [Algebra.smul_def]
      exact (h₄.map (algebraMap R (CubeCover R x₁ x₂ x₃))).mul ((hu₁.mul hu₂).mul hu₃)
    exact cube_injective (hd.mul_left_inj.mp (hβ.1.trans hα.symm))

end OMA.Mo267415

open OMA.Mo267415 OMA.S_mo_267415

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_267415.main := by
  intro R _ x₁ x₂ x₃
  refine ⟨⟨sq₁, sq₂, sq₃, ?_⟩, ?_, ?_⟩
  · refine ⟨cubeEquiv σ₁ ?_ ?_ ?_ ?_, cubeEquiv σ₂ ?_ ?_ ?_ ?_,
      cubeEquiv σ₃ ?_ ?_ ?_ ?_, ?actions⟩
    case actions =>
      refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
        show σ₁ (y₁ R x₁ x₂ x₃) = _ from ?_,
        show σ₁ (y₂ R x₁ x₂ x₃) = _ from ?_,
        show σ₁ (y₃ R x₁ x₂ x₃) = _ from ?_,
        show σ₂ (y₁ R x₁ x₂ x₃) = _ from ?_,
        show σ₂ (y₂ R x₁ x₂ x₃) = _ from ?_,
        show σ₂ (y₃ R x₁ x₂ x₃) = _ from ?_,
        show σ₃ (y₁ R x₁ x₂ x₃) = _ from ?_,
        show σ₃ (y₂ R x₁ x₂ x₃) = _ from ?_,
        show σ₃ (y₃ R x₁ x₂ x₃) = _ from ?_⟩
      all_goals simp only [σ₁, σ₂, σ₃, y₁, y₂, y₃, qneg, mkCube, neg_zero]
    all_goals
      try unfold Function.Involutive
      intros
      apply qext <;> apply qext <;> apply qext <;>
        simp only [σ₁, σ₂, σ₃, mkCube, qmul, qadd, cmap, neg_zero, neg_neg] <;> ring
  · refine ⟨cube_injective, cube_mul, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, odd_smul,
      fun h => ⟨even_space h, odd_space h⟩⟩
    all_goals
      first
      | apply qext <;> apply qext <;> apply qext <;>
          simp [toCube, w₁, w₂, w₃, y₁, y₂, y₃, mkCube, qmul, qadd]
      | apply bext <;> simp [w₁, w₂, w₃, bmul, bsmul, bmap]
  · refine ⟨dualIso, pair_coeff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trace_inverse⟩
    all_goals
      intros
      repeat' apply And.intro
      all_goals
        simp [dualIso_apply, pair_apply, bone, w₁, w₂, w₃, oneg, oddσ₁, oddσ₂, oddσ₃,
          barσ₁, barσ₂, barσ₃] <;> ring
