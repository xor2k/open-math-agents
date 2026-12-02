import OMAStatements.S_mo_385780

namespace OMA.P_mo_385780

private abbrev Coords (k : Type) := k × k × k × k × k

/-- The coordinates are the coefficients of `1, x, y, u, v`.
The radical products are `y² = u`, `xy = v`, and `yx = tv`. -/
private def R {k : Type} (_ : k) := Coords k

namespace R

variable {k : Type} {t : k}

private def pack (a x y u v : k) : R t := (a, x, y, u, v)

private def a (r : R t) : k := (show Coords k from r).1
private def x (r : R t) : k := (show Coords k from r).2.1
private def y (r : R t) : k := (show Coords k from r).2.2.1
private def u (r : R t) : k := (show Coords k from r).2.2.2.1
private def v (r : R t) : k := (show Coords k from r).2.2.2.2

@[simp] private theorem a_pack (a x y u v : k) :
    (pack (t := t) a x y u v).a = a := rfl
@[simp] private theorem x_pack (a x y u v : k) :
    (pack (t := t) a x y u v).x = x := rfl
@[simp] private theorem y_pack (a x y u v : k) :
    (pack (t := t) a x y u v).y = y := rfl
@[simp] private theorem u_pack (a x y u v : k) :
    (pack (t := t) a x y u v).u = u := rfl
@[simp] private theorem v_pack (a x y u v : k) :
    (pack (t := t) a x y u v).v = v := rfl

private theorem ext {r s : R t} (ha : r.a = s.a) (hx : r.x = s.x) (hy : r.y = s.y)
    (hu : r.u = s.u) (hv : r.v = s.v) : r = s :=
  Prod.ext ha (Prod.ext hx (Prod.ext hy (Prod.ext hu hv)))

variable [Field k]

instance : AddCommGroup (R t) := inferInstanceAs (AddCommGroup (Coords k))

@[simp] private theorem a_add (r s : R t) :
    (r + s).a = r.a + s.a := rfl
@[simp] private theorem x_add (r s : R t) :
    (r + s).x = r.x + s.x := rfl
@[simp] private theorem y_add (r s : R t) :
    (r + s).y = r.y + s.y := rfl
@[simp] private theorem u_add (r s : R t) :
    (r + s).u = r.u + s.u := rfl
@[simp] private theorem v_add (r s : R t) :
    (r + s).v = r.v + s.v := rfl

private def scalar (a : k) : R t := pack a 0 0 0 0

private def product (r s : R t) : R t :=
  pack (r.a * s.a)
    (r.a * s.x + r.x * s.a)
    (r.a * s.y + r.y * s.a)
    (r.a * s.u + r.u * s.a + r.y * s.y)
    (r.a * s.v + r.v * s.a + r.x * s.y + t * r.y * s.x)

instance : Ring (R t) where
  __ := (inferInstance : AddCommGroup (R t))
  one := scalar 1
  mul := product
  mul_assoc r s w := by
    change product (product r s) w = product r (product s w)
    apply ext <;> simp [product] <;> ring
  one_mul r := by
    change product (scalar 1) r = r
    apply ext <;> simp [product, scalar]
  mul_one r := by
    change product r (scalar 1) = r
    apply ext <;> simp [product, scalar]
  zero_mul r := by
    change product (pack 0 0 0 0 0) r = pack 0 0 0 0 0
    apply ext <;> simp [product]
  mul_zero r := by
    change product r (pack 0 0 0 0 0) = pack 0 0 0 0 0
    apply ext <;> simp [product]
  left_distrib r s w := by
    change product r (s + w) = product r s + product r w
    apply ext <;> simp [product] <;> ring
  right_distrib r s w := by
    change product (r + s) w = product r w + product s w
    apply ext <;> simp [product] <;> ring

private theorem mul_def (r s : R t) : r * s = product r s := rfl

private theorem zero_def : (0 : R t) = pack 0 0 0 0 0 := rfl

@[simp] private theorem a_mul (r s : R t) : (r * s).a = r.a * s.a := rfl

@[simp] private theorem a_zero : (0 : R t).a = 0 := rfl

@[simp] private theorem a_one : (1 : R t).a = 1 := rfl

@[simp] private theorem a_scalar (z : k) : (scalar (t := t) z).a = z := rfl

private def scalarHom : k →+* R t where
  toFun := scalar
  map_one' := rfl
  map_zero' := rfl
  map_add' z w := by apply ext <;> simp [scalar]
  map_mul' z w := by apply ext <;> simp [mul_def, product, scalar]

private theorem scalar_commutes (z : k) (r : R t) :
    scalar z * r = r * scalar z := by
  apply ext <;> simp [mul_def, product, scalar, mul_comm]

private theorem square_zero_coords {r : R t} (h : r * r = 0) :
    r.a = 0 ∧ r.y = 0 := by
  have ha : r.a = 0 := by
    simpa only [a_mul, a_zero, mul_self_eq_zero] using congrArg a h
  have hy : r.y * r.y = 0 := by
    simpa [mul_def, product, ha, zero_def] using congrArg u h
  exact ⟨ha, mul_self_eq_zero.mp hy⟩

private theorem commute_square_zero {r s : R t} (hr : r.a = 0) (hs : s.a = 0)
    (hy : s.y = 0) : r * s = scalar t * (s * r) := by
  apply ext <;> simp [mul_def, product, hr, hs, hy, scalar]
  ring

private theorem square [CharP k 2] (r : R t) :
    r * r = pack (r.a * r.a) 0 0 (r.y * r.y) (r.x * r.y + t * r.y * r.x) := by
  have h (w : k) : w + w = 0 := by
    rw [← two_mul, show (2 : k) = 0 from CharP.cast_eq_zero k 2, zero_mul]
  apply ext <;> simp [mul_def, product, mul_comm r.x r.a, mul_comm r.y r.a,
    mul_comm r.u r.a, mul_comm r.v r.a, h]

private theorem fourth [CharP k 2] (r : R t) : r ^ 4 = scalar (r.a ^ 4) := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two, pow_two, square, square]
  have h : r.a * r.a * (r.a * r.a) = r.a ^ 4 := by ring
  simp [scalar, h]

private def anti (f : R t ≃+* (R t)ᵐᵒᵖ) (r : R t) : R t := (f r).unop

private theorem anti_mul (f : R t ≃+* (R t)ᵐᵒᵖ) (r s : R t) :
    anti f (r * s) = anti f s * anti f r := by
  simp only [anti, map_mul, MulOpposite.unop_mul]

private theorem anti_pow (f : R t ≃+* (R t)ᵐᵒᵖ) (r : R t) (n : ℕ) :
    anti f (r ^ n) = anti f r ^ n := by
  simp only [anti, map_pow, MulOpposite.unop_pow]

private theorem anti_zero (f : R t ≃+* (R t)ᵐᵒᵖ) : anti f 0 = 0 := by simp [anti]

private theorem anti_injective (f : R t ≃+* (R t)ᵐᵒᵖ) : Function.Injective (anti f) :=
  MulOpposite.unop_injective.comp f.injective

private def transform (e : k ≃+* k) (r : R t) : R t :=
  pack (e r.a) (e r.x) (e r.y) (e r.u) (t * e r.v)

private def selfOpposite (e : k ≃+* k) (h : t * e t = 1) : R t ≃+* (R t)ᵐᵒᵖ where
  toFun r := MulOpposite.op (transform e r)
  invFun z :=
    let r := z.unop
    pack (e.symm r.a) (e.symm r.x) (e.symm r.y) (e.symm r.u)
      (e.symm (e t * r.v))
  left_inv r := by
    change pack _ _ _ _ _ = r
    apply ext <;> simp [transform, ← mul_assoc, mul_comm (e t) t, h]
  right_inv z := by
    apply MulOpposite.unop_injective
    change transform e (pack _ _ _ _ _) = z.unop
    apply ext <;> simp [transform, ← mul_assoc, h]
  map_add' r s := by
    apply MulOpposite.unop_injective
    change transform e (r + s) = transform e r + transform e s
    apply ext <;> simp [transform, map_add, mul_add]
  map_mul' r s := by
    apply MulOpposite.unop_injective
    change transform e (r * s) = transform e s * transform e r
    apply ext
    case hv =>
      simp [transform, mul_def, product, map_add, map_mul]
      linear_combination h * (e r.y * e s.x)
    all_goals
      simp [transform, mul_def, product, map_add, map_mul]
      ring

/-- A multiplication-reversing map cannot fix the distinguished scalar. -/
private theorem anti_moves_scalar [CharP k 2] {t : k} (ht : t ^ 2 ≠ 1)
    (f : R t ≃+* (R t)ᵐᵒᵖ) : anti f (scalar t) ≠ scalar t := by
  intro hf
  let x₀ : R t := pack 0 1 0 0 0
  let y₀ : R t := pack 0 0 1 0 0
  have hx : x₀ * x₀ = 0 := by simp [x₀, mul_def, product, zero_def]
  have hy : y₀ ^ 4 = 0 := by simp [fourth, y₀, scalar, zero_def]
  have hx' : anti f x₀ * anti f x₀ = 0 := by rw [← anti_mul, hx, anti_zero]
  have hy' : anti f y₀ ^ 4 = 0 := by rw [← anti_pow, hy, anti_zero]
  obtain ⟨hxa, hxy⟩ := square_zero_coords hx'
  have hya : (anti f y₀).a = 0 := by
    rw [fourth] at hy'
    exact (pow_eq_zero_iff (by decide)).mp (congrArg a hy')
  have hcomm := commute_square_zero (r := y₀) (s := x₀) rfl rfl rfl
  have hanti := commute_square_zero hya hxa hxy
  have h : anti f y₀ * anti f x₀ = scalar (t * t) * (anti f y₀ * anti f x₀) := by
    calc
      anti f y₀ * anti f x₀ = scalar t * (anti f x₀ * anti f y₀) := hanti
      _ = scalar t * ((anti f y₀ * anti f x₀) * scalar t) := by
        rw [← anti_mul f y₀ x₀, hcomm, anti_mul, anti_mul, hf]
      _ = scalar (t * t) * (anti f y₀ * anti f x₀) := by
        rw [← scalar_commutes t (anti f y₀ * anti f x₀), ← mul_assoc]
        change (scalarHom t * scalarHom t) * _ = scalarHom (t * t) * _
        rw [map_mul]
  have hunit : IsUnit ((scalarHom : k →+* R t) (1 - t * t)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (by simpa only [pow_two, ne_comm] using ht))).map
      scalarHom
  have hz : anti f y₀ * anti f x₀ = 0 := hunit.mul_right_eq_zero.mp (by
    rw [map_sub, sub_mul, map_one, one_mul]
    exact sub_eq_zero.mpr h)
  have hzero : x₀ * y₀ = 0 := (anti_injective f) (by rw [anti_mul, hz, anti_zero])
  have hone : (1 : k) = 0 := by
    simpa [x₀, y₀, mul_def, product, zero_def] using congrArg v hzero
  exact one_ne_zero hone

end R

noncomputable section

private abbrev K := GaloisField 2 4

local instance : Fintype K := Fintype.ofFinite K

private theorem card_K : Fintype.card K = 16 := by
  simpa [Nat.card_eq_fintype_card] using (GaloisField.card 2 4 (by decide))

private theorem pow_sixteen_K (z : K) : z ^ 16 = z := by
  simpa only [card_K] using FiniteField.pow_card z

private theorem exists_cube_root : ∃ t : K, t ≠ 1 ∧ t ^ 3 = 1 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : 3 ∣ Fintype.card Kˣ := by rw [Fintype.card_units, card_K]; decide
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card 3 hd
  refine ⟨(z : K), ?_, ?_⟩
  · intro he
    have he' : z = 1 := Units.val_injective he
    simp [he'] at hz
  · exact congrArg (fun w : Kˣ => (w : K)) (hz ▸ pow_orderOf_eq_one z : z ^ 3 = 1)

private def frob : K ≃ₐ[ZMod 2] K := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K

private theorem frob_apply (a : K) : frob a = a ^ 2 := by
  change FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K a = _
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

/-- An involution of the field fixes every cube root of unity. -/
private theorem involutive_fixes (e : K ≃+* K) (he : Function.Involutive e)
    {t : K} (ht : t ^ 3 = 1) : e t = t := by
  let e' : K ≃ₐ[ZMod 2] K :=
    { e with
      commutes' := fun a =>
        DFunLike.congr_fun
          (Subsingleton.elim (e.toRingHom.comp (algebraMap (ZMod 2) K))
            (algebraMap (ZMod 2) K)) a }
  have e'_sq : e' ^ 2 = 1 := by
    ext a
    rw [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply]
    exact he a
  have hrank : Module.finrank (ZMod 2) K = 4 := GaloisField.finrank 2 (by decide)
  have hfrob : orderOf frob = 4 :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod 2) K).trans hrank
  obtain ⟨i, hi⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod 2) K).2 e'
  change frob ^ i.val = e' at hi
  have hp : frob ^ (i.val * 2) = 1 := by rw [pow_mul, hi, e'_sq]
  have hdiv : 4 ∣ i.val * 2 := by
    simpa only [hfrob] using (orderOf_dvd_iff_pow_eq_one.mpr hp)
  have hil : i.val < 4 := i.isLt.trans_le hrank.le
  have hic : i.val = 0 ∨ i.val = 2 := by omega
  change e' t = t
  rcases hic with h | h
  · rw [← hi, h, pow_zero, AlgEquiv.one_apply]
  · rw [← hi, h, pow_two, AlgEquiv.mul_apply, frob_apply, frob_apply, ← pow_mul]
    change t ^ (3 + 1) = t
    rw [pow_succ, ht, one_mul]

namespace R

private theorem sixteenth {t : K} (r : R t) : r ^ 16 = scalar r.a := by
  change r ^ (4 * 4) = _
  rw [pow_mul, fourth r]
  change ((scalarHom : K →+* R t) (r.a ^ 4)) ^ 4 = scalarHom r.a
  rw [← map_pow, ← pow_mul, pow_sixteen_K]

private def oppResidue {t : K} : (R t)ᵐᵒᵖ →+* K where
  toFun r := r.unop.a
  map_zero' := a_zero
  map_one' := a_one
  map_add' r s := by simp only [MulOpposite.unop_add, a_add]
  map_mul' r s := by simp only [MulOpposite.unop_mul, a_mul, mul_comm]

private def scalarAction {t : K} (f : R t ≃+* (R t)ᵐᵒᵖ) : K →+* K :=
  oppResidue.comp (f.toRingHom.comp scalarHom)

/-- The scalars are exactly the elements fixed by the sixteenth power map. -/
private theorem anti_scalar {t : K} (f : R t ≃+* (R t)ᵐᵒᵖ) (z : K) :
    anti f (scalar z) = scalar (scalarAction f z) := by
  calc
    anti f (scalar z) = anti f ((scalar z) ^ 16) := by rw [sixteenth, a_scalar]
    _ = anti f (scalar z) ^ 16 := anti_pow f _ _
    _ = scalar (scalarAction f z) := sixteenth _

private theorem scalarAction_involutive {t : K} (f : R t ≃+* (R t)ᵐᵒᵖ)
    (hf : Function.Involutive (anti f)) : Function.Involutive (scalarAction f) := by
  intro z
  have h : anti f (anti f (scalar z)) = scalar z := hf (scalar z)
  simpa only [anti_scalar, a_scalar] using congrArg a h

end R

private theorem example_exists : type_of% @OMA.S_mo_385780.main := by
  obtain ⟨t, ht, ht3⟩ := exists_cube_root
  have ht2 : t ^ 2 ≠ 1 := by
    intro h
    apply ht
    simpa only [show (3 : ℕ) = 2 + 1 by decide, pow_succ, h, one_mul] using ht3
  refine ⟨R t, inferInstance, ⟨R.selfOpposite frob.toRingEquiv ?_⟩, ?_⟩
  · change t * frob t = 1
    rw [frob_apply, ← pow_succ']
    exact ht3
  · rintro ⟨f, hf⟩
    have hi := R.scalarAction_involutive f hf
    let e := RingEquiv.ofBijective (R.scalarAction f) hi.bijective
    have hfix : R.scalarAction f t = t := involutive_fixes e hi ht3
    exact R.anti_moves_scalar ht2 f ((R.anti_scalar f t).trans (congrArg R.scalar hfix))

end

end OMA.P_mo_385780

theorem OMA.solution : type_of% @OMA.S_mo_385780.main := OMA.P_mo_385780.example_exists
