import OMAStatements.S_mo_167844

/-!
Proof that `ℕ → ℚ × ZMod 2` is a non-surjective commutative semiring epimorphism
whose codomain has zero divisors, and that every epimorphism in `CommRingCat`
remains an epimorphism in `CommSemiRingCat`.
-/

namespace OMA167844

open CategoryTheory

private lemma add_inv_unique {M : Type*} [AddCommMonoid M] {a b c : M}
    (ha : a + c = 0) (hb : b + c = 0) : a = b := by
  calc
    a = a + (b + c) := by rw [hb, add_zero]
    _ = (a + c) + b := by ac_rfl
    _ = b := by rw [ha, zero_add]

private structure WithNeg {S : Type} (m : S) where
  val : S

private lemma WithNeg.ext {S : Type} {m : S} {a b : WithNeg m} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private instance {S : Type} {m : S} [Add S] : Add (WithNeg m) := ⟨fun a b => ⟨a.val + b.val⟩⟩
private instance {S : Type} {m : S} [Zero S] : Zero (WithNeg m) := ⟨⟨0⟩⟩
private instance {S : Type} {m : S} [Mul S] : Mul (WithNeg m) := ⟨fun a b => ⟨a.val * b.val⟩⟩
private instance {S : Type} {m : S} [One S] : One (WithNeg m) := ⟨⟨1⟩⟩
private instance {S : Type} {m : S} [SMul ℕ S] : SMul ℕ (WithNeg m) := ⟨fun n a => ⟨n • a.val⟩⟩
private instance {S : Type} {m : S} [Pow S ℕ] : Pow (WithNeg m) ℕ := ⟨fun a n => ⟨a.val ^ n⟩⟩
private instance {S : Type} {m : S} [NatCast S] : NatCast (WithNeg m) := ⟨fun n => ⟨(n : S)⟩⟩
private instance {S : Type} {m : S} [Mul S] : Neg (WithNeg m) := ⟨fun a => ⟨m * a.val⟩⟩
private instance {S : Type} {m : S} [Add S] [Mul S] : Sub (WithNeg m) :=
  ⟨fun a b => ⟨a.val + m * b.val⟩⟩

private instance {S : Type} {m : S} [CommSemiring S] : CommSemiring (WithNeg m) where
  add_assoc a b c := WithNeg.ext (add_assoc a.val b.val c.val)
  zero_add a := WithNeg.ext (zero_add a.val)
  add_zero a := WithNeg.ext (add_zero a.val)
  add_comm a b := WithNeg.ext (add_comm a.val b.val)
  nsmul n a := n • a
  nsmul_zero a := WithNeg.ext (zero_nsmul a.val)
  nsmul_succ n a := WithNeg.ext (succ_nsmul a.val n)
  left_distrib a b c := WithNeg.ext (mul_add a.val b.val c.val)
  right_distrib a b c := WithNeg.ext (add_mul a.val b.val c.val)
  zero_mul a := WithNeg.ext (zero_mul a.val)
  mul_zero a := WithNeg.ext (mul_zero a.val)
  mul_assoc a b c := WithNeg.ext (mul_assoc a.val b.val c.val)
  one_mul a := WithNeg.ext (one_mul a.val)
  mul_one a := WithNeg.ext (mul_one a.val)
  npow n a := a ^ n
  npow_zero a := WithNeg.ext (pow_zero a.val)
  npow_succ n a := WithNeg.ext (pow_succ a.val n)
  natCast_zero := WithNeg.ext Nat.cast_zero
  natCast_succ n := WithNeg.ext (Nat.cast_succ n)
  mul_comm a b := WithNeg.ext (mul_comm a.val b.val)

private lemma nat_cast_epi_q_zmod2 :
    CategoryTheory.Epi (CommSemiRingCat.ofHom (Nat.castRingHom (ℚ × ZMod 2))) := by
  refine CategoryTheory.Epi.mk fun {S} g h hgh => ?_
  apply CommSemiRingCat.hom_ext
  ext p
  let g' : (ℚ × ZMod 2) →+* S := g.hom
  let h' : (ℚ × ZMod 2) →+* S := h.hom
  change g' p = h' p
  let e1 : ℚ × ZMod 2 := (1, 0)
  let e2 : ℚ × ZMod 2 := (0, 1)
  let half : ℚ × ZMod 2 := (1 / 2, 0)
  have he2_add : e2 + e2 = 0 := by
    ext
    · simp [e2]
    · decide
  have hhalf_add : half + half = e1 := by
    ext
    · norm_num [half, e1]
    · simp [half, e1]
  have he1_add_e2 : e1 + e2 = 1 := by
    ext <;> simp [e1, e2]
  have he1_mul_e2 : e1 * e2 = 0 := by
    ext <;> simp [e1, e2]
  set x : S := g' e2
  set y : S := h' e2
  set u : S := g' half
  set v : S := h' half
  have hx2 : x + x = 0 := by
    calc
      x + x = g' (e2 + e2) := by rw [← map_add]
      _ = 0 := by rw [he2_add, map_zero]
  have hy2 : y + y = 0 := by
    calc
      y + y = h' (e2 + e2) := by rw [← map_add]
      _ = 0 := by rw [he2_add, map_zero]
  have hux : u + u + x = 1 := by
    calc
      u + u + x = g' (half + half + e2) := by simp only [u, x, map_add]
      _ = g' (e1 + e2) := by rw [hhalf_add]
      _ = g' 1 := by rw [he1_add_e2]
      _ = 1 := map_one g'
  have hvy : v + v + y = 1 := by
    calc
      v + v + y = h' (half + half + e2) := by simp only [v, y, map_add]
      _ = h' (e1 + e2) := by rw [hhalf_add]
      _ = h' 1 := by rw [he1_add_e2]
      _ = 1 := map_one h'
  have hge1x : g' e1 * x = 0 := by
    calc
      g' e1 * x = g' (e1 * e2) := by rw [← map_mul]
      _ = 0 := by rw [he1_mul_e2, map_zero]
  have hhe1y : h' e1 * y = 0 := by
    calc
      h' e1 * y = h' (e1 * e2) := by rw [← map_mul]
      _ = 0 := by rw [he1_mul_e2, map_zero]
  have hxy : x = y := by
    have hx_eq : x = x * y := by
      calc
        x = x * 1 := (mul_one x).symm
        _ = x * (v + v + y) := by rw [hvy]
        _ = (x + x) * v + x * y := by ring
        _ = 0 * v + x * y := by rw [hx2]
        _ = x * y := by simp
    have hy_eq : y = x * y := by
      calc
        y = y * 1 := (mul_one y).symm
        _ = y * (u + u + x) := by rw [hux]
        _ = (y + y) * u + y * x := by ring
        _ = 0 * u + y * x := by rw [hy2]
        _ = x * y := by simp [mul_comm]
    exact hx_eq.trans hy_eq.symm
  have he1 : g' e1 = h' e1 := by
    have h1 : g' e1 = g' e1 * h' e1 := by
      calc
        g' e1 = g' e1 * 1 := (mul_one _).symm
        _ = g' e1 * h' (e1 + e2) := by rw [he1_add_e2, map_one]
        _ = g' e1 * (h' e1 + y) := by rw [map_add]
        _ = g' e1 * h' e1 + g' e1 * y := by ring
        _ = g' e1 * h' e1 + g' e1 * x := by rw [← hxy]
        _ = g' e1 * h' e1 := by rw [hge1x, add_zero]
    have h2 : h' e1 = g' e1 * h' e1 := by
      calc
        h' e1 = h' e1 * 1 := (mul_one _).symm
        _ = h' e1 * g' (e1 + e2) := by rw [he1_add_e2, map_one]
        _ = h' e1 * (g' e1 + x) := by rw [map_add]
        _ = g' e1 * h' e1 + h' e1 * x := by ring
        _ = g' e1 * h' e1 + h' e1 * y := by rw [hxy]
        _ = g' e1 * h' e1 := by rw [hhe1y, add_zero]
    exact h1.trans h2.symm
  have hnat : ∀ n : ℕ, g' ((n : ℚ), 0) = h' ((n : ℚ), 0) := by
    intro n
    have hn : ((n : ℚ), (0 : ZMod 2)) = (n : ℚ × ZMod 2) * e1 := by
      ext <;> simp [e1]
    rw [hn, map_mul, map_mul, map_natCast, map_natCast, he1]
  have hint : ∀ z : ℤ, g' ((z : ℚ), 0) = h' ((z : ℚ), 0) := by
    intro z
    cases z with
    | ofNat n =>
      simpa using hnat n
    | negSucc n =>
      have hsum : ((Int.negSucc n : ℚ), (0 : ZMod 2)) + (((n + 1 : ℕ) : ℚ), 0) = 0 := by
        ext
        · simp [Int.negSucc_eq]
        · simp
      have ha : g' ((Int.negSucc n : ℚ), 0) + g' (((n + 1 : ℕ) : ℚ), 0) = 0 := by
        rw [← map_add, hsum, map_zero]
      have hb : h' ((Int.negSucc n : ℚ), 0) + g' (((n + 1 : ℕ) : ℚ), 0) = 0 := by
        rw [hnat (n + 1), ← map_add, hsum, map_zero]
      exact add_inv_unique ha hb
  have hinv : ∀ d : ℕ, d ≠ 0 → g' ((d : ℚ)⁻¹, 0) = h' ((d : ℚ)⁻¹, 0) := by
    intro d hd
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hmul_e1 : ∀ q : ℚ, (q, (0 : ZMod 2)) * e1 = (q, 0) := by
      intro q; ext <;> simp [e1]
    have hmul_inv : ((d : ℚ), (0 : ZMod 2)) * ((d : ℚ)⁻¹, 0) = e1 := by
      ext
      · simp [e1, mul_inv_cancel₀ hdq]
      · simp [e1]
    set a : S := g' ((d : ℚ)⁻¹, 0)
    set b : S := h' ((d : ℚ)⁻¹, 0)
    have hae1 : a * g' e1 = a := by
      calc
        a * g' e1 = g' (((d : ℚ)⁻¹, 0) * e1) := (map_mul g' _ _).symm
        _ = a := by rw [hmul_e1]
    have hbe1 : g' e1 * b = b := by
      calc
        g' e1 * b = h' e1 * b := by rw [he1]
        _ = h' (e1 * ((d : ℚ)⁻¹, 0)) := (map_mul h' _ _).symm
        _ = b := by rw [mul_comm e1, hmul_e1]
    have hDa : g' ((d : ℚ), 0) * a = g' e1 := by
      rw [← map_mul, hmul_inv]
    have hDb : g' ((d : ℚ), 0) * b = g' e1 := by
      rw [hnat d, ← map_mul, hmul_inv, he1]
    calc
      a = a * g' e1 := hae1.symm
      _ = a * (g' ((d : ℚ), 0) * b) := by rw [hDb]
      _ = (g' ((d : ℚ), 0) * a) * b := by ring
      _ = g' e1 * b := by rw [hDa]
      _ = b := hbe1
  have hrat : ∀ q : ℚ, g' (q, 0) = h' (q, 0) := by
    intro q
    have hq : (q, (0 : ZMod 2)) = ((q.num : ℚ), 0) * ((q.den : ℚ)⁻¹, 0) := by
      ext
      · change q = (q.num : ℚ) * (q.den : ℚ)⁻¹
        rw [← div_eq_mul_inv]
        exact (Rat.num_div_den q).symm
      · simp
    rw [hq, map_mul, map_mul, hint q.num, hinv q.den q.den_nz]
  rcases p with ⟨q, r⟩
  have hp : (q, r) = (q, (0 : ZMod 2)) + (0, r) := by
    ext <;> simp
  rw [hp, map_add, map_add, hrat q]
  congr 1
  have hr : r = 0 ∨ r = 1 := by
    fin_cases r
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hr with rfl | rfl
  · simp [show ((0 : ℚ), (0 : ZMod 2)) = 0 from rfl]
  · exact hxy

private lemma ring_epi_to_semiring_epi :
    ∀ (A B : CommRingCat.{0}) (f : A ⟶ B),
      CategoryTheory.Epi f →
        CategoryTheory.Epi ((CategoryTheory.forget₂ CommRingCat CommSemiRingCat).map f) := by
  intro A B f hf
  refine CategoryTheory.Epi.mk fun {S} g h hgh => ?_
  let m : S := g.hom (-1 : B)
  have hm : (1 : S) + m = 0 := by
    calc
      (1 : S) + m = g.hom (1 : B) + g.hom (-1 : B) := by rw [map_one]
      _ = g.hom ((1 : B) + (-1 : B)) := (map_add g.hom _ _).symm
      _ = g.hom 0 := by rw [add_neg_cancel]
      _ = 0 := map_zero g.hom
  let : CommRing (WithNeg m) :=
    { (inferInstance : CommSemiring (WithNeg m)) with
      neg := Neg.neg
      sub := Sub.sub
      sub_eq_add_neg := fun _ _ => rfl
      zsmul := zsmulRec
      neg_add_cancel := fun a => WithNeg.ext (by
        change m * a.val + a.val = 0
        calc
          m * a.val + a.val = (1 + m) * a.val := by ring
          _ = 0 * a.val := by rw [hm]
          _ = 0 := zero_mul a.val) }
  let g' : B ⟶ CommRingCat.of (WithNeg m) := CommRingCat.ofHom
    { toFun := fun b => ⟨g.hom b⟩
      map_one' := by change (⟨g.hom 1⟩ : WithNeg m) = ⟨1⟩; simp [map_one]
      map_mul' := fun x y => by
        change (⟨g.hom (x * y)⟩ : WithNeg m) = ⟨g.hom x * g.hom y⟩
        simp [map_mul]
      map_zero' := by change (⟨g.hom 0⟩ : WithNeg m) = ⟨0⟩; simp [map_zero]
      map_add' := fun x y => by
        change (⟨g.hom (x + y)⟩ : WithNeg m) = ⟨g.hom x + g.hom y⟩
        simp [map_add] }
  let h' : B ⟶ CommRingCat.of (WithNeg m) := CommRingCat.ofHom
    { toFun := fun b => ⟨h.hom b⟩
      map_one' := by change (⟨h.hom 1⟩ : WithNeg m) = ⟨1⟩; simp [map_one]
      map_mul' := fun x y => by
        change (⟨h.hom (x * y)⟩ : WithNeg m) = ⟨h.hom x * h.hom y⟩
        simp [map_mul]
      map_zero' := by change (⟨h.hom 0⟩ : WithNeg m) = ⟨0⟩; simp [map_zero]
      map_add' := fun x y => by
        change (⟨h.hom (x + y)⟩ : WithNeg m) = ⟨h.hom x + h.hom y⟩
        simp [map_add] }
  have hcomp : f ≫ g' = f ≫ h' := by
    apply CommRingCat.hom_ext
    ext a
    have ha := congrArg (fun φ => φ.hom a) hgh
    exact congrArg WithNeg.mk ha
  have hgh' : g' = h' := (CategoryTheory.cancel_epi f).mp hcomp
  apply CommSemiRingCat.hom_ext
  ext b
  exact congrArg (fun φ => (φ.hom b).val) hgh'

end OMA167844

theorem OMA.solution : type_of% @OMA.S_mo_167844.main := by
  refine ⟨OMA167844.nat_cast_epi_q_zmod2, ?_, ?_, OMA167844.ring_epi_to_semiring_epi⟩
  · intro hsurj
    rcases hsurj (1 / 2, 0) with ⟨n, hn⟩
    have hq : (n : ℚ) = 1 / 2 := congrArg Prod.fst hn
    have h2 : ((2 * n : ℕ) : ℚ) = (1 : ℕ) := by
      push_cast
      linarith
    have hnat : 2 * n = 1 := Nat.cast_injective h2
    omega
  · refine ⟨(1, 0), (0, 1), ?_, ?_, ?_⟩
    · simp
    · simp
    · ext <;> simp
