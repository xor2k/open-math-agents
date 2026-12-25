import OMAStatements.S_mo_229398

open OMA.S_mo_229398

namespace OMA.P_mo_229398

/-- The Heisenberg group of order 27: triples over ZMod 3. -/
structure Heis where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3

theorem Heis.ext' {x y : Heis} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) : x = y := by
  cases x
  cases y
  cases h1
  cases h2
  cases h3
  rfl

instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

theorem Heis.mul_a (x y : Heis) : (x * y).a = x.a + y.a := rfl
theorem Heis.mul_b (x y : Heis) : (x * y).b = x.b + y.b := rfl
theorem Heis.mul_c (x y : Heis) : (x * y).c = x.c + y.c + x.a * y.b := rfl
theorem Heis.one_a : (1 : Heis).a = 0 := rfl
theorem Heis.one_b : (1 : Heis).b = 0 := rfl
theorem Heis.one_c : (1 : Heis).c = 0 := rfl
theorem Heis.inv_a (x : Heis) : x⁻¹.a = -x.a := rfl
theorem Heis.inv_b (x : Heis) : x⁻¹.b = -x.b := rfl
theorem Heis.inv_c (x : Heis) : x⁻¹.c = -x.c + x.a * x.b := rfl

instance : Group Heis :=
  Group.ofLeftAxioms
    (fun x y z => Heis.ext' (by simp only [Heis.mul_a]; ring) (by simp only [Heis.mul_b]; ring)
      (by simp only [Heis.mul_a, Heis.mul_b, Heis.mul_c]; ring))
    (fun x => Heis.ext' (by simp only [Heis.mul_a, Heis.one_a]; ring)
      (by simp only [Heis.mul_b, Heis.one_b]; ring)
      (by simp only [Heis.mul_c, Heis.one_a, Heis.one_c]; ring))
    (fun x => Heis.ext' (by simp only [Heis.mul_a, Heis.inv_a, Heis.one_a]; ring)
      (by simp only [Heis.mul_b, Heis.inv_b, Heis.one_b]; ring)
      (by simp only [Heis.mul_c, Heis.inv_a, Heis.inv_b, Heis.inv_c, Heis.one_c]; ring))

/-- The center: elements with a = b = 0. -/
def cen : Subgroup Heis where
  carrier := {g | g.a = 0 ∧ g.b = 0}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    show x.a + y.a = 0 ∧ x.b + y.b = 0
    rw [hx1, hy1, hx2, hy2, add_zero]
    exact ⟨rfl, rfl⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    show -x.a = 0 ∧ -x.b = 0
    rw [hx1, hx2, neg_zero]
    exact ⟨rfl, rfl⟩

/-- Inversion on the quotient, identity on the center. -/
def Jf (x : Heis) : Heis := ⟨-x.a, -x.b, x.c⟩

theorem Jf_invol (x : Heis) : Jf (Jf x) = x :=
  Heis.ext' (neg_neg x.a) (neg_neg x.b) rfl

def J : Heis ≃* Heis where
  toFun := Jf
  invFun := Jf
  left_inv := Jf_invol
  right_inv := Jf_invol
  map_mul' := by
    intro x y
    refine Heis.ext' ?_ ?_ ?_
    · show -(x.a + y.a) = -x.a + -y.a
      ring
    · show -(x.b + y.b) = -x.b + -y.b
      ring
    · show x.c + y.c + x.a * y.b = x.c + y.c + -x.a * -y.b
      ring

def eqv : Heis ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.a, x.b, x.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv x := rfl
  right_inv p := rfl

theorem key {E : Type} [Group E] (A : Subgroup E) (hcen : ∀ a ∈ A, ∀ g : E, a * g = g * a)
    (a b u v : E) (ha : a ∈ A) (hb : b ∈ A) :
    a * u * (b * v) * (a * u)⁻¹ * (b * v)⁻¹ = u * v * u⁻¹ * v⁻¹ := by
  calc a * u * (b * v) * (a * u)⁻¹ * (b * v)⁻¹
      = (a * (u * b * v * u⁻¹)) * a⁻¹ * v⁻¹ * b⁻¹ := by group
    _ = ((u * b * v * u⁻¹) * a) * a⁻¹ * v⁻¹ * b⁻¹ := by rw [hcen a ha (u * b * v * u⁻¹)]
    _ = u * (b * (v * u⁻¹ * v⁻¹)) * b⁻¹ := by group
    _ = u * ((v * u⁻¹ * v⁻¹) * b) * b⁻¹ := by rw [hcen b hb (v * u⁻¹ * v⁻¹)]
    _ = u * v * u⁻¹ * v⁻¹ := by group

theorem part1 : ∀ (E : Type) [Group E] (A : Subgroup E) (J : E ≃* E),
    (∀ a ∈ A, ∀ g : E, a * g = g * a) →
    (∀ x y : E, x * y * x⁻¹ * y⁻¹ ∈ A) →
    (∀ x : E, J x * x ∈ A) →
    (∀ a ∈ A, J a = a⁻¹) →
    (∀ a ∈ A, a * a = 1 → a = 1) →
    ∀ x y : E, x * y = y * x := by
  intro E _ A J hcen hcomm hinv hJA h2 x y
  obtain ⟨c, hcdef⟩ : ∃ c : E, c = x * y * x⁻¹ * y⁻¹ := ⟨_, rfl⟩
  have hc : c ∈ A := by rw [hcdef]; exact hcomm x y
  have e1 : J x = (J x * x) * x⁻¹ := by group
  have e2 : J y = (J y * y) * y⁻¹ := by group
  have hJc : J c = x⁻¹ * y⁻¹ * x⁻¹⁻¹ * y⁻¹⁻¹ := by
    calc J c = J x * J y * (J x)⁻¹ * (J y)⁻¹ := by
          rw [hcdef, map_mul, map_mul, map_mul, map_inv, map_inv]
      _ = (J x * x) * x⁻¹ * ((J y * y) * y⁻¹) * ((J x * x) * x⁻¹)⁻¹ * ((J y * y) * y⁻¹)⁻¹ := by
          rw [← e1, ← e2]
      _ = x⁻¹ * y⁻¹ * x⁻¹⁻¹ * y⁻¹⁻¹ := key A hcen _ _ _ _ (hinv x) (hinv y)
  have hxy : x * y = c * (y * x) := by rw [hcdef]; group
  have h' : x⁻¹ * y⁻¹ * x⁻¹⁻¹ * y⁻¹⁻¹ = c := by
    calc x⁻¹ * y⁻¹ * x⁻¹⁻¹ * y⁻¹⁻¹ = x⁻¹ * y⁻¹ * (x * y) := by group
      _ = x⁻¹ * y⁻¹ * (c * (y * x)) := by rw [hxy]
      _ = x⁻¹ * y⁻¹ * ((y * x) * c) := by rw [hcen c hc (y * x)]
      _ = c := by group
  have hfix : J c = c := hJc.trans h'
  have hcc : c * c = 1 := by
    have h3 : c⁻¹ = c := (hJA c hc).symm.trans hfix
    calc c * c = c * c⁻¹ := by rw [h3]
      _ = 1 := mul_inv_cancel c
  have hc1 : c = 1 := h2 c hc hcc
  calc x * y = c * (y * x) := hxy
    _ = y * x := by rw [hc1, one_mul]

theorem part2 : ∃ (E : Type) (_ : Group E) (A : Subgroup E) (J : E ≃* E),
    Nat.card E = 27 ∧
    (∀ a ∈ A, ∀ g : E, a * g = g * a) ∧
    (∀ x y : E, x * y * x⁻¹ * y⁻¹ ∈ A) ∧
    (∀ x : E, J x * x ∈ A) ∧
    (∀ a ∈ A, J a = a) ∧
    (∀ a ∈ A, a * a = 1 → a = 1) ∧
    ∃ x y : E, x * y ≠ y * x := by
  refine ⟨Heis, inferInstance, cen, J, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  · rintro x ⟨hxa, hxb⟩ g
    refine Heis.ext' ?_ ?_ ?_
    · rw [Heis.mul_a, Heis.mul_a]; ring
    · rw [Heis.mul_b, Heis.mul_b]; ring
    · rw [Heis.mul_c, Heis.mul_c, hxa, hxb]; ring
  · intro x y
    show _ ∧ _
    refine ⟨?_, ?_⟩
    · show x.a + y.a + -x.a + -y.a = 0
      ring
    · show x.b + y.b + -x.b + -y.b = 0
      ring
  · intro x
    show _ ∧ _
    refine ⟨?_, ?_⟩
    · show -x.a + x.a = 0
      ring
    · show -x.b + x.b = 0
      ring
  · rintro x ⟨hxa, hxb⟩
    refine Heis.ext' ?_ ?_ rfl
    · show -x.a = x.a
      rw [hxa, neg_zero]
    · show -x.b = x.b
      rw [hxb, neg_zero]
  · rintro x ⟨hxa, hxb⟩ hxx
    have hc2 : x.c + x.c = 0 := by
      have := congrArg Heis.c hxx
      rw [Heis.mul_c, hxa, zero_mul, add_zero] at this
      exact this
    have t : ∀ t : ZMod 3, t + t = 0 → t = 0 := by decide
    exact Heis.ext' hxa hxb (t _ hc2)
  · refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ?_⟩
    intro h
    have h3 := congrArg Heis.c h
    rw [Heis.mul_c, Heis.mul_c] at h3
    revert h3
    decide

end OMA.P_mo_229398

theorem OMA.solution : type_of% @OMA.S_mo_229398.main :=
  ⟨OMA.P_mo_229398.part1, OMA.P_mo_229398.part2⟩
