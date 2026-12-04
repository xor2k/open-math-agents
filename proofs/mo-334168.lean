import OMAStatements.S_mo_334168

/-!
The quantum torus has a basis indexed by ℤ², with the product of two basis
vectors twisted by a power of the indeterminate given by their determinant.
Its zero-constant subspace is closed under commutators and squaring in
characteristic two.
-/

open OMA.S_mo_334168

namespace OMA
namespace QuantumTorus

noncomputable section

universe u

private abbrev K := RatFunc (ULift.{u} (ZMod 2))
private abbrev G := ℤ ×ₗ ℤ
private abbrev A := G →₀ K.{u}

private def det (a b : G) : ℤ :=
  (ofLex a).1 * (ofLex b).2 - (ofLex a).2 * (ofLex b).1

@[simp] private lemma det_add_left (a b c : G) : det (a + b) c = det a c + det b c := by
  unfold det
  change ((ofLex a).1 + (ofLex b).1) * _ - ((ofLex a).2 + (ofLex b).2) * _ = _
  ring

@[simp] private lemma det_add_right (a b c : G) : det a (b + c) = det a b + det a c := by
  unfold det
  change _ * ((ofLex b).2 + (ofLex c).2) - _ * ((ofLex b).1 + (ofLex c).1) = _
  ring

@[simp] private lemma det_zero_left (a : G) : det 0 a = 0 := by
  change 0 * _ - 0 * _ = _
  ring

@[simp] private lemma det_zero_right (a : G) : det a 0 = 0 := by
  change _ * 0 - _ * 0 = _
  ring

@[simp] private lemma det_self (a : G) : det a a = 0 := by unfold det; ring
private lemma det_swap (a b : G) : det b a = -det a b := by unfold det; ring

@[simp] private lemma det_neg_left (a b : G) : det (-a) b = -det a b := by
  have h := det_add_left (-a) a b
  rw [neg_add_cancel, det_zero_left] at h
  omega

@[simp] private lemma det_neg_right (a b : G) : det a (-b) = -det a b := by
  rw [det_swap, det_neg_left, det_swap]
  simp

private def q (n : ℤ) : K.{u} := RatFunc.X ^ n

private lemma q_ne_zero (n : ℤ) : q.{u} n ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero

@[simp] private lemma q_zero : q.{u} 0 = 1 := zpow_zero _
private lemma q_add (a b : ℤ) : q.{u} (a + b) = q.{u} a * q.{u} b :=
  zpow_add₀ RatFunc.X_ne_zero _ _

private lemma q_degree (n : ℤ) : (q.{u} n).intDegree = n := by
  have h : ∀ m : ℕ, (q.{u} (m : ℤ)).intDegree = (m : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, q_add, RatFunc.intDegree_mul (q_ne_zero _) (q_ne_zero _), ih]
      simp [q, RatFunc.intDegree_X]
  cases n with
  | ofNat m => exact h m
  | negSucc m =>
    change (q.{u} (-(↑(m + 1) : ℤ))).intDegree = -(↑(m + 1) : ℤ)
    rw [q, zpow_neg, RatFunc.intDegree_inv]
    exact congrArg Neg.neg (h (m + 1))

private lemma q_injective : Function.Injective q.{u} := fun _ _ h => by
  simpa only [q_degree] using congrArg RatFunc.intDegree h

private def basis (a : G) : A.{u} := Finsupp.single a 1

private def mulLinear : A.{u} →ₗ[K.{u}] A.{u} →ₗ[K.{u}] A.{u} :=
  Finsupp.lsum K.{u} fun a =>
    LinearMap.toSpanSingleton K.{u} _ (Finsupp.lsum K.{u} fun b =>
      LinearMap.toSpanSingleton K.{u} _ (q.{u} (det a b) • basis.{u} (a + b)))

local instance : Mul A.{u} := ⟨fun f g => mulLinear f g⟩
local instance : One A.{u} := ⟨basis.{u} 0⟩

private lemma mul_single (a b : G) (s t : K.{u}) :
    (Finsupp.single a s : A.{u}) * Finsupp.single b t =
      (s * t * q.{u} (det a b)) • basis.{u} (a + b) := by
  change mulLinear _ _ = _
  simp [mulLinear, Finsupp.lsum_single, smul_smul, mul_assoc]

private lemma mul_basis (a b : G) : basis.{u} a * basis.{u} b = q.{u} (det a b) • basis.{u} (a + b) := by
  simpa only [basis, one_mul] using mul_single a b 1 1

private lemma smul_mul_axiom (s : K.{u}) (f g : A.{u}) : (s • f) * g = s • (f * g) := by
  change mulLinear (s • f) g = s • mulLinear f g
  simp

private lemma mul_smul_axiom (s : K.{u}) (f g : A.{u}) : f * (s • g) = s • (f * g) :=
  (mulLinear f).map_smul s g

private lemma add_mul_axiom (f g h : A.{u}) : (f + g) * h = f * h + g * h := by
  change mulLinear (f + g) h = _
  simp only [map_add, LinearMap.add_apply]
  rfl

private lemma mul_add_axiom (f g h : A.{u}) : f * (g + h) = f * g + f * h :=
  (mulLinear f).map_add g h

private lemma zero_mul_axiom (f : A.{u}) : 0 * f = 0 := by
  change mulLinear 0 f = 0
  rw [map_zero, LinearMap.zero_apply]

private lemma mul_zero_axiom (f : A.{u}) : f * 0 = 0 := (mulLinear f).map_zero

private lemma induction_basis {P : A.{u} → Prop} (hz : P 0)
    (ha : ∀ f g, P f → P g → P (f + g))
    (hs : ∀ a (s : K.{u}), P (s • basis.{u} a)) (f : A.{u}) : P f := by
  induction f using Finsupp.induction_linear with
  | zero => exact hz
  | add f g hf hg => exact ha f g hf hg
  | single a s => simpa [basis, Finsupp.smul_single] using hs a s

private lemma mul_assoc_axiom (f g h : A.{u}) : (f * g) * h = f * (g * h) := by
  induction f using induction_basis with
  | hz => simp only [zero_mul_axiom]
  | ha f f' hf hf' => simp only [add_mul_axiom, hf, hf']
  | hs a s =>
    induction g using induction_basis with
    | hz => simp only [mul_zero_axiom, zero_mul_axiom]
    | ha g g' hg hg' => simp only [mul_add_axiom, add_mul_axiom, hg, hg']
    | hs b t =>
      induction h using induction_basis with
      | hz => simp only [mul_zero_axiom]
      | ha h h' hh hh' => simp only [mul_add_axiom, hh, hh']
      | hs c u =>
        simp only [smul_mul_axiom, mul_smul_axiom, mul_basis, smul_smul, add_assoc,
          det_add_left, det_add_right, q_add]
        congr 1
        ring

private lemma one_mul_axiom (f : A.{u}) : 1 * f = f := by
  induction f using induction_basis with
  | hz => exact mul_zero_axiom _
  | ha f g hf hg => rw [mul_add_axiom, hf, hg]
  | hs a s =>
    change basis.{u} 0 * (s • basis.{u} a) = s • basis.{u} a
    rw [mul_smul_axiom, mul_basis]
    simp

private lemma mul_one_axiom (f : A.{u}) : f * 1 = f := by
  induction f using induction_basis with
  | hz => exact zero_mul_axiom _
  | ha f g hf hg => rw [add_mul_axiom, hf, hg]
  | hs a s =>
    change (s • basis.{u} a) * basis.{u} 0 = s • basis.{u} a
    rw [smul_mul_axiom, mul_basis]
    simp

local instance : Ring A.{u} :=
  { (inferInstance : AddCommGroup A.{u}) with
    mul := (· * ·)
    one := 1
    zero_mul := zero_mul_axiom
    mul_zero := mul_zero_axiom
    left_distrib := mul_add_axiom
    right_distrib := add_mul_axiom
    mul_assoc := mul_assoc_axiom
    one_mul := one_mul_axiom
    mul_one := mul_one_axiom }

local instance : Algebra K.{u} A.{u} := Algebra.ofModule smul_mul_axiom mul_smul_axiom
local instance : LieRing A.{u} := LieRing.ofAssociativeRing

private lemma basis_apply (a b : G) : basis.{u} a b = if a = b then 1 else 0 :=
  Finsupp.single_apply

private lemma smul_basis_apply (a b : G) (s : K.{u}) :
    (s • basis.{u} a) b = if a = b then s else 0 := by
  by_cases h : a = b <;> simp [Finsupp.smul_apply, basis_apply, h]

private lemma mul_coeff (f g : A.{u}) (c : G) :
    (f * g) c =
      ∑ a ∈ f.support, ∑ b ∈ g.support,
        if a + b = c then f a * g b * q.{u} (det a b) else 0 := by
  change (mulLinear f g) c = _
  rw [mulLinear, Finsupp.lsum_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.toSpanSingleton_apply,
    Finsupp.finsetSum_apply, LinearMap.smul_apply, Finsupp.smul_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finsupp.lsum_apply, Finsupp.sum, LinearMap.toSpanSingleton_apply,
    Finsupp.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a + b = c <;> simp [basis_apply, h, mul_assoc]

private lemma char_two_add (s : K.{u}) : s + s = 0 := CharTwo.add_self_eq_zero s

private lemma trace_comm (f g : A.{u}) : (f * g) 0 = (g * f) 0 := by
  simp only [mul_coeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a + b = 0
  · have hb : b = -a := eq_neg_of_add_eq_zero_right h
    subst b
    simp [mul_comm]
  · have h' : b + a ≠ 0 := by rwa [add_comm]
    simp [h, h']

private lemma trace_square (f : A.{u}) : (f * f) 0 = f 0 * f 0 := by
  induction f using induction_basis with
  | hz => rw [zero_mul_axiom]; simp
  | ha f g hf hg =>
    simp only [add_mul, mul_add, Finsupp.add_apply]
    rw [← trace_comm f g]
    have h := char_two_add ((f * g) 0)
    have h' := char_two_add (f 0 * g 0)
    rw [show (g 0 * f 0) = f 0 * g 0 from mul_comm _ _]
    calc
      _ = ((f * f) 0 + (g * g) 0) + ((f * g) 0 + (f * g) 0) := by abel
      _ = _ := by
        rw [hf, hg, h, add_zero]
        symm
        rw [show f 0 * f 0 + f 0 * g 0 + (f 0 * g 0 + g 0 * g 0) =
          (f 0 * f 0 + g 0 * g 0) + (f 0 * g 0 + f 0 * g 0) by abel, h', add_zero]
  | hs a s =>
    rw [smul_mul_axiom, mul_smul_axiom, mul_basis, smul_smul, smul_smul]
    have h : a + a = 0 ↔ a = 0 := by
      change ((ofLex a).1 + (ofLex a).1, (ofLex a).2 + (ofLex a).2) = (0, 0) ↔ _
      change _ ↔ ((ofLex a).1, (ofLex a).2) = (0, 0)
      simp only [Prod.mk.injEq]
      omega
    by_cases ha : a = 0 <;> simp [smul_basis_apply, h, ha]

private def torusLie : LieSubalgebra K.{u} A.{u} :=
  { LinearMap.ker (Finsupp.lapply 0 : A.{u} →ₗ[K.{u}] K.{u}) with
    lie_mem' := by
      intro f g _ _
      change (f * g - g * f) 0 = 0
      rw [Finsupp.sub_apply, trace_comm, sub_self] }

private abbrev L := ↥torusLie

private lemma coeff_zero (f : L.{u}) : (f : A.{u}) 0 = 0 := f.property

private def square (f : L.{u}) : L.{u} :=
  ⟨(f : A.{u}) * (f : A.{u}), by
    change ((f : A.{u}) * (f : A.{u})) 0 = 0
    rw [trace_square, coeff_zero, zero_mul]⟩

private lemma coe_lie (f g : L.{u}) : (↑⁅f, g⁆ : A.{u}) = (f : A.{u}) * (g : A.{u}) - (g : A.{u}) * (f : A.{u}) :=
  rfl

private lemma add_self_A (f : A.{u}) : f + f = 0 := by
  ext a
  exact char_two_add (f a)

private lemma jacobson_two (f g : L.{u}) :
    jacobsonSummand K.{u} 2 L.{u} f g 1 = ⁅g, f⁆ := by
  simp only [jacobsonSummand, Nat.reduceSub, Nat.cast_one, inv_one, one_smul, pow_one]
  change (((Finsupp.mapRange.linearMap (adLinear K.{u} L.{u} g) +
    Finsupp.lmapDomain L.{u} K.{u} Nat.succ ∘ₗ Finsupp.mapRange.linearMap (adLinear K.{u} L.{u} f)) :
      (ℕ →₀ L.{u}) →ₗ[K.{u}] (ℕ →₀ L.{u})) (Finsupp.single 0 f)) 0 = _
  simp [adLinear, Finsupp.mapRange.linearMap_apply, Finsupp.lmapDomain_apply]

private lemma commutator_square {R : Type u} [Ring R] (x y : R)
    (h : ∀ z : R, z + z = 0) :
    x * x * y - y * (x * x) = x * (x * y - y * x) - (x * y - y * x) * x := by
  symm
  calc
    _ = x * x * y - y * (x * x) - (x * (y * x) + x * (y * x)) +
        (y * (x * x) + y * (x * x)) := by
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    _ = _ := by simp only [h, sub_zero, add_zero]

private instance restricted : RestrictedLieAlgebra K.{u} 2 L.{u} where
  pOp := square
  pOp_smul := by
    intro s f
    apply Subtype.ext
    change (s • (f : A.{u})) * (s • (f : A.{u})) = s ^ 2 • ((f : A.{u}) * (f : A.{u}))
    rw [smul_mul_axiom, mul_smul_axiom, smul_smul, pow_two]
  pOp_ad := by
    intro f
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    change (↑⁅square f, g⁆ : A.{u}) = ↑⁅f, ⁅f, g⁆⁆
    simp only [coe_lie, square]
    exact commutator_square (f : A.{u}) (g : A.{u}) add_self_A
  pOp_add := by
    intro f g
    have hI : Finset.Icc 1 (2 - 1) = {1} := by norm_num
    rw [hI, Finset.sum_singleton, jacobson_two]
    apply Subtype.ext
    change ((f : A.{u}) + (g : A.{u})) * ((f : A.{u}) + (g : A.{u})) =
      (f : A.{u}) * (f : A.{u}) + (g : A.{u}) * (g : A.{u}) + ↑⁅g, f⁆
    rw [coe_lie, add_mul, mul_add, mul_add]
    rw [sub_eq_add_neg, ← eq_neg_of_add_eq_zero_right (add_self_A ((f : A.{u}) * (g : A.{u})))]
    abel

private lemma det_sub_right (a b c : G) : det a (b - c) = det a b - det a c := by
  simp [sub_eq_add_neg]

private lemma det_direction (a b : G) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u : G, det u a ≠ 0 ∧ det u b ≠ 0 := by
  have ha' : (ofLex a).1 ≠ 0 ∨ (ofLex a).2 ≠ 0 := by
    by_contra! h
    exact ha (Prod.ext h.1 h.2)
  have hb' : (ofLex b).1 ≠ 0 ∨ (ofLex b).2 ≠ 0 := by
    by_contra! h
    exact hb (Prod.ext h.1 h.2)
  by_contra h
  have bad (n : ℤ) : det (toLex (1, n)) a = 0 ∨ det (toLex (1, n)) b = 0 := by
    by_contra! hn
    exact h ⟨_, hn⟩
  have h0 := bad 0
  have h1 := bad 1
  have h2 := bad 2
  simp [det] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

private def weight (n : ℤ) : K.{u} := q.{u} n - q.{u} (-n)

@[simp] private lemma weight_zero : weight.{u} 0 = 0 := by simp [weight]

private lemma weight_ne_zero {n : ℤ} (hn : n ≠ 0) : weight.{u} n ≠ 0 := by
  intro h
  have := q_injective (sub_eq_zero.mp h)
  omega

private lemma weight_neg (n : ℤ) : weight.{u} (-n) = weight.{u} n := by
  simp only [weight, neg_neg, CharTwo.sub_eq_add]
  exact add_comm _ _

private lemma weight_square_separates {a b : ℤ}
    (h : weight.{u} a * weight.{u} a = weight.{u} b * weight.{u} b) : a = b ∨ a = -b := by
  have h' : weight.{u} a = weight.{u} b := by
    have hz : (weight.{u} a + weight.{u} b) * (weight.{u} a + weight.{u} b) = 0 := by
      rw [show (weight.{u} a + weight.{u} b) * (weight.{u} a + weight.{u} b) =
        (weight.{u} a * weight.{u} a + weight.{u} b * weight.{u} b) +
          (weight.{u} a * weight.{u} b + weight.{u} a * weight.{u} b) by ring,
        h, char_two_add, char_two_add, add_zero]
    exact CharTwo.add_eq_zero.mp (mul_self_eq_zero.mp hz)
  have qi (n : ℤ) : q.{u} (-n) = (q.{u} n)⁻¹ := zpow_neg _ _
  simp only [weight, qi] at h'
  have hf : (q.{u} a - q.{u} b) * (q.{u} a * q.{u} b + 1) = 0 := by
    field_simp [q_ne_zero] at h'
    linear_combination h'
  rcases mul_eq_zero.mp hf with hq | hq
  · exact Or.inl (q_injective (sub_eq_zero.mp hq))
  · have hh : q.{u} a * q.{u} b = 1 := by
      simpa only [CharTwo.add_eq_zero] using hq
    have hab := q_injective (show q.{u} (a + b) = q.{u} 0 by rw [q_add, hh, q_zero])
    exact Or.inr (by omega)

private def atom (a : G) : L.{u} :=
  if h : a = 0 then 0 else ⟨basis.{u} a, by
    change basis.{u} a 0 = 0
    simp [basis_apply, h]⟩

private lemma atom_coe {a : G} (ha : a ≠ 0) : (atom.{u} a : A.{u}) = basis.{u} a := by
  simp [atom, ha]

private lemma bracket_basis_coeff (a c : G) (f : A.{u}) :
    (basis.{u} a * f - f * basis.{u} a) c = weight.{u} (det a (c - a)) * f (c - a) := by
  induction f using induction_basis with
  | hz => simp only [mul_zero_axiom, zero_mul_axiom, sub_self, Finsupp.zero_apply, mul_zero]
  | ha f g hf hg =>
    simp only [add_mul_axiom, Finsupp.add_apply, mul_add]
    rw [add_sub_add_comm, Finsupp.add_apply, hf, hg]
  | hs b s =>
    rw [smul_mul_axiom, mul_smul_axiom, mul_basis, mul_basis, det_swap a b, add_comm b a,
      Finsupp.sub_apply, smul_smul, smul_smul, smul_basis_apply, smul_basis_apply,
      smul_basis_apply]
    by_cases h : a + b = c
    · have h' : c - a = b := by rw [← h, add_comm, add_sub_cancel_right]
      simp only [h, if_pos, h', weight]
      ring
    · have h' : b ≠ c - a := by
        intro he
        apply h
        rw [he, add_comm, sub_add_cancel]
      simp [h, h']

private lemma bracket_coeff (a c : G) (f : L.{u}) :
    (↑⁅atom.{u} a, f⁆ : A.{u}) c = weight.{u} (det a (c - a)) * (f : A.{u}) (c - a) := by
  by_cases ha : a = 0
  · subst a
    simp [atom]
  · rw [coe_lie, atom_coe ha, bracket_basis_coeff]

private def diagonal (u : G) (f : L.{u}) : L.{u} := ⁅atom.{u} (-u), ⁅atom.{u} u, f⁆⁆

private lemma diagonal_coeff (u a : G) (f : L.{u}) :
    (diagonal u f : A.{u}) a = (weight.{u} (det u a) * weight.{u} (det u a)) * (f : A.{u}) a := by
  simp only [diagonal, bracket_coeff, sub_neg_eq_add, add_sub_cancel_right, det_neg_left,
    det_add_right, det_self, neg_zero, add_zero, weight_neg, mul_assoc]

private lemma atom_bracket {a b : G} (h : det a b ≠ 0) :
    ⁅atom.{u} a, atom.{u} b⁆ = weight.{u} (det a b) • atom.{u} (a + b) := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hb : b ≠ 0 := by rintro rfl; simp at h
  have hab : a + b ≠ 0 := by
    intro hz
    have hz' : b = -a := eq_neg_of_add_eq_zero_right hz
    simp [hz'] at h
  apply Subtype.ext
  change (↑⁅atom.{u} a, atom.{u} b⁆ : A.{u}) = weight.{u} (det a b) • (atom.{u} (a + b) : A.{u})
  rw [coe_lie, atom_coe ha, atom_coe hb, atom_coe hab, mul_basis, mul_basis, det_swap a b,
    add_comm b a, ← sub_smul]
  rfl

private lemma atom_ne_zero {a : G} (ha : a ≠ 0) : atom.{u} a ≠ 0 := by
  intro h
  have hc := congrArg (fun f : L.{u} => (f : A.{u}) a) h
  change (atom.{u} a : A.{u}) a = (0 : A.{u}) a at hc
  simp [atom_coe ha, basis_apply] at hc

private lemma nonabelian : ¬ IsLieAbelian L.{u} := by
  intro h
  let a : G := toLex (1, 0)
  let b : G := toLex (0, 1)
  have hd : det a b ≠ 0 := by norm_num [det, a, b]
  have hs : a + b ≠ 0 := by decide
  have he : ⁅atom.{u} a, atom.{u} b⁆ = 0 := h.trivial _ _
  rw [atom_bracket hd] at he
  exact (smul_ne_zero (weight_ne_zero hd) (atom_ne_zero hs)) he

private def support (f : L.{u}) : Finset G := (f : A.{u}).support

private lemma mem_support {f : L.{u}} {a : G} : a ∈ support f ↔ (f : A.{u}) a ≠ 0 :=
  Finsupp.mem_support_iff

private lemma ne_zero_of_mem_support {f : L.{u}} {a : G} (ha : a ∈ support f) : f ≠ 0 := by
  rintro rfl
  exact (mem_support.mp ha) rfl

private lemma support_nonempty {f : L.{u}} (hf : f ≠ 0) : (support f).Nonempty := by
  by_contra! h
  apply hf
  apply Subtype.ext
  exact Finsupp.support_eq_empty.mp h

private lemma degree_ne_zero {f : L.{u}} {a : G} (ha : a ∈ support f) : a ≠ 0 := by
  rintro rfl
  exact (mem_support.mp ha) (coeff_zero f)

private lemma bracket_support_card (u : G) (f : L.{u}) :
    (support ⁅atom.{u} u, f⁆).card ≤ (support f).card := by
  classical
  calc
    _ ≤ ((support f).image (u + ·)).card := by
      apply Finset.card_le_card
      intro c hc
      have hh := mem_support.mp hc
      rw [bracket_coeff] at hh
      exact Finset.mem_image.mpr
        ⟨c - u, mem_support.mpr (right_ne_zero_of_mul hh), by rw [add_comm, sub_add_cancel]⟩
    _ ≤ _ := Finset.card_image_le

/-- Two degrees in an element of minimum support can differ only by a sign. -/
private lemma minimal_degrees (I : LieIdeal K.{u} L.{u}) {f : L.{u}} (hf : f ∈ I)
    (hmin : ∀ g ∈ I, g ≠ 0 → (support f).card ≤ (support g).card)
    {a b : G} (ha : a ∈ support f) (hb : b ∈ support f) : a = b ∨ a = -b := by
  classical
  by_contra! h
  obtain ⟨u, hsub, hadd⟩ := det_direction (a - b) (a + b)
    (sub_ne_zero.mpr h.1) (by intro hz; exact h.2 (eq_neg_of_add_eq_zero_left hz))
  rw [det_sub_right] at hsub
  rw [det_add_right] at hadd
  let e (c : G) := weight.{u} (det u c) * weight.{u} (det u c)
  have he : e a ≠ e b := by
    intro heq
    rcases weight_square_separates heq with heq' | heq'
    · exact hsub (sub_eq_zero.mpr heq')
    · exact hadd (by rw [heq', neg_add_cancel])
  let g : L.{u} := diagonal u f - e a • f
  have hg : g ∈ I := I.sub_mem (lie_mem_right K.{u} L.{u} I _ _ (lie_mem_right K.{u} L.{u} I _ _ hf)) (I.smul_mem _ hf)
  have hcoeff (c : G) : (g : A.{u}) c = (e c - e a) * (f : A.{u}) c := by
    change (diagonal u f : A.{u}) c - e a * (f : A.{u}) c = _
    rw [diagonal_coeff, sub_mul]
  have hbg : b ∈ support g := by
    rw [mem_support, hcoeff]
    exact mul_ne_zero (sub_ne_zero.mpr he.symm) (mem_support.mp hb)
  have hproper : support g ⊂ support f := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [mem_support, hcoeff] at hc
      exact mem_support.mpr (right_ne_zero_of_mul hc)
    · intro hEq
      have hh : a ∈ support g := hEq.symm ▸ ha
      rw [mem_support, hcoeff, sub_self, zero_mul] at hh
      exact hh rfl
  exact (not_lt_of_ge (hmin g hg (ne_zero_of_mem_support hbg))) (Finset.card_lt_card hproper)

/-- A.{u} minimum-support element must be a monomial: a bracket translates any opposite pair. -/
private lemma ideal_contains_atom (I : LieIdeal K.{u} L.{u}) {x : L.{u}} (hx : x ∈ I) (hx0 : x ≠ 0) :
    ∃ a : G, a ≠ 0 ∧ atom.{u} a ∈ I := by
  classical
  let P (n : ℕ) := ∃ f : L.{u}, f ∈ I ∧ f ≠ 0 ∧ (support f).card = n
  have hP : ∃ n, P n := ⟨_, x, hx, hx0, rfl⟩
  obtain ⟨f, hf, hf0, hfmin⟩ := Nat.find_spec hP
  have hmin (g : L.{u}) (hg : g ∈ I) (hg0 : g ≠ 0) : (support f).card ≤ (support g).card := by
    rw [hfmin]
    exact Nat.find_min' hP ⟨g, hg, hg0, rfl⟩
  obtain ⟨a, ha⟩ := support_nonempty hf0
  have ha0 := degree_ne_zero ha
  have hs : ∀ b ∈ support f, b = a := by
    intro b hb
    rcases minimal_degrees I hf hmin hb ha with h | h
    · exact h
    · exfalso
      obtain ⟨u, hu, _⟩ := det_direction a a ha0 ha0
      let g : L.{u} := ⁅atom.{u} u, f⁆
      have hg := lie_mem_right K.{u} L.{u} I (atom.{u} u) f hf
      have shift_mem {c : G} (hc : c ∈ support f) (hd : det u c ≠ 0) :
          u + c ∈ support g := by
        rw [mem_support]
        change (↑⁅atom.{u} u, f⁆ : A.{u}) (u + c) ≠ 0
        rw [bracket_coeff, add_comm u c, add_sub_cancel_right]
        exact mul_ne_zero (weight_ne_zero hd) (mem_support.mp hc)
      have hga := shift_mem ha hu
      have hgb := shift_mem hb (by rw [h, det_neg_right]; exact neg_ne_zero.mpr hu)
      have hcard : (support g).card = (support f).card :=
        le_antisymm (bracket_support_card u f) (hmin g hg (ne_zero_of_mem_support hga))
      have hmin' (z : L.{u}) (hz : z ∈ I) (hz0 : z ≠ 0) :
          (support g).card ≤ (support z).card := hcard ▸ hmin z hz hz0
      rcases minimal_degrees I hg hmin' hga hgb with he | he
      · have hb' : a = -a := (add_left_cancel he).trans h
        have hdet := congrArg (det u) hb'
        rw [det_neg_right] at hdet
        exact hu (by omega)
      · have hsum : u + u = 0 := by
          have hz := congrArg (fun c : G => c + (u + b)) he
          rw [neg_add_cancel] at hz
          simpa [h, add_assoc, add_left_comm, add_comm] using hz
        have hdet := congrArg (fun c : G => det c a) hsum
        simp only [det_add_left, det_zero_left] at hdet
        exact hu (by omega)
  have heq : f = (f : A.{u}) a • atom.{u} a := by
    apply Subtype.ext
    apply Finsupp.ext
    intro b
    change (f : A.{u}) b = ((f : A.{u}) a • (atom.{u} a : A.{u})) b
    rw [atom_coe ha0, smul_basis_apply]
    by_cases hab : a = b
    · subst b
      simp
    · rw [if_neg hab]
      by_contra hn
      exact hab (hs b (mem_support.mpr hn)).symm
  have hmon : (f : A.{u}) a • atom.{u} a ∈ I := heq ▸ hf
  have hscaled := I.smul_mem ((f : A.{u}) a)⁻¹ hmon
  rw [smul_smul, inv_mul_cancel₀ (mem_support.mp ha), one_smul] at hscaled
  exact ⟨a, ha0, hscaled⟩

private lemma ideal_top_of_atom (I : LieIdeal K.{u} L.{u}) {a : G} (ha : a ≠ 0)
    (hI : atom.{u} a ∈ I) : I = ⊤ := by
  classical
  have transfer {b c : G} (hb : atom.{u} b ∈ I) (hd : det c b ≠ 0) : atom.{u} c ∈ I := by
    have hz : det (c - b) b ≠ 0 := by
      simpa [sub_eq_add_neg] using hd
    have hh := lie_mem_right K.{u} L.{u} I (atom.{u} (c - b)) (atom.{u} b) hb
    rw [atom_bracket hz, sub_add_cancel] at hh
    have hh' := I.smul_mem (weight.{u} (det (c - b) b))⁻¹ hh
    rwa [smul_smul, inv_mul_cancel₀ (weight_ne_zero hz), one_smul] at hh'
  have allAtoms (b : G) (hb : b ≠ 0) : atom.{u} b ∈ I := by
    obtain ⟨u, hu, hv⟩ := det_direction a b ha hb
    apply transfer (transfer hI hu)
    rw [det_swap u b]
    exact neg_ne_zero.mpr hv
  apply top_unique
  intro f _
  have he : f = ∑ b ∈ support f, (f : A.{u}) b • atom.{u} b := by
    apply Subtype.ext
    change (f : A.{u}) = ((torusLie : Submodule K.{u} A.{u}).subtype)
      (∑ b ∈ support f, (f : A.{u}) b • atom.{u} b)
    rw [map_sum]
    apply Finsupp.ext
    intro c
    rw [Finsupp.finsetSum_apply]
    by_cases hc : c ∈ support f
    · rw [Finset.sum_eq_single_of_mem c hc]
      · change (f : A.{u}) c = ((f : A.{u}) c • (atom.{u} c : A.{u})) c
        rw [atom_coe (degree_ne_zero hc), smul_basis_apply, if_pos rfl]
      · intro b hb hbc
        change ((f : A.{u}) b • (atom.{u} b : A.{u})) c = 0
        rw [atom_coe (degree_ne_zero hb), smul_basis_apply, if_neg hbc]
    · rw [Finset.sum_eq_zero]
      · exact not_ne_iff.mp (mt mem_support.mpr hc)
      · intro b hb
        change ((f : A.{u}) b • (atom.{u} b : A.{u})) c = 0
        rw [atom_coe (degree_ne_zero hb), smul_basis_apply, if_neg (by
          intro h
          exact hc (h ▸ hb))]
  rw [he]
  exact I.toSubmodule.sum_mem fun b hb => I.smul_mem _ (allAtoms b (degree_ne_zero hb))

private lemma simple : IsRestrictedSimple K.{u} 2 L.{u} := by
  refine ⟨nonabelian, fun I _ => ?_⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · obtain ⟨x, hx, hx0⟩ : ∃ x ∈ I, x ≠ (0 : L.{u}) := by
      by_contra! h
      apply hI
      apply bot_unique
      intro y hy
      simpa using h y hy
    obtain ⟨a, ha, hmem⟩ := ideal_contains_atom I hx hx0
    exact Or.inr (ideal_top_of_atom I ha hmem)

private def IsLeading (d : G →+ G) (f : L.{u}) (a : G) : Prop :=
  a ∈ support f ∧ ∀ b ∈ support f, d b ≤ d a

private lemma exists_positive_leading {f : L.{u}} (hf : f ≠ 0) :
    ∃ (d : G →+ G) (a : G), Function.Injective d ∧ 0 < d a ∧ IsLeading d f a := by
  classical
  have hs := support_nonempty hf
  by_cases h : ∃ b ∈ support f, 0 < b
  · obtain ⟨b, hb, hb0⟩ := h
    let a := (support f).max' hs
    exact ⟨AddMonoidHom.id _, a, fun _ _ he => he,
      hb0.trans_le (Finset.le_max' _ _ hb),
      Finset.max'_mem _ _, fun c hc => Finset.le_max' _ _ hc⟩
  · let d : G →+ G :=
      { toFun := fun x => -x
        map_zero' := neg_zero
        map_add' := neg_add }
    let a := (support f).min' hs
    have ha : a ∈ support f := Finset.min'_mem _ _
    have ha0 : a < 0 :=
      lt_of_le_of_ne (le_of_not_gt (fun hz => h ⟨a, ha, hz⟩)) (degree_ne_zero ha)
    exact ⟨d, a, neg_injective, neg_pos.mpr ha0, ha, fun b hb =>
      neg_le_neg (Finset.min'_le _ _ hb)⟩

/-- Only the pair of leading monomials can contribute at twice the leading degree. -/
private lemma leading_square (d : G →+ G) (hd : Function.Injective d) {f : L.{u}} {a : G}
    (h : IsLeading d f a) : IsLeading d (square f) (a + a) := by
  classical
  have pair_eq {i j : G} (hi : i ∈ support f) (hj : j ∈ support f)
      (he : i + j = a + a) : i = a ∧ j = a := by
    have hh := congrArg d he
    simp only [map_add] at hh
    have hi' : d i = d a := by
      apply le_antisymm (h.2 i hi)
      by_contra! hlt
      exact (ne_of_lt (add_lt_add_of_lt_of_le hlt (h.2 j hj))) hh
    exact ⟨hd hi', hd (add_left_cancel (hi' ▸ hh))⟩
  constructor
  · rw [mem_support]
    change (((f : A.{u}) * (f : A.{u})) (a + a)) ≠ 0
    rw [mul_coeff]
    have ha : a ∈ (f : A.{u}).support := h.1
    rw [Finset.sum_eq_single_of_mem a ha]
    · rw [Finset.sum_eq_single_of_mem a ha]
      · simp only [det_self, q_zero, mul_one]
        exact mul_ne_zero (mem_support.mp h.1) (mem_support.mp h.1)
      · intro j hj hja
        exact if_neg (fun he => hja (pair_eq h.1 hj he).2)
    · intro i hi hia
      exact Finset.sum_eq_zero fun j hj => if_neg (fun he => hia (pair_eq hi hj he).1)
  · intro c hc
    have hh := mem_support.mp hc
    change (((f : A.{u}) * (f : A.{u})) c) ≠ 0 at hh
    rw [mul_coeff] at hh
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    obtain ⟨j, hj, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have he : i + j = c := by
      by_contra hn
      simp [hn] at hne'
    rw [← he, map_add, map_add]
    exact add_le_add (h.2 i hi) (h.2 j hj)

private lemma not_pAlgebraic (f : L.{u}) (hf : f ≠ 0) : ¬ IsPAlgebraic K.{u} 2 L.{u} f := by
  classical
  intro hfinite
  change Module.Finite K.{u} (Submodule.span K.{u} (Set.range fun n : ℕ => square^[n] f)) at hfinite
  obtain ⟨generators, hgen⟩ := Module.Finite.iff_fg.mp hfinite
  let degrees := generators.biUnion support
  have all_degrees (n : ℕ) : support (square^[n] f) ⊆ degrees := by
    intro c hc
    by_contra hcd
    let coeff : L.{u} →ₗ[K.{u}] K.{u} :=
      (Finsupp.lapply c).comp (torusLie : Submodule K.{u} A.{u}).subtype
    have hker : Submodule.span K.{u} (↑generators : Set L.{u}) ≤ LinearMap.ker coeff := by
      apply Submodule.span_le.mpr
      intro g hg
      change (g : A.{u}) c = 0
      by_contra hgc
      exact hcd (Finset.mem_biUnion.mpr ⟨g, hg, mem_support.mpr hgc⟩)
    rw [hgen] at hker
    exact (mem_support.mp hc) (hker (Submodule.subset_span (Set.mem_range_self n)))
  obtain ⟨d, a, hd, ha, hlead⟩ := exists_positive_leading hf
  let exponent (n : ℕ) : G := (fun b : G => b + b)^[n] a
  have hsucc (n : ℕ) : exponent (n + 1) = exponent n + exponent n :=
    Function.iterate_succ_apply' _ _ _
  have hiter (n : ℕ) : 0 < d (exponent n) ∧ IsLeading d (square^[n] f) (exponent n) := by
    induction n with
    | zero => exact ⟨ha, hlead⟩
    | succ n ih =>
      rw [hsucc, map_add, Function.iterate_succ_apply']
      exact ⟨add_pos ih.1 ih.1, leading_square d hd ih.2⟩
  have hgrow : StrictMono (d ∘ exponent) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change d (exponent n) < d (exponent (n + 1))
    rw [hsucc, map_add]
    simpa only [zero_add] using add_lt_add_left (hiter n).1 (d (exponent n))
  have hinj : Function.Injective exponent := fun i j he => hgrow.injective (congrArg d he)
  exact (Set.infinite_range_of_injective hinj) (degrees.finite_toSet.subset (by
    rintro c ⟨n, rfl⟩
    exact all_degrees n (hiter n).2.1))

private lemma witness : type_of% @OMA.S_mo_334168.main.{u} := by
  exact ⟨K.{u}, inferInstance, 2, inferInstance, Nat.prime_two, L.{u},
    inferInstance, inferInstance, restricted, simple, not_pAlgebraic⟩

end
end QuantumTorus
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_334168.main :=
  OMA.QuantumTorus.witness
