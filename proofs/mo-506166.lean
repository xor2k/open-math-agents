import OMAStatements.S_mo_506166
open OMA.S_mo_506166

universe v

namespace Mo506166Counterexample

open AddMonoidAlgebra (single)

abbrev Coordinates := ℤ × ℤ × ℕ × ℕ

def degree (p : Coordinates) : ℕ := p.2.2.1 + p.2.2.2

def admissible (p : Coordinates) : Prop :=
  (degree p = 0 → 0 ≤ p.1 ∧ 0 ≤ p.2.1) ∧
  (degree p = 1 → 0 ≤ p.1 ∨ 0 ≤ p.2.1)

lemma degree_add (p q : Coordinates) : degree (p + q) = degree p + degree q := by
  change (p.2.2.1 + q.2.2.1) + (p.2.2.2 + q.2.2.2) =
    (p.2.2.1 + p.2.2.2) + (q.2.2.1 + q.2.2.2)
  omega

def exponents : AddSubmonoid Coordinates where
  carrier := {p | admissible p}
  zero_mem' := by
    change admissible (0, 0, 0, 0)
    norm_num [admissible, degree]
  add_mem' := by
    intro p q hp hq
    change admissible p at hp
    change admissible q at hq
    change admissible (p + q)
    constructor
    · intro h
      rw [degree_add] at h
      obtain ⟨px, py⟩ := hp.1 (by omega)
      obtain ⟨qx, qy⟩ := hq.1 (by omega)
      exact ⟨add_nonneg px qx, add_nonneg py qy⟩
    · intro h
      rw [degree_add] at h
      change 0 ≤ p.1 + q.1 ∨ 0 ≤ p.2.1 + q.2.1
      by_cases hp0 : degree p = 0
      · obtain ⟨px, py⟩ := hp.1 hp0
        rcases hq.2 (by omega) with qx | qy
        · exact Or.inl (add_nonneg px qx)
        · exact Or.inr (add_nonneg py qy)
      · obtain ⟨qx, qy⟩ := hq.1 (by omega)
        rcases hp.2 (by omega) with px | py
        · exact Or.inl (add_nonneg px qx)
        · exact Or.inr (add_nonneg py qy)

abbrev Exponent : Type v := ULift.{v} ↥exponents

def coordinates (m : Exponent.{v}) : Coordinates := m.down.val

lemma coordinates_injective : Function.Injective coordinates.{v} := by
  intro m n h
  exact ULift.down_injective (Subtype.ext h)

lemma coordinates_admissible (m : Exponent.{v}) : admissible (coordinates m) :=
  m.down.property

instance : UniqueSums Exponent.{v} := by
  let f : Exponent.{v} →ₙ+ Coordinates :=
    ⟨coordinates, fun _ _ => rfl⟩
  have hf : Function.Injective f := by
    intro m n h
    exact coordinates_injective h
  first
  | exact UniqueSums.of_injective_addHom f hf inferInstance
  | exact UniqueSums.of_injective_addHom f hf

def point (p : Coordinates) (hp : admissible p) : Exponent.{v} :=
  ⟨⟨p, hp⟩⟩

def xExponent : Exponent.{v} :=
  point (1, 0, 0, 0) (by norm_num [admissible, degree])

def yExponent : Exponent.{v} :=
  point (0, 1, 0, 0) (by norm_num [admissible, degree])

def axisPoint (i j : ℕ) : Exponent.{v} :=
  point (0, 0, i, j) (by simp [admissible])

lemma shift_x (p : Coordinates) (hp : admissible p)
    (hzero : degree p = 0 → 1 ≤ p.1 ∧ 0 ≤ p.2.1)
    (hone : degree p = 1 → 1 ≤ p.1 ∨ 0 ≤ p.2.1) :
    ∃ m : Exponent.{v}, xExponent + m = point p hp := by
  have hq : admissible (p.1 - 1, p.2.1, p.2.2) := by
    constructor
    · intro h
      obtain ⟨hx, hy⟩ := hzero h
      have hx' : 0 ≤ p.1 - 1 := by omega
      exact ⟨hx', hy⟩
    · intro h
      rcases hone h with hx | hy
      · have hx' : 0 ≤ p.1 - 1 := by omega
        exact Or.inl hx'
      · exact Or.inr hy
  refine ⟨point (p.1 - 1, p.2.1, p.2.2) hq, ?_⟩
  apply coordinates_injective
  change (1 + (p.1 - 1), 0 + p.2.1, 0 + p.2.2.1, 0 + p.2.2.2) = p
  have hx : 1 + (p.1 - 1) = p.1 := by omega
  simp only [hx, zero_add]

lemma shift_y (p : Coordinates) (hp : admissible p)
    (hzero : degree p = 0 → 0 ≤ p.1 ∧ 1 ≤ p.2.1)
    (hone : degree p = 1 → 0 ≤ p.1 ∨ 1 ≤ p.2.1) :
    ∃ m : Exponent.{v}, yExponent + m = point p hp := by
  have hq : admissible (p.1, p.2.1 - 1, p.2.2) := by
    constructor
    · intro h
      obtain ⟨hx, hy⟩ := hzero h
      have hy' : 0 ≤ p.2.1 - 1 := by omega
      exact ⟨hx, hy'⟩
    · intro h
      rcases hone h with hx | hy
      · exact Or.inl hx
      · have hy' : 0 ≤ p.2.1 - 1 := by omega
        exact Or.inr hy'
  refine ⟨point (p.1, p.2.1 - 1, p.2.2) hq, ?_⟩
  apply coordinates_injective
  change (0 + p.1, 1 + (p.2.1 - 1), 0 + p.2.2.1, 0 + p.2.2.2) = p
  have hy : 1 + (p.2.1 - 1) = p.2.1 := by omega
  simp only [hy, zero_add]

lemma shift_nonzero (m : Exponent.{v}) (hm : m ≠ 0) :
    (∃ n, xExponent + n = m) ∨ (∃ n, yExponent + n = m) := by
  let p := coordinates m
  have hp : admissible p := coordinates_admissible m
  have he : point p hp = m := coordinates_injective rfl
  rw [← he]
  by_cases h0 : degree p = 0
  · have hnot1 : degree p ≠ 1 := by omega
    obtain ⟨hx, hy⟩ := hp.1 h0
    by_cases hx1 : 1 ≤ p.1
    · exact Or.inl (shift_x p hp (fun _ => ⟨hx1, hy⟩) (fun h => (hnot1 h).elim))
    · have hy1 : 1 ≤ p.2.1 := by
        by_contra hn
        apply hm
        apply coordinates_injective
        change p = (0 : Coordinates)
        have hxy : p.1 = 0 ∧ p.2.1 = 0 := ⟨by omega, by omega⟩
        have hdeg : p.2.2.1 + p.2.2.2 = 0 := h0
        have hi : p.2.2.1 = 0 := by omega
        have hj : p.2.2.2 = 0 := by omega
        exact Prod.ext hxy.1 (Prod.ext hxy.2 (Prod.ext hi hj))
      exact Or.inr (shift_y p hp (fun _ => ⟨hx, hy1⟩) (fun h => (hnot1 h).elim))
  · by_cases h1 : degree p = 1
    · rcases hp.2 h1 with hx | hy
      · exact Or.inr (shift_y p hp (fun h => (h0 h).elim) (fun _ => Or.inl hx))
      · exact Or.inl (shift_x p hp (fun h => (h0 h).elim) (fun _ => Or.inr hy))
    · exact Or.inl (shift_x p hp (fun h => (h0 h).elim) (fun h => (h1 h).elim))

lemma no_double_shift (i j : ℕ) (h : i + j = 1) (m : Exponent.{v}) :
    xExponent + yExponent + m ≠ axisPoint i j := by
  intro he
  have hx := congrArg (fun n => (coordinates n).1) he
  have hy := congrArg (fun n => (coordinates n).2.1) he
  have hi := congrArg (fun n => (coordinates n).2.2.1) he
  have hj := congrArg (fun n => (coordinates n).2.2.2) he
  change 1 + 0 + (coordinates m).1 = 0 at hx
  change 0 + 1 + (coordinates m).2.1 = 0 at hy
  change 0 + 0 + (coordinates m).2.2.1 = i at hi
  change 0 + 0 + (coordinates m).2.2.2 = j at hj
  have hd : degree (coordinates m) = 1 := by
    unfold degree
    omega
  rcases (coordinates_admissible m).2 hd with hp | hp <;> omega

lemma axis_ne : axisPoint.{v} 1 0 ≠ axisPoint 0 1 := by
  intro h
  have hn : (1 : ℕ) = 0 := congrArg (fun m => (coordinates m).2.2.1) h
  omega

abbrev CounterRing : Type v := AddMonoidAlgebra (ZMod 2) Exponent.{v}

lemma counter_domain : IsDomain CounterRing.{v} := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  infer_instance

noncomputable def x : CounterRing.{v} := single xExponent 1

noncomputable def y : CounterRing.{v} := single yExponent 1

lemma x_ne_zero : x.{v} ≠ 0 := by simp [x]

lemma y_ne_zero : y.{v} ≠ 0 := by simp [y]

noncomputable abbrev leftIdeal : Ideal CounterRing.{v} := Ideal.span {x}

noncomputable abbrev rightIdeal : Ideal CounterRing.{v} := Ideal.span {y}

noncomputable abbrev intersection : Ideal CounterRing.{v} := leftIdeal ⊓ rightIdeal

noncomputable abbrev productInside : Submodule CounterRing.{v} ↥intersection.{v} :=
  Submodule.comap intersection.subtype (leftIdeal * rightIdeal)

lemma monomial_induction (P : CounterRing.{v} → Prop) (p : CounterRing.{v})
    (hz : P 0) (ha : ∀ f g, P f → P g → P (f + g))
    (hs : ∀ (m : Exponent.{v}) (c : ZMod 2), P (single m c)) : P p := by
  first
  | exact AddMonoidAlgebra.induction_linear p hz ha hs
  | exact Finsupp.induction_linear p hz ha hs

lemma single_mem_span (m n : Exponent.{v}) (c : ZMod 2) :
    (single (m + n) c : CounterRing.{v}) ∈ Ideal.span {single m 1} := by
  apply Ideal.mem_span_singleton'.mpr
  refine ⟨single n c, ?_⟩
  rw [AddMonoidAlgebra.single_mul_single, mul_one, add_comm n m]

noncomputable def constantClass (c : ULift.{v} (ZMod 2)) :
    CounterRing.{v} ⧸ (leftIdeal.{v} ⊔ rightIdeal.{v}) :=
  Ideal.Quotient.mk _ (single 0 c.down)

lemma constantClass_surjective : Function.Surjective constantClass.{v} := by
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := leftIdeal.{v} ⊔ rightIdeal.{v}) q
  refine monomial_induction
    (fun f => ∃ c, constantClass.{v} c = Ideal.Quotient.mk _ f) p ?_ ?_ ?_
  · exact ⟨⟨0⟩, by simp [constantClass, AddMonoidAlgebra.single_zero]⟩
  · intro f g hf hg
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨⟨a.down + b.down⟩, ?_⟩
    have hc : constantClass.{v} ⟨a.down + b.down⟩ =
        constantClass.{v} a + constantClass.{v} b := by
      simp only [constantClass, AddMonoidAlgebra.single_add, map_add]
    rw [hc, ha, hb, map_add]
  · intro m c
    by_cases hm : m = 0
    · subst m
      exact ⟨⟨c⟩, rfl⟩
    · have hs : (single m c : CounterRing.{v}) ∈ leftIdeal.{v} ⊔ rightIdeal.{v} := by
        rcases shift_nonzero m hm with ⟨n, hn⟩ | ⟨n, hn⟩
        · apply (le_sup_left : leftIdeal.{v} ≤ leftIdeal.{v} ⊔ rightIdeal.{v})
          rw [← hn]
          exact single_mem_span xExponent n c
        · apply (le_sup_right : rightIdeal.{v} ≤ leftIdeal.{v} ⊔ rightIdeal.{v})
          rw [← hn]
          exact single_mem_span yExponent n c
      have hq := Ideal.Quotient.eq_zero_iff_mem.mpr hs
      exact ⟨⟨0⟩, by simp [constantClass, AddMonoidAlgebra.single_zero, hq]⟩

lemma axis_mem_intersection (i j : ℕ) (h : i + j = 1) (c : ZMod 2) :
    (single (axisPoint i j) c : CounterRing.{v}) ∈ intersection.{v} := by
  have hp : admissible (0, 0, i, j) := by simp [admissible]
  have hz : degree (0, 0, i, j) ≠ 0 := by
    change i + j ≠ 0
    omega
  change (single (axisPoint i j) c : CounterRing.{v}) ∈ leftIdeal.{v} ∧
    (single (axisPoint i j) c : CounterRing.{v}) ∈ rightIdeal.{v}
  constructor
  · obtain ⟨n, hn⟩ := shift_x.{v} (0, 0, i, j) hp
      (fun hh => (hz hh).elim) (fun _ => Or.inr (le_refl (0 : ℤ)))
    have he : xExponent + n = axisPoint i j := hn
    rw [← he]
    exact single_mem_span xExponent n c
  · obtain ⟨n, hn⟩ := shift_y.{v} (0, 0, i, j) hp
      (fun hh => (hz hh).elim) (fun _ => Or.inl (le_refl (0 : ℤ)))
    have he : yExponent + n = axisPoint i j := hn
    rw [← he]
    exact single_mem_span yExponent n c

noncomputable def coefficient (p : CounterRing.{v}) (m : Exponent.{v}) : ZMod 2 := by
  first
  | exact p.coeff m
  | exact p m

@[local simp] lemma coefficient_zero (m : Exponent.{v}) : coefficient 0 m = 0 := by
  first | rfl | simp [coefficient]

@[local simp] lemma coefficient_add (p q : CounterRing.{v}) (m : Exponent.{v}) :
    coefficient (p + q) m = coefficient p m + coefficient q m := by
  first | rfl | simp [coefficient]

@[local simp] lemma coefficient_sub (p q : CounterRing.{v}) (m : Exponent.{v}) :
    coefficient (p - q) m = coefficient p m - coefficient q m := by
  first | rfl | simp [coefficient]

@[local simp] lemma coefficient_single_same (m : Exponent.{v}) (c : ZMod 2) :
    coefficient (single m c) m = c := by
  change Finsupp.single m c m = c
  simp

lemma coefficient_single_other {m n : Exponent.{v}} (h : m ≠ n) (c : ZMod 2) :
    coefficient (single m c) n = 0 := by
  classical
  change Finsupp.single m c n = 0
  rw [Finsupp.single_apply, if_neg h]

lemma coefficient_multiple (i j : ℕ) (h : i + j = 1) (p : CounterRing.{v}) :
    coefficient ((x * y) * p) (axisPoint i j) = 0 := by
  refine monomial_induction
    (fun f => coefficient ((x * y) * f) (axisPoint i j) = 0) p ?_ ?_ ?_
  · simp
  · intro f g hf hg
    simp [mul_add, hf, hg]
  · intro m c
    unfold x y
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    exact coefficient_single_other (no_double_shift i j h m) _

lemma coefficient_product (i j : ℕ) (h : i + j = 1) {p : CounterRing.{v}}
    (hp : p ∈ leftIdeal.{v} * rightIdeal.{v}) :
    coefficient p (axisPoint i j) = 0 := by
  change p ∈ Ideal.span {x} * Ideal.span {y} at hp
  rw [Ideal.span_singleton_mul_span_singleton] at hp
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.mp hp
  rw [← hf, mul_comm f (x * y)]
  exact coefficient_multiple i j h f

noncomputable def representative (p : ZMod 2 × ZMod 2) : ↥intersection.{v} :=
  ⟨single (axisPoint 1 0) p.1 + single (axisPoint 0 1) p.2,
    intersection.add_mem (axis_mem_intersection 1 0 (by omega) p.1)
      (axis_mem_intersection 0 1 (by omega) p.2)⟩

lemma coefficient_representative_first (p : ZMod 2 × ZMod 2) :
    coefficient (representative.{v} p : CounterRing.{v}) (axisPoint 1 0) = p.1 := by
  change coefficient (single (axisPoint 1 0) p.1 + single (axisPoint 0 1) p.2)
    (axisPoint.{v} 1 0) = p.1
  simp only [coefficient_add, coefficient_single_same,
    coefficient_single_other (Ne.symm axis_ne.{v}), add_zero]

lemma coefficient_representative_second (p : ZMod 2 × ZMod 2) :
    coefficient (representative.{v} p : CounterRing.{v}) (axisPoint 0 1) = p.2 := by
  change coefficient (single (axisPoint 1 0) p.1 + single (axisPoint 0 1) p.2)
    (axisPoint.{v} 0 1) = p.2
  simp only [coefficient_add, coefficient_single_same,
    coefficient_single_other axis_ne.{v}, zero_add]

noncomputable def pairClass (p : ULift.{v} (ZMod 2 × ZMod 2)) :
    ↥intersection.{v} ⧸ productInside.{v} :=
  Submodule.Quotient.mk (representative p.down)

lemma pairClass_injective : Function.Injective pairClass.{v} := by
  intro a b hab
  change Submodule.Quotient.mk (p := productInside.{v}) (representative a.down) =
    Submodule.Quotient.mk (p := productInside.{v}) (representative b.down) at hab
  have hm := (Submodule.Quotient.eq productInside.{v}).mp hab
  have hp : (representative a.down : CounterRing.{v}) - (representative b.down : CounterRing.{v}) ∈
      leftIdeal.{v} * rightIdeal.{v} := hm
  apply ULift.down_injective
  apply Prod.ext
  · apply sub_eq_zero.mp
    simpa only [coefficient_sub, coefficient_representative_first] using
      (coefficient_product 1 0 (by omega) hp)
  · apply sub_eq_zero.mp
    simpa only [coefficient_sub, coefficient_representative_second] using
      (coefficient_product 0 1 (by omega) hp)

lemma no_bound :
    ¬ Cardinal.mk (↥intersection.{v} ⧸ productInside.{v}) ≤
      Cardinal.mk (CounterRing.{v} ⧸ (leftIdeal.{v} ⊔ rightIdeal.{v})) := by
  intro h
  have hc : Cardinal.mk (ULift.{v} (ZMod 2 × ZMod 2)) ≤ Cardinal.mk (ULift.{v} (ZMod 2)) :=
    (Cardinal.mk_le_of_injective pairClass_injective.{v}).trans
      (h.trans (Cardinal.mk_le_of_surjective constantClass_surjective.{v}))
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hc
  have hf := Fintype.card_le_of_injective (fun z => f z) f.injective
  have hbad : (4 : ℕ) ≤ 2 := by
    simpa only [Fintype.card_ulift, Fintype.card_prod, ZMod.card] using hf
  omega

end Mo506166Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506166.main) := by
  intro h
  exact Mo506166Counterexample.no_bound
    (@h Mo506166Counterexample.CounterRing inferInstance Mo506166Counterexample.counter_domain
      Mo506166Counterexample.x Mo506166Counterexample.y
      Mo506166Counterexample.x_ne_zero Mo506166Counterexample.y_ne_zero)
