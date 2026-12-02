import OMAReductions.R_oeis_a001171_R1
import Mathlib

/-!
The complex moment counts permutations by the total number of cycles of the permutation
and its product with a long cycle. An alternating sum over signed invariant subsets detects
long cycles in the convolution of two such cycle enumerators. Its diagonal terms and the
terms from replacing one element of a subset give a sum of squared hook products. A binomial
shift and a telescoping identity give the square-moment recurrence, from which we extract
the coefficients of degrees zero, one, and two in the shifted variable.
-/

namespace OMA.OeisA001171

open Equiv Equiv.Perm Finset Polynomial
open scoped BigOperators

noncomputable section

private def orbitSetoid {α : Type*} (p : Perm α) : Setoid α :=
  ⟨p.SameCycle, SameCycle.equivalence p⟩

private abbrev Orbits {α : Type*} (p : Perm α) := Quotient (orbitSetoid p)

private def orb {α : Type*} (p : Perm α) (a : α) : Orbits p := Quotient.mk _ a

private theorem orb_eq {α : Type*} {p : Perm α} {a b : α} :
    orb p a = orb p b ↔ p.SameCycle a b := Quotient.eq

private theorem orb_apply {α : Type*} (p : Perm α) (a : α) : orb p (p a) = orb p a :=
  orb_eq.mpr (sameCycle_apply_left.mpr (SameCycle.refl p a))

private theorem orb_surj {α : Type*} (p : Perm α) : Function.Surjective (orb p) :=
  Quotient.mk_surjective

private def cycles {α : Type*} (p : Perm α) := Nat.card (Orbits p)

private theorem invariant_orb {α β : Type*} [Finite α] (p : Perm α) (f : α → β)
    (h : ∀ a, f (p a) = f a) {a b : α} (hab : p.SameCycle a b) : f a = f b := by
  obtain ⟨i, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_apply, h, ih]

private theorem graph_cycles {α : Type*} [Finite α] (p : Perm α) :
    Nat.card (SimpleGraph.fromRel (fun a b => p a = b)).ConnectedComponent = cycles p := by
  have h (a b : α) : (SimpleGraph.fromRel (fun a b => p a = b)).Reachable a b ↔
      p.SameCycle a b := by
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact SameCycle.refl _ _
      | cons e _ ih =>
        exact (e.2.elim (fun h => h ▸ sameCycle_apply_right.mpr (.refl _ _))
          (fun h => h ▸ sameCycle_apply_left.mpr (.refl _ _))).trans ih
    · intro hab
      obtain ⟨i, rfl⟩ := hab.exists_nat_pow_eq
      clear hab
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', mul_apply]
        exact ih.trans (by
          by_cases he : (p ^ i) a = p ((p ^ i) a)
          · rw [← he]
          · exact SimpleGraph.Adj.reachable ⟨he, Or.inl rfl⟩)
  exact Nat.card_congr (Quot.congrRight h)

private theorem cycles_congr {α β : Type*} (e : α ≃ β) (p : Perm α) :
    cycles (e.permCongr p) = cycles p := by
  apply Nat.card_congr
  refine Quotient.congr e ?_ |>.symm
  intro a b
  change p.SameCycle a b ↔ (e.permCongr p).SameCycle (e a) (e b)
  have hh (i : ℤ) : (e.permCongr p) ^ i = e.permCongr (p ^ i) :=
    (map_zpow e.permCongrHom p i).symm
  simp [SameCycle, hh, Equiv.permCongr_apply]

private theorem cycles_conj {α : Type*} (p e : Perm α) :
    cycles (e * p * e⁻¹) = cycles p := by
  exact cycles_congr e p

private theorem cycles_sum {α β : Type*} [Finite α] [Finite β] (p : Perm α) (q : Perm β) :
    cycles (Equiv.sumCongr p q) = cycles p + cycles q := by
  classical
  let r : Perm (α ⊕ β) := Equiv.sumCongr p q
  have rp (i : ℤ) : r ^ i = Equiv.sumCongr (p ^ i) (q ^ i) := by
    simpa [r] using ((sumCongrHom α β).map_zpow (p, q) i).symm
  have left (a b : α) : r.SameCycle (.inl a) (.inl b) ↔ p.SameCycle a b := by
    simp [SameCycle, rp]
  have right (a b : β) : r.SameCycle (.inr a) (.inr b) ↔ q.SameCycle a b := by
    simp [SameCycle, rp]
  have cross (a : α) (b : β) : ¬r.SameCycle (.inl a) (.inr b) := by
    simp [SameCycle, rp]
  let e : Orbits r ≃ Orbits p ⊕ Orbits q := Equiv.ofBijective
    (Quotient.lift (Sum.map (orb p) (orb q)) (by
      intro a b h
      change r.SameCycle a b at h
      cases a <;> cases b
      · exact congrArg Sum.inl (orb_eq.mpr (left _ _ |>.mp h))
      · exact (cross _ _ h).elim
      · exact (cross _ _ h.symm).elim
      · exact congrArg Sum.inr (orb_eq.mpr (right _ _ |>.mp h)))) (by
      constructor
      · intro A B h
        obtain ⟨a, rfl⟩ := orb_surj r A
        obtain ⟨b, rfl⟩ := orb_surj r B
        change Sum.map (orb p) (orb q) a = Sum.map (orb p) (orb q) b at h
        cases a <;> cases b <;> simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
          Sum.inr.injEq, orb_eq, left, right, reduceCtorEq] at h ⊢ <;> exact h
      · intro A
        rcases A with A | A
        · obtain ⟨a, rfl⟩ := orb_surj p A
          exact ⟨orb r (.inl a), rfl⟩
        · obtain ⟨a, rfl⟩ := orb_surj q A
          exact ⟨orb r (.inr a), rfl⟩)
  have : Finite (Orbits p) := Finite.of_surjective _ (orb_surj p)
  have : Finite (Orbits q) := Finite.of_surjective _ (orb_surj q)
  exact (Nat.card_congr e).trans Nat.card_sum

/-- A transposition joining two different orbits replaces them by their union. -/
private theorem cycles_merge {α : Type*} [Finite α] [DecidableEq α] (p : Perm α)
    {a b : α} (h : ¬p.SameCycle a b) : cycles p = cycles (swap a b * p) + 1 := by
  classical
  let q := swap a b * p
  have hab : a ≠ b := fun he => h (he ▸ SameCycle.refl _ _)
  have hq : q.SameCycle a b := by
    by_contra hn
    have reach (i : ℕ) : p.SameCycle a ((q ^ i) a) := by
      induction i with
      | zero => simpa using SameCycle.refl p a
      | succ i ih =>
        rw [pow_succ', mul_apply]
        have hp := sameCycle_apply_right.mpr ih
        have ha : p ((q ^ i) a) ≠ a := by
          intro he
          apply hn
          refine ⟨(i + 1 : ℕ), ?_⟩
          rw [zpow_natCast, pow_succ', mul_apply]
          simp [q, he]
        have hb : p ((q ^ i) a) ≠ b := fun he => h (he ▸ hp)
        simpa [q, swap_apply_of_ne_of_ne ha hb] using hp
    have hpre : q.SameCycle a (q⁻¹ a) := ⟨-1, by simp⟩
    obtain ⟨i, hi⟩ := hpre.exists_nat_pow_eq
    have hp := sameCycle_apply_right.mpr (hi ▸ reach i)
    apply h
    have he : p (q⁻¹ a) = b := by
      have hh := q.apply_symm_apply a
      change swap a b (p (q⁻¹ a)) = a at hh
      simpa using congrArg (swap a b) hh
    exact he ▸ hp
  let f : α → {A : Orbits p // A ≠ orb p b} := fun x =>
    if hx : orb p x = orb p b then ⟨orb p a, fun e => h (orb_eq.mp e)⟩ else ⟨orb p x, hx⟩
  have fp (x : α) : f (p x) = f x := by
    apply Subtype.ext
    simp only [f, orb_apply]
  have fab : f a = f b := by
    apply Subtype.ext
    have ha : orb p a ≠ orb p b := fun e => h (orb_eq.mp e)
    simp [f, ha]
  have fs (x : α) : f (swap a b x) = f x := by
    by_cases ha : x = a
    · subst x; simpa using fab.symm
    by_cases hb : x = b
    · subst x; simpa using fab
    simp [swap_apply_of_ne_of_ne ha hb]
  have qp (x : α) : orb q (p x) = orb q x := by
    have hs (y : α) : orb q (swap a b y) = orb q y := by
      by_cases ha : y = a
      · subst y; simpa using (orb_eq.mpr hq).symm
      by_cases hb : y = b
      · subst y; simpa using orb_eq.mpr hq
      simp [swap_apply_of_ne_of_ne ha hb]
    exact (hs (p x)).symm.trans (orb_apply q x)
  let e : Orbits q ≃ {A : Orbits p // A ≠ orb p b} := Equiv.ofBijective
    (Quotient.lift f (fun _ _ hxy => invariant_orb q f (fun x => (fs _).trans (fp x)) hxy)) (by
    constructor
    · intro A B hAB
      obtain ⟨x, rfl⟩ := orb_surj q A
      obtain ⟨y, rfl⟩ := orb_surj q B
      change f x = f y at hAB
      have toQ {u v : α} (h : orb p u = orb p v) : orb q u = orb q v :=
        invariant_orb p (orb q) qp (orb_eq.mp h)
      have hx (x : α) : orb q x = orb q (Quotient.out (f x).1) := by
        have hh := Quotient.out_eq (f x).1
        change orb p (Quotient.out (f x).1) = (f x).1 at hh
        by_cases hx : orb p x = orb p b
        · exact (toQ hx).trans ((orb_eq.mpr hq).symm.trans (toQ (by simpa [f, hx] using hh)).symm)
        · exact (toQ (by simpa [f, hx] using hh)).symm
      rw [hx x, hx y, hAB]
    · rintro ⟨A, hA⟩
      obtain ⟨x, rfl⟩ := orb_surj p A
      refine ⟨orb q x, ?_⟩
      change f x = _
      simp [f, hA])
  have : Finite (Orbits p) := Finite.of_surjective _ (orb_surj p)
  let := Fintype.ofFinite (Orbits p)
  rw [cycles, cycles, Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun A : Orbits p => A = orb p b), Fintype.card_subtype_eq]
  have : Nonempty (Orbits p) := ⟨orb p a⟩
  have := Fintype.card_pos (α := Orbits p)
  omega

private theorem cycles_inv {α : Type*} (p : Perm α) : cycles p⁻¹ = cycles p :=
  Nat.card_congr (Quotient.congr (Equiv.refl _) (by intro a b; exact sameCycle_inv))

private theorem cycles_option {α : Type*} [Finite α] (p : Perm α) :
    cycles (p.optionCongr : Perm (Option α)) = cycles p + 1 := by
  let e : α ⊕ PUnit.{1} ≃ Option α := (Equiv.optionEquivSumPUnit.{0} α).symm
  have he : e.permCongr (Equiv.sumCongr p (1 : Perm PUnit.{1})) = p.optionCongr := by
    ext x
    cases x <;> rfl
  rw [← he, cycles_congr, cycles_sum]
  have : Unique (Orbits (1 : Perm PUnit.{1})) :=
    ⟨⟨orb _ PUnit.unit⟩, fun a => by obtain ⟨u, rfl⟩ := orb_surj _ a; cases u; rfl⟩
  rw [show cycles (1 : Perm PUnit.{1}) = 1 from Nat.card_unique]

private theorem option_cycles_insert {α : Type*} [Finite α] [DecidableEq α] (p : Perm α) (a : α) :
    cycles (Equiv.Perm.decomposeOption.symm (some a, p)) = cycles p := by
  rw [Equiv.Perm.decomposeOption_symm_apply]
  have h : ¬ SameCycle (p.optionCongr : Perm (Option α)) none (some a) := by
    intro h
    simpa using h.eq_of_left (rfl : p.optionCongr none = none)
  have hm := cycles_merge (p.optionCongr : Perm (Option α)) h
  rw [cycles_option] at hm
  change cycles (swap none (some a) * (p.optionCongr : Perm (Option α))) = cycles p
  omega

private abbrev P := Polynomial ℚ
private def ε {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) : P :=
  C (((sign p : ℤˣ) : ℤ) : ℚ)

@[simp] private theorem eps_one {α : Type*} [Fintype α] [DecidableEq α] :
    ε (1 : Perm α) = 1 := by simp [ε]

@[simp] private theorem eps_mul {α : Type*} [Fintype α] [DecidableEq α] (p q : Perm α) :
    ε (p * q) = ε p * ε q := by simp [ε]

@[simp] private theorem eps_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) :
    ε p⁻¹ = ε p := by simp [ε, sign_inv]

@[simp] private theorem eps_swap {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (h : a ≠ b) :
    ε (swap a b) = -1 := by simp [ε, h]

private theorem eps_congr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (p : Perm α) : ε (e.permCongr p) = ε p := by
  simp [ε, sign_permCongr]

private def rise (x : P) (n : ℕ) := ∏ i ∈ range n, (x + C (i : ℚ))
private def fall (x : P) (n : ℕ) := ∏ i ∈ range n, (x - C (i : ℚ))

private theorem rise_succ (x : P) (n : ℕ) : rise x (n + 1) = (x + C (n : ℚ)) * rise x n := by
  rw [rise, prod_range_succ, ← rise, mul_comm]

private theorem fall_succ (x : P) (n : ℕ) : fall x (n + 1) = (x - C (n : ℚ)) * fall x n := by
  rw [fall, prod_range_succ, ← fall, mul_comm]

/-- Inserting a new singleton contributes `x`. Inserting into an existing cycle contributes
`1` in the ordinary enumerator and `-1` in the signed enumerator. -/
private theorem enumerate (x : P) (n : ℕ) :
    (∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n →
      (∑ p : Perm α, x ^ cycles p) = rise x n ∧
      (∑ p : Perm α, ε p * x ^ cycles p) = fall x n) := by
  induction n with
  | zero =>
    intro α _ _ hα
    let : IsEmpty α := Fintype.card_eq_zero_iff.mp hα
    have hc (p : Perm α) : cycles p = 0 := by
      have : IsEmpty (Orbits p) := ⟨fun A => by obtain ⟨a, _⟩ := orb_surj p A; exact isEmptyElim a⟩
      simp [cycles]
    let : Unique (Perm α) := ⟨⟨1⟩, fun p => Equiv.ext isEmptyElim⟩
    simp [hc, rise, fall]
  | succ n ih =>
    intro α _ _ hα
    let e : α ≃ Option (Fin n) := (Fintype.equivOfCardEq (by simpa using hα))
    have he (f : Perm (Option (Fin n)) → P) : (∑ p, f (e.permCongr p)) = ∑ p, f p :=
      Equiv.sum_comp e.permCongr f
    have substSum (f : Perm (Option (Fin n)) → P) : (∑ p, f p) =
        ∑ p : Perm (Fin n), ∑ i : Option (Fin n), f (Equiv.Perm.decomposeOption.symm (i, p)) := by
      rw [← Equiv.sum_comp Equiv.Perm.decomposeOption.symm f, Fintype.sum_prod_type, sum_comm]
    have hn (p : Perm (Fin n)) : cycles (Equiv.Perm.decomposeOption.symm (none, p)) = cycles p + 1 := by
      simpa [← Perm.one_def] using cycles_option p
    have hs (p : Perm (Fin n)) (i : Fin n) :
        ε (Equiv.Perm.decomposeOption.symm (some i, p)) = - ε p := by
      simp [ε]
    constructor
    · rw [rise_succ]
      calc
        (∑ p : Perm α, x ^ cycles p) = ∑ p : Perm (Option (Fin n)), x ^ cycles p := by
          simpa only [cycles_congr] using he (fun p => x ^ cycles p)
        _ = (x + C (n : ℚ)) * rise x n := by
          rw [substSum, ← (ih (Fin n) (Fintype.card_fin n)).1, mul_sum]
          apply sum_congr rfl
          intro p _
          simp only [Fintype.sum_option, hn, option_cycles_insert, pow_succ, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, C_eq_natCast]
          ring
    · calc
        (∑ p : Perm α, ε p * x ^ cycles p) = ∑ p : Perm (Option (Fin n)), ε p * x ^ cycles p := by
          simpa only [cycles_congr, eps_congr] using he (fun p => ε p * x ^ cycles p)
        _ = fall x (n + 1) := by
          rw [substSum, fall_succ, ← (ih (Fin n) (Fintype.card_fin n)).2, mul_sum]
          apply sum_congr rfl
          intro p _
          simp only [Fintype.sum_option, hn, option_cycles_insert, hs, pow_succ, sum_const,
            card_univ, Fintype.card_fin, nsmul_eq_mul, C_eq_natCast,
            show ∀ p : Perm (Fin n), ε (Equiv.Perm.decomposeOption.symm (none, p)) = ε p from
              fun p => by simp [ε]]
          ring

section Subsets

variable {α : Type} [Fintype α] [DecidableEq α]

private abbrev Moves (A B : Finset α) := {p : Perm α // ∀ a, p a ∈ B ↔ a ∈ A}

private def restriction {A B : Finset α} (p : Moves A B) : A ≃ B :=
  p.1.subtypeEquiv (fun a => (p.2 a).symm)

private def moved (A : Finset α) (p : Perm α) : Finset α := A.map p.toEmbedding

omit [Fintype α] [DecidableEq α] in
private theorem moved_iff {A B : Finset α} (p : Perm α) :
    moved A p = B ↔ ∀ a, p a ∈ B ↔ a ∈ A := by
  constructor
  · rintro rfl a
    simp [moved]
  · intro h
    ext b
    simpa [moved, mem_map_equiv] using (h (p.symm b)).symm

private def eFiber (A B : Finset α) : {p : Perm α // moved A p = B} ≃ Moves A B :=
  Equiv.subtypeEquivRight (moved_iff (A := A) (B := B))

private def movedInv {A B : Finset α} (p : Moves A B) : Moves B A :=
  ⟨p.1⁻¹, fun a => by simpa using (p.2 (p.1⁻¹ a)).symm⟩

private def movedMul {A B D : Finset α} (p : Moves B D) (q : Moves A B) : Moves A D :=
  ⟨p.1 * q.1, fun a => (p.2 (q.1 a)).trans (q.2 a)⟩

private def movedOne (A : Finset α) : Moves A A := ⟨1, fun _ => Iff.rfl⟩

private def inside {A : Finset α} (p : Moves A A) : Perm A := p.1.subtypePerm p.2

omit [Fintype α] [DecidableEq α] in
private theorem inside_mul {A : Finset α} (p q : Moves A A) :
    inside (movedMul p q) = inside p * inside q := rfl

private def translate {A B : Finset α} (e : Moves A B) : Moves A A ≃ Moves A B where
  toFun p := movedMul e p
  invFun p := movedMul (movedInv e) p
  left_inv p := Subtype.ext (by simp [movedMul, movedInv, ← mul_assoc])
  right_inv p := Subtype.ext (by simp [movedMul, movedInv, ← mul_assoc])

private def outside {A : Finset α} (p : Moves A A) : Perm {a : α // a ∉ A} :=
  p.1.subtypePerm (fun a => not_congr (p.2 a))

private def eSplit (A : Finset α) : Moves A A ≃ Perm A × Perm {a : α // a ∉ A} where
  toFun p := (inside p, outside p)
  invFun q := ⟨q.1.subtypeCongr q.2, fun a => by
    by_cases h : a ∈ A
    · simp [Perm.subtypeCongr.left_apply _ _ h, h]
    · simpa [Perm.subtypeCongr.right_apply _ _ h, h] using (q.2 ⟨a, h⟩).property⟩
  left_inv p := by
    apply Subtype.ext
    ext a
    by_cases h : a ∈ A
    · rw [Perm.subtypeCongr.left_apply _ _ h]; rfl
    · rw [Perm.subtypeCongr.right_apply _ _ h]; rfl
  right_inv := by
    rintro ⟨u, v⟩
    apply Prod.ext <;> dsimp only <;> ext x : 1 <;> apply Subtype.ext
    · exact Perm.subtypeCongr.left_apply_subtype u v x
    · exact Perm.subtypeCongr.right_apply_subtype u v x

private theorem cycles_split {A : Finset α} (p : Moves A A) :
    cycles p.1 = cycles (inside p) + cycles (outside p) := by
  have h : p.1 = ((eSplit A).symm ((eSplit A) p)).1 := congrArg Subtype.val ((eSplit A).symm_apply_apply p).symm
  conv_lhs => rw [h]
  exact (cycles_congr _ _).trans (cycles_sum _ _)

private def signedSum (x : P) {A B : Finset α} (e : Moves A B) : P :=
  ∑ p : Moves A B, ε (inside (movedMul (movedInv e) p)) * x ^ cycles p.1

private def traceTerm (x : P) (A B : Finset α) : P :=
  ∑ p : Moves A B, ∑ q : Moves A B,
    ε (inside (movedMul (movedInv q) p)) * x ^ (cycles p.1 + cycles q.1)

/-- For two permutations taking `A` to `B`, the sign of their relative permutation on `A`
factors into the two signs measured from the same reference bijection. -/
private theorem trace_sq (x : P) {A B : Finset α} (e : Moves A B) :
    traceTerm x A B = signedSum x e ^ 2 := by
  rw [traceTerm, signedSum, pow_two, sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  have hh : movedMul (movedInv q) p =
      movedMul (movedInv (movedMul (movedInv e) q)) (movedMul (movedInv e) p) := by
    apply Subtype.ext
    simp [movedMul, movedInv, mul_assoc]
  have hi {A : Finset α} (v : Moves A A) : inside (movedInv v) = (inside v)⁻¹ := by
    ext a : 1
    rfl
  rw [hh, inside_mul, hi, eps_mul, eps_inv, pow_add]
  ring

private theorem trace_empty (x : P) {A B : Finset α} (h : IsEmpty (Moves A B)) :
    traceTerm x A B = 0 := by simp [traceTerm]

omit [Fintype α] in
private theorem swap_pres {A : Finset α} {a b : α} (ha : a ∈ A ↔ b ∈ A) :
    ∀ c, swap a b c ∈ A ↔ c ∈ A := by
  intro c
  by_cases h₁ : c = a
  · subst c; simpa using ha.symm
  by_cases h₂ : c = b
  · subst c; simpa using ha
  simp [swap_apply_of_ne_of_ne h₁ h₂]

/-- Conjugation by a transposition in `A \ B` preserves the orbit weight and flips the
restricted sign on `A`. -/
private theorem trace_far (x : P) {A B : Finset α} {a b : α} (hab : a ≠ b)
    (ha : a ∈ A) (hb : b ∈ A) (hna : a ∉ B) (hnb : b ∉ B) : traceTerm x A B = 0 := by
  classical
  by_cases h : Nonempty (Moves A B)
  · obtain ⟨e⟩ := h
    let sA : Moves A A := ⟨swap a b, swap_pres (by simp [ha, hb])⟩
    let sB : Moves B B := ⟨swap a b, swap_pres (by simp [hna, hnb])⟩
    let T (p : Moves A B) := movedMul sB (movedMul p sA)
    have Ti (p : Moves A B) : T (T p) = p := by
      apply Subtype.ext
      change swap a b * (swap a b * (p.1 * swap a b) * swap a b) = p.1
      simp [mul_assoc]
    let E : Moves A B ≃ Moves A B := ⟨T, T, Ti, Ti⟩
    have hs : inside sA = swap (⟨a, ha⟩ : A) ⟨b, hb⟩ := by
      ext ⟨c, hc⟩ : 1
      apply Subtype.ext
      change swap a b c = (swap (⟨a, ha⟩ : A) ⟨b, hb⟩ ⟨c, hc⟩ : A).val
      simp only [swap_apply_def, Subtype.ext_iff]; split_ifs <;> rfl
    have he (p : Moves A B) : inside (movedMul (movedInv e) (T p)) =
        inside (movedMul (movedInv e) p) * inside sA := by
      ext c : 1
      apply Subtype.ext
      have hm : p.1 (swap a b c.val) ∈ B := (p.2 _).2 (sA.2 _ |>.2 c.prop)
      change e.1⁻¹ (swap a b (p.1 (swap a b c.val))) = e.1⁻¹ (p.1 (swap a b c.val))
      rw [swap_apply_of_ne_of_ne (show p.1 (swap a b c.val) ≠ a from fun h => hna (h ▸ hm))
        (show p.1 (swap a b c.val) ≠ b from fun h => hnb (h ▸ hm))]
    have hc (p : Moves A B) : cycles (T p).1 = cycles p.1 := by
      change cycles (swap a b * (p.1 * swap a b)) = cycles p.1
      simpa only [Equiv.swap_inv, mul_assoc] using cycles_conj p.1 (swap a b)
    have hsneg : ε (inside sA) = -1 := by
      rw [hs, eps_swap]; exact fun h => hab (congrArg Subtype.val h)
    have hh := Equiv.sum_comp E (fun p => ε (inside (movedMul (movedInv e) p)) * x ^ cycles p.1)
    change (∑ p, ε (inside (movedMul (movedInv e) (T p))) * x ^ cycles (T p).1) = signedSum x e at hh
    simp only [he, hc, eps_mul, hsneg, mul_neg_one, neg_mul, sum_neg_distrib] at hh
    change -signedSum x e = signedSum x e at hh
    have hz : signedSum x e = 0 := by
      have hzero : (2 : P) * signedSum x e = 0 := by linear_combination -hh
      exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
    simp [trace_sq x e, hz]
  · exact trace_empty x (not_nonempty_iff.mp h)

private def diagonalSum (x : P) (A : Finset α) : P :=
  fall x A.card * rise x (Fintype.card α - A.card)

private theorem signed_diagonal (x : P) (A : Finset α) :
    signedSum x (movedOne A) = diagonalSum x A := by
  have hh (p : Moves A A) : movedMul (movedInv (movedOne A)) p = p := by
    apply Subtype.ext
    simp [movedInv, movedMul, movedOne]
  have hc : Fintype.card {a : α // a ∉ A} = Fintype.card α - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [signedSum, diagonalSum]
  simp only [hh, cycles_split, pow_add]
  rw [← (enumerate x A.card A (Fintype.card_coe A)).2,
    ← (enumerate x _ {a : α // a ∉ A} hc).1, sum_mul]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type (fun pq : Perm A × Perm {a : α // a ∉ A} =>
    ε pq.1 * x ^ cycles pq.1 * x ^ cycles pq.2)]
  exact Fintype.sum_equiv (eSplit A) _ _ (by intro p; rw [mul_assoc]; rfl)

private theorem trace_diagonal (x : P) (A : Finset α) :
    traceTerm x A A = (diagonalSum x A)^2 := by
  rw [trace_sq x (movedOne A), signed_diagonal]

private def arm (x : P) (l : ℕ) := ∏ i ∈ range l, (x + C ((i : ℚ) + 1))
private def leg (x : P) (r : ℕ) := ∏ i ∈ range r, (x - C ((i : ℚ) + 1))
private def hook (x : P) (r l : ℕ) := x * leg x r * arm x l

private theorem rise_arm (x : P) (l : ℕ) : rise x (l + 1) = x * arm x l := by
  simp [rise, arm, prod_range_succ', mul_comm, Nat.cast_add]

private theorem fall_leg (x : P) (r : ℕ) : fall x (r + 1) = x * leg x r := by
  simp [fall, leg, prod_range_succ', mul_comm, Nat.cast_add]

private theorem hook_arm (x : P) (r l : ℕ) :
    hook x r (l + 1) = (x + C ((l : ℚ) + 1)) * hook x r l := by
  rw [hook, arm, prod_range_succ, ← arm, hook]
  ring

private theorem hook_leg (x : P) (r l : ℕ) :
    hook x (r + 1) l = (x - C ((r : ℚ) + 1)) * hook x r l := by
  rw [hook, leg, prod_range_succ, ← leg, hook]
  ring

private def neighbor (A : Finset α) (a : A) (b : {a : α // a ∉ A}) : Finset α :=
  insert b.val (A.erase a.val)

omit [Fintype α] in
private theorem neighbor_move (A : Finset α) (a : A) (b : {a : α // a ∉ A}) :
    ∀ c, swap a.val b.val c ∈ neighbor A a b ↔ c ∈ A := by
  have hab : a.val ≠ b.val := fun h => b.prop (h ▸ a.prop)
  intro c
  by_cases ha : c = a.val
  · subst c
    simp [neighbor, a.prop]
  by_cases hb : c = b.val
  · subst c
    simp [neighbor, hab, b.prop]
  simp [swap_apply_of_ne_of_ne ha hb, neighbor, ha, hb]

omit [Fintype α] in
private theorem neighbor_diff (A : Finset α) (a : A) (b : {a : α // a ∉ A}) :
    A \ neighbor A a b = {a.val} ∧ neighbor A a b \ A = {b.val} := by
  have hab : b.val ≠ a.val := fun h => b.prop (h.symm ▸ a.prop)
  refine ⟨?_, ?_⟩ <;> ext x <;>
    by_cases ha : x = a.val <;> by_cases hb : x = b.val <;>
    simp_all [neighbor, a.prop, b.prop]

/-- Replacing one element of `A` merges its cycle with a cycle of the complement. -/
private theorem neighbor_trace (x : P) (hx : x ≠ 0) (A : Finset α) (a : A) (b : {a : α // a ∉ A}) :
    traceTerm x A (neighbor A a b) = (hook x (A.card - 1) (Fintype.card α - A.card - 1)) ^ 2 := by
  let e : Moves A (neighbor A a b) := ⟨swap a.val b.val, neighbor_move A a b⟩
  rw [trace_sq x e]
  congr 1
  have hc (p : Moves A A) : cycles p.1 = cycles ((translate e) p).1 + 1 := by
    apply cycles_merge p.1
    intro h
    have H := invariant_orb p.1 (fun c : α => decide (c ∈ A)) (by intro c; simp [(p.2 c)]) h
    simp [a.prop, b.prop] at H
  have he (p : Moves A A) : movedMul (movedInv e) ((translate e) p) = p :=
    (translate e).symm_apply_apply p
  have hmul : x * signedSum x e = diagonalSum x A := by
    rw [← signed_diagonal]
    unfold signedSum
    rw [← Equiv.sum_comp (translate e), mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [he]
    have hh : movedMul (movedInv (movedOne A)) p = p := by
      apply Subtype.ext
      simp [movedInv, movedMul, movedOne]
    rw [hh, hc p, pow_succ]
    ring
  have hA : 0 < A.card := Finset.card_pos.mpr ⟨a.val, a.prop⟩
  have hB : 0 < Fintype.card α - A.card := by
    rw [← card_compl]
    exact Finset.card_pos.mpr ⟨b.val, mem_compl.mpr b.prop⟩
  apply mul_left_cancel₀ hx
  have hF : fall x A.card = x * leg x (A.card - 1) := by
    simpa [show A.card - 1 + 1 = A.card by omega] using fall_leg x (A.card - 1)
  have hR : rise x (Fintype.card α - A.card) = x * arm x (Fintype.card α - A.card - 1) := by
    simpa [show Fintype.card α - A.card - 1 + 1 = Fintype.card α - A.card by omega] using
      rise_arm x (Fintype.card α - A.card - 1)
  rw [hmul, diagonalSum, hF, hR, hook]
  ring

private theorem sum_trace (x : P) (hx : x ≠ 0) (A : Finset α) :
    (∑ B : Finset α, traceTerm x A B) = (diagonalSum x A)^2 +
      (A.card : P) * ((Fintype.card α - A.card : ℕ) : P) *
        (hook x (A.card - 1) (Fintype.card α - A.card - 1)) ^ 2 := by
  classical
  let N : A × {a : α // a ∉ A} → Finset α := fun ab => neighbor A ab.1 ab.2
  have hN : Function.Injective N := by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    have h₁ := (neighbor_diff A a b).1.symm.trans ((congrArg (fun B => A \ B) h).trans (neighbor_diff A c d).1)
    have h₂ := (neighbor_diff A a b).2.symm.trans ((congrArg (fun B => B \ A) h).trans (neighbor_diff A c d).2)
    exact Prod.ext (Subtype.ext (singleton_injective h₁)) (Subtype.ext (singleton_injective h₂))
  let ns := (univ : Finset (A × {a : α // a ∉ A})).map ⟨N, hN⟩
  have hnot : A ∉ ns := by
    intro h
    obtain ⟨⟨a, b⟩, _, he⟩ := mem_map.mp h
    have hh := (neighbor_diff A a b).1
    change neighbor A a b = A at he
    simp [he] at hh
  have hs : ∀ B ∉ insert A ns, traceTerm x A B = 0 := by
    intro B hB
    by_cases hp : Nonempty (Moves A B)
    · obtain ⟨p⟩ := hp
      have heq : A.card = B.card := by
        simpa [Fintype.card_coe] using Fintype.card_congr (restriction p)
      have hn : A ≠ B := fun h => hB (by simp [← h])
      have hs : 1 ≤ (A \ B).card := by
        by_contra! h
        have hab : A ⊆ B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
        exact hn (eq_of_subset_of_card_le hab heq.ge)
      by_cases h : (A \ B).card = 1
      · obtain ⟨a, ha⟩ := card_eq_one.mp h
        obtain ⟨b, hb⟩ := card_eq_one.mp ((card_sdiff_comm heq).symm.trans h)
        have ham := mem_sdiff.mp (show a ∈ A \ B by simp [ha])
        have hbm := mem_sdiff.mp (show b ∈ B \ A by simp [hb])
        have hh : neighbor A ⟨a, ham.1⟩ ⟨b, hbm.2⟩ = B := by
          ext c
          have ha' : c ∈ A ∧ c ∉ B ↔ c = a := by
            simpa using (show c ∈ A \ B ↔ c ∈ ({a} : Finset α) by rw [ha])
          have hb' : c ∈ B ∧ c ∉ A ↔ c = b := by
            simpa using (show c ∈ B \ A ↔ c ∈ ({b} : Finset α) by rw [hb])
          simp only [neighbor, mem_insert, mem_erase]
          tauto
        exact (hB (mem_insert_of_mem (mem_map.mpr ⟨(⟨a, ham.1⟩, ⟨b, hbm.2⟩), mem_univ _, hh⟩))).elim
      · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < (A \ B).card by omega)
        exact trace_far x hab (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2
    · exact trace_empty x (not_nonempty_iff.mp hp)
  symm
  rw [← sum_subset (subset_univ (insert A ns)) (fun B _ => hs B), sum_insert hnot,
    trace_diagonal]
  congr 1
  rw [show (∑ B ∈ ns, traceTerm x A B) = ∑ ab : A × {a : α // a ∉ A}, traceTerm x A (N ab) from
    sum_map _ _ _]
  simp only [N, neighbor_trace x hx, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
    Fintype.card_coe, Fintype.card_subtype_compl]

end Subsets

private theorem cycle_parity (n : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (hn : Fintype.card α = n) (p : Perm α) : (-1 : P)^n * ε p = (-1)^cycles p := by
  induction n generalizing α with
  | zero =>
    let : IsEmpty α := Fintype.card_eq_zero_iff.mp hn
    have h : p = 1 := Equiv.ext isEmptyElim
    have : IsEmpty (Orbits p) := ⟨fun A => by obtain ⟨a, _⟩ := orb_surj p A; exact isEmptyElim a⟩
    simp [cycles, h]
  | succ n ih =>
    let e : α ≃ Option (Fin n) := Fintype.equivOfCardEq (by simpa using hn)
    let q := e.permCongr p
    have he := (Equiv.Perm.decomposeOption.symm_apply_apply q).symm
    rw [← eps_congr e p, ← cycles_congr e p]
    change (-1 : P)^(n+1) * ε q = (-1)^cycles q
    generalize Equiv.Perm.decomposeOption q = v at he
    rw [he]
    rcases v with ⟨_ | a, u⟩
    · have h : cycles (Equiv.Perm.decomposeOption.symm (none, u)) = cycles u + 1 := by
        simpa [← Perm.one_def] using cycles_option u
      have hs : ε (Equiv.Perm.decomposeOption.symm (none, u)) = ε u := by simp [ε]
      rw [h, hs, pow_succ, pow_succ, ← ih (Fin n) (Fintype.card_fin n) u]
      ring
    · have hs : ε (Equiv.Perm.decomposeOption.symm (some a, u)) = - ε u := by simp [ε]
      rw [option_cycles_insert, hs, pow_succ, ← ih (Fin n) (Fintype.card_fin n) u]
      ring

section Detector

variable {α : Type} [Fintype α] [DecidableEq α]

private def orbitsOf {p : Perm α} (A : Finset α) : Finset (Orbits p) := by
  classical
  exact A.image (orb p)

omit [Fintype α] [DecidableEq α] in
private theorem mem_orbitsOf {p : Perm α} {A : Finset α} {o : Orbits p} :
    o ∈ orbitsOf (p := p) A ↔ ∃ a ∈ A, orb p a = o := by
  classical
  exact mem_image

omit [DecidableEq α] in
private theorem mem_move_orbit {p : Perm α} {A : Finset α}
    (h : ∀ a, p a ∈ A ↔ a ∈ A) {a b : α} (he : orb p a = orb p b) : a ∈ A ↔ b ∈ A :=
  Iff.of_eq (invariant_orb p (fun a => a ∈ A) (fun a => propext (h a)) (orb_eq.mp he))

omit [Fintype α] [DecidableEq α] in
private theorem cycles_inside_card {A : Finset α} (p : Moves A A) :
    cycles (inside p) = (orbitsOf (p := p.1) A).card := by
  classical
  let f (a : A) : orbitsOf (p := p.1) A := ⟨orb p.1 a, mem_orbitsOf.mpr ⟨_, a.prop, rfl⟩⟩
  have hf (a b : A) : f a = f b ↔ (inside p).SameCycle a b := by
    change f a = f b ↔ (p.1.subtypePerm p.2).SameCycle a b
    rw [Subtype.ext_iff, sameCycle_subtypePerm]
    exact orb_eq
  let E : Orbits (inside p) ≃ orbitsOf (p := p.1) A := Equiv.ofBijective
    (Quotient.lift f fun a b h => (hf a b).2 h) (by
    constructor
    · intro a b h
      obtain ⟨a, rfl⟩ := orb_surj (inside p) a
      obtain ⟨b, rfl⟩ := orb_surj (inside p) b
      exact orb_eq.mpr ((hf a b).1 h)
    · rintro ⟨o, ho⟩
      obtain ⟨a, ha, rfl⟩ := mem_orbitsOf.mp ho
      exact ⟨orb (inside p) ⟨a, ha⟩, rfl⟩)
  exact (Nat.card_congr E).trans ((Nat.card_eq_fintype_card).trans (Fintype.card_coe _))

private abbrev Avoiding (p : Perm α) (a : α) :=
  {A : Finset α // (∀ t, p t ∈ A ↔ t ∈ A) ∧ a ∉ A}

private abbrev OtherOrbits (p : Perm α) (a : α) := {o : Orbits p // o ≠ orb p a}

private instance orbitFintype (p : Perm α) : Fintype (Orbits p) := by
  have : Finite (Orbits p) := Finite.of_surjective _ (orb_surj p)
  exact Fintype.ofFinite _

private def avoidingEquiv (p : Perm α) (a : α) : Avoiding p a ≃ Finset (OtherOrbits p a) := by
  classical
  refine ⟨fun A => univ.filter (fun o => o.val ∈ orbitsOf (p := p) A.val),
    fun S => ⟨univ.filter (fun v => ∃ h : orb p v ≠ orb p a, (⟨orb p v, h⟩ : OtherOrbits p a) ∈ S), ?_, ?_⟩,
    ?_, ?_⟩
  · intro v
    simp [orb_apply]
  · simp
  · intro A
    apply Subtype.ext
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_orbitsOf]
    constructor
    · rintro ⟨_, t, ht, he⟩
      exact (mem_move_orbit A.prop.1 he).mp ht
    · intro hv
      refine ⟨?_, v, hv, rfl⟩
      intro h
      exact A.prop.2 ((mem_move_orbit A.prop.1 h).mp hv)
  · intro S
    ext ⟨o, ho⟩
    simp only [mem_filter, mem_univ, true_and, mem_orbitsOf]
    constructor
    · rintro ⟨t, ⟨ht, htS⟩, rfl⟩
      exact htS
    · intro hs
      obtain ⟨t, rfl⟩ := orb_surj p o
      exact ⟨t, ⟨ho, hs⟩, rfl⟩

omit [DecidableEq α] in
private theorem avoiding_card (p : Perm α) (a : α) (A : Avoiding p a) :
    ((avoidingEquiv p a) A).card = (orbitsOf (p := p) A.val).card := by
  classical
  let T := (avoidingEquiv p a) A
  have hmap : T.map ⟨Subtype.val, Subtype.val_injective⟩ = orbitsOf (p := p) A.val := by
    ext o
    simp only [mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨o, _⟩, hm, rfl⟩
      exact (mem_filter.mp hm).2
    · intro hm
      have h : o ≠ orb p a := by
        rintro rfl
        obtain ⟨v, hv, he⟩ := mem_orbitsOf.mp hm
        exact A.prop.2 ((mem_move_orbit A.prop.1 he).mp hv)
      exact ⟨⟨o, h⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩
  rw [← hmap, card_map]

private theorem sum_all_finsets {β : Type*} [Fintype β] [DecidableEq β] (f : Finset β → P) :
    (∑ A : Finset β, f A) = ∑ A ∈ (univ : Finset β).powerset, f A := rfl

/-- An invariant subset avoiding the root is a union of any of the other orbits.
The alternating sum over these choices is the indicator of having a single orbit. -/
private theorem root_detector (p : Perm α) (a : α) :
    (∑ A : Avoiding p a, (-1 : P)^A.val.card * ε (inside (⟨p, A.prop.1⟩ : Moves A.val A.val))) =
      if cycles p = 1 then 1 else 0 := by
  classical
  have hn : Fintype.card (OtherOrbits p a) = cycles p - 1 := by
    rw [cycles, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hp : 0 < cycles p := by
    have : Nonempty (Orbits p) := ⟨orb p a⟩
    exact Nat.card_pos
  calc
    _ = ∑ A : Finset (OtherOrbits p a), (-1 : P)^A.card := by
      apply Fintype.sum_equiv (avoidingEquiv p a)
      intro A
      rw [cycle_parity A.val.card A.val (Fintype.card_coe A.val), cycles_inside_card, avoiding_card]
    _ = _ := by
      rw [sum_all_finsets, sum_powerset_apply_card, card_univ]
      have he := add_pow (-1 : P) 1 (Fintype.card (OtherOrbits p a))
      simp only [neg_add_cancel, one_pow, mul_one] at he
      simp_rw [nsmul_eq_mul, mul_comm (↑(Nat.choose _ _) : P)]
      rw [← he]
      rw [hn]
      split_ifs with h
      · simp [h]
      · exact zero_pow (by omega)

private theorem sum_subtype_dite {β : Type*} [Fintype β] {H : β → Prop} [DecidablePred H]
    (f : Subtype H → P) : (∑ b : β, if h : H b then f ⟨b, h⟩ else 0) = ∑ b, f b := by
  rw [Finset.sum_dite]
  simp only [sum_const_zero, add_zero]
  let e : ↥(univ.filter H) ≃ Subtype H := Equiv.subtypeEquivRight (by simp)
  exact Fintype.sum_equiv e _ _ (by intro b; rfl)

private def score (p : Perm α) (A : Finset α) : P := by
  classical
  exact if h : ∀ a, p a ∈ A ↔ a ∈ A then ε (inside (⟨p, h⟩ : Moves A A)) else 0

private def rootScore (p : Perm α) (a : α) (A : Finset α) : P := by
  classical
  exact if h : (∀ t, p t ∈ A ↔ t ∈ A) ∧ a ∉ A then
    (-1)^A.card * ε (inside (⟨p, h.1⟩ : Moves A A)) else 0

private def outerWeight (A : Finset α) : P := (-1)^A.card * ((Fintype.card α - A.card : ℕ) : P)

private theorem detector (p : Perm α) :
    (∑ A : Finset α, outerWeight A * score p A) =
      if cycles p = 1 then (Fintype.card α : P) else 0 := by
  classical
  have hA (A : Finset α) : outerWeight A * score p A = ∑ a : α, rootScore p a A := by
    by_cases h : ∀ t, p t ∈ A ↔ t ∈ A
    · rw [outerWeight, score, dif_pos h]
      have he (a : α) : rootScore p a A = if a ∉ A then (-1)^A.card * score p A else 0 := by
        by_cases ha : a ∈ A <;> simp [rootScore, score, h, ha]
      simp_rw [he]
      simp only [score, dif_pos h]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hc : (univ.filter (fun a : α => a ∉ A)).card = Fintype.card α - A.card := by
        rw [show univ.filter (fun a : α => a ∉ A) = Aᶜ by ext a; simp, card_compl]
      rw [hc]
      ring
    · simp [rootScore, score, h]
  calc
    _ = ∑ a : α, ∑ A : Finset α, rootScore p a A := by simp_rw [hA]; exact sum_comm
    _ = _ := by
      have hroot (a : α) : (∑ A : Finset α, rootScore p a A) =
          if cycles p = 1 then 1 else 0 := by
        unfold rootScore
        exact (sum_subtype_dite (H := fun A => (∀ t, p t ∈ A ↔ t ∈ A) ∧ a ∉ A)
          (fun A : Avoiding p a => (-1)^A.val.card *
             ε (inside (⟨p, A.prop.1⟩ : Moves A.val A.val)))).trans (root_detector p a)
      simp_rw [hroot]
      rw [sum_ite_irrel]
      split_ifs <;> simp

private def pairFiber (A : Finset α) :
    (Σ B : Finset α, Moves A B × Moves A B) ≃
      {pq : Perm α × Perm α // moved A pq.1 = moved A pq.2} := by
  have sigmaEq (B C : Finset α) (h : B = C) (p q : Moves A B) (u v : Moves A C)
      (hp : p.1 = u.1) (hq : q.1 = v.1) :
      (⟨B, (p,q)⟩ : Σ J : Finset α, Moves A J × Moves A J) = ⟨C, (u,v)⟩ := by
    subst C
    rw [Subtype.ext hp, Subtype.ext hq]
  refine ⟨fun ⟨B, p, q⟩ => ⟨(p.1, q.1),
    ((moved_iff p.1).2 p.2).trans ((moved_iff q.1).2 q.2).symm⟩,
    fun ⟨⟨p, q⟩, h⟩ => ⟨moved A p, (eFiber A _ ⟨p, rfl⟩), (eFiber A _ ⟨q, h.symm⟩)⟩,
    ?_, ?_⟩
  · rintro ⟨B, p, q⟩
    exact sigmaEq _ _ ((moved_iff p.1).2 p.2) _ _ _ _ rfl rfl
  · intro pq
    exact Subtype.ext rfl

private theorem trace_pair (x : P) (A : Finset α) :
    (∑ B : Finset α, traceTerm x A B) =
    ∑ pq : Perm α × Perm α, score (pq.2⁻¹ * pq.1) A * x ^ (cycles pq.1 + cycles pq.2) := by
  classical
  have hp (p q : Perm α) : (∀ a, (q⁻¹ * p) a ∈ A ↔ a ∈ A) ↔ moved A p = moved A q := by
    rw [moved_iff]
    have hq := (moved_iff (A := A) (B := moved A q) q).mp rfl
    have hh (a : α) : p a ∈ moved A q ↔ (q⁻¹ * p) a ∈ A := by
      simpa using hq (q⁻¹ (p a))
    exact ⟨fun H a => (hh a).trans (H a), fun H a => (hh a).symm.trans (H a)⟩
  conv_rhs =>
    arg 2
    ext pq
    rw [score, dite_mul]
    simp only [zero_mul]
  have ht (pq : Perm α × Perm α) :
      (if h : ∀ a, (pq.2⁻¹ * pq.1) a ∈ A ↔ a ∈ A then
        ε (inside (⟨pq.2⁻¹ * pq.1, h⟩ : Moves A A)) * x^(cycles pq.1 + cycles pq.2) else 0) =
      if h : moved A pq.1 = moved A pq.2 then
        ε (inside (⟨pq.2⁻¹ * pq.1, (hp pq.1 pq.2).2 h⟩ : Moves A A)) * x^(cycles pq.1 + cycles pq.2) else 0 := by
    by_cases h : moved A pq.1 = moved A pq.2
    · rw [dif_pos h, dif_pos ((hp pq.1 pq.2).2 h)]
    · rw [dif_neg h, dif_neg (fun H => h ((hp pq.1 pq.2).1 H))]
  simp_rw [ht]
  rw [sum_subtype_dite (H := fun pq : Perm α × Perm α => moved A pq.1 = moved A pq.2)
    (fun pq => ε (inside (⟨pq.val.2⁻¹ * pq.val.1, (hp pq.val.1 pq.val.2).2 pq.prop⟩ : Moves A A)) *
      x ^ (cycles pq.val.1 + cycles pq.val.2))]
  let f (z : Σ B : Finset α, Moves A B × Moves A B) : P :=
    ε (inside (movedMul (movedInv z.2.2) z.2.1)) * x^(cycles z.2.1.1 + cycles z.2.2.1)
  calc
    _ = ∑ z, f z := by
      rw [Fintype.sum_sigma f]
      apply sum_congr rfl
      intro B _
      exact (Fintype.sum_prod_type (fun pq : Moves A B × Moves A B => f ⟨B,pq⟩)).symm
    _ = _ := Fintype.sum_equiv (pairFiber A) f _ (fun _ => rfl)

private theorem sum_trace_detector (x : P) :
    (∑ A : Finset α, outerWeight A * ∑ B : Finset α, traceTerm x A B) =
      (Fintype.card α : P) * ∑ pq : Perm α × Perm α,
        if cycles (pq.2⁻¹ * pq.1) = 1 then x ^ (cycles pq.1 + cycles pq.2) else 0 := by
  classical
  simp_rw [trace_pair, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro pq _
  rw [← sum_mul, detector]
  split_ifs <;> simp

private def moment (x : P) (g : Perm α) : P := ∑ p : Perm α, x ^ (cycles p + cycles (g * p))

private theorem moment_conj (x : P) (g c : Perm α) : moment x (c * g * c⁻¹) = moment x g := by
  classical
  unfold moment
  rw [← Equiv.sum_comp (Equiv.permCongr c)]
  apply sum_congr rfl
  intro p _
  have h : (c * g * c⁻¹) * (c.permCongr p) = (c.permCongr (g * p) : Perm α) := by
    change (c * g * c⁻¹) * (c * p * c⁻¹) = c * (g * p) * c⁻¹
    group
  rw [h, cycles_congr, cycles_congr]

private theorem one_cycle_conj (g p : Perm α) (hn : 2 ≤ Fintype.card α)
    (hg : cycles g = 1) (hp : cycles p = 1) : IsConj g p := by
  have hcard (u : Perm α) (hu : cycles u = 1) : u.IsCycle ∧ u.support = univ := by
    have H := Nat.card_eq_one_iff_unique.mp hu
    have transitive (a b : α) : u.SameCycle a b := orb_eq.mp (@Subsingleton.elim _ H.1 _ _)
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hn
    have hfix (a : α) : u a ≠ a := by
      intro h
      obtain ⟨b, hb⟩ := exists_ne a
      exact hb ((transitive a b).eq_of_left h).symm
    inhabit α
    exact ⟨⟨default, hfix _, fun {_} _ => transitive _ _⟩,
      Finset.eq_univ_of_forall (fun a => mem_support.mpr (hfix a))⟩
  obtain ⟨hg', hgs⟩ := hcard g hg
  obtain ⟨hp', hps⟩ := hcard p hp
  exact hg'.isConj hp' (by rw [hgs, hps])

private theorem count_long (n : ℕ) (hn : Fintype.card α = n + 1) :
    (∑ p : Perm α, if cycles p = 1 then (1 : P) else 0) = (n.factorial : P) := by
  classical
  have h (m : ℕ) : (rise (X : P) (m + 1)).coeff 0 = 0 ∧
      (rise (X : P) (m + 1)).coeff 1 = (m.factorial : ℚ) := by
    induction m with
    | zero => simp [rise_arm, arm]
    | succ m ih =>
      rw [rise_succ, add_mul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
        coeff_X_mul, coeff_X_mul_zero, ih.1, ih.2, Nat.factorial_succ]
      simp
  have hy := congrArg (fun p : P => p.coeff 1) (enumerate X (n+1) α hn).1
  simp only [finsetSum_coeff, coeff_X_pow, (h n).2] at hy
  have ht := congrArg (C : ℚ →+* P) hy
  simpa [map_sum, apply_ite, eq_comm, C_eq_natCast] using ht

private theorem normalize_trace (x : P) (n : ℕ) (hn : Fintype.card α = n + 1)
    (hn' : 2 ≤ Fintype.card α) (g : Perm α) (hg : cycles g = 1) :
    (∑ A : Finset α, outerWeight A * ∑ B : Finset α, traceTerm x A B) =
      ((n+1).factorial : P) * moment x g := by
  classical
  let E : Perm α × Perm α ≃ Perm α × Perm α :=
    ⟨fun (p,q) => (q⁻¹ * p, p⁻¹), fun (r,s) => (s⁻¹, s⁻¹ * r⁻¹),
      fun (p,q) => by simp, fun (r,s) => by simp⟩
  have hsum : (∑ pq : Perm α × Perm α,
        if cycles (pq.2⁻¹ * pq.1) = 1 then x ^ (cycles pq.1 + cycles pq.2) else 0) =
      ∑ r : Perm α, if cycles r = 1 then moment x r else 0 := by
    let f (r : Perm α × Perm α) := if cycles r.1 = 1 then x^(cycles r.2 + cycles (r.1 * r.2)) else 0
    calc
      _ = ∑ r, f r := Fintype.sum_equiv E _ _ (by
        rintro ⟨p, q⟩
        simp [E, f, cycles_inv, mul_assoc])
      _ = _ := by simp [f, Fintype.sum_prod_type, sum_ite_irrel, moment]
  have he (r : Perm α) : (if cycles r = 1 then moment x r else 0) =
      (if cycles r = 1 then 1 else 0) * moment x g := by
    split_ifs with h
    · obtain ⟨c, rfl⟩ := isConj_iff.mp (one_cycle_conj g r hn' hg h)
      simp [moment_conj]
    · simp
  rw [sum_trace_detector, hsum]
  simp_rw [he]
  rw [← sum_mul, count_long n hn, hn, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

end Detector
open Finset.HasAntidiagonal

private def traceWeight (x : P) (r l : ℕ) : P :=
  (fall x r * rise x l)^2 + (r : P) * (l : P) * (hook x (r - 1) (l - 1))^2

private def hookWeight (x : P) (m r l : ℕ) : P :=
  (m.choose r : P) * (-1)^r * (hook x r l)^2

private def hookSum (x : P) (m : ℕ) (f : ℕ → ℕ → P) :=
  ∑ ij ∈ antidiagonal m, hookWeight x m ij.1 ij.2 * f ij.1 ij.2

/-- The diagonal and single-replacement contributions at size `r` combine into the
two hook products indexed by `(r,l-1)` and `(r-1,l)`. -/
private theorem trace_weight_identity (x : P) (m r l : ℕ) (h : r+l = m+1) :
    ((m+1).choose r : P) * traceWeight x r l =
      (if l = 0 then 0 else (m.choose r : P) * (hook x r (l - 1))^2) +
      (if r = 0 then 0 else (m.choose (r - 1) : P) * (hook x (r - 1) l)^2) := by
  cases r with
  | zero =>
    have hl : l = m + 1 := by omega
    subst l
    simp [traceWeight, fall, hook, leg, rise_arm]
  | succ r =>
    cases l with
    | zero =>
      have hr : r = m := by omega
      subst r
      simp [traceWeight, rise, hook, arm, fall_leg]
    | succ l =>
      simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, traceWeight, rise_arm, fall_leg,
        hook_leg, hook_arm]
      have hc : ((m+1 : ℕ) : P) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
      have hl := congrArg (fun t : ℕ => (t : P)) (Nat.choose_mul_succ_eq m (r + 1))
      have hr := congrArg (fun t : ℕ => (t : P)) (Nat.add_one_mul_choose_eq m r)
      have hn : m+1-(r+1) = l+1 := by omega
      rw [hn] at hl
      apply mul_left_cancel₀ hc
      push_cast
      push_cast at hl hr
      rw [C_add, C_eq_natCast, map_one, C_add, C_eq_natCast, map_one]
      have h' : (m : P) + 1 = ((r : P) + 1) + ((l : P) + 1) := by exact_mod_cast h.symm
      unfold hook
      linear_combination
        (x - ((r : P) + 1))^2 * (x * leg x r * arm x l)^2 * (-hl) +
        (x + ((l : P) + 1))^2 * (x * leg x r * arm x l)^2 * (-hr) +
        ((m+1).choose (r+1) : P) * (x^2 + ((r : P) + 1) * ((l : P) + 1)) *
          (x * leg x r * arm x l)^2 * h'

private theorem trace_to_hook (x : P) (m : ℕ) :
    (∑ ij ∈ antidiagonal (m + 1), ((m+1).choose ij.1 : P) *
      traceWeight x ij.1 ij.2 * ((-1)^ij.1 * (ij.2 : P))) = hookSum x m (fun _ _ => 1) := by
  let R (ij : ℕ × ℕ) : P := (if ij.2 = 0 then 0 else (m.choose ij.1 : P) * (hook x ij.1 (ij.2 - 1))^2) *
     ((-1)^ij.1 * (ij.2 : P))
  let L (ij : ℕ × ℕ) : P := (if ij.1 = 0 then 0 else (m.choose (ij.1 - 1) : P) * (hook x (ij.1 - 1) ij.2)^2) *
     ((-1)^ij.1 * (ij.2 : P))
  calc
    _ = ∑ ij ∈ antidiagonal (m + 1), (R ij + L ij) := by
      apply sum_congr rfl
      intro ij h
      rw [trace_weight_identity x m _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp h), add_mul]
    _ = hookSum x m (fun _ _ => 1) := by
      rw [sum_add_distrib, Finset.Nat.sum_antidiagonal_succ' (f := R),
        Finset.Nat.sum_antidiagonal_succ (f := L)]
      simp only [R, L, if_true, zero_mul, zero_add, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, if_false, Nat.add_sub_cancel, ← sum_add_distrib]
      unfold hookSum
      apply sum_congr rfl
      intro ij _
      simp only [hookWeight, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

private theorem moment_hook {α : Type} [Fintype α] [DecidableEq α] (x : P) (hx : x ≠ 0)
    (m : ℕ) (hm : Fintype.card α = m + 1) (h₂ : 2 ≤ Fintype.card α) (γ : Perm α)
    (hγ : cycles γ = 1) : ((m+1).factorial : P) * moment x γ = hookSum x m (fun _ _ => 1) := by
  classical
  rw [← normalize_trace x m hm h₂ γ hγ]
  have ht (A : Finset α) : (∑ B : Finset α, traceTerm x A B) =
      traceWeight x A.card (Fintype.card α - A.card) := sum_trace x hx A
  simp_rw [ht, outerWeight, hm]
  rw [sum_all_finsets, sum_powerset_apply_card (fun r => (-1)^r * ((m+1-r : ℕ) : P) *
    traceWeight x r (m+1-r)), card_univ, hm]
  have he := trace_to_hook x m
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  simpa only [nsmul_eq_mul, mul_left_comm, mul_assoc, mul_comm] using he

private theorem hook_sum_succ (x : P) (m : ℕ) (f : ℕ → ℕ → P) :
    hookSum x (m + 1) f = hookSum x m (fun r l =>
      (x + C ((l : ℚ) + 1))^2 * f r (l+1) - (x - C ((r : ℚ) + 1))^2 * f (r+1) l) := by
  let g (r l : ℕ) : P := (-1)^r * (hook x r l)^2 * f r l
  have h := Finset.sum_antidiagonal_choose_succ_mul g m
  calc
    hookSum x (m+1) f = ∑ ij ∈ antidiagonal (m+1), ((m+1).choose ij.1 : P) * g ij.1 ij.2 := by
      simp [hookSum, hookWeight, g, mul_assoc]
    _ = _ := by
      rw [h, ← sum_add_distrib, hookSum]
      apply sum_congr rfl
      intro ij hij
      have he := Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm
      rw [← he]
      simp only [g, hook_arm, hook_leg, hookWeight, pow_succ]
      ring

/-- Shifting one index in each sum makes the two terms cancel by the binomial
coefficient identities and the two hook product extensions. -/
private theorem hook_sum_telescope (x : P) (m : ℕ) :
    hookSum x m (fun r l => (l : P) * (x - C ((r : ℚ) + 1))^2 +
      (r : P) * (x + C ((l : ℚ) + 1))^2) = 0 := by
  cases m with
  | zero => simp [hookSum]
  | succ m =>
    unfold hookSum
    simp_rw [mul_add, sum_add_distrib]
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, ← sum_add_distrib]
    apply sum_eq_zero
    intro ij hij
    have hl := congrArg (fun n : ℕ => (n : P)) (Nat.choose_mul_succ_eq m ij.1)
    rw [show m + 1 - ij.1 = ij.2 + 1 by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega] at hl
    have hr := congrArg (fun n : ℕ => (n : P)) (Nat.add_one_mul_choose_eq m ij.1)
    push_cast at hl hr
    simp only [hookWeight, hook_arm, hook_leg, pow_succ, Nat.cast_add, Nat.cast_one]
    linear_combination (hr-hl) * (-1 : P)^ij.1 * (hook x ij.1 ij.2)^2 *
      (x + C ((ij.2 : ℚ) + 1))^2 * (x - C ((ij.1 : ℚ) + 1))^2

private theorem hook_sum_recurrence (x : P) (m : ℕ) :
    ((m : P) + 4) * hookSum x (m+2) (fun _ _ => 1) =
      (4*(m : P)+10) * ((m : P)+3) * x * hookSum x (m+1) (fun _ _ => 1) +
      ((m : P)+1) * ((m : P)+2)^3 * ((m : P)+3) * hookSum x m (fun _ _ => 1) := by
  simp only [show m+2 = (m+1)+1 by rfl, hook_sum_succ, mul_one]
  have h := hook_sum_telescope x m
  unfold hookSum at h ⊢
  simp_rw [mul_sum, ← sum_add_distrib]
  have hh : (∑ ij ∈ antidiagonal m,
      (-2 * (2*(m : P)+5) * ((m : P)+3)) *
       (hookWeight x m ij.1 ij.2 * ((ij.2 : P) * (x - C ((ij.1 : ℚ) + 1))^2 +
         (ij.1 : P) * (x + C ((ij.2 : ℚ) + 1))^2))) = 0 := by rw [← mul_sum, h, mul_zero]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib, ← hh]
  apply sum_congr rfl
  intro ij hij
  have hcast : (m : P) = (ij.1 : P) + (ij.2 : P) := by
    exact_mod_cast (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm
  simp only [hcast, Nat.cast_add, Nat.cast_one, C_add, C_eq_natCast, map_one]
  ring

private theorem rotate_cycles (n : ℕ) (hn : 2 ≤ n) : cycles (finRotate n) = 1 := by
  have h (a : Fin n) : finRotate n a ≠ a := by
    apply mem_support.mp
    rw [support_finRotate_of_le hn]
    exact mem_univ _
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩, ⟨orb (finRotate n) ⟨0, by omega⟩⟩⟩
  intro A B
  obtain ⟨a, rfl⟩ := orb_surj _ A
  obtain ⟨b, rfl⟩ := orb_surj _ B
  exact orb_eq.mpr ((isCycle_finRotate_of_le hn).sameCycle (h a) (h b))

private def U (n : ℕ) : P := moment (X - 1) (finRotate n)

private theorem U_hook (m : ℕ) (hm : 1 ≤ m) :
    ((m+1).factorial : P) * U (m+1) = hookSum (X-1) m (fun _ _ => 1) := by
  apply moment_hook (X-1) (by exact X_sub_C_ne_zero 1) m (Fintype.card_fin _) (by simpa) _
  exact rotate_cycles _ (by omega)

private theorem U_recurrence (k : ℕ) (hk : 2 ≤ k) :
    ((k : P) + 3) * U (k + 2) = (4 * (k : P) + 6) * (X - 1) * U (k + 1) +
      (k : P) * ((k : P) + 1)^2 * U k := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ k = m+1 := ⟨k-1, by omega, by omega⟩
  have he := hook_sum_recurrence (X-1) m
  rw [← U_hook (m+2) (by omega), ← U_hook (m+1) (by omega), ← U_hook m hm] at he
  have hne : ((m+3).factorial : P) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+3)
  apply mul_left_cancel₀ hne
  simp only [show m+3 = (m+2)+1 by rfl, show m+2 = (m+1)+1 by rfl,
    Nat.factorial_succ (m+2), Nat.factorial_succ (m+1), Nat.cast_mul,
    Nat.cast_add, Nat.cast_one] at he ⊢
  linear_combination he

private theorem U_two : U 2 = 2 * (X - 1)^3 := by
  have he := U_hook 1 (by decide)
  norm_num [hookSum, hookWeight, Finset.Nat.sum_antidiagonal_succ, hook, arm, leg,
    prod_range_succ] at he
  have hh : (2 : P) * (U 2 - 2 * (X - 1)^3) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))

private theorem U_three : U 3 = 5 * (X - 1)^4 + (X - 1)^2 := by
  have he := U_hook 2 (by decide)
  norm_num [hookSum, hookWeight, Finset.Nat.sum_antidiagonal_succ, hook, arm, leg,
    prod_range_succ] at he
  have hh : (6 : P) * (U 3 - (5 * (X - 1)^4 + (X - 1)^2)) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))

private def B (k : ℕ) : P := (2 * X - C ((k : ℚ) + 1)) * U k - U (k + 1)

private theorem B_recurrence (k : ℕ) (hk : 2 ≤ k) :
    C ((k : ℚ) + 3) * B (k + 1) = C (k : ℚ) *
      (C 2 * (X * B k) + C ((k : ℚ) + 1) * B k) - C (4 * (k : ℚ)) * (X^2 * U k) := by
  have he := U_recurrence k hk
  unfold B
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, C_eq_natCast, map_one, map_ofNat]
  linear_combination -he

private theorem coeff_sq_zero (p : P) : (X^2 * p).coeff 0 = 0 := by
  rw [pow_two, mul_assoc, coeff_X_mul_zero]

private theorem coeff_sq_one (p : P) : (X^2 * p).coeff 1 = 0 := by
  rw [pow_two, mul_assoc, show (1 : ℕ) = 0+1 by rfl, coeff_X_mul, coeff_X_mul_zero]

private theorem coeff_sq_two (p : P) : (X^2 * p).coeff 2 = p.coeff 0 := by
  rw [pow_two, mul_assoc, show (2 : ℕ) = (0+1)+1 by rfl, coeff_X_mul, coeff_X_mul]

private theorem coeff_X_one (p : P) : (X * p).coeff 1 = p.coeff 0 := coeff_X_mul p 0

private theorem coeff_X_two (p : P) : (X * p).coeff 2 = p.coeff 1 := coeff_X_mul p 1

private theorem B_initial : B 2 = -(X^2 * (X - 1)^2) := by
  rw [B, U_two, U_three]
  norm_num
  rw [show (C (3 : ℚ) : P) = 3 from map_ofNat C 3]
  ring

/-- The homogeneous part of the recurrence preserves divisibility by `X²`. -/
private theorem B_low (k : ℕ) (hk : 2 ≤ k) : (B k).coeff 0 = 0 ∧ (B k).coeff 1 = 0 := by
  induction k, hk using Nat.le_induction with
  | base => simp [B_initial, coeff_sq_one]
  | succ k hk ih =>
    have he := B_recurrence k hk
    have hc : (k : ℚ) + 3 ≠ 0 := by positivity
    have e0 := congrArg (fun p : P => p.coeff 0) he
    have e1 := congrArg (fun p : P => p.coeff 1) he
    simp only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_mul_zero, coeff_sq_zero, ih.1, mul_zero,
      add_zero, sub_zero] at e0
    change ((k : ℚ) + 3) * (B (k+1)).coeff 0 = 0 at e0
    simp only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_one,
      coeff_sq_one, ih.1, ih.2, mul_zero, add_zero, sub_zero] at e1
    exact ⟨(mul_eq_zero.mp e0).resolve_left hc, (mul_eq_zero.mp e1).resolve_left hc⟩

private theorem U_constant (k : ℕ) (hk : 2 ≤ k) :
    (U k).coeff 0 = (-1 : ℚ)^(k+1) * (k.factorial : ℚ) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [U_two, coeff_zero_eq_eval_zero]
  | succ k hk ih =>
    have h := (B_low k hk).1
    simp only [B, sub_mul, mul_assoc, coeff_sub, ← C_ofNat, coeff_C_mul, coeff_X_mul_zero,
      mul_zero, zero_sub, ih] at h
    rw [pow_succ (-1 : ℚ) (k+1), Nat.factorial_succ]
    push_cast
    linear_combination -h

private theorem graph_sum (n : ℕ) : U n = ∑ p : Perm (Fin n),
    (X - 1) ^ (Nat.card (SimpleGraph.fromRel (fun i j : Fin n => p i = j)).ConnectedComponent +
      Nat.card (SimpleGraph.fromRel (fun i j : Fin n => j.val = ((p i).val+1) % n)).ConnectedComponent) := by
  unfold U moment
  apply sum_congr rfl
  intro p _
  have he : (fun i j : Fin n => j.val = ((p i).val+1) % n) = (fun i j => (finRotate n * p) i = j) := by
    funext i j
    have : NeZero n := i.neZero
    apply propext
    rw [mul_apply, finRotate_apply, ← Fin.val_inj, Fin.val_add, Fin.val_one']
    rw [Nat.add_mod_mod]
    exact eq_comm
  rw [he, graph_cycles, graph_cycles]

private theorem prove_H1 : OMA.R_oeis_a001171_R1.H1 := by
  classical
  unfold OMA.R_oeis_a001171_R1.H1
  dsimp only
  simp_rw [← graph_sum]
  intro k hk
  change ((k : ℚ) + 3) * (B (k + 1)).coeff 2 = (k : ℚ) * ((k : ℚ) + 1) * (B k).coeff 2 -
    4 * (k : ℚ) * ((-1 : ℚ)^(k+1)*(k.factorial : ℚ))
  have h := congrArg (fun p : P => p.coeff 2) (B_recurrence k hk)
  simp only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_two,
    coeff_sq_two, (B_low k hk).2, U_constant k hk, mul_zero, zero_add] at h
  linear_combination h

end
end OMA.OeisA001171

theorem OMA.solution : OMA.R_oeis_a001171_R1.H1 := OMA.OeisA001171.prove_H1
