import OMAStatements.S_mo_250234
import Mathlib

open OMA.S_mo_250234

namespace HeckeProof

variable {G K : Type*} [Group G] [Finite G] [Field K] [CharZero K]

private lemma cardNZ (A : Type*) [Finite A] [Nonempty A] : (Nat.card A : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private noncomputable def extVal (H : Subgroup G) (χ : H →* Kˣ) (g : G) : K := by
  classical
  exact if h : g ∈ H then (χ ⟨g, h⟩ : K) else 0

omit [CharZero K] in
private lemma invariant (H : Subgroup G) (χ : H →* Kˣ) :
    IsClassFunction (indChar H χ) := by
  intro t g
  let _ := Fintype.ofFinite G
  change (Nat.card H : K)⁻¹ * ∑ x : G, extVal H χ (x * (t * g * t⁻¹) * x⁻¹) =
    (Nat.card H : K)⁻¹ * ∑ x : G, extVal H χ (x * g * x⁻¹)
  congr 1
  refine Fintype.sum_bijective (· * t) (Group.mulRight_bijective t) _ _ fun x => ?_
  simp only [mul_inv_rev, mul_assoc]

private lemma scale (H : Subgroup G) (a : K) :
    (Nat.card H : K)⁻¹ * ((Nat.card G : K) * a) = H.index * a := by
  rw [← H.index_mul_card, Nat.cast_mul]
  have := cardNZ (K := K) H
  field_simp

private lemma central (H : Subgroup G) (χ : H →* Kˣ) (g : G)
    (hg : ∀ x : G, x * g * x⁻¹ = g) : indChar H χ g = H.index * extVal H χ g := by
  let _ := Fintype.ofFinite G
  change (Nat.card H : K)⁻¹ * ∑ x : G, extVal H χ (x * g * x⁻¹) = _
  simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, scale]

private lemma degree (H : Subgroup G) (χ : H →* Kˣ) : indChar H χ 1 = (H.index : K) := by
  rw [central H χ 1 (by simp)]
  have h : extVal H χ 1 = 1 := by
    unfold extVal
    rw [dif_pos (H.one_mem)]
    change (χ 1 : K) = 1
    simp
  rw [h, mul_one]

private lemma reciprocity (H : Subgroup G) (χ : H →* Kˣ) (ψ : G → K)
    (hψ : IsClassFunction ψ) :
    charInner (indChar H χ) ψ =
      charInner (fun h : H => (χ h : K)) (fun h : H => ψ h) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  let f := fun g : G => extVal H χ g * ψ g⁻¹
  have sub : ∑ g : G, f g = ∑ h : H, (χ h : K) * ψ (h.val)⁻¹ := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun g => g ∈ H) f]
    have hz : (∑ g : {x : G // x ∉ H}, f g) = 0 := by
      exact Finset.sum_eq_zero fun g _ => by simp [f, extVal, g.property]
    rw [hz, add_zero]
    refine Finset.sum_congr ?_ ?_
    · exact congrArg (@Fintype.elems H) (Subsingleton.elim _ _)
    · intro g _
      simp [f, extVal, g.property]
  have row (x : G) :
      ∑ g : G, extVal H χ (x * g * x⁻¹) * ψ g⁻¹ = ∑ g : G, f g := by
    refine Fintype.sum_bijective (fun g => x * g * x⁻¹)
      ((Group.mulRight_bijective x⁻¹).comp (Group.mulLeft_bijective x)) _ _ fun g => ?_
    dsimp [f]
    rw [show (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹ by group, hψ]
  change (Nat.card G : K)⁻¹ * ∑ g : G,
    ((Nat.card H : K)⁻¹ * ∑ x : G, extVal H χ (x * g * x⁻¹)) * ψ g⁻¹ =
    (Nat.card H : K)⁻¹ * ∑ h : H, (χ h : K) * ψ (h.val)⁻¹
  simp_rw [mul_assoc (Nat.card H : K)⁻¹, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [row, sub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  rw [mul_left_comm, inv_mul_cancel_left₀ (cardNZ G)]

private lemma separate (φ θ : G → K) (hp : IsClassFunction φ) (ht : IsClassFunction θ)
    (h : ∀ ψ : G → K, IsClassFunction ψ → charInner φ ψ = charInner θ ψ) : φ = θ := by
  classical
  let _ := Fintype.ofFinite G
  let ψ := fun y : G => (φ y⁻¹ - θ y⁻¹)⁻¹
  have hψ : IsClassFunction ψ := by
    intro x g
    dsimp [ψ]
    rw [show (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹ by group, hp, ht]
  have he := h ψ hψ
  unfold charInner at he
  have hs := sub_eq_zero.mpr (mul_left_cancel₀ (inv_ne_zero (cardNZ G)) he)
  rw [← Finset.sum_sub_distrib] at hs
  have hi (a b : K) : (a - b) * (a - b)⁻¹ = if a ≠ b then 1 else 0 := by
    split
    · exact mul_inv_cancel₀ (sub_ne_zero.mpr ‹_›)
    · simp [not_ne_iff.mp ‹_›]
  simp only [← sub_mul, ψ, inv_inv, hi, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hs
  funext g
  by_contra hn
  have hc : ((Finset.univ.filter (fun y => φ y ≠ θ y)).card : K) = 0 := by
    exact hs
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
    ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩) hc

open DihedralGroup

private abbrev D := DihedralGroup 4

-- Exponents of the fourth root of unity, with 4 marking nonmembership.
private def code (a : Fin 3) : D → ℕ
  | r i => if a = 0 ∨ i.val % 2 = 0 then i.val else 4
  | sr i => if a ≠ 0 ∧ i.val % 2 = a.val - 1 then 2 * (i.val / 2) else 4

private lemma first : ∀ a, code a 1 = 0 := by decide +kernel

private lemma product : ∀ a x y, code a x < 4 → code a y < 4 →
    code a (x * y) = (code a x + code a y) % 4 := by decide +kernel

private lemma inverse : ∀ a x, code a x < 4 → code a x⁻¹ < 4 := by decide +kernel

private lemma toggle : ∀ a, ∃ t : D, ∀ x : D,
    Xor (code a (x * t) < 4) (code a x < 4) := by decide +kernel

private lemma distinct : ∀ a b, a ≠ b → ∃ x, code a x < 4 ∧ ¬ code b x < 4 := by
  decide +kernel

private lemma evenCode : ∀ a, a ≠ 0 → ∀ x, code a x < 4 →
    code a x = 0 ∨ code a x = 2 := by decide +kernel

private def pairs (i j k : ℕ) : Prop :=
  if k = 0 then i = 0 ∧ j = 0
  else if k = 2 then i = 2 ∧ j = 2
  else (i = 4 ∧ j = 4) ∨ (i < 4 ∧ j = (i + 2) % 4)

private def shift : D → D
  | r _ => sr 0
  | sr _ => r 1

private lemma conjugates : ∀ a g x,
    pairs (code a (x * g * x⁻¹)) (code a (shift g * x * g * (shift g * x)⁻¹))
      (code 0 g) := by
  unfold pairs
  decide +kernel

private lemma rotations : ∀ x, code 0 x < 4 →
    (code 0 x = 0 ∧ code 0 x⁻¹ = 0 ∧ code 0 ((r 1 * x)⁻¹) = 3) ∨
    (code 0 x = 1 ∧ code 0 x⁻¹ = 3 ∧ code 0 ((r 1 * x)⁻¹) = 2) ∨
    (code 0 x = 2 ∧ code 0 x⁻¹ = 2 ∧ code 0 ((r 1 * x)⁻¹) = 1) ∨
    (code 0 x = 3 ∧ code 0 x⁻¹ = 1 ∧ code 0 ((r 1 * x)⁻¹) = 0) := by decide +kernel

private def projection (m : ℕ) : DihedralGroup (4 * m + 4) →* D :=
  let p := ZMod.castHom (by omega : 4 ∣ 4 * m + 4) (ZMod 4)
  { toFun := fun
      | r i => r (p i)
      | sr i => sr (p i)
    map_one' := by change r (p 0) = 1; rw [map_zero, r_zero]
    map_mul' := by
      intro x y
      cases x <;> cases y <;> simp [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] }

private lemma onto (m : ℕ) : Function.Surjective (projection m) := by
  rintro (i | i)
  · exact ⟨r i.val, by simp only [projection, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast, ZMod.natCast_zmod_val]⟩
  · exact ⟨sr i.val, by simp only [projection, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast, ZMod.natCast_zmod_val]⟩

variable (p : G →* D)

private def sub (a : Fin 3) : Subgroup G where
  carrier := {g | code a (p g) < 4}
  one_mem' := by change code a (p 1) < 4; rw [map_one, first]; decide
  mul_mem' {x y} hx hy := by
    change code a (p (x * y)) < 4
    rw [map_mul, product a _ _ hx hy]
    exact Nat.mod_lt _ (by decide)
  inv_mem' {x} hx := by
    change code a (p x⁻¹) < 4
    rw [map_inv]
    exact inverse a _ hx

omit [Finite G] in
private lemma indexTwo (hp : Function.Surjective p) (a : Fin 3) :
    (sub p a).index = 2 := by
  obtain ⟨t, ht⟩ := toggle a
  obtain ⟨g, rfl⟩ := hp t
  refine Subgroup.index_eq_two_iff.mpr ⟨g, fun x => ?_⟩
  change Xor (code a (p (x * g)) < 4) (code a (p x) < 4)
  rw [map_mul]
  exact ht _

omit [Finite G] in
private lemma different (hp : Function.Surjective p) {a b : Fin 3} (hab : a ≠ b) :
    sub p a ≠ sub p b := by
  obtain ⟨x, h, k⟩ := distinct a b hab
  obtain ⟨g, rfl⟩ := hp x
  intro e
  exact k (show g ∈ sub p b from e ▸ (show g ∈ sub p a from h))

private lemma modFour {M : Type*} [Monoid M] (u : M) (hu : u ^ 4 = 1) (n : ℕ) :
    u ^ (n % 4) = u ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, hu, one_pow, mul_one]

variable (u : Kˣ) (hu : (u : K) ^ 2 = -1)

omit [CharZero K] in
include hu in
private lemma fourth : u ^ 4 = 1 := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  rw [show 4 = 2 * 2 by rfl, pow_mul, hu]
  norm_num

private def character (hu : (u : K) ^ 2 = -1) (a : Fin 3) : sub p a →* Kˣ where
  toFun x := u ^ code a (p x.val)
  map_one' := by simp [first]
  map_mul' x y := by
    rw [Subgroup.coe_mul, map_mul, product a _ _ x.property y.property,
      modFour u (fourth u hu), pow_add]

omit [Finite G] in
private lemma quadratic (hp : Function.Surjective p) (a : Fin 3) (ha : a ≠ 0) :
    (∀ x, character p u hu a x ^ 2 = 1) ∧ ∃ x, character p u hu a x ≠ 1 := by
  constructor
  · intro x
    change (u ^ code a (p x.val)) ^ 2 = 1
    rcases evenCode a ha _ x.property with h | h
    · simp [h]
    · rw [h, ← pow_mul]
      exact fourth u hu
  · obtain ⟨x, hx⟩ := hp (r 2)
    have h : code a (p x) = 2 := by
      rw [hx]
      exact (by decide +kernel : ∀ i, code i (r 2) = 2) a
    refine ⟨⟨x, show code a (p x) < 4 by rw [h]; decide⟩, ?_⟩
    change u ^ code a (p x) ≠ 1
    rw [h]
    intro he
    have e := congrArg Units.val he
    rw [Units.val_pow_eq_pow_val, hu, Units.val_one] at e
    norm_num at e

private def value (i : ℕ) : K := if i < 4 then (u : K) ^ i else 0

private def traceVal (K : Type*) [Field K] (k : ℕ) : K :=
  if k = 0 then 2 else if k = 2 then -2 else 0

omit [CharZero K] in
include hu in
private lemma pairValue {i j k : ℕ} (h : pairs i j k) :
    value u i + value u j = traceVal K k := by
  unfold pairs at h
  unfold traceVal
  split_ifs at h ⊢
  · rcases h with ⟨rfl, rfl⟩
    norm_num [value]
  · rcases h with ⟨rfl, rfl⟩
    norm_num [value, hu]
  · rcases h with ⟨rfl, rfl⟩ | ⟨hi, rfl⟩
    · norm_num [value]
    · have h4 : (u : K) ^ 4 = 1 := by
        rw [← Units.val_pow_eq_pow_val, fourth u hu, Units.val_one]
      unfold value
      rw [if_pos hi, if_pos (Nat.mod_lt _ (by decide)), modFour _ h4, pow_add, hu]
      ring

omit [Finite G] [CharZero K] in
private lemma extend (a : Fin 3) (x : G) :
    extVal (sub p a) (character p u hu a) x = value u (code a (p x)) := by
  unfold extVal value
  by_cases hx : code a (p x) < 4
  · rw [dif_pos (show x ∈ sub p a from hx), if_pos hx]
    exact Units.val_pow_eq_pow_val _ _
  · rw [dif_neg (show x ∉ sub p a from hx), if_neg hx]

omit [Finite G] [CharZero K] in
private lemma pairSum [Fintype G] (t : G) (f : G → K) (c : K)
    (h : ∀ x, f x + f (t * x) = c) : (∑ x, f x) + (∑ x, f x) = (Nat.card G : K) * c := by
  have he : ∑ x, f (t * x) = ∑ x, f x :=
    Fintype.sum_bijective (t * ·) (Group.mulLeft_bijective t) _ _ fun _ => rfl
  conv_lhs => rhs; rw [← he]
  rw [← Finset.sum_add_distrib]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

private lemma induced (hp : Function.Surjective p) (a : Fin 3) (g : G) :
    indChar (sub p a) (character p u hu a) g = traceVal K (code 0 (p g)) := by
  let _ := Fintype.ofFinite G
  let f := fun x : G => extVal (sub p a) (character p u hu a) (x * g * x⁻¹)
  obtain ⟨t, ht⟩ := hp (shift (p g))
  have hs := pairSum t f (traceVal K (code 0 (p g))) (by
    intro x
    simp only [f, extend, map_mul, map_inv, ht]
    exact pairValue u hu (conjugates a (p g) (p x)))
  change (Nat.card (sub p a) : K)⁻¹ * ∑ x, f x = _
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  rw [two_mul, ← mul_add, hs, scale, indexTwo p hp, Nat.cast_ofNat]

private lemma selfInner (hp : Function.Surjective p) :
    charInner (indChar (sub p 0) (character p u hu 0))
      (indChar (sub p 0) (character p u hu 0)) = 1 := by
  let H := sub p 0
  let χ := character p u hu 0
  rw [reciprocity _ _ _ (invariant _ _)]
  let _ := Fintype.ofFinite H
  let f := fun x : H => (χ x : K) * indChar H χ (x.val)⁻¹
  obtain ⟨y, hy⟩ := hp (r 1)
  have hy' : code 0 (p y) = 1 := by rw [hy]; rfl
  let t : H := ⟨y, show code 0 (p y) < 4 by rw [hy']; decide⟩
  have ht : (χ t : K) = (u : K) := by
    change ((u ^ code 0 (p y) : Kˣ) : K) = _
    rw [hy', pow_one]
  have hs : ∀ x : H, f x + f (t * x) = 2 := by
    intro x
    have hx : (χ x : K) = (u : K) ^ code 0 (p x.val) := Units.val_pow_eq_pow_val _ _
    have ht' : p t.val = r 1 := hy
    have h4 : (u : K) ^ 4 = 1 := by
      rw [← Units.val_pow_eq_pow_val, fourth u hu, Units.val_one]
    dsimp only [f]
    rw [map_mul, Units.val_mul, ht, hx, induced p u hu hp, induced p u hu hp,
      Subgroup.coe_mul, map_inv, map_inv, map_mul, ht']
    rcases rotations (p x.val) x.property with
      ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
      rw [h₁, h₂, h₃] <;> norm_num [traceVal, hu, ← pow_succ', h4]
    rw [← sq, hu]
    norm_num
  have e := pairSum t f 2 hs
  change (Nat.card H : K)⁻¹ * ∑ x, f x = 1
  rw [← two_mul, mul_comm (Nat.card H : K)] at e
  rw [mul_left_cancel₀ (two_ne_zero (α := K)) e, inv_mul_cancel₀ (cardNZ H)]

private lemma rigid {A : Type*} [CommGroup A] [Finite A] (H J : Subgroup A)
    (χ : H →* Kˣ) (η : J →* Kˣ) (h : indChar H χ = indChar J η) :
    H = J ∧ ∀ (g : A) (hg : g ∈ H) (jg : g ∈ J), χ ⟨g, hg⟩ = η ⟨g, jg⟩ := by
  have hi : (H.index : K) = J.index := by
    rw [← degree H χ, ← degree J η, h]
  have eq (g : A) : extVal H χ g = extVal J η g := by
    have hc (x : A) : x * g * x⁻¹ = g := by rw [mul_comm x g, mul_assoc, mul_inv_cancel, mul_one]
    have he := congrFun h g
    rw [central H χ g hc, central J η g hc, hi] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite) he
  have mem (S : Subgroup A) (ξ : S →* Kˣ) (g : A) :
      g ∈ S ↔ extVal S ξ g ≠ 0 := by
    by_cases hg : g ∈ S <;> simp [extVal, hg]
  constructor
  · ext g
    rw [mem H χ, mem J η, eq]
  · intro g hg jg
    apply Units.ext
    simpa only [extVal, dif_pos hg, dif_pos jg] using eq g

end HeckeProof

open HeckeProof

theorem OMA.solution : type_of% @OMA.S_mo_250234.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ K _ _
    refine ⟨fun H χ => ⟨invariant H χ, degree H χ, reciprocity H χ⟩, ?_⟩
    intro H J χ η
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h ψ hψ
      rw [← reciprocity H χ ψ hψ, ← reciprocity J η ψ hψ, h]
    · intro h
      apply separate _ _ (invariant H χ) (invariant J η)
      intro ψ hψ
      rw [reciprocity H χ ψ hψ, reciprocity J η ψ hψ, h ψ hψ]
    · intro h
      refine ⟨?_, fun g k => congrFun h (g ^ k)⟩
      have e := congrFun h 1
      rw [degree, degree] at e
      exact Nat.cast_injective e
  · intro m K _ _ ι hι
    let u : Kˣ := ⟨ι, -ι, by rw [mul_neg, ← sq, hι, neg_neg],
      by rw [neg_mul, ← sq, hι, neg_neg]⟩
    have hu : (u : K) ^ 2 = -1 := hι
    let p := projection m
    have hp : Function.Surjective p := onto m
    refine ⟨sub p 0, sub p 1, sub p 2, character p u hu 0, character p u hu 1,
      character p u hu 2, different p hp (by decide), different p hp (by decide),
      different p hp (by decide), indexTwo p hp 0, indexTwo p hp 1, indexTwo p hp 2,
      ?_, quadratic p u hu hp 1 (by decide), quadratic p u hu hp 2 (by decide),
      ?_, ?_, selfInner p u hu hp⟩
    · obtain ⟨x, hx⟩ := hp (.r 1)
      have e : code 0 (p x) = 1 := by rw [hx]; rfl
      refine ⟨⟨x, show code 0 (p x) < 4 by rw [e]; decide⟩, ?_⟩
      change ((u ^ code 0 (p x) : Kˣ) : K) ^ 2 = -1
      rw [e, pow_one, hu]
    · funext g
      rw [induced p u hu hp, induced p u hu hp]
    · funext g
      rw [induced p u hu hp, induced p u hu hp]
  · intro G _ _ K _ _ H J χ η h
    exact rigid H J χ η h
