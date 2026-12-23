import OMAStatements.S_mo_405856
import Mathlib

open OMA.S_mo_405856
namespace Counts
variable {F : Type} [Field F]

local instance : MulAction Fˣ (ShortWeierstrass F) where
  smul u E := ⟨(u.val ^ 4 * E.val.1, u.val ^ 6 * E.val.2), by
    change 4 * (_ ^ 4 * _) ^ 3 + 27 * (_ ^ 6 * _) ^ 2 ≠ (0 : F)
    convert mul_ne_zero (pow_ne_zero 12 u.ne_zero) E.property using 1
    ring⟩
  one_smul E := by
    apply Subtype.ext
    change (((1 : Fˣ).val ^ 4 * E.val.1, (1 : Fˣ).val ^ 6 * E.val.2) : F × F) = E.val
    simp
  mul_smul u v E := by
    apply Subtype.ext
    change ((u * v).val ^ 4 * E.val.1, (u * v).val ^ 6 * E.val.2) =
      (u.val ^ 4 * (v.val ^ 4 * E.val.1), u.val ^ 6 * (v.val ^ 6 * E.val.2))
    simp [mul_pow, mul_assoc]

variable [Fintype F]
noncomputable local instance curves : Fintype (ShortWeierstrass F) := by
  classical
  unfold ShortWeierstrass
  infer_instance

def cls (E : ShortWeierstrass F) : EllipticModuli F :=
  Quotient.mk (ellipticIsoSetoid F) E

omit [Fintype F] in
lemma act (u : Fˣ) (E D : ShortWeierstrass F) :
    u • E = D ↔ u.val ^ 4 * E.val.1 = D.val.1 ∧ u.val ^ 6 * E.val.2 = D.val.2 :=
  ⟨fun h => Prod.ext_iff.mp (congrArg Subtype.val h),
   fun h => Subtype.ext (Prod.ext h.1 h.2)⟩

lemma fiber (C : EllipticModuli F) :
    Nat.card {E : ShortWeierstrass F // cls E = C} * ellipticClassAutCard F C =
      Fintype.card F - 1 := by
  classical
  induction C using Quotient.inductionOn with
  | _ E =>
    have ho : {D : ShortWeierstrass F | cls D = cls E} = MulAction.orbit Fˣ E := by
      ext D
      change cls D = cls E ↔ ∃ u : Fˣ, u • E = D
      rw [eq_comm, show cls E = cls D ↔ ellipticIso F E D from Quotient.eq]
      exact exists_congr fun u => by rw [act, and_congr eq_comm eq_comm]
    have ha : ellipticAutCard F E = Nat.card (MulAction.stabilizer Fˣ E) := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro u
      rw [MulAction.mem_stabilizer_iff, act]
    change Nat.card ↥{D : ShortWeierstrass F | cls D = cls E} * ellipticAutCard F E = _
    rw [ho, ha, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group, Fintype.card_units]

lemma weighted [Fintype (EllipticModuli F)] (w : EllipticModuli F → ℚ) :
    ∑ E : ShortWeierstrass F, w (cls E) * (ellipticAutCard F E : ℚ) =
      (∑ C, w C) * ((Fintype.card F - 1 : ℕ) : ℚ) := by
  classical
  rw [← Fintype.sum_fiberwise cls, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro C _
  rw [← fiber C, Nat.cast_mul, Nat.card_eq_fintype_card]
  change ∑ E : {E // cls E = C}, w (cls E.val) * (ellipticClassAutCard F (cls E.val) : ℚ) = _
  have h (E : {E // cls E = C}) : cls E.val = C := E.property
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma roots (n : ℕ) :
    Nat.card {u : Fˣ // u.val ^ n = 1} = Nat.gcd n (Fintype.card F - 1) := by
  classical
  rw [Nat.gcd_comm, ← Fintype.card_units, ← Nat.card_eq_fintype_card,
    ← IsCyclic.card_powMonoidHom_ker]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro u
  rw [MonoidHom.mem_ker, Units.ext_iff]
  rfl

lemma total (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Fintype.card (ShortWeierstrass F) = Fintype.card F * (Fintype.card F - 1) := by
  classical
  let S := {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0}
  let e : F ≃ S := {
    toFun := fun t => ⟨(-3*t^2, 2*t^3), by dsimp; ring⟩
    invFun := fun p => -3*p.val.2 / (2*p.val.1)
    left_inv := by
      intro t
      dsimp
      by_cases ht : t = 0
      · simp [ht]
      field_simp
    right_inv := by
      rintro ⟨⟨a,b⟩, h⟩
      dsimp at h
      apply Subtype.ext
      apply Prod.ext
      all_goals
        dsimp
        by_cases ha : a = 0
        · have hb : b = 0 := by
            have hh : (27 : F) ≠ 0 := by convert pow_ne_zero 3 h3 using 1; ring
            simpa [ha, hh] using h
          simp [ha, hb]
      · field_simp
        linear_combination -h
      · field_simp
        linear_combination -b*h }
  have hc : Fintype.card S = Fintype.card F := Fintype.card_congr e.symm
  unfold ShortWeierstrass
  rw [Fintype.card_subtype_compl (fun p : F × F => 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0),
    hc, Fintype.card_prod, Nat.mul_sub, mul_one]

lemma axis (f : F → F × F) (g : F × F → F) (p : ShortWeierstrass F → Prop)
    [DecidablePred p] (hf : ∀ t, g (f t) = t)
    (hs : ∀ t : F, t ≠ 0 → 4 * (f t).1 ^ 3 + 27 * (f t).2 ^ 2 ≠ 0)
    (hp : ∀ E, p E ↔ f (g E.val) = E.val) (hz : f 0 = (0,0)) (r : ℚ) :
    (∑ E, if p E then r else 0) = ((Fintype.card F - 1 : ℕ) : ℚ) * r := by
  classical
  let e : Fˣ ≃ {E // p E} := {
    toFun := fun u => ⟨⟨f u.val, hs _ u.ne_zero⟩, (hp _).mpr (by dsimp; rw [hf])⟩
    invFun := fun E => Units.mk0 (g E.val.val) (by
      intro h
      have he := (hp E.val).mp E.property
      rw [h, hz] at he
      have hn := E.val.property
      rw [← he] at hn
      simp at hn)
    left_inv := fun u => Units.ext (hf _)
    right_inv := fun E => Subtype.ext (Subtype.ext ((hp _).mp E.property)) }
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← Fintype.card_congr e, Fintype.card_units]

lemma aut (h2 : (2 : F) ≠ 0) (E : ShortWeierstrass F) [DecidableEq F] :
    (ellipticAutCard F E : ℚ) = 2 +
      (if E.val.2 = 0 then (Nat.gcd 4 (Fintype.card F - 1) : ℚ) - 2 else 0) +
      (if E.val.1 = 0 then (Nat.gcd 6 (Fintype.card F - 1) : ℚ) - 2 else 0) := by
  have aux (n : ℕ) (h : ∀ u : Fˣ,
      (u.val ^ 4 * E.val.1 = E.val.1 ∧ u.val ^ 6 * E.val.2 = E.val.2) ↔
      u.val ^ n = 1) : ellipticAutCard F E = Nat.gcd n (Fintype.card F - 1) :=
    (Nat.card_congr (Equiv.subtypeEquivRight h)).trans (roots n)
  have cancel (x y : F) (hy : y ≠ 0) : x * y = y ↔ x = 1 :=
    ⟨fun h => mul_right_cancel₀ hy (h.trans (one_mul y).symm), by rintro rfl; simp⟩
  by_cases ha : E.val.1 = 0
  · have hb : E.val.2 ≠ 0 := by
      intro hb
      exact E.property (by simp [ha, hb])
    rw [aux 6 (by intro u; simp [ha, cancel _ _ hb]), if_neg hb, if_pos ha]
    ring
  by_cases hb : E.val.2 = 0
  · rw [aux 4 (by intro u; simp [hb, cancel _ _ ha]), if_pos hb, if_neg ha]
    ring
  have ho := FiniteField.odd_card_of_char_ne_two (F := F) (by
    intro he
    have hh := (ringChar.spec F (ringChar F)).mpr (dvd_refl _)
    rw [he] at hh
    exact h2 (by simpa using hh))
  have hg : Nat.gcd 2 (Fintype.card F - 1) = 2 :=
    Nat.gcd_eq_left (by omega)
  rw [aux 2, hg, if_neg ha, if_neg hb]
  · norm_num
  intro u
  rw [cancel _ _ ha, cancel _ _ hb]
  constructor
  · rintro ⟨h4,h6⟩
    rwa [show 6 = 4 + 2 from rfl, pow_add, h4, one_mul] at h6
  · intro h
    rw [show 4 = 2 * 2 from rfl, pow_mul, h, one_pow,
        show 6 = 2 * 3 from rfl, pow_mul, h, one_pow]
    simp

lemma unitpos (F : Type) [Field F] [Fintype F] :
    ((Fintype.card F - 1 : ℕ) : ℚ) ≠ 0 := by
  classical
  rw [← Fintype.card_units]
  positivity

lemma formula (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ellipticModuliCard F =
      2 * Fintype.card F - 4 + Nat.gcd 4 (Fintype.card F - 1) +
        Nat.gcd 6 (Fintype.card F - 1) := by
  classical
  let _ : Fintype (EllipticModuli F) := by
    unfold EllipticModuli
    exact Fintype.ofFinite _
  have hx := axis (fun t : F => (t,0)) Prod.fst (fun E => E.val.2 = 0)
    (fun _ => rfl) (by
      have hh : (4 : F) ≠ 0 := by convert pow_ne_zero 2 h2 using 1; ring
      intro t ht; simp [hh, ht]) (by intro E; simp [Prod.ext_iff, eq_comm]) rfl
  have hy := axis (fun t : F => (0,t)) Prod.snd (fun E => E.val.1 = 0)
    (fun _ => rfl) (by
      have hh : (27 : F) ≠ 0 := by convert pow_ne_zero 3 h3 using 1; ring
      intro t ht; simp [hh, ht]) (by intro E; simp [Prod.ext_iff, eq_comm]) rfl
  have hw := weighted (F := F) (fun _ => 1)
  simp only [one_mul, aut h2, Finset.sum_add_distrib, hx, hy, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, total h2 h3, Nat.cast_mul] at hw
  unfold ellipticModuliCard
  rw [Nat.card_eq_fintype_card]
  have hq := Fintype.one_lt_card (α := F)
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul]
  apply mul_right_cancel₀ (unitpos F)
  rw [← hw]
  push_cast
  ring

lemma stack (F : Type) [Field F] [Fintype F] [Fintype (EllipticModuli F)]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ∑ C : EllipticModuli F, (1 : ℚ) / (ellipticClassAutCard F C : ℚ) =
      (Fintype.card F : ℚ) := by
  apply mul_right_cancel₀ (unitpos F)
  rw [← weighted]
  have h (E : ShortWeierstrass F) :
      1 / (ellipticClassAutCard F (cls E) : ℚ) * (ellipticAutCard F E : ℚ) = 1 := by
    apply div_mul_cancel₀
    intro he
    have hz : ellipticClassAutCard F (cls E) = 0 := by exact_mod_cast he
    have hh := fiber (cls E)
    rw [hz, mul_zero] at hh
    exact unitpos F (by rw [← hh, Nat.cast_zero])
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    total h2 h3, Nat.cast_mul]

lemma exampleCard (F : Type) [Field F] [Fintype F] (p : ℕ) (prime : p.Prime)
    (hp : 3 < p) (h : Fintype.card F = p) :
    ellipticModuliCard F = 2 * p - 4 + Nat.gcd 4 (p - 1) + Nat.gcd 6 (p - 1) := by
  haveI : Fact p.Prime := ⟨prime⟩
  haveI : CharP F p := charP_of_card_eq_prime h
  have hn (n : ℕ) (h0 : 0 < n) (hlt : n < p) : (n : F) ≠ 0 :=
    fun ht => (not_le.mpr hlt) (Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff F p n).mp ht))
  rw [formula F (by simpa using hn 2 (by decide) (by omega))
    (by simpa using hn 3 (by decide) hp), h]
end Counts

open Counts

theorem OMA.solution : type_of% @OMA.S_mo_405856.main := by
  refine ⟨formula, ?_, stack, ?_⟩
  · intro F _ _ h2 h3
    have hq := Fintype.one_lt_card (α := F)
    rw [formula F h2 h3, Nat.gcd_rec 4, Nat.gcd_rec 6]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      intro h
      rw [show (Fintype.card F - 1) % 4 = (Fintype.card F % 12 - 1) % 4 by omega,
          show (Fintype.card F - 1) % 6 = (Fintype.card F % 12 - 1) % 6 by omega, h]
      norm_num
      <;> omega
  · intro F _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      intro h
      rw [exampleCard F _ (by decide) (by decide) h]
      decide
