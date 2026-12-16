import OMAStatements.S_mo_115874
import Mathlib

open OMA.S_mo_115874

namespace Descent

local instance group (F : FieldObj) : CommGroupWithZero F.Carrier where
  mul := F.mul
  one := F.one
  zero := F.zero
  inv := F.inv
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fun a => (F.mul_comm a F.one).trans (F.one_mul a)
  mul_comm := F.mul_comm
  zero_mul := F.zero_mul
  mul_zero := F.mul_zero
  exists_pair_ne := ⟨_, _, F.zero_ne_one⟩
  mul_inv_cancel := F.mul_inv_cancel
  inv_zero := F.inv_zero

variable {K : FrobField} {I : Type}

lemma power (F : FieldObj) (x : F.Carrier) (n : ℕ) : fpow F x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fpow, ih, pow_succ]; rfl

lemma it (i : ℕ) (x : K.field.Carrier) : iterFrob K i x = x ^ (K.q ^ i) := by
  induction i with
  | zero => simp [iterFrob]
  | succ i ih => rw [iterFrob, frob, power, ih, ← pow_mul, pow_succ]

def C (K : FrobField) (i : ℕ) (u x : K.field.Carrier) :=
  u * (x * (iterFrob K i u)⁻¹)

lemma comp (i : ℕ) (u v x : K.field.Carrier) :
    C K i u (C K i v x) = C K i (u * v) x := by
  simp only [C, it, mul_pow, mul_inv_rev]
  ac_rfl

lemma ident (i : ℕ) (x : K.field.Carrier) : C K i 1 x = x := by
  simp [C, it]

lemma nz (σ : FieldAut K) {x : K.field.Carrier} (h : x ≠ 0) : σ.toFun x ≠ 0 :=
  fun e => h ((Function.LeftInverse.injective σ.left_inv) (e.trans σ.map_zero.symm))

lemma equivC (σ : FieldAut K) (i : ℕ) (u x : K.field.Carrier) :
    σ.toFun (C K i u x) = C K i (σ.toFun u) (σ.toFun x) := by
  have hp (n : ℕ) : σ.toFun (fpow K.field u n) = fpow K.field (σ.toFun u) n := by
    induction n with
    | zero => exact σ.map_one
    | succ n ih => rw [fpow, σ.map_mul, ih, fpow]
  have hi : σ.toFun (iterFrob K i u) = iterFrob K i (σ.toFun u) := by
    rw [it, it, ← power, ← power, hp]
  unfold C
  rw [show ∀ a b, σ.toFun (a * b) = σ.toFun a * σ.toFun b from σ.map_mul,
      show ∀ a b, σ.toFun (a * b) = σ.toFun a * σ.toFun b from σ.map_mul,
      show ∀ a, σ.toFun a⁻¹ = (σ.toFun a)⁻¹ from σ.map_inv, hi]

lemma fixedC (i : ℕ) {u : K.field.Carrier} (hu : u ≠ 0)
    (hi : iterFrob K i u = u) (x : K.field.Carrier) : C K i u x = x := by
  rw [C, hi, mul_left_comm, mul_inv_cancel₀ hu, mul_one]

lemma periodic {d n : ℕ} {u : K.field.Carrier} (h : iterFrob K d u = u)
    (hd : d ∣ n) : iterFrob K n u = u := by
  obtain ⟨m, rfl⟩ := hd
  rw [it] at h ⊢
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

lemma model (φ : DrinfeldFamily K I) (u : K.field.Carrier) (hu : u ≠ 0) :
    ∃ ψ, IsIsoDrinfeld K φ ψ u := by
  refine ⟨⟨fun a => conjTwistPoly K u (φ.phi a), φ.deg, ?_, ?_⟩, hu, fun a i => rfl⟩
  · intro a
    change C K _ u _ ≠ 0
    exact mul_ne_zero hu (mul_ne_zero (φ.lead_ne_zero a)
      (inv_ne_zero (by rw [it]; exact pow_ne_zero _ hu)))
  · intro a i hi
    change C K i u ((φ.phi a).coeff i) = 0
    rw [C, φ.coeff_gt_deg a i hi]
    change u * (0 * _) = 0
    simp

lemma transfer {φ ψ : DrinfeldFamily K I} {w : K.field.Carrier}
    (τ : FieldAut K) (e : IsIsoDrinfeld K φ ψ w)
    (h : ∀ a i, τ.toFun ((ψ.phi a).coeff i) = (ψ.phi a).coeff i) :
    IsIsoDrinfeld K φ (actDrinfeld K τ φ) ((τ.toFun w)⁻¹ * w) := by
  have hw := nz τ e.1
  refine ⟨mul_ne_zero (inv_ne_zero hw) e.1, ?_⟩
  intro a i
  let x := (φ.phi a).coeff i
  have he : (ψ.phi a).coeff i = C K i w x := e.2 a i
  have ht := h a i
  rw [he, equivC] at ht
  change τ.toFun x = C K i _ x
  rw [← comp, ← ht, comp, inv_mul_cancel₀ hw, ident]

lemma sums (q d : ℕ) (hq : 2 ≤ q) (hd : 1 ≤ d) :
    (q - 1) * geomSum q d = q ^ d - 1 ∧
    (geomSum q d = 1 ↔ d = 1) ∧ (2 ≤ d → 1 < geomSum q d) := by
  have eq (n : ℕ) : (q - 1) * geomSum q n + 1 = q ^ n := by
    induction n with
    | zero => simp [geomSum]
    | succ n ih =>
      rw [geomSum, Nat.mul_add, Nat.add_right_comm, ih, pow_succ, Nat.mul_comm (q-1)]
      rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have e := eq d
  refine ⟨by omega, ?_⟩
  match d with
  | 0 => omega
  | 1 => simp [geomSum]
  | n+2 =>
    have hp : 0 < q ^ (n+1) := pow_pos (by omega) _
    have ht : 0 < q ^ n := pow_pos (by omega) _
    rw [geomSum, geomSum]
    omega

section Example

variable (L : Type) [Field L] [CharP L 2]

def binary : FrobField where
  field := ⟨L, 0, 1, (· + ·), Neg.neg, (· * ·), Inv.inv, zero_ne_one,
    add_assoc, add_comm, zero_add, add_neg_cancel, mul_assoc, mul_comm, one_mul,
    zero_mul, mul_zero, mul_add, fun _ => mul_inv_cancel₀, inv_zero⟩
  q := 2
  q_ge_two := le_rfl
  frob_add := by
    intro a b
    change (1 * (a + b)) * (a + b) = (1 * a) * a + (1 * b) * b
    simpa [pow_two] using add_pow_char a b 2

variable [Finite L]

noncomputable def fourth : FieldAut (binary L) :=
  let f := (frobeniusEquiv L 2).trans (frobeniusEquiv L 2)
  ⟨f, f.symm, f.symm_apply_apply, f.apply_symm_apply, map_zero f, map_one f,
   map_add f, map_mul f, map_inv₀ f⟩

lemma fourth_apply (x : L) : (fourth L).toFun x = x ^ 4 := by
  change (x ^ 2) ^ 2 = x ^ 4
  rw [← pow_mul]

variable {L}

def mono (x : L) (hx : x ≠ 0) : DrinfeldFamily (binary L) Unit where
  phi := fun _ => ⟨fun i => if i = 2 then x else (0 : L), 3, by
    intro i hi
    change (if i = 2 then x else (0 : L)) = 0
    exact if_neg (by omega)⟩
  deg := fun _ => 2
  lead_ne_zero := fun _ => hx
  coeff_gt_deg := by
    intro a i hi
    change (if i = 2 then x else (0 : L)) = 0
    exact if_neg (by omega)

def step (i : ℕ) (v : L) : L := iterFrob (binary L) i v

omit [Finite L] in
lemma iter2 (v : L) : step 2 v = v ^ 4 := by
  change 1 * (1 * v * v) * (1 * v * v) = v ^ 4
  ring

lemma monoIso (x : L) (hx : x ≠ 0) :
    IsIsoDrinfeld (binary L) (mono (x ^ 3) (pow_ne_zero _ hx)) (mono (1 : L) one_ne_zero) x := by
  refine ⟨hx, ?_⟩
  intro a i
  change (if i = 2 then (1 : L) else 0) =
    x * ((if i = 2 then x ^ 3 else 0) * (step i x)⁻¹)
  by_cases hi : i = 2
  · subst i
    rw [if_pos rfl, if_pos rfl, iter2, ← mul_assoc, ← pow_succ', mul_inv_cancel₀ (pow_ne_zero _ hx)]
  · simp [hi]

lemma monoFixed : IsDefinedOver (binary L) (IsFixedField _ (fun σ => σ = fourth L))
    (mono (1 : L) one_ne_zero) := by
  intro a i σ _
  have h (z : L) (hz : z = 1 ∨ z = 0) : σ.toFun z = z := by
    rcases hz with rfl | rfl
    · exact σ.map_one
    · exact σ.map_zero
  exact h (if i = 2 then 1 else 0) (by split <;> simp)

lemma witness : ∃ x : GaloisField 2 6, x ≠ 0 ∧ (x ^ 3) ^ 4 ≠ x ^ 3 := by
  have hc : 9 < Nat.card (GaloisField 2 6)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 6 (by decide)]
    decide
  obtain ⟨a, ha⟩ := exists_pow_ne_one_of_isCyclic (by decide : 9 ≠ 0) hc
  refine ⟨a, a.ne_zero, fun e => ha ?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  apply mul_right_cancel₀ (pow_ne_zero 3 a.ne_zero)
  rw [one_mul, ← pow_add]
  rw [← pow_mul] at e
  exact e

end Example

end Descent

open Descent

local instance (F : FieldObj) : CommGroupWithZero F.Carrier := group F

theorem OMA.solution : type_of% @OMA.S_mo_115874.main := by
  refine ⟨⟨fun K f i => ident i (f.coeff i), ?_, ?_, ?_, sums⟩, ?_, ?_⟩
  · intro K u v f _ _ i
    exact comp i u v (f.coeff i)
  · intro K I d sgn φ u h hu hf
    exact ⟨hu, fun a => (fixedC _ hu (periodic hf (h.1 a)) _).trans (h.2 a)⟩
  · intro K I φ u h e
    obtain ⟨a, ha⟩ := h
    let x := (φ.phi a).coeff 1
    have hx : x ≠ 0 := ha
    have hf : iterFrob K 1 u ≠ 0 := by rw [it]; exact pow_ne_zero _ e.1
    have he : x = u * (x * (iterFrob K 1 u)⁻¹) := e.2 a 1
    apply mul_right_cancel₀ hx
    change iterFrob K 1 u * x = u * x
    calc
      _ = iterFrob K 1 u * (u * (x * (iterFrob K 1 u)⁻¹)) := congrArg _ he
      _ = u * x := by rw [mul_left_comm, mul_left_comm (iterFrob K 1 u), mul_inv_cancel₀ hf, mul_one]
  · intro K G I d sgn φ c _ h
    refine ⟨?_, ?_, fun w ψ τ e ht => ⟨_, transfer τ e ht⟩⟩
    · intro u hu hc
      obtain ⟨ψ, e⟩ := model φ u⁻¹ (inv_ne_zero hu)
      refine ⟨ψ, e, ?_⟩
      intro a i σ hs
      let x := (φ.phi a).coeff i
      have he : (ψ.phi a).coeff i = C K i u⁻¹ x := e.2 a i
      have hx : σ.toFun x = C K i (c σ hs) x := (h σ hs).2 a i
      have hi : σ.toFun u⁻¹ = (σ.toFun u)⁻¹ := σ.map_inv u
      rw [he, equivC, hi, hx, comp, ← show σ.toFun u * u⁻¹ = c σ hs from hc σ hs, inv_mul_cancel_left₀ (nz σ hu)]
    · rintro ⟨σ, hs, hn⟩
      refine ⟨fun he => hn fun a i => he a i σ hs, ?_⟩
      intro hf v ψ hv e he
      have ht := transfer σ e (fun a i => he a i σ hs)
      rw [hf v hv σ hs, inv_mul_cancel₀ e.1] at ht
      exact hn fun a i => (ht.2 a i).trans (ident i _)
  · obtain ⟨x, hx, hn⟩ := witness
    let L := GaloisField 2 6
    let φ := mono (x ^ 3) (pow_ne_zero _ hx)
    let G := fun σ : FieldAut (binary L) => σ = fourth L
    have hφ : ¬ IsDefinedOver (binary L) (IsFixedField _ G) φ := by
      intro h
      exact hn ((fourth_apply L (x ^ 3)).symm.trans (h () 2 (fourth L) rfl))
    refine ⟨binary L, G, Unit, fun _ => x ^ 3, φ, mono (1 : L) one_ne_zero, x,
      rfl, ⟨fun _ => dvd_refl _, fun _ => rfl⟩, monoIso x hx, monoFixed, hφ, ?_⟩
    intro v ψ hv e h
    apply hφ
    intro a i
    by_cases hi : i = 2
    · subst i
      have he := (e.2 a 2).trans (fixedC 2 e.1 hv ((φ.phi a).coeff 2))
      rw [← he]
      exact h a 2
    · have he : (φ.phi a).coeff i = (binary L).field.zero := by
        change (if i = 2 then x ^ 3 else 0) = 0
        exact if_neg hi
      rw [he]
      exact fun σ _ => σ.map_zero
