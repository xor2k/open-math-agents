import OMAStatements.S_mo_374992
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Pi

open OMA.S_mo_374992

namespace Ribet

abbrev F (k : ℕ) := ZMod (k + 1)
abbrev V (k n : ℕ) := Fin n → F k

variable {k m n : ℕ} {hp : IsPrime (k + 1)}

lemma power (h : k + 1 ≥ 2) (a r : ℕ) :
    fpPow (k + 1) h a r = ((a : F k) ^ r : F k) := by
  induction r with
  | zero => rw [fpPow, pow_zero]; rfl
  | succ r ih =>
    rw [fpPow, pow_succ', ← ih]
    apply Fin.ext
    change _ % (k + 1) = ZMod.val ((a : F k) * _)
    erw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    rfl

lemma sum_eq (h : k + 1 ≥ 2) (l : ℕ) (f : ℕ → V k n) :
    vecSum (k + 1) h l f = ∑ i ∈ Finset.range l, f i := by
  induction l with
  | zero => erw [vecSum, Finset.range_zero, Finset.sum_empty]; rfl
  | succ l ih => erw [vecSum, Finset.sum_range_succ, ih]; rfl

variable [Fact (k + 1).Prime]

lemma pos (a : (F k)ˣ) : 1 ≤ ZMod.val (a : F k) := by
  exact Nat.pos_of_ne_zero (fun e => a.ne_zero (by
    rw [← ZMod.natCast_zmod_val (a : F k), e, Nat.cast_zero]))

def unitOf (a : ℕ) (ha : 1 ≤ a) (hlt : a < k + 1) : (F k)ˣ :=
  Units.mk0 (a : F k) (fun e => by
    have := ZMod.val_natCast_of_lt hlt
    rw [e, ZMod.val_zero] at this
    omega)

def rho (M : DeltaModule (k+1) n hp) (a : (F k)ˣ) : V k n →ₗ[F k] V k n where
  toFun := M.act _ (pos a) (ZMod.val_lt _)
  map_add' := M.act_add _ _ _
  map_smul' := M.act_smul _ _ _

lemma rho_nat (M : DeltaModule (k+1) n hp) (a : ℕ) (ha : 1 ≤ a) (hlt : a < k+1)
    (v : V k n) : rho M (unitOf a ha hlt) v = M.act a ha hlt v := by
  change M.act (ZMod.val (a : F k)) _ _ v = _
  congr 1
  exact ZMod.val_natCast_of_lt hlt

lemma rho_mul (M : DeltaModule (k+1) n hp) (a b : (F k)ˣ) (v : V k n) :
    rho M (a * b) v = rho M a (rho M b v) := by
  have e : ZMod.val ((a * b : (F k)ˣ) : F k) =
      (ZMod.val (a : F k) * ZMod.val (b : F k)) % (k+1) := ZMod.val_mul _ _
  have h := pos (a * b)
  rw [e] at h
  refine Eq.trans ?_ (M.act_mul _ _ (pos a) (ZMod.val_lt _) (pos b) (ZMod.val_lt _)
    h (Nat.mod_lt _ (Nat.succ_pos k)) v)
  change M.act _ (pos (a * b)) _ v = _
  congr 1

def wt (k r : ℕ) (a : (F k)ˣ) : F k :=
  (a : F k) ^ (k - r % k)

lemma wt_cancel (r : ℕ) (a : (F k)ˣ) :
    wt k r a * (a : F k) ^ r = 1 := by
  have hk : 0 < k := by
    have := (Fact.out : (k + 1).Prime).two_le
    omega
  have ha : (a : F k) ^ k = 1 := ZMod.pow_card_sub_one_eq_one a.ne_zero
  unfold wt
  rw [pow_eq_pow_mod r ha, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt r hk).le, ha]

def twist (M : DeltaModule (k+1) n hp) (r : ℕ) (a : (F k)ˣ) : V k n →ₗ[F k] V k n :=
  wt k r a • rho M a

lemma twist_mul (M : DeltaModule (k+1) n hp) (r : ℕ) (a b : (F k)ˣ) (v : V k n) :
    twist M r a (twist M r b v) = twist M r (a*b) v := by
  simp only [twist, LinearMap.smul_apply, map_smul, smul_smul, rho_mul, wt,
    Units.val_mul, mul_pow]
  rw [mul_comm]

def proj (M : DeltaModule (k+1) n hp) (r : ℕ) : V k n →ₗ[F k] V k n :=
  (k : F k) • ∑ a : (F k)ˣ, twist M r a

lemma proj_apply (M : DeltaModule (k+1) n hp) (r : ℕ) (v : V k n) :
    proj M r v = (k : F k) • ∑ a : (F k)ˣ, twist M r a v := by
  simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply]

lemma invariant (M : DeltaModule (k+1) n hp) (r : ℕ) (b : (F k)ˣ) (v : V k n) :
    twist M r b (proj M r v) = proj M r v ∧ proj M r (twist M r b v) = proj M r v := by
  simp only [proj_apply, map_smul, map_sum, twist_mul]
  constructor
  · exact congrArg ((k : F k) • ·) (Equiv.sum_comp (Equiv.mulLeft b) (fun a => twist M r a v))
  · exact congrArg ((k : F k) • ·) (Equiv.sum_comp (Equiv.mulRight b) (fun a => twist M r a v))

lemma norm_factor : (k : F k) * (Fintype.card (F k)ˣ : F k) = 1 := by
  have e : (k : F k) + 1 = 0 := by
    rw [← Nat.cast_add_one]
    exact ZMod.natCast_self (k+1)
  have he : (k : F k) = -1 := eq_neg_of_add_eq_zero_left e
  rw [Fintype.card_units, ZMod.card, Nat.add_sub_cancel, he, neg_mul_neg, one_mul]

lemma fix_map {W : Type} [AddCommGroup W] [Module (F k) W]
    (M : DeltaModule (k+1) n hp) (r : ℕ) (v : V k n) (f : V k n →ₗ[F k] W)
    (h : ∀ a, f (twist M r a v) = f v) : f (proj M r v) = f v := by
  rw [proj_apply, map_smul, map_sum]
  simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (F k),
    smul_smul, norm_factor, one_smul]

lemma untwist (M : DeltaModule (k+1) n hp) (r : ℕ) (a : (F k)ˣ) (v : V k n) :
    rho M a v = (a : F k) ^ r • twist M r a v := by
  rw [twist, LinearMap.smul_apply, smul_smul, mul_comm, wt_cancel, one_smul]

lemma eig_iff (M : DeltaModule (k+1) n hp) (r : ℕ) (v : V k n) :
    InEigenspace M r v ↔ ∀ a, twist M r a v = v := by
  constructor
  · intro h a
    have e := h _ (pos a) (ZMod.val_lt _)
    erw [power, ZMod.natCast_zmod_val] at e
    change rho M a v = (a : F k) ^ r • v at e
    rw [twist, LinearMap.smul_apply, e, smul_smul, wt_cancel, one_smul]
  · intro h a ha hlt
    rw [power, ← rho_nat M a ha hlt v, untwist M r, h]
    rfl

lemma char_eq (M : DeltaModule (k+1) n hp) (r : ℕ) (v : V k n) :
    charProj M r v = proj M r v := by
  have hk : k < k + 1 := Nat.lt_succ_self _
  have ec : (⟨k, hk⟩ : Fin (k+1)) = (k : F k) := by
    apply Fin.ext
    exact (ZMod.val_natCast_of_lt hk).symm
  unfold charProj
  dsimp only [Nat.add_sub_cancel]
  erw [sum_eq, proj_apply, ec]
  refine congrArg (fun w : V k n => (k : F k) • w) ?_
  refine Finset.sum_bij (fun i hi => unitOf (i+1) (Nat.succ_pos _) (Nat.succ_lt_succ
    (Finset.mem_range.mp hi))) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i hi j hj e
    have eq := congrArg (fun u : (F k)ˣ => ZMod.val (u : F k)) e
    change ZMod.val ((i+1 : ℕ) : F k) = ZMod.val ((j+1 : ℕ) : F k) at eq
    rw [ZMod.val_natCast_of_lt (Nat.succ_lt_succ (Finset.mem_range.mp hi)),
        ZMod.val_natCast_of_lt (Nat.succ_lt_succ (Finset.mem_range.mp hj))] at eq
    exact Nat.succ.inj eq
  · intro a _
    have hl := pos a
    have hu := ZMod.val_lt (a : F k)
    refine ⟨ZMod.val (a : F k) - 1, Finset.mem_range.mpr (by omega), ?_⟩
    apply Units.ext
    change ((ZMod.val (a : F k) - 1 + 1 : ℕ) : F k) = (a : F k)
    rw [Nat.sub_add_cancel hl, ZMod.natCast_zmod_val]
  · intro i hi
    rw [dif_pos (Finset.mem_range.mp hi), power, twist, LinearMap.smul_apply, rho_nat]
    rfl

lemma transfer (A : DeltaModule (k+1) m hp) (G : DeltaModule (k+1) n hp)
    (r : ℕ) (e : ArtinIso A G) :
    HasNonzeroEigenspace A r ↔ HasNonzeroEigenspace G r := by
  let f : V k m →ₗ[F k] V k n :=
    { toFun := e.toFun
      map_add' := e.map_add
      map_smul' := e.map_smul }
  have inj : Function.Injective f := Function.LeftInverse.injective e.left_inv
  have he (v : V k m) : InEigenspace A r v ↔ InEigenspace G r (f v) := by
    constructor
    · intro h a ha hlt
      change G.act a ha hlt (e.toFun v) = _
      erw [← e.map_act, h a ha hlt, e.map_smul]
      rfl
    · intro h a ha hlt
      apply inj
      change e.toFun (A.act a ha hlt v) = e.toFun _
      erw [e.map_act, e.map_smul, h a ha hlt]
      rfl
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨f v, ?_, (he v).mp h⟩
    change f v ≠ 0
    exact fun eq => hv (inj (eq.trans (map_zero f).symm))
  · rintro ⟨w, hw, h⟩
    let v : V k m := e.invFun w
    have ev : f v = w := e.right_inv w
    refine ⟨v, ?_, (he v).mpr (by rw [ev]; exact h)⟩
    change v ≠ 0
    exact fun eq => hw (ev.symm.trans ((congrArg f eq).trans (map_zero f)))

lemma proj_fix (M : DeltaModule (k+1) n hp) (r : ℕ) (v : V k n)
    (hv : InEigenspace M r v) : proj M r v = v :=
  fix_map M r v (LinearMap.id : V k n →ₗ[F k] V k n) ((eig_iff M r v).mp hv)

lemma quotient (M : DeltaModule (k+1) n hp) (r : ℕ) :
    HasNonzeroEigenspace M r ↔ HasDegreePQuotient M r := by
  constructor
  · rintro ⟨v, hv, h⟩
    change V k n at v
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hzero
      exact hv (funext hzero)
    let f : V k n →ₗ[F k] F k := (LinearMap.proj i).comp (proj M r)
    have fv : f v ≠ 0 := by
      change proj M r v i ≠ 0
      rw [proj_fix M r v h]
      exact hi
    refine ⟨f, fun v w => map_add f v w, fun c v => map_smul f (show F k from c) (show V k n from v), ?_, ?_⟩
    · intro y
      change F k at y
      refine ⟨(y / f v) • v, ?_⟩
      change f ((y / f v) • v) = y
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ fv]
    · intro a ha hlt w
      change V k n at w
      have hw : f (twist M r (unitOf a ha hlt) w) = f w :=
        congrFun (invariant M r (unitOf a ha hlt) w).2 i
      rw [power, ← rho_nat M a ha hlt w, untwist M r, map_smul, hw]
      rfl
  · rintro ⟨ψ, hadd, hsmul, hsurj, heq⟩
    let f : V k n →ₗ[F k] F k :=
      { toFun := ψ
        map_add' := hadd
        map_smul' := hsmul }
    obtain ⟨v, hv⟩ := hsurj (1 : F k)
    change V k n at v
    change f v = 1 at hv
    have hf (a : (F k)ˣ) : f (twist M r a v) = f v := by
      have e := heq _ (pos a) (ZMod.val_lt _) v
      erw [power, ZMod.natCast_zmod_val] at e
      change f (rho M a v) = (a : F k) ^ r * f v at e
      rw [twist, LinearMap.smul_apply, map_smul, e, smul_eq_mul,
        ← mul_assoc, wt_cancel, one_mul]
    refine ⟨proj M r v, ?_, (eig_iff M r _).mpr (fun a => (invariant M r a v).1)⟩
    change proj M r v ≠ 0
    intro hz
    have e := fix_map M r v f hf
    rw [hz, map_zero, hv] at e
    exact zero_ne_one e

end Ribet

open Ribet

theorem OMA.solution : type_of% @OMA.S_mo_374992.main := by
  constructor
  · intro p n hp M r v
    cases p with
    | zero => have := hp.1; omega
    | succ k =>
      letI : Fact (k + 1).Prime := ⟨Nat.prime_def.mpr hp⟩
      change V k n at v
      erw [char_eq M r v]
      exact ⟨(eig_iff M r _).mpr (fun a => (invariant M r a v).1), proj_fix M r v⟩
  · intro p m n hp A G r e
    cases p with
    | zero => have := hp.1; omega
    | succ k =>
      letI : Fact (k + 1).Prime := ⟨Nat.prime_def.mpr hp⟩
      exact (transfer A G r e).trans (Ribet.quotient G r)
