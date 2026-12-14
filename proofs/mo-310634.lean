import OMAStatements.S_mo_310634
import Mathlib

open OMA.S_mo_310634

namespace TorsionProof

lemma mapZero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have e := congrArg (B.add (B.neg (f.toFun A.zero))) h
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at e
  exact e.symm

lemma mapN {A B : AbGroup} (f : AbHom A B) (n : ℕ) (x : A.Carrier) :
    f.toFun (nsmul A n x) = nsmul B n (f.toFun x) := by
  induction n with
  | zero => exact mapZero f
  | succ n ih => rw [nsmul, f.map_add, ih, nsmul]

lemma addN (A : AbGroup) (n : ℕ) (x y : A.Carrier) :
    nsmul A n (A.add x y) = A.add (nsmul A n x) (nsmul A n y) := by
  induction n with
  | zero => simp [nsmul, A.zero_add]
  | succ n ih =>
    simp only [nsmul, ih, A.add_assoc]
    rw [← A.add_assoc (nsmul A n y), A.add_comm (nsmul A n y) x, A.add_assoc]

lemma liftT {A B C : AbGroup} (e : ShortExactSeq A B C) {n : ℕ}
    (h : IsNDivisible A n) (y : C.Carrier) (hy : IsNTorsion C n y) :
    ∃ x, IsNTorsion B n x ∧ e.surj.toFun x = y := by
  obtain ⟨b, rfl⟩ := e.surj_surjective y
  obtain ⟨a, ha⟩ := (e.exact_im_eq_ker (nsmul B n b)).mp (by rw [mapN]; exact hy)
  obtain ⟨c, hc⟩ := h (A.neg a)
  refine ⟨B.add (e.inj.toFun c) b, ?_, ?_⟩
  · unfold IsNTorsion
    rw [addN, ← mapN, hc, ← ha, ← e.inj.map_add, A.add_left_neg, mapZero]
  · rw [e.surj.map_add, (e.exact_im_eq_ker _).mpr ⟨c, rfl⟩, C.zero_add]

lemma descend {A B C : AbGroup} (e : ShortExactSeq A B C) {n : ℕ}
    (h : IsNDivisible A n) (hb : HasNoNTorsion B n) : HasNoNTorsion C n := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := liftT e h y hy
  rw [hb x hx, mapZero]

lemma cyclic (n : ℕ) (hn : 1 ≤ n) (x : Fin n) :
    IsNTorsion (zmodAbGroup n hn) n x := by
  have aux (k : ℕ) :
      (show Fin n from nsmul (zmodAbGroup n hn) k x).val = k * x.val % n := by
    induction k with
    | zero => simp [nsmul, zmodAbGroup]
    | succ k ih =>
      change ((show Fin n from nsmul (zmodAbGroup n hn) k x).val + x.val) % n = _
      rw [ih, Nat.mod_add_mod, Nat.succ_mul]
  apply Fin.ext
  rw [aux, Nat.mul_mod_right]
  rfl

lemma powMod (p t n : ℕ) : modPow p t n = t ^ n % p := by
  induction n with
  | zero => simp [modPow]
  | succ n ih => rw [modPow, ih, Nat.mod_mul_mod, pow_succ]

lemma fermat (p a : ℕ) (hp : IsPrimeNat p) : modPow p a p = a % p := by
  letI : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
  rw [powMod]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow]
  simpa only [ZMod.card] using FiniteField.pow_card (a : ZMod p)

lemma castRem (p : ℕ) (a : ℤ) : ((a % (p : ℤ) : ℤ) : ZMod p) = (a : ZMod p) :=
  (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (Int.emod_emod _ _)

lemma sep (p k u t : ℕ) (hp : 1 < p) (hu : u * (k + 1) % p = 1) :
    ((u : ℤ) * ((t : ℤ) * kummerDerivEval p (k+1) t -
      ((k+1 : ℕ) : ℤ) * kummerPolyEval p (k+1) t)) % (p : ℤ) = 1 := by
  have hu' : ((u * (k+1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hu.trans (Nat.mod_eq_of_lt hp).symm)
  have ht : (modPow p t (k+1) : ZMod p) = ((modPow p t k * t : ℕ) : ZMod p) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact Nat.mod_mod _ _
  refine Eq.trans ((ZMod.intCast_eq_intCast_iff' _ 1 p).mp ?_) (Int.emod_eq_of_lt (by decide) (by omega))
  simp only [kummerDerivEval, kummerPolyEval, Int.cast_mul, Int.cast_sub, castRem,
    Int.cast_natCast, Int.cast_one, ht, Nat.cast_mul]
  push_cast at hu' ⊢
  linear_combination hu'

lemma residue {s : ℕ} (d : Fin s → ℕ) (hd : ∀ i, 1 ≤ d i)
    (x : Fin s → ℤ) (i : Fin s) :
    ((ext1ModMap s d hd x i).val : ℤ) = x i % (d i : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := hd i; omega))

lemma relation (b s : ℕ) (d : Fin s → ℕ) (hd : ∀ i, 1 ≤ d i) (x y : Fin s → ℤ) :
    Ext1Rel b s d x y ↔ ext1ModMap s d hd x = ext1ModMap s d hd y := by
  constructor
  · rintro ⟨f, hf⟩
    funext i
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [residue, residue]
    exact (Int.modEq_iff_dvd.mpr ⟨f ⟨b + i.val, by omega⟩, hf i⟩).symm
  · intro h
    have div (i : Fin s) : (d i : ℤ) ∣ x i - y i := by
      apply Int.modEq_iff_dvd.mp
      unfold Int.ModEq
      rw [← residue d hd y, ← residue d hd x, h]
    choose g hg using div
    refine ⟨fun j => if hj : j.val - b < s then g ⟨j.val - b, hj⟩ else 0, ?_⟩
    intro i
    simpa [dualDiagMap, i.isLt] using hg i

def sequence (B : AbGroup) : ShortExactSeq trivialAbGroup B B where
  inj := ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm⟩
  surj := ⟨id, fun _ _ => rfl⟩
  inj_injective := by intros; rfl
  surj_surjective := fun b => ⟨b, rfl⟩
  exact_im_eq_ker := by
    intro b
    exact ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

end TorsionProof

open TorsionProof

theorem OMA.solution : type_of% @OMA.S_mo_310634.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B C e n h
    refine ⟨?_, liftT e h, descend e h⟩
    intro x hx h0
    obtain ⟨a, rfl⟩ := (e.exact_im_eq_ker x).mp h0
    refine ⟨a, e.inj_injective _ _ ?_, rfl⟩
    rw [mapN, mapZero]
    exact hx
  · intro G A B C e n hn hg ha hk
    apply descend e ha
    intro x hx
    obtain ⟨f, hf⟩ := hk x hx
    apply hf
    intro g
    obtain ⟨v, rfl⟩ := hg g
    rw [mapN]
    exact cyclic n hn (f.toFun v)
  · intro b s d hd
    refine ⟨?_, relation b s d hd, ?_⟩
    · intro r
      refine ⟨fun i => (r i).val, ?_⟩
      funext i
      apply Fin.ext
      apply Int.ofNat_inj.mp
      rw [residue]
      exact Int.emod_eq_of_lt (by simp) (by exact_mod_cast (r i).isLt)
    · intro x y i
      apply Int.ofNat_inj.mp
      rw [Int.natCast_emod, Int.natCast_add, residue, residue, residue]
      exact Int.add_emod _ _ _
  · intro b d x y
    exact ⟨fun _ => 0, fun i => Fin.elim0 i⟩
  · intro A B f hf h n hn x hx
    apply hf
    rw [mapZero]
    apply h n hn
    unfold IsNTorsion at *
    rw [← mapN, hx, mapZero]
  · intro p n hp hn h
    obtain ⟨u, hu, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime h hp.1
    rw [Nat.mul_comm] at he
    refine ⟨u, hu, he, ?_⟩
    cases n with
    | zero => omega
    | succ k => exact fun t => sep p k u t hp.1 he
  · intro p hp
    constructor
    · intro t
      cases p with
      | zero => rfl
      | succ k => exact Int.mul_emod_right _ _
    · intro a
      rw [fermat p a hp]
  · refine ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ?_, ?_⟩
    · refine ⟨Prod.fst, ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
      rintro f ⟨hz, ho, ha, hm⟩
      have he : f dualF2Eps = false := by
        have h := hm dualF2Eps dualF2Eps
        change f dualF2Zero = _ at h
        rw [hz, Bool.and_self] at h
        exact h.symm
      have ht := ha dualF2One dualF2Eps
      rw [ho, he] at ht
      funext ⟨a, b⟩
      cases a <;> cases b
      · exact hz
      · exact he
      · exact ho
      · exact ht
    · refine ⟨sequence _, fun f _ => mapZero f, ?_⟩
      intro h
      have bad := h (⟨1, by decide⟩ : Fin 2) (by rfl)
      exact absurd (congrArg Fin.val bad) (by decide)
