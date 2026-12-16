import OMAStatements.S_mo_203888
import Mathlib

open OMA.S_mo_203888

namespace CoendProof

variable {R : CharZeroCommRing} {C : SmallCat} {ω : SuperFiberFunctor R C}
  {W : RModule R}

local instance ringInst (R : CharZeroCommRing) : CommRing R.Carrier :=
  @CommRing.ofMinimalAxioms R.Carrier ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
    R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.mul_comm R.one_mul R.left_distrib

lemma z (R : CharZeroCommRing) : R.zero = 0 := rfl
lemma u (R : CharZeroCommRing) : R.one = 1 := rfl
lemma ad (R : CharZeroCommRing) (x y : R.Carrier) : R.add x y = x + y := rfl
lemma ml (R : CharZeroCommRing) (x y : R.Carrier) : R.mul x y = x * y := rfl
lemma ng (R : CharZeroCommRing) (x : R.Carrier) : R.neg x = -x := rfl

lemma castN (R : CharZeroCommRing) (n : ℕ) : R.ofNat n = (n : R.Carrier) := by
  induction n with
  | zero => exact R.ofNat_zero.trans (Nat.cast_zero.symm)
  | succ n ih => rw [R.ofNat_succ, ih, Nat.cast_succ]; rfl

lemma nonzero (R : CharZeroCommRing) : R.one ≠ R.zero := by
  have h := R.char_zero 0
  rwa [R.ofNat_succ, R.ofNat_zero, R.zero_add] at h

lemma selfNeg {x : R.Carrier} (h : x = R.neg x) : x = R.zero := by
  have h2 : (R.ofNat 2) * x = 0 := by
    have hh : x + x = 0 := (congrArg (fun y => R.add y x) h).trans (R.add_left_neg x)
    rw [R.ofNat_succ 1, R.ofNat_succ 0, R.ofNat_zero, R.zero_add, ad, add_mul, u, one_mul, hh]
  have hi : R.ofNat 2 * R.inv (R.ofNat 2) = 1 := R.mul_inv_cancel _ (R.char_zero 1)
  change x = 0
  calc
    x = R.ofNat 2 * R.inv (R.ofNat 2) * x := by rw [hi, one_mul]
    _ = R.ofNat 2 * x * R.inv (R.ofNat 2) := mul_right_comm _ _ _
    _ = 0 := by rw [h2, zero_mul]

lemma cancelW {a b c : W.Carrier} (h : W.add a b = W.add a c) : b = c := by
  have t := congrArg (W.add (W.neg a)) h
  rwa [← W.add_assoc, ← W.add_assoc, W.add_left_neg, W.zero_add, W.zero_add] at t

lemma linZero {M : RModule R} (f : RLinearMap R M W) : f.toFun M.zero = W.zero := by
  apply cancelW (a := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, W.add_comm, W.zero_add]

lemma linNeg {M : RModule R} (f : RLinearMap R M W) (x : M.Carrier) :
    f.toFun (M.neg x) = W.neg (f.toFun x) := by
  apply cancelW (a := f.toFun x)
  rw [← f.map_add, M.add_comm, M.add_left_neg, linZero, W.add_comm, W.add_left_neg]

def ev (α : SuperDinat R C ω W) : CoendExpr R C ω → W.Carrier
  | .zero => W.zero
  | .gen g => α.comp g.obj g.row g.col
  | .add x y => W.add (ev α x) (ev α y)
  | .neg x => W.neg (ev α x)
  | .smul r x => W.smul r (ev α x)

lemma evFin (α : SuperDinat R C ω W) {n : ℕ} (f : Fin n → CoendExpr R C ω) :
    ev α (finSumExpr R C ω f) = finSumMod R W (fun i => ev α (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSumExpr, ev, finSumMod, ih]

lemma evSum (α : SuperDinat R C ω W) (d : SuperDim) (f : SuperIdx d → CoendExpr R C ω) :
    ev α (superSumExpr R C ω d f) = superSumMod R W d (fun i => ev α (f i)) := by
  rw [superSumExpr, ev, superSumMod, evFin, evFin]

lemma respects (α : SuperDinat R C ω W) {x y : CoendExpr R C ω} (h : CoendRel R C ω x y) :
    ev α x = ev α y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | add_congr _ _ i j => exact congrArg₂ W.add i j
  | neg_congr _ i => exact congrArg W.neg i
  | smul_congr r _ i => exact congrArg (W.smul r) i
  | add_assoc => exact W.add_assoc _ _ _
  | add_comm => exact W.add_comm _ _
  | zero_add => exact W.zero_add _
  | add_left_neg => exact W.add_left_neg _
  | smul_add => exact W.smul_add _ _ _
  | add_smul => exact W.add_smul _ _ _
  | smul_smul => exact W.smul_smul _ _ _
  | one_smul => exact W.one_smul _
  | dinat f i j =>
    rw [evSum, evSum]
    exact α.dinat f i j

def liftFamily (α : SuperDinat R C ω W) : RLinearMap R (SuperCoend R C ω) W where
  toFun := Quot.lift (ev α) (fun _ _ h => respects α h)
  map_add a b := by
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    rfl
  map_smul r a := by
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    rfl

lemma uniqueLift (α : SuperDinat R C ω W) (ψ : RLinearMap R (SuperCoend R C ω) W)
    (h : ∀ X i j, ψ.toFun (SuperCoend.ofGen X i j) = α.comp X i j)
    (x : (SuperCoend R C ω).Carrier) : ψ.toFun x = (liftFamily α).toFun x := by
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  induction e with
  | zero => exact linZero ψ
  | gen g => exact h g.obj g.row g.col
  | add x y i j =>
    exact (ψ.map_add (Quot.mk _ x) (Quot.mk _ y)).trans (congrArg₂ W.add i j)
  | neg x i => exact (linNeg ψ (Quot.mk _ x)).trans (congrArg W.neg i)
  | smul r x i => exact (ψ.map_smul r (Quot.mk _ x)).trans (congrArg (W.smul r) i)

abbrev regular (R : CharZeroCommRing) : RModule R where
  Carrier := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_left_neg := R.add_left_neg
  smul_add := R.left_distrib
  add_smul := fun r s x => add_mul r s x
  smul_smul := fun r s x => (R.mul_assoc r s x).symm
  one_smul := R.one_mul

lemma sumReg (R : CharZeroCommRing) {n : ℕ} (f : Fin n → R.Carrier) :
    finSumMod R (regular R) f = ∑ i, f i := by
  induction n with
  | zero => rw [Fin.sum_univ_zero]; rfl
  | succ n ih =>
    rw [finSumMod, Fin.sum_univ_castSucc, ih]
    rfl

local instance idxFin (d : SuperDim) : Fintype (SuperIdx d) := by
  unfold SuperIdx
  infer_instance

local instance idxDec (d : SuperDim) : DecidableEq (SuperIdx d) := by
  unfold SuperIdx
  infer_instance

lemma sumIdx (R : CharZeroCommRing) (d : SuperDim) (f : SuperIdx d → R.Carrier) :
    superSumMod R (regular R) d f = ∑ i, f i := by
  rw [superSumMod, sumReg, sumReg]
  exact (Fintype.sum_sum_type f).symm

lemma deltaEq (R : CharZeroCommRing) {d : SuperDim} (i j : SuperIdx d) :
    SuperIdx.delta R i j = if i = j then (1 : R.Carrier) else 0 := by
  cases i <;> cases j <;> simp [SuperIdx.delta, SuperIdx.beq, z, u, SuperIdx]

def counitFamily (R : CharZeroCommRing) (C : SmallCat) (ω : SuperFiberFunctor R C) :
    SuperDinat R C ω (regular R) where
  comp _ i j := SuperIdx.delta R i j
  dinat f i j := by
    rw [sumIdx, sumIdx]
    simp [regular, ml, deltaEq]

lemma dimension (R : CharZeroCommRing) (d : SuperDim) :
    catDim R d = R.add (R.ofNat d.evenDim) (R.neg (R.ofNat d.oddDim)) := by
  have pos (n : ℕ) : finSum R (fun _ : Fin n => R.one) = R.ofNat n := by
    induction n with
    | zero => exact R.ofNat_zero.symm
    | succ n ih => rw [finSum, ih, R.ofNat_succ]
  have neg (n : ℕ) : finSum R (fun _ : Fin n => R.neg R.one) = R.neg (R.ofNat n) := by
    induction n with
    | zero => simp [finSum, R.ofNat_zero, z, ng]
    | succ n ih => rw [finSum, ih, R.ofNat_succ, ad, ad, ng, ng, ng, neg_add]
  exact congrArg₂ R.add (pos _) (neg _)

lemma tensorDim (R : CharZeroCommRing) (d e : SuperDim) :
    catDim R (d.tensor e) = R.mul (catDim R d) (catDim R e) := by
  simp only [dimension, SuperDim.tensor, castN, ad, ng, ml, Nat.cast_add, Nat.cast_mul]
  ring

lemma oddDim (R : CharZeroCommRing) : catDim R ⟨0, 1⟩ = R.neg R.one := by
  simp [dimension, castN, ad, ng, u]

lemma obstruction (R : CharZeroCommRing) (F : SVecToVecFunctor R) : False := by
  have h := F.preserves_catDim ⟨0, 1⟩
  rw [oddDim, dimension] at h
  simp only [R.ofNat_zero, ng, z, neg_zero, ad, add_zero] at h
  apply R.char_zero (F.objDim ⟨0, 1⟩)
  rw [R.ofNat_succ, ← h, ad, z, neg_add_cancel]

lemma mapDimension {S : CharZeroCommRing} (χ : CRingHom R S) (d : SuperDim) :
    χ.toFun (catDim R d) = catDim S d := by
  have mapN (n : ℕ) : χ.toFun (R.ofNat n) = S.ofNat n := by
    induction n with
    | zero => rw [R.ofNat_zero, S.ofNat_zero, χ.map_zero]
    | succ n ih => rw [R.ofNat_succ, S.ofNat_succ, χ.map_add, χ.map_one, ih]
  rw [dimension, dimension, χ.map_add, χ.map_neg, mapN, mapN]

lemma signs (R : CharZeroCommRing) (p q : Parity) :
    coendBraidSign R p p q q = R.one ∧
    coendBraidSign R .even .odd .even .odd = R.neg R.one := by
  cases p <;> cases q <;> simp [coendBraidSign, Parity.sign, ml, ng, u]

variable {d : SuperDim} {n p : ℕ}

lemma adjSwap (i : ℕ) (hi : i + 1 < n) (T : TensorPow R d n) (f : Fin n → SuperIdx d) :
    adjTransp R d n i hi T f =
      R.mul (Parity.sign R (f ⟨i, by omega⟩).parity (f ⟨i+1, hi⟩).parity)
        (T (f ∘ Equiv.swap ⟨i, by omega⟩ ⟨i+1, hi⟩)) := by
  unfold adjTransp
  dsimp only
  apply congrArg
  apply congrArg T
  funext k
  simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff, apply_ite f]

lemma evenParity (x : SuperIdx ⟨p, 0⟩) : x.parity = .even := by
  cases x with
  | inl => rfl
  | inr i => exact Fin.elim0 i

lemma duplicate {T : TensorPow R ⟨p, 0⟩ n} (h : IsAlternating R ⟨p, 0⟩ n T)
    (f : Fin n → SuperIdx ⟨p, 0⟩) (a b : Fin n) (hab : a < b) (he : f a = f b) :
    T f = R.zero := by
  have hi : a.val + 1 < n := by omega
  let c : Fin n := ⟨a.val + 1, hi⟩
  have hc : c.val = a.val + 1 := rfl
  have hs := h a.val hi f
  simp only [adjSwap, evenParity, Parity.sign, R.one_mul] at hs
  change T (f ∘ Equiv.swap a c) = R.neg (T f) at hs
  by_cases hcb : c = b
  · rw [hcb] at hs
    have fix : f ∘ Equiv.swap a b = f := by
      funext k
      by_cases ka : k = a
      · simp [ka, he]
      by_cases kb : k = b
      · simp [kb, he]
      simp [Equiv.swap_apply_of_ne_of_ne ka kb]
    rw [fix] at hs
    exact selfNeg hs
  · have hlt : c < b := by omega
    have hdup : (f ∘ Equiv.swap a c) c = (f ∘ Equiv.swap a c) b := by
      simp only [Function.comp_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (ne_of_gt hab) (Ne.symm hcb), he]
    have hz := duplicate h _ c b hlt hdup
    rw [hz, ng, z] at hs
    change T f = 0
    exact neg_eq_zero.mp hs.symm
termination_by b.val - a.val
decreasing_by omega

lemma exterior (R : CharZeroCommRing) (p n : ℕ) (hp : p < n)
    (T : TensorPow R ⟨p, 0⟩ n) (h : IsAlternating R ⟨p, 0⟩ n T) :
    T = TensorPow.zero R ⟨p, 0⟩ n := by
  funext f
  have hc : Fintype.card (SuperIdx ⟨p, 0⟩) < Fintype.card (Fin n) := by
    simpa [SuperIdx] using hp
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact duplicate h f a b hlt he
  · exact duplicate h f b a hgt he.symm

lemma pure (R : CharZeroCommRing) (n : ℕ) (x : SuperIdx d) :
    ∃ T : TensorPow R d n, T ≠ TensorPow.zero R d n ∧
      ∀ i hi f, adjTransp R d n i hi T f =
        R.mul (Parity.sign R x.parity x.parity) (T f) := by
  classical
  let T : TensorPow R d n := fun f => if f = (fun _ => x) then R.one else R.zero
  refine ⟨T, ?_, ?_⟩
  · intro h
    have hx := congrFun h (fun _ => x)
    exact nonzero R (by simpa [T, TensorPow.zero] using hx)
  · intro i hi f
    rw [adjSwap]
    by_cases h : f = (fun _ => x)
    · subst f
      rfl
    · have hne (σ : Equiv.Perm (Fin n)) : f ∘ σ ≠ (fun _ => x) := by
        intro he
        apply h
        funext k
        obtain ⟨j, rfl⟩ := σ.surjective k
        exact congrFun he j
      simp only [T, if_neg (hne _), if_neg h, ml, z, mul_zero]

lemma altPure (R : CharZeroCommRing) (n : ℕ) (x : SuperIdx d) (hx : x.parity = .odd) :
    ∃ T : TensorPow R d n, IsAlternating R d n T ∧ T ≠ TensorPow.zero R d n := by
  obtain ⟨T, hn, ht⟩ := pure R n x
  refine ⟨T, fun i hi f => ?_, hn⟩
  rw [ht, hx, Parity.sign, ml, ng, u, neg_one_mul]
  rfl

lemma symPure (R : CharZeroCommRing) (n : ℕ) (x : SuperIdx d) (hx : x.parity = .even) :
    ∃ T : TensorPow R d n, IsSymmetric R d n T ∧ T ≠ TensorPow.zero R d n := by
  obtain ⟨T, hn, ht⟩ := pure R n x
  refine ⟨T, fun i hi f => ?_, hn⟩
  simp only [ht, hx, Parity.sign, R.one_mul]

lemma oddSquare (R : CharZeroCommRing) (T : TensorPow R ⟨0, 1⟩ 2)
    (h : IsSymmetric R ⟨0, 1⟩ 2 T) : T = TensorPow.zero R ⟨0, 1⟩ 2 := by
  have uniq (x : SuperIdx ⟨0, 1⟩) : x = .inr ⟨0, by decide⟩ := by
    cases x with
    | inl i => exact Fin.elim0 i
    | inr i => exact congrArg Sum.inr (Subsingleton.elim _ _)
  have hp (x : SuperIdx ⟨0, 1⟩) : x.parity = .odd := by rw [uniq x]; rfl
  funext f
  have fix (σ : Equiv.Perm (Fin 2)) : f ∘ σ = f :=
    funext fun k => (uniq _).trans (uniq _).symm
  have hs := h 0 (by decide) f
  rw [adjSwap, fix, hp, hp, Parity.sign, ml, ng, u, neg_one_mul] at hs
  exact selfNeg (R := R) hs.symm

def E : SuperIdx ⟨1, 1⟩ := .inl ⟨0, by decide⟩
def O : SuperIdx ⟨1, 1⟩ := .inr ⟨0, by decide⟩

lemma binary (x : SuperIdx ⟨1, 1⟩) : x = E ∨ x = O := by
  cases x with
  | inl i => exact Or.inl (congrArg Sum.inl (Subsingleton.elim _ _))
  | inr i => exact Or.inr (congrArg Sum.inr (Subsingleton.elim _ _))

set_option maxHeartbeats 1500000 in
lemma hook (R : CharZeroCommRing) (T : Tensor4 R ⟨1, 1⟩) (a b c e : SuperIdx ⟨1, 1⟩) :
    youngSym22 R ⟨1, 1⟩ T a b c e = R.zero := by
  rcases binary a with rfl | rfl <;>
    rcases binary b with rfl | rfl <;>
    rcases binary c with rfl | rfl <;>
    rcases binary e with rfl | rfl <;>
    simp only [youngSym22, Tensor4.sub, Tensor4.add, tau13, tau24, tau34, tau12,
      E, O, SuperIdx.parity, Parity.sign, ml, ad, ng, u, z, one_mul, neg_one_mul] <;>
    abel

lemma ordinary (R : CharZeroCommRing) :
    ∃ (T : Tensor4 R ⟨2, 0⟩) (a b c e : SuperIdx ⟨2, 0⟩),
      youngSym22 R ⟨2, 0⟩ T a b c e ≠ R.zero := by
  let x : SuperIdx ⟨2, 0⟩ := .inl ⟨0, by decide⟩
  let y : SuperIdx ⟨2, 0⟩ := .inl ⟨1, by decide⟩
  have h : y ≠ x := by
    intro he
    have hv : (1 : ℕ) = 0 := congrArg Fin.val (Sum.inl.inj he)
    contradiction
  let T : Tensor4 R ⟨2, 0⟩ := fun a b _ _ => if a = x ∧ b = x then R.one else R.zero
  refine ⟨T, x, x, y, y, ?_⟩
  have hv : youngSym22 R ⟨2, 0⟩ T x x y y = R.ofNat 4 := by
    simp [youngSym22, Tensor4.sub, Tensor4.add, tau13, tau24, tau34, tau12,
      evenParity, Parity.sign, T, h, ml, ad, ng, u, z, castN]
    <;> ring
  rw [hv]
  exact R.char_zero 3

end CoendProof

open CoendProof

theorem OMA.solution : type_of% @OMA.S_mo_203888.main := by
  refine ⟨?_, ?_, signs, ?_, ?_, ?_⟩
  · intro R C ω W α
    exact ⟨liftFamily α, fun _ _ _ => rfl, uniqueLift α⟩
  · intro R C ω
    exact ⟨liftFamily (counitFamily R C ω), fun _ _ _ => rfl⟩
  · intro R S χ C ω d
    exact ⟨rfl, mapDimension χ d⟩
  · intro R
    exact ⟨dimension R, tensorDim R, oddDim R, obstruction R⟩
  · intro R
    refine ⟨exterior R, ?_, oddSquare R, ?_, hook R, ordinary R⟩
    · intro n _
      exact altPure R n (.inr ⟨0, by decide⟩) rfl
    · intro n _
      exact ⟨altPure R n O rfl, symPure R n E rfl⟩
