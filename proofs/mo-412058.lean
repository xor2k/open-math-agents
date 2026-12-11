import OMAStatements.S_mo_412058
import Mathlib

namespace OMA412058

open OMA.S_mo_412058

private theorem part1 : Part1 := by
  intro R D Θ M G _ _ _ _ _ A MM F F1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m f ξ P s
    have h := A.emb_comm_R ξ f
    have hh : A.emb ξ * A.ι f = A.ι f * A.emb ξ + A.ι (A.actR ξ f) := by
      rw [← h]
      abel
    simp only [kosDiff1Sign, ← F.balanced, ← MM.rmul_mul, A.emb_smul,
      ← mul_assoc, hh, MM.rmul_add_right, F.add_left, add_mul, F.add_right, add_zsmul,
      one_zsmul]
    rw [F.balanced, smul_add]
    abel
  · intro m f ξ P
    have h := A.emb_comm_R ξ f
    have hh : A.emb ξ * A.ι f = A.ι f * A.emb ξ + A.ι (A.actR ξ f) := by
      rw [← h]
      abel
    simp only [kosDiff1, A.emb_smul]
    constructor
    · rw [← MM.rmul_mul, F.balanced, mul_assoc]
    · rw [← F.balanced, ← MM.rmul_mul, ← mul_assoc, hh, MM.rmul_add_right,
        F.add_left, add_mul, F.add_right, F.balanced m (A.actR ξ f)]
      abel
  · intro m ξ P
    simp [kosAug0, MM.rmul_mul]
  · intro m ξ P
    rw [kosDiff2, A.bracket_self, F1.zero_ξ]
    abel
  · intro m x y P
    have h : A.emb x * A.emb y = A.emb y * A.emb x + A.emb (A.bracket x y) := by
      rw [← A.emb_bracket]
      abel
    simp only [kosDiff1, ← MM.rmul_mul, ← mul_assoc, h, MM.rmul_add_right, F.add_left,
      add_mul, F.add_right]
    abel

private theorem part2 : Part2 := by
  intro R D Θ M G _ _ _ _ _ A MM F0 F1 actG ha hs h0 h1
  exact ⟨fun _ _ _ => MM.rmul_mul _ _ _, by
    intro m ξ P Q
    simp [kosDiff1, hs, h0, mul_assoc], by
    intro m x y P Q
    simp [kosDiff2, ha, hs, h1, mul_assoc]⟩

private abbrev Chain := KosChain

private def tail {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod (n+1) M) :
    CommDerivMod n M where
  act x i := C.act x i.succ
  act_add x y i := C.act_add x y i.succ
  act_zero i := C.act_zero i.succ
  act_comm x i j := C.act_comm x i.succ j.succ

private def slice {n : Nat} {M : Type} (c : Chain (n+1) M) (b : Bool) (a : Nat) :
    Chain n M :=
  fun I α => c (Fin.cases b I) (Fin.cases a α)

private def join {n : Nat} {M : Type} (u : Bool → Nat → Chain n M) : Chain (n+1) M :=
  fun I α => u (I 0) (α 0) (fun k => I k.succ) (fun k => α k.succ)

private theorem cases_eta {n : Nat} {X : Type} (f : Fin (n+1) → X) :
    Fin.cases (f 0) (fun k => f k.succ) = f := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp

@[simp] private theorem slice_join {n : Nat} {M : Type} (u : Bool → Nat → Chain n M)
    (b a) : slice (join u) b a = u b a := by
  rfl

private theorem join_slice {n : Nat} {M : Type} (c : Chain (n+1) M) :
    join (slice c) = c := by
  funext I α
  simp [join, slice, cases_eta]

private theorem slice_inj {n : Nat} {M : Type} {c e : Chain (n+1) M}
    (h : ∀ b a, slice c b a = slice e b a) : c = e := by
  rw [← join_slice c, ← join_slice e]
  congr 1
  funext b a
  exact h b a

private theorem sum_map {n : Nat} {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (L : M →+ N) (f : Fin n → M) : L (sumFin n f) = sumFin n (fun k => L (f k)) := by
  induction n with
  | zero => exact L.map_zero
  | succ n ih => simp only [sumFin, map_add, ih]

private theorem diff_map {n : Nat} {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (C : CommDerivMod n M) (D : CommDerivMod n N) (L : M →+ N)
    (h : ∀ x k, L (C.act x k) = D.act (L x) k) (c : Chain n M) :
    kosDiffAll D (fun I α => L (c I α)) = fun I α => L (kosDiffAll C c I α) := by
  funext I α
  simp only [kosDiffAll, sum_map]
  congr 1
  funext k
  split_ifs <;> simp_all

private def actHom {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod n M)
    (k : Fin n) : M →+ M := ⟨⟨fun x => C.act x k, C.act_zero k⟩, fun x y => C.act_add x y k⟩

private def prodCM {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod n M) :
    CommDerivMod n (M × M) where
  act x k := (C.act x.1 k, C.act x.2 k)
  act_add x y k := Prod.ext (C.act_add x.1 y.1 k) (C.act_add x.2 y.2 k)
  act_zero k := Prod.ext (C.act_zero k) (C.act_zero k)
  act_comm x i j := Prod.ext (C.act_comm x.1 i j) (C.act_comm x.2 i j)

@[simp] private theorem diff_zero {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod n M) : kosDiffAll C 0 = 0 := by
  exact diff_map C C (0 : M →+ M) (by simp [C.act_zero]) 0

@[simp] private theorem diff_add {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod n M) (c e : Chain n M) :
    kosDiffAll C (c + e) = kosDiffAll C c + kosDiffAll C e := by
  let u : Chain n (M × M) := fun I α => (c I α, e I α)
  have h₁ := diff_map (prodCM C) C (AddMonoidHom.fst M M) (fun _ _ => rfl) u
  have h₂ := diff_map (prodCM C) C (AddMonoidHom.snd M M) (fun _ _ => rfl) u
  have h₃ := diff_map (prodCM C) C
    (AddMonoidHom.fst M M + AddMonoidHom.snd M M) (fun x k => (C.act_add x.1 x.2 k).symm) u
  exact h₃.trans (congrArg₂ (· + ·) h₁.symm h₂.symm)

private def diffHom {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod n M) :
    Chain n M →+ Chain n M := ⟨⟨kosDiffAll C, diff_zero C⟩, diff_add C⟩

@[simp] private theorem diff_neg {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod n M) (c : Chain n M) :
    kosDiffAll C (-c) = -kosDiffAll C c := (diffHom C).map_neg c

@[simp] private theorem diff_sub {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod n M) (c e : Chain n M) :
    kosDiffAll C (c - e) = kosDiffAll C c - kosDiffAll C e := (diffHom C).map_sub c e

private def headAct {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod (n+1) M)
    (c : Chain n M) : Chain n M := fun I α => C.act (c I α) 0

@[simp] private theorem head_zero {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod (n+1) M) : headAct C 0 = 0 := by
  funext I α
  exact C.act_zero 0

private theorem diff_head {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod (n+1) M) (c : Chain n M) :
    kosDiffAll (tail C) (headAct C c) = headAct C (kosDiffAll (tail C) c) :=
  diff_map (tail C) (tail C) (actHom C 0) (fun x k => C.act_comm x k.succ 0) c

private def shift {X : Type} [Zero X] (u : Nat → X) : Nat → X
  | 0 => 0
  | a+1 => u a

private def coordDiff {X : Type} [AddCommGroup X] (A : X → X) (u : Nat → X) (a : Nat) : X :=
  A (u a) - shift u a

private theorem diff_coord {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod (n+1) M) (u : Nat → Chain n M) (a : Nat) :
    kosDiffAll (tail C) (coordDiff (headAct C) u a) =
      coordDiff (headAct C) (fun a => kosDiffAll (tail C) (u a)) a := by
  cases a <;> simp [coordDiff, shift, diff_head]

private theorem set_head {n : Nat} (b b' : Bool) (I : Fin n → Bool) :
    setBit (Fin.cases b I) 0 b' = Fin.cases b' I := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [setBit]

private theorem set_tail {n : Nat} (b b' : Bool) (I : Fin n → Bool) (i : Fin n) :
    setBit (Fin.cases b I) i.succ b' = Fin.cases b (setBit I i b') := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [setBit, Ne.symm (Fin.succ_ne_zero _)]

private theorem dec_head {n : Nat} (a : Nat) (α : Fin n → Nat) :
    decCoord (Fin.cases a α) 0 = Fin.cases (a-1) α := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [decCoord]

private theorem dec_tail {n : Nat} (a : Nat) (α : Fin n → Nat) (i : Fin n) :
    decCoord (Fin.cases a α) i.succ = Fin.cases a (decCoord α i) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [decCoord, Ne.symm (Fin.succ_ne_zero _)]

private theorem sign_tail {n : Nat} (b : Bool) (I : Fin n → Bool) (i : Fin n) :
    kosSign (Fin.cases b I) i.succ = if b then -kosSign I i else kosSign I i := by
  cases i with
  | mk j hj =>
    change (if ((if b then 1 else 0) + countBefore I ⟨j, hj⟩) % 2 = 0
      then (1 : Int) else -1) = _
    cases b
    · simp [kosSign]
    · simp only [kosSign, if_true]
      split_ifs <;> first | rfl | omega

private theorem sign_head {n : Nat} (I : Fin (n+1) → Bool) : kosSign I 0 = 1 := rfl

private theorem sum_neg {n : Nat} {M : Type} [AddCommGroup M] (f : Fin n → M) :
    sumFin n (fun k => - f k) = -sumFin n f := by
  exact (sum_map (-(AddMonoidHom.id M)) f).symm

private theorem sum_succ {n : Nat} {M : Type} [AddCommGroup M] (f : Fin (n+1) → M) :
    sumFin (n+1) f = f 0 + sumFin n (fun i => f i.succ) := rfl

@[simp] private theorem slice_diff_false {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod (n+1) M) (c : Chain (n+1) M) (a : Nat) :
    slice (kosDiffAll C c) false a =
      coordDiff (headAct C) (slice c true) a + kosDiffAll (tail C) (slice c false a) := by
  funext I α
  simp only [slice, kosDiffAll, sum_succ, Fin.cases_zero, Fin.cases_succ, Bool.false_eq_true,
    ↓reduceIte, set_head, dec_head, sign_tail, set_tail, dec_tail, Pi.add_apply]
  congr 1
  cases a <;> simp [sign_head, coordDiff, headAct, shift, slice]

@[simp] private theorem slice_diff_true {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod (n+1) M) (c : Chain (n+1) M) (a : Nat) :
    slice (kosDiffAll C c) true a = -kosDiffAll (tail C) (slice c true a) := by
  funext I α
  simp only [slice, kosDiffAll, sum_succ, Fin.cases_zero, Fin.cases_succ,
    ↓reduceIte, zero_add, sign_tail, set_tail, dec_tail, Pi.neg_apply, tail]
  rw [← sum_neg]
  congr 1
  funext k
  cases I k <;> simp [*]

private theorem coord_neg {X : Type} [AddCommGroup X] (A : X →+ X) (u : Nat → X) (a : Nat) :
    coordDiff A (fun j => -u j) a = -coordDiff A u a := by
  cases a <;> simp [coordDiff, shift, sub_eq_add_neg, add_comm]

private def headActHom {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod (n+1) M) :
    Chain n M →+ Chain n M where
  toFun := headAct C
  map_zero' := head_zero C
  map_add' x y := by
    funext I α
    exact C.act_add (x I α) (y I α) 0

private theorem diff_sq {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod n M) (c : Chain n M) : kosDiffAll C (kosDiffAll C c) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply slice_inj
    intro b a
    have hz : slice (0 : Chain (n+1) M) b a = 0 := rfl
    cases b
    · rw [slice_diff_false, slice_diff_false, diff_add, diff_coord, ih, add_zero, hz]
      have he : slice (kosDiffAll C c) true = fun j => -kosDiffAll (tail C) (slice c true j) :=
        funext (slice_diff_true C c)
      rw [he, show headAct C = ⇑(headActHom C) from rfl, coord_neg, neg_add_cancel]
    · rw [slice_diff_true, slice_diff_true, diff_neg, ih, neg_zero, neg_zero, hz]


private theorem pop_head {n : Nat} (b : Bool) (I : Fin n → Bool) :
    popcount (Fin.cases b I) = (if b then 1 else 0) + popcount I := rfl

private theorem pop_set {n : Nat} (I : Fin n → Bool) (k : Fin n) (h : I k = false) :
    popcount (setBit I k true) = popcount I + 1 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [← cases_eta I] at h ⊢
    revert h
    refine Fin.cases ?_ (fun i => ?_) k
    · intro h
      rw [set_head, pop_head, pop_head]
      change I 0 = false at h
      simp [h, Nat.add_comm]
    · intro h
      rw [set_tail, pop_head, pop_head, ih _ _ h, Nat.add_assoc]

private theorem diff_degree {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod n M) (c : Chain n M) (p : Nat) (hc : InDegree c (p+1)) :
    InDegree (kosDiffAll C c) p := by
  intro I α hI
  have he (k : Fin n) (hk : I k = false) (β : Fin n → Nat) :
      c (setBit I k true) β = 0 := by
    apply hc
    rw [pop_set _ _ hk]
    exact fun h => hI (Nat.add_right_cancel h)
  unfold kosDiffAll
  have hz : (fun k : Fin n =>
        if I k then 0 else
          kosSign I k • (C.act (c (setBit I k true) α) k -
            if α k = 0 then 0 else c (setBit I k true) (decCoord α k))) = fun _ => 0 := by
    funext k
    cases hk : I k
    · simp [he k hk, C.act_zero]
    · simp
  rw [hz]
  clear hI hc he hz I α C c
  induction n with
  | zero => rfl
  | succ n ih => simp [sum_succ, ih]

private theorem slice_shift_head {n : Nat} {M : Type} [AddCommGroup M]
    (c : Chain (n+1) M) (b : Bool) (a : Nat) :
    slice (kosRmulDeriv c 0) b a = shift (slice c b) a := by
  funext I α
  cases a <;> simp [slice, kosRmulDeriv, shift, dec_head]

private theorem slice_shift_tail {n : Nat} {M : Type} [AddCommGroup M]
    (c : Chain (n+1) M) (i : Fin n) (b : Bool) (a : Nat) :
    slice (kosRmulDeriv c i.succ) b a = kosRmulDeriv (slice c b a) i := by
  funext I α
  simp [slice, kosRmulDeriv, dec_tail]

private theorem coord_shift {X : Type} [AddCommGroup X] (A : X →+ X) (u : Nat → X) (a : Nat) :
    coordDiff A (shift u) a = shift (coordDiff A u) a := by
  cases a with
  | zero => simp [coordDiff, shift]
  | succ a => cases a <;> simp [coordDiff, shift]

private theorem shift_tail_coord {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod (n+1) M) (u : Nat → Chain n M) (i : Fin n) (a : Nat) :
    coordDiff (headAct C) (fun j => kosRmulDeriv (u j) i) a =
      kosRmulDeriv (coordDiff (headAct C) u a) i := by
  funext I α
  cases a <;> by_cases h : α i = 0 <;>
    simp [kosRmulDeriv, h, coordDiff, shift, headAct, C.act_zero]

private theorem diff_shift {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod n M) (c : Chain n M) (r : Fin n) :
    kosDiffAll C (kosRmulDeriv c r) = kosRmulDeriv (kosDiffAll C c) r := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) r
    · apply slice_inj
      intro b a
      rw [slice_shift_head]
      cases b
      · rw [slice_diff_false, slice_shift_head]
        have h : slice (kosRmulDeriv c 0) true = shift (slice c true) :=
          funext (slice_shift_head c true)
        rw [h, show headAct C = ⇑(headActHom C) from rfl, coord_shift]
        cases a with
        | zero => simp [shift]
        | succ a => simp [shift, slice_diff_false]; rfl
      · rw [slice_diff_true, slice_shift_head]
        cases a <;> simp [shift, slice_diff_true]
    · apply slice_inj
      intro b a
      rw [slice_shift_tail]
      cases b
      · rw [slice_diff_false, slice_diff_false, slice_shift_tail, ih]
        have h : slice (kosRmulDeriv c i.succ) true = fun j => kosRmulDeriv (slice c true j) i :=
          funext (slice_shift_tail c i true)
        rw [h, shift_tail_coord]
        funext I α
        by_cases ha : α i = 0 <;> simp [kosRmulDeriv, ha]
      · rw [slice_diff_true, slice_diff_true, slice_shift_tail, ih]
        funext I α
        by_cases ha : α i = 0 <;> simp [kosRmulDeriv, ha]

private theorem dual_cases {n : Nat} (b : Bool) (I : Fin n → Bool) :
    deRhamDual (Fin.cases b I) = Fin.cases (!b) (deRhamDual I) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> rfl

private theorem dual_pop {n : Nat} (I : Fin n → Bool) :
    popcount (deRhamDual I) + popcount I = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← cases_eta I, dual_cases, pop_head, pop_head]
    have h := ih (fun k => I k.succ)
    cases I 0 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false,
      if_true, zero_add] <;> omega

private theorem dual_set {n : Nat} (I : Fin n → Bool) (k : Fin n) :
    deRhamDual (setBit I k false) = setBit (deRhamDual I) k true := by
  funext i
  by_cases h : i = k <;> simp [deRhamDual, setBit, h]

private theorem part3 : Part3 := by
  intro n M _ C c
  refine ⟨?_, diff_degree C c, ?_, ?_, ?_, ?_⟩
  · intro I α
    rw [diff_sq]
    rfl
  · intro r I α
    rw [diff_shift]
  · intro L ha hc I α
    have hz : L 0 = 0 := by
      have h := ha 0 0
      rw [add_zero] at h
      exact left_eq_add.mp h
    let L' : M →+ M := ⟨⟨L, hz⟩, ha⟩
    exact congrFun (congrFun (diff_map C C L' hc c) I) α
  · intro I
    exact ⟨by funext k; simp [deRhamDual], dual_pop I⟩
  · intro J α
    unfold twistedDRDiff kosDiffAll
    congr 1
    funext k
    cases hk : J k <;> simp [deRhamDual, hk, dual_set]


private def back {X : Type} [AddCommGroup X] (A : X → X) (u : Nat → X) :
    Nat → Nat → X
  | 0, _ => 0
  | B+1, a => A (back A u B (a+1)) - u (a+1)

private def project {X : Type} [AddCommGroup X] (A : X → X) (u : Nat → X) (B : Nat) : X :=
  u 0 - A (back A u B 0)

private theorem back_map {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (A : X → X) (T : Y → Y) (F : X →+ Y) (h : ∀ x, F (A x) = T (F x))
    (u : Nat → X) (B a : Nat) :
    F (back A u B a) = back T (fun j => F (u j)) B a := by
  induction B generalizing a with
  | zero => simp [back]
  | succ B ih => simp [back, h, ih]

private theorem back_add {X : Type} [AddCommGroup X] (A : X →+ X) (u v : Nat → X) (B a : Nat) :
    back A (fun j => u j + v j) B a = back A u B a + back A v B a := by
  induction B generalizing a with
  | zero => simp [back]
  | succ B ih =>
    simp only [back, ih, map_add]
    abel

private theorem back_coord {X : Type} [AddCommGroup X] (A : X → X) (u : Nat → X)
    (B a : Nat) (h : u (a+B) = 0) : back A (coordDiff A u) B a = u a := by
  induction B generalizing a with
  | zero => exact h.symm
  | succ B ih =>
    have hh : u (a+1+B) = 0 := by rwa [show a+1+B = a+(B+1) by omega]
    rw [back, ih (a+1) hh]
    simp [coordDiff, shift]

private theorem back_stable {X : Type} [AddCommGroup X] (A : X →+ X) (u : Nat → X)
    (B a : Nat) (h : u (a+B+1) = 0) : back A u (B+1) a = back A u B a := by
  induction B generalizing a with
  | zero => simp [back, show u (a+1) = 0 from h]
  | succ B ih =>
    have hh : u (a+1+B+1) = 0 := by rwa [show a+1+B+1 = a+(B+1)+1 by omega]
    change A (back A u (B+1) (a+1)) - u (a+1) =
      A (back A u B (a+1)) - u (a+1)
    rw [ih (a+1) hh]

private theorem coord_back {X : Type} [AddCommGroup X] (A : X →+ X) (u : Nat → X)
    (B : Nat) (h : ∀ j, B ≤ j → u j = 0) (a : Nat) :
    coordDiff A (back A u B) a = u a - (if a = 0 then project A u B else 0) := by
  cases a with
  | zero => simp [coordDiff, shift, project]
  | succ a =>
    have hh := back_stable A u B a (h _ (by omega))
    rw [coordDiff, shift, ← hh, back]
    simp

private theorem back_zero_at {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod (n+1) M) (u : Nat → Chain n M) (I : Fin n → Bool) (α : Fin n → Nat)
    (h : ∀ j, u j I α = 0) (B a : Nat) : back (headAct C) u B a I α = 0 := by
  induction B generalizing a with
  | zero => rfl
  | succ B ih => simp [back, headAct, ih, h, C.act_zero]

private def liftZero {n : Nat} {M : Type} [AddCommGroup M] (c : Chain n M) : Chain (n+1) M :=
  join (fun b a => if b then 0 else if a = 0 then c else 0)

private def liftTrue {n : Nat} {M : Type} [AddCommGroup M] (u : Nat → Chain n M) : Chain (n+1) M :=
  join (fun b a => if b then u a else 0)

private def lower {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod (n+1) M)
    (B : Nat) (c : Chain (n+1) M) : Chain n M :=
  project (headAct C) (slice c false) B

private def headHomotopy {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod (n+1) M)
    (B : Nat) (c : Chain (n+1) M) : Chain (n+1) M :=
  liftTrue (back (headAct C) (slice c false) B)

private theorem lift_diff {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod (n+1) M) (c : Chain n M) :
    kosDiffAll C (liftZero c) = liftZero (kosDiffAll (tail C) c) := by
  apply slice_inj
  intro b a
  cases b <;> cases a <;> simp [liftZero, coordDiff, shift, head_zero]

private theorem lower_lift {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod (n+1) M)
    (B : Nat) (c : Chain n M) : lower C B (liftZero c) = c := by
  have h (a : Nat) : back (headAct C) (slice (liftZero c) false) B a = 0 := by
    induction B generalizing a with
    | zero => rfl
    | succ B ih => rw [back, ih, head_zero]; simp [liftZero]
  rw [lower, project, h, head_zero]
  simp [liftZero]

private theorem slice_vanish {n : Nat} {M : Type} [AddCommGroup M] {c : Chain (n+1) M}
    {B : Nat} (hc : HasBound c B) (b : Bool) (a : Nat) (ha : B ≤ a) : slice c b a = 0 := by
  funext I α
  apply hc
  exact ⟨0, ha⟩

private theorem lower_bound {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod (n+1) M)
    (B : Nat) (c : Chain (n+1) M) (hc : HasBound c B) : HasBound (lower C B c) B := by
  rintro I α ⟨k, hk⟩
  have h (a : Nat) : slice c false a I α = 0 := hc _ _ ⟨k.succ, hk⟩
  simp [lower, project, headAct, h, back_zero_at C _ I α h, C.act_zero]

private theorem lower_degree {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod (n+1) M)
    (B : Nat) (c : Chain (n+1) M) (p : Nat) (hc : InDegree c p) : InDegree (lower C B c) p := by
  intro I α hI
  have h (a : Nat) : slice c false a I α = 0 := by
    apply hc
    simpa [pop_head] using hI
  simp [lower, project, headAct, h, back_zero_at C _ I α h, C.act_zero]

private theorem diff_back {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod (n+1) M) (u : Nat → Chain n M) (B a : Nat) :
    kosDiffAll (tail C) (back (headAct C) u B a) =
      back (headAct C) (fun j => kosDiffAll (tail C) (u j)) B a :=
  back_map (headAct C) (headAct C) (diffHom (tail C)) (diff_head C) u B a

private theorem lower_diff {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod (n+1) M)
    (B : Nat) (c : Chain (n+1) M) (hc : HasBound c B) :
    lower C B (kosDiffAll C c) = kosDiffAll (tail C) (lower C B c) := by
  have h : slice (kosDiffAll C c) false = fun a =>
      coordDiff (headAct C) (slice c true) a + kosDiffAll (tail C) (slice c false a) :=
    funext (slice_diff_false C c)
  change project (headActHom C) _ B = _
  rw [h, project, back_add, map_add]
  change (coordDiff (headAct C) (slice c true) 0 + _) -
    (headAct C (back (headAct C) (coordDiff (headAct C) (slice c true)) B 0) +
      headAct C (back (headAct C) _ B 0)) =
    kosDiffAll (tail C) (project (headAct C) (slice c false) B)
  rw [back_coord _ _ _ _ (slice_vanish hc true (0+B) (by omega)),
    project, diff_sub, diff_head, diff_back]
  change ((headAct C (slice c true 0) - 0) + _) - (_ + _) = _
  abel

private theorem head_identity {n : Nat} {M : Type} [AddCommGroup M] (C : CommDerivMod (n+1) M)
    (B : Nat) (c : Chain (n+1) M) (hc : HasBound c B) :
    kosDiffAll C (headHomotopy C B c) + headHomotopy C B (kosDiffAll C c) =
      c - liftZero (lower C B c) := by
  apply slice_inj
  intro b a
  change slice (kosDiffAll C (headHomotopy C B c)) b a +
    slice (headHomotopy C B (kosDiffAll C c)) b a = slice c b a - slice (liftZero (lower C B c)) b a
  cases b
  · simp only [slice_diff_false, headHomotopy, liftTrue, liftZero, slice_join, Bool.false_eq_true,
      ↓reduceIte, diff_zero, add_zero]
    exact coord_back (headActHom C) (slice c false) B (slice_vanish hc false) a
  · simp only [slice_diff_true, headHomotopy, liftTrue, liftZero, slice_join,
      ↓reduceIte, sub_zero]
    have h : slice (kosDiffAll C c) false = fun j =>
        coordDiff (headAct C) (slice c true) j + kosDiffAll (tail C) (slice c false j) :=
      funext (slice_diff_false C c)
    rw [h, ← show ⇑(headActHom C) = headAct C from rfl, back_add, back_coord _ _ _ _
      (slice_vanish hc true (a+B) (by omega))]
    change -kosDiffAll (tail C) (back (headAct C) (slice c false) B a) +
      (slice c true a + back (headAct C) (fun j => kosDiffAll (tail C) (slice c false j)) B a) = _
    rw [diff_back]
    abel


private theorem lift_add {n : Nat} {M : Type} [AddCommGroup M] (c e : Chain n M) :
    liftZero (c + e) = liftZero c + liftZero e := by
  funext I α
  cases h : I 0 <;> by_cases ha : α 0 = 0 <;> simp [liftZero, join, h, ha]

private theorem lift_sub {n : Nat} {M : Type} [AddCommGroup M] (c e : Chain n M) :
    liftZero (c - e) = liftZero c - liftZero e := by
  funext I α
  cases h : I 0 <;> by_cases ha : α 0 = 0 <;> simp [liftZero, join, h, ha]

private theorem homotopy_zero {n : Nat} {M : Type} [AddCommGroup M]
    (C : CommDerivMod (n+1) M) (B : Nat) : headHomotopy C B 0 = 0 := by
  have h (a : Nat) : back (headAct C) (slice (0 : Chain (n+1) M) false) B a = 0 := by
    funext I α
    exact back_zero_at C _ I α (fun _ => rfl) B a
  funext I α
  simp [headHomotopy, liftTrue, join, h]

private theorem part4 : Part4 := by
  intro n M _
  induction n with
  | zero =>
    intro C B
    refine ⟨fun c => c Fin.elim0 Fin.elim0, fun m _ _ => m, fun _ => 0,
      fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro c _ I α
      have hI : I = Fin.elim0 := Subsingleton.elim _ _
      have hα : α = Fin.elim0 := Subsingleton.elim _ _
      subst I
      subst α
      change (0 : M) + 0 = c _ _ - c _ _
      simp
    · intro c p _ hc _
      refine ⟨0, fun I α => ?_⟩
      exact (hc I α (by change 0 ≠ p+1; omega)).symm
  | succ n ih =>
    intro C B
    obtain ⟨ε, s, H, hs, hε, hH, hex⟩ := ih (tail C) B
    let E := lower C B
    let K := headHomotopy C B
    refine ⟨fun c => ε (E c), fun m => liftZero (s m),
      fun c => K c + liftZero (H (E c)), ?_, ?_, ?_, ?_⟩
    · intro m
      change ε (lower C B (liftZero (s m))) = m
      rw [lower_lift, hs]
    · intro c hc
      change ε (lower C B (kosDiffAll C c)) = 0
      rw [lower_diff C B c hc]
      exact hε _ (lower_bound C B c hc)
    · intro c hc I α
      have hh : kosDiffAll (tail C) (H (E c)) + H (kosDiffAll (tail C) (E c)) =
          E c - s (ε (E c)) := funext (fun J => funext (hH _ (lower_bound C B c hc) J))
      have he : E (kosDiffAll C c) = kosDiffAll (tail C) (E c) := lower_diff C B c hc
      have eq : kosDiffAll C (K c + liftZero (H (E c))) +
          (K (kosDiffAll C c) + liftZero (H (E (kosDiffAll C c)))) =
          c - liftZero (s (ε (E c))) := by
        rw [diff_add, lift_diff, he]
        calc
          _ = (kosDiffAll C (K c) + K (kosDiffAll C c)) +
              liftZero (kosDiffAll (tail C) (H (E c)) + H (kosDiffAll (tail C) (E c))) := by
            rw [lift_add]
            abel
          _ = _ := by
            rw [show kosDiffAll C (K c) + K (kosDiffAll C c) = c - liftZero (E c)
              from head_identity C B c hc, hh, lift_sub]
            abel
      exact congrFun (congrFun eq I) α
    · intro c p hc hp hz
      have hc0 : kosDiffAll C c = 0 := funext (fun I => funext (hz I))
      have hE : kosDiffAll (tail C) (E c) = 0 := by
        rw [show kosDiffAll (tail C) (E c) = lower C B (kosDiffAll C c)
          from (lower_diff C B c hc).symm, hc0]
        funext I α
        have h : ∀ a, slice (0 : Chain (n+1) M) false a I α = 0 := fun _ => rfl
        simp [lower, project, headAct, h, back_zero_at C _ I α h, C.act_zero]
      obtain ⟨b, hb⟩ := hex _ p (lower_bound C B c hc) (lower_degree C B c _ hp)
        (fun I α => congrFun (congrFun hE I) α)
      have hb' : kosDiffAll (tail C) b = E c := funext (fun I => funext (hb I))
      have hh := head_identity C B c hc
      rw [hc0, homotopy_zero, add_zero] at hh
      refine ⟨K c + liftZero b, fun I α => ?_⟩
      have eq : kosDiffAll C (K c + liftZero b) = c := by
        rw [diff_add, lift_diff, hb']
        change kosDiffAll C (headHomotopy C B c) + liftZero (lower C B c) = c
        rw [hh, sub_add_cancel]
      exact congrFun (congrFun eq I) α

end OMA412058

theorem OMA.solution : type_of% @OMA.S_mo_412058.main :=
  ⟨OMA412058.part1, OMA412058.part2, OMA412058.part3, OMA412058.part4⟩
