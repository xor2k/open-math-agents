import OMAStatements.S_mo_95499
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Nodup

open OMA.S_mo_95499

namespace OMA.SignProof

variable {n : ℕ}

private def s (b : Bool) : ℤ := if b then -1 else 1

private lemma sx (a b : Bool) : s (xor a b) = s a * s b := by
  cases a <;> cases b <;> rfl

private lemma sinj : Function.Injective s := by
  intro a b h
  cases a <;> cases b <;> simp [s] at h ⊢

private lemma charProd (A x : Fin n → Bool) :
    signChar A x = ∏ i, s (A i && x i) := by
  have aux (k : ℕ) (h : k ≤ n) :
      signCharAux k n h A x =
        ∏ i : Fin k, s (A (Fin.castLE h i) && x (Fin.castLE h i)) := by
    induction k with
    | zero => simp [signCharAux]
    | succ k ih =>
      rw [signCharAux, ih, Fin.prod_univ_castSucc]
      congr 1
      change (if A ⟨k, h⟩ then s (x ⟨k, h⟩) else 1) = s (A ⟨k, h⟩ && x ⟨k, h⟩)
      cases A ⟨k, h⟩ <;> rfl
  exact aux n le_rfl

private lemma parityChar (x : Fin n → Bool) :
    s (signParity x) = signChar (fun _ => true) x := by
  have aux (k : ℕ) (h : k ≤ n) :
      s (signParityAux k n h x) = signCharAux k n h (fun _ => true) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [signParityAux, signCharAux, sx, ih]
      rfl
  exact aux n le_rfl

private lemma charX (A x y : Fin n → Bool) :
    signChar A (signXor x y) = signChar A x * signChar A y := by
  simp only [charProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold signXor
  cases A i <;> cases x i <;> cases y i <;> rfl

private lemma xorChar (A B x : Fin n → Bool) :
    signChar (signXor A B) x = signChar A x * signChar B x := by
  simp only [charProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold signXor
  cases A i <;> cases B i <;> cases x i <;> rfl

private lemma parityX (x y : Fin n → Bool) :
    signParity (signXor x y) = xor (signParity x) (signParity y) := by
  apply sinj
  rw [sx, parityChar, parityChar, parityChar, charX]

private lemma cancelX (x y : Fin n → Bool) : signXor x (signXor x y) = y := by
  funext i
  simp [signXor]

private lemma complChar (A x : Fin n → Bool) (h : signParity x = false) :
    signChar (fun i => !(A i)) x = signChar A x := by
  have e : (fun i => !(A i)) = signXor A (fun _ => true) := by
    funext i
    simp [signXor]
  rw [e, xorChar, ← parityChar, h]
  simp [s]

private lemma permChar (σ : Perm n) (A x : Fin n → Bool) :
    signChar A (fun j => x (σ.invFun j)) = signChar (fun i => A (σ.toFun i)) x := by
  let e : Fin n ≃ Fin n := ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩
  rw [charProd, charProd, ← Equiv.prod_comp e (fun j => s (A j && x (σ.invFun j)))]
  exact Finset.prod_congr rfl fun i _ => by
    change s (A (σ.toFun i) && x (σ.invFun (σ.toFun i))) = _
    rw [σ.left_inv]

private lemma snocFirst (b : Bool) (x : Fin n → Bool) (i : Fin n) :
    signSnoc b x i.castSucc = x i := by
  simp [signSnoc]

private lemma snocLast (b : Bool) (x : Fin n → Bool) :
    signSnoc b x (Fin.last n) = b := by
  simp [signSnoc]

private lemma snocParity (b : Bool) (x : Fin n → Bool) :
    signParity (signSnoc b x) = xor (signParity x) b := by
  apply sinj
  rw [sx, parityChar, parityChar, charProd, charProd, Fin.prod_univ_castSucc]
  simp only [snocFirst, snocLast, Bool.true_and]

private lemma nodupVec (n : ℕ) (p : Bool) : (signVecsWithParity n p).Nodup := by
  induction n generalizing p with
  | zero => cases p <;> simp [signVecsWithParity]
  | succ n ih =>
    have inj (b : Bool) : Function.Injective (@signSnoc n b) := by
      intro x y h
      funext i
      simpa only [snocFirst] using congrFun h i.castSucc
    rw [signVecsWithParity, List.nodup_append']
    refine ⟨(ih p).map (inj false), (ih _).map (inj true), ?_⟩
    intro x h₁ h₂
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨z, _, hz⟩ := List.mem_map.mp h₂
    simpa only [snocLast, Bool.true_eq_false] using congrFun hz (Fin.last n)

private lemma memVec (p : Bool) (x : Fin n → Bool) :
    x ∈ signVecsWithParity n p ↔ signParity x = p := by
  induction n generalizing p with
  | zero =>
    have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    cases p <;> simp [signVecsWithParity, hx, signParity, signParityAux]
  | succ n ih =>
    rw [signVecsWithParity, List.mem_append]
    simp only [List.mem_map, ih]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> simp [snocParity, hy]
    · let y : Fin n → Bool := fun i => x i.castSucc
      have e : signSnoc (x (Fin.last n)) y = x := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact snocLast _ _
        · exact snocFirst _ _ _
      intro h
      rw [← e, snocParity] at h
      cases hb : x (Fin.last n) <;> rw [hb] at h e
      · exact Or.inl ⟨y, by simpa using h, e⟩
      · exact Or.inr ⟨y, by rw [← h]; simp, e⟩

private def E (n : ℕ) := (signVecsWithParity n false).toFinset

private lemma memE (x : Fin n → Bool) : x ∈ E n ↔ signParity x = false := by
  rw [E, List.mem_toFinset, memVec]

private lemma eqTest (x y : Fin n → Bool) :
    finEqAux (fun a b => a == b) n n le_rfl x y = true ↔ x = y := by
  have aux (k : ℕ) (h : k ≤ n) :
      finEqAux (fun a b => a == b) k n h x y = true ↔
        ∀ i : Fin n, i.val < k → x i = y i := by
    induction k with
    | zero => simp [finEqAux]
    | succ k ih =>
      rw [finEqAux, Bool.and_eq_true, ih, beq_iff_eq]
      constructor
      · rintro ⟨h₁, h₂⟩ i hi
        by_cases hlt : i.val < k
        · exact h₁ i hlt
        · have e : i = ⟨k, h⟩ := Fin.ext (show i.val = k by omega)
          exact e.symm ▸ h₂
      · exact fun H => ⟨fun i hi => H i (Nat.lt_succ_of_lt hi), H ⟨k, h⟩ (Nat.lt_succ_self k)⟩
  rw [aux]
  exact ⟨fun h => funext fun i => h i i.isLt, fun h i _ => congrFun h i⟩

private lemma foldAdd (f : (Fin n → Bool) → ℤ) :
    (signVecsWithParity n false).foldr (fun x a => a + f x) 0 = ∑ x ∈ E n, f x := by
  rw [E, List.sum_toFinset f (nodupVec n false)]
  induction signVecsWithParity n false with
  | nil => rfl
  | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih, add_comm]

private lemma foldIf (P : (Fin n → Bool) → Bool) (f : (Fin n → Bool) → ℤ) :
    (signVecsWithParity n false).foldr (fun x a => if P x then f x + a else a) 0 =
      ∑ x ∈ E n, if P x then f x else 0 := by
  rw [← foldAdd]
  congr 1
  funext x a
  cases P x <;> simp [add_comm]

private def hit (u : Fin n → Fin n) (g : WDn n) : Bool :=
  finEqAux (fun a b => decide (a.val = b.val)) n n le_rfl u g.perm.toFun

private lemma pick (b : Bool) (u : (Fin n → Bool) → Fin n → Bool)
    (y t : Fin n → Bool) (f : (Fin n → Bool) → ℤ)
    (ht : signParity t = false) (hu : ∀ x, u x = y ↔ x = t) :
    (∑ x ∈ E n, if b && finEqAux (fun a b => a == b) n n le_rfl (u x) y then f x else 0) =
      if b then f t else 0 := by
  rw [Finset.sum_eq_single_of_mem t ((memE t).mpr ht)]
  · simp only [Bool.and_eq_true, eqTest, hu, and_true]
  · intro x _ h
    simp [eqTest, hu, h]

private lemma coeff (A : Fin n → Bool) (g : WDn n) :
    evenSignCoeff A g = if hit (fun i => i) g then signChar A g.sign else 0 := by
  rw [evenSignCoeff, foldIf]
  exact pick _ (fun x => x) _ g.sign (signChar A) g.even (fun _ => Iff.rfl)

private lemma convolution (A B : Fin n → Bool) (g : WDn n) :
    mulEvenSignEvenSign A B g =
      (∑ x ∈ E n, signChar (signXor A B) x) * evenSignCoeff B g := by
  rw [mulEvenSignEvenSign, foldAdd, Finset.sum_mul, coeff]
  refine Finset.sum_congr rfl fun x hx => ?_
  have ht : signParity (signXor x g.sign) = false := by
    rw [parityX, (memE x).mp hx, g.even]
    rfl
  have hu (y : Fin n → Bool) : signXor x y = g.sign ↔ y = signXor x g.sign := by
    constructor
    · intro h
      rw [← h, cancelX]
    · rintro rfl
      exact cancelX _ _
  unfold hit
  rw [foldIf, pick _ (signXor x) g.sign _ _ ht hu]
  rw [xorChar, charX, mul_assoc]
  split <;> simp

private def bit (i : Fin n) (j : Fin n) := decide (j = i)

private lemma bitChar (A : Fin n → Bool) (i : Fin n) : signChar A (bit i) = s (A i) := by
  rw [charProd, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [bit]
  · intro j _ h
    simp [bit, h, s]

private lemma vanish (C : Fin n → Bool) (i j : Fin n)
    (hi : C i = true) (hj : C j = false) : (∑ x ∈ E n, signChar C x) = 0 := by
  let d := signXor (bit i) (bit j)
  have hd : signParity d = false := by
    apply sinj
    unfold d
    rw [parityChar, charX, bitChar, bitChar]
    rfl
  have hc : signChar C d = -1 := by
    unfold d
    rw [charX, bitChar, bitChar, hi, hj]
    rfl
  have he (x : Fin n → Bool) : signChar C (signXor d x) = -signChar C x := by
    rw [charX, hc, neg_one_mul]
  apply Finset.sum_involution (fun x _ => signXor d x)
  · intro x _
    rw [he, add_neg_cancel]
  · intro x _ hx h
    have e := he x
    rw [h] at e
    omega
  · intro x hx
    rw [memE, parityX, hd, (memE x).mp hx]
    rfl
  · exact fun x _ => cancelX d x

private lemma rightCons (A : Fin n → Bool) (g : WDn n) (σ : Perm n) (c : ℤ)
    (L : AlgElem n) :
    mulRightEvenSign ((c, wdnOfPerm σ) :: L) A g =
      mulRightEvenSign L A g + if hit σ.toFun g then c * signChar A g.sign else 0 := by
  unfold mulRightEvenSign
  rw [List.foldr_cons]
  apply congrArg (_ + ·)
  rw [foldIf]
  refine pick (hit σ.toFun g) (fun x => signXor (fun _ => false) x) g.sign g.sign
    (fun x => c * signChar A x) g.even ?_
  intro x
  have e : signXor (fun _ => false) x = x := by
    funext i
    simp [signXor]
  rw [e]

private lemma leftCons (A : Fin n → Bool) (g : WDn n) (σ : Perm n) (c : ℤ)
    (L : AlgElem n) :
    mulLeftEvenSign A ((c, wdnOfPerm σ) :: L) g =
      mulLeftEvenSign A L g +
        if hit σ.toFun g then c * signChar (fun i => A (σ.toFun i)) g.sign else 0 := by
  let t := fun j => g.sign (σ.invFun j)
  have ht : signParity t = false := by
    apply sinj
    unfold t
    rw [parityChar, permChar]
    exact (parityChar g.sign).symm.trans (congrArg s g.even)
  let u := fun x : Fin n → Bool => signXor (fun i => x (σ.toFun i)) (fun _ => false)
  have hu (x) : u x = g.sign ↔ x = t := by
    constructor
    · intro h
      funext j
      simpa only [u, signXor, Bool.xor_false, σ.right_inv, t] using congrFun h (σ.invFun j)
    · rintro rfl
      funext i
      simp [u, t, signXor, σ.left_inv]
  rw [← permChar, mul_comm c, ← pick (hit σ.toFun g) u g.sign t (fun x => signChar A x * c) ht hu]
  unfold mulLeftEvenSign
  rw [foldAdd, foldAdd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [List.foldr_cons, wdnOfPerm, u, hit]
  have step (b : Bool) (z a : ℤ) :
      (if b then z + a else a) = a + (if b then z else 0) := by
    cases b <;> simp [add_comm]
  exact step _ _ _

private lemma leftNil (A : Fin n → Bool) (g : WDn n) :
    mulLeftEvenSign A [] g = 0 := by
  rw [mulLeftEvenSign, foldAdd]
  simp

private lemma commute (A : Fin n → Bool) (σ : Perm n)
    (h : (∀ i, A (σ.toFun i) = A i) ∨ (∀ i, A (σ.toFun i) = !(A i))) (g : WDn n) :
    mulRightEvenSign (permElem σ) A g = mulLeftEvenSign A (permElem σ) g := by
  rw [permElem, rightCons, leftCons, leftNil]
  have h0 : mulRightEvenSign [] A g = 0 := rfl
  rw [h0]
  rcases h with hf | hs
  · rw [funext hf]
  · rw [funext hs, complChar A g.sign g.even]

private lemma splitProd (w : Perm n) (hw : ∀ i, w.toFun (w.toFun i) = i) (g : WDn n) :
    algMulCoeff (algAdd (permElem (permId n)) (permElem w))
      (algAdd (permElem (permId n)) (algScale (-1) (permElem w))) g = 0 := by
  simp only [algMulCoeff, algAdd, algScale, permElem, permId, wdnOfPerm, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil, hw]
  split_ifs <;> decide

end OMA.SignProof

open OMA.SignProof

theorem OMA.solution : type_of% @OMA.S_mo_95499.main := by
  refine ⟨?_, ?_, ?_, fun _ => commute, ?_⟩
  · intro n A g
    have e : signXor A A = fun _ => false := by
      funext i
      simp [signXor]
    rw [convolution, e]
    have h (x : Fin n → Bool) : signChar (fun _ => false) x = 1 := by
      simp [charProd, s]
    simp [h, E, List.toFinset_card_of_nodup (nodupVec n false)]
  · intro n A g
    rw [coeff, coeff, complChar A g.sign g.even]
  · intro n A B i j hi hj g
    have h₁ : signXor A B i = true := by
      unfold signXor
      cases ha : A i <;> cases hb : B i <;> simp [ha, hb] at hi ⊢
    have h₂ : signXor A B j = false := by simp [signXor, hj]
    rw [convolution, vanish _ i j h₁ h₂, zero_mul]
  · intro n A w hw hA
    have h0 (g : WDn n) : mulRightEvenSign [] A g = 0 := rfl
    have hid : (permId n).toFun = fun i => i := rfl
    refine ⟨?_, ?_, ?_, splitProd w hw⟩
    · intro g
      simp only [algAdd, permElem, List.cons_append, List.nil_append, rightCons, leftCons,
        h0, leftNil, hid, funext hA, complChar A g.sign g.even]
    · intro g
      simp only [algAdd, algScale, permElem, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, rightCons, leftCons, h0, leftNil, hid, funext hA, complChar A g.sign g.even]
    · intro g
      simp only [algAdd, algScale, permElem, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, rightCons, h0, hid, coeff, one_mul, neg_one_mul, zero_add]
      split_ifs <;> omega
