import OMAStatements.S_mo_196720
import Mathlib

open OMA.S_mo_196720
namespace OMA_Helpers

variable {C : CutPasteCategory} {R : Type}

abbrev asRing (D : CommRingData R) : CommRing R :=
  letI : Add R := ⟨D.add⟩
  letI : Mul R := ⟨D.mul⟩
  letI : Neg R := ⟨D.neg⟩
  letI : Zero R := ⟨D.zero⟩
  letI : One R := ⟨D.one⟩
  CommRing.ofMinimalAxioms D.add_assoc D.zero_add D.add_left_neg D.mul_assoc
    D.mul_comm D.one_mul D.left_distrib

abbrev mk (l : List (ℤ × C.Obj)) : K0 C := Quot.mk (K0Rel C) l

instance : Zero (K0 C) := ⟨mk []⟩
instance : Add (K0 C) := ⟨fun x y =>
  Quot.lift (fun l => Quot.lift (fun r => mk (l ++ r))
    (fun _ _ h => Quot.sound (.append_cong (.refl l) h)) y)
    (fun _ _ h => Quot.inductionOn y fun r =>
      Quot.sound (.append_cong h (.refl r))) x⟩

theorem ac (x y : K0 C) : x + y = y + x := by
  induction x using Quot.inductionOn with
  | _ l =>
    induction y using Quot.inductionOn with
    | _ r =>
      change mk (C := C) (l ++ r) = mk (r ++ l)
      apply Quot.sound
      have move (a : ℤ × C.Obj) (s t : List (ℤ × C.Obj)) :
          K0Rel C (a :: (s ++ t)) (s ++ a :: t) := by
        induction s with
        | nil => exact .refl _
        | cons b s ih => exact .trans (.swap _ _ _) (.append_cong (.refl [b]) ih)
      induction l with
      | nil => rw [List.append_nil]; exact .refl _
      | cons a l ih =>
        have hh := K0Rel.append_cong (.refl [a]) ih
        exact hh.trans (move a r l)

theorem invEx (x : K0 C) : ∃ y : K0 C, y + x = 0 := by
  induction x using Quot.inductionOn with
  | _ l =>
    suffices ∃ r, K0Rel C (r ++ l) [] by
      obtain ⟨r,h⟩ := this
      exact ⟨mk r, Quot.sound h⟩
    induction l with
    | nil => exact ⟨[], .refl _⟩
    | cons a l ih =>
      obtain ⟨r,h⟩ := ih
      refine ⟨r ++ [(-a.1,a.2)], ?_⟩
      rw [List.append_assoc]
      apply K0Rel.trans _ h
      apply K0Rel.append_cong (.refl r)
      apply K0Rel.trans (.coeff_add (-a.1) a.1 a.2 l)
      rw [neg_add_cancel]
      exact .coeff_zero _ _

noncomputable instance : AddCommGroup (K0 C) :=
  letI : Neg (K0 C) := ⟨fun x => (invEx x).choose⟩
  letI := AddGroup.ofLeftAxioms (G := K0 C)
    (by
      intro x y z
      induction x using Quot.inductionOn with
      | _ l =>
        induction y using Quot.inductionOn with
        | _ r =>
          induction z using Quot.inductionOn with
          | _ s => exact congrArg (mk (C := C)) (List.append_assoc l r s))
    (fun x => Quot.inductionOn x fun _ => rfl)
    (fun x => (invEx x).choose_spec)
  { add_comm := ac }

theorem empty : k0Class C.empty = (0 : K0 C) := Quot.sound (.empty_zero _ _)
theorem cut {x z u : C.Obj} (h : C.CutRel x z u) :
    k0Class x = k0Class z + k0Class u := Quot.sound (.scissor _ h _)

theorem single (x : C.Obj) (n : ℤ) :
    mk (C := C) [(n,x)] = n • k0Class x := by
  let f : ℤ →+ K0 C := AddMonoidHom.mk' (fun i => mk [(i,x)])
    (fun a b => Quot.sound (.symm (.coeff_add a b x [])))
  have h := map_zsmul f n 1
  rw [smul_eq_mul, mul_one] at h
  exact h

theorem extK [AddCommGroup R] {f g : K0 C →+ R}
    (h : ∀ x : C.Obj, f (k0Class x) = g (k0Class x)) : f = g := by
  ext a
  induction a using Quot.inductionOn with
  | _ l =>
    induction l with
    | nil => exact (map_zero f).trans (map_zero g).symm
    | cons a l ih =>
      change f (mk [a] + mk l) = g (mk [a] + mk l)
      rw [map_add, map_add, show mk (C := C) [a] = _ from single a.2 a.1,
        map_zsmul, map_zsmul, h, ih]

section
variable [AddCommGroup R] (f : C.Obj → R) (e : f C.empty = 0)
  (s : ∀ x z u, C.CutRel x z u → f x = f z + f u)

def total (l : List (ℤ × C.Obj)) : R := (l.map fun a => a.1 • f a.2).sum

include e s in
theorem respects {l r} (h : K0Rel C l r) : total f l = total f r := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | append_cong _ _ i j => simp [total] at *; rw [i,j]
  | swap => simp [total, add_left_comm]
  | coeff_add => simp [total, add_smul, add_assoc]
  | coeff_zero => simp [total]
  | empty_zero => simp [total,e]
  | scissor c h l => simp [total,s _ _ _ h, smul_add, add_assoc]

noncomputable def liftK : K0 C →+ R := AddMonoidHom.mk'
  (Quot.lift (total f) (fun _ _ h => respects f e s h))
  (fun x y => Quot.inductionOn x fun l => Quot.inductionOn y fun r => by
    change total f (l ++ r) = total f l + total f r
    simp [total])

@[simp] theorem liftClass (x : C.Obj) : liftK f e s (k0Class x) = f x := by
  change total f [(1,x)] = _
  simp [total]
end

noncomputable def act (x : C.Obj) : K0 C →+ K0 C :=
  liftK (fun y => k0Class (C.prod y x)) (by rw [C.empty_prod, empty])
    (fun _ _ _ h => cut (C.cut_prod_left _ _ _ x h))

@[simp] theorem actCl (x y : C.Obj) : act x (k0Class y) = k0Class (C.prod y x) :=
  liftClass _ _ _ _

noncomputable def m (C : CutPasteCategory) : K0 C →+ K0 C →+ K0 C :=
  liftK act (by
    apply extK
    intro x
    simp [C.prod_comm x, C.empty_prod, empty])
    (by
      intro x z u h
      apply extK
      intro y
      simp only [AddMonoidHom.add_apply, actCl, C.prod_comm y]
      exact cut (C.cut_prod_left _ _ _ y h))

@[simp] theorem mCl (x : C.Obj) : m C (k0Class x) = act x := liftClass _ _ _ _

theorem mc (x y : K0 C) : m C x y = m C y x := by
  have h : m C = (m C).flip := by
    apply extK
    intro a
    apply extK
    intro b
    simp [C.prod_comm a]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

theorem ma (x y z : K0 C) : m C (m C x y) z = m C x (m C y z) := by
  have aux (a : C.Obj) (b c : K0 C) :
      m C (m C (k0Class a) b) c = m C (k0Class a) (m C b c) := by
    suffices h : (m C).comp (act a) =
        (AddMonoidHom.compHom (act a)).comp (m C) by
      rw [mCl]
      exact DFunLike.congr_fun (DFunLike.congr_fun h b) c
    apply extK
    intro i
    apply extK
    intro j
    simp [C.prod_assoc]
  have h : ((m C).flip z).comp ((m C).flip y) = (m C).flip (m C y z) :=
    extK fun a => aux a y z
  exact DFunLike.congr_fun h x

noncomputable def kd (C : CutPasteCategory) : CommRingData (K0 C) where
  zero := 0
  one := k0Class C.pt
  add := (· + ·)
  neg := Neg.neg
  mul := fun x y => m C x y
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := ma
  mul_comm := mc
  one_mul := by
    intro x
    have h : m C (k0Class C.pt) = AddMonoidHom.id _ := by
      apply extK
      intro y
      simp [C.prod_comm y, C.pt_prod]
    exact DFunLike.congr_fun h x
  left_distrib := fun x => map_add (m C x)

theorem mult [CommRing R] (f : K0 C →+ R)
    (h : ∀ x y : C.Obj, f (k0Class (C.prod x y)) = f (k0Class x) * f (k0Class y))
    (x y : K0 C) : f (m C x y) = f x * f y := by
  have aux (a : C.Obj) : f.comp (m C (k0Class a)) =
      (AddMonoidHom.mulLeft (f (k0Class a))).comp f := by
    apply extK
    intro b
    simp [C.prod_comm b, h]
  have t : f.comp ((m C).flip y) = (AddMonoidHom.mulRight (f y)).comp f :=
    extK fun a => DFunLike.congr_fun (aux a) y
  exact DFunLike.congr_fun t x

theorem first : Pillar1GrothendieckRingAndPointCounting := by
  intro C
  have univ (R : Type) (D : CommRingData R) (v : C.Obj → R)
      (e : v C.empty = D.zero) (o : v C.pt = D.one)
      (p : ∀ x y, v (C.prod x y) = D.mul (v x) (v y))
      (s : ∀ x z u, C.CutRel x z u → v x = D.add (v z) (v u)) :
      ∃ f : OMA.S_mo_196720.RingHom (kd C) D, ∀ x, f.toFun (k0Class x) = v x := by
    let _ := asRing D
    let f := liftK v e s
    refine ⟨⟨f, map_zero f, (liftClass v e s _).trans o, map_add f, mult f ?_⟩,
      liftClass v e s⟩
    intro x y
    simp only [f, liftClass]
    exact p x y
  refine ⟨kd C, empty.symm, rfl, ?_, fun _ _ _ h => cut h, ?_,
    univ _ pcfRing C.ptCount C.ptCount_empty C.ptCount_pt C.ptCount_prod C.ptCount_cut⟩
  · intro x y
    change m C (k0Class x) (k0Class y) = _
    simp [C.prod_comm x]
  · intro R D v e o p s
    refine ⟨univ R D v e o p s, ?_⟩
    intro f g hf hg x
    let _ := asRing D
    let F : K0 C →+ R := AddMonoidHom.mk' f.toFun f.map_add
    let G : K0 C →+ R := AddMonoidHom.mk' g.toFun g.map_add
    have t : F = G := extK fun a => (hf a).trans (hg a).symm
    exact DFunLike.congr_fun t x

theorem ce (P : IntPoly) (i : ℕ) :
    polyCoeff P (i+1) = polyCoeff P.tail i := by cases P <;> simp [polyCoeff]

theorem ev (P : IntPoly) (x : ℤ) :
    polyEval P x = polyCoeff P 0 + x * polyEval P.tail x := by
  cases P <;> simp [polyCoeff, polyEval]

def two (n : ℕ) : PrimePower :=
  ⟨2,n+1,⟨by decide, by intros; omega⟩,by omega⟩

theorem unique (P Q : IntPoly)
    (h : ∀ n : ℕ, polyEval P (2^(n+1)) = polyEval Q (2^(n+1))) : PolyEq P Q := by
  have headEq (A B : IntPoly)
      (t : ∀ n : ℕ, polyEval A (2^(n+1)) = polyEval B (2^(n+1))) :
      polyCoeff A 0 = polyCoeff B 0 := by
    let d := polyCoeff A 0 - polyCoeff B 0
    by_contra hn
    have dn : d ≠ 0 := sub_ne_zero.mpr hn
    have dv : (2 : ℤ) ^ (d.natAbs+1) ∣ d := by
      specialize t d.natAbs
      rw [ev A, ev B] at t
      refine ⟨polyEval B.tail (2^(d.natAbs+1)) - polyEval A.tail (2^(d.natAbs+1)), ?_⟩
      unfold d at *
      rw [mul_sub]
      linarith
    have le := Int.le_of_dvd (abs_pos.mpr dn) (show (2 : ℤ) ^ (d.natAbs+1) ∣ |d| by rcases abs_choice d with hd|hd <;> rw [hd] <;> simp [dv])
    have lt : d.natAbs+1 < 2^(d.natAbs+1) := Nat.lt_two_pow_self
    rw [← Int.natCast_natAbs] at le
    norm_cast at le
    omega
  intro i
  induction i generalizing P Q with
  | zero => exact headEq P Q h
  | succ i ih =>
    rw [ce, ce]
    apply ih
    intro n
    have t := h n
    rw [ev P, ev Q, headEq P Q h] at t
    exact mul_left_cancel₀ (by positivity) (add_left_cancel t)

variable (D : CommRingData R) (χ : OMA.S_mo_196720.RingHom D pcfRing) (L : R)

theorem eqEval (P Q : IntPoly) (h : PolyEq P Q) :
    polyEvalRing D P L = polyEvalRing D Q L := by
  let _ := asRing D
  have step (A : IntPoly) :
      polyEvalRing D A L = ringZMul D (polyCoeff A 0) D.one + L * polyEvalRing D A.tail L := by
    cases A with
    | nil =>
      change (0 : R) = 0 + L * 0
      simp
    | cons => rfl
  suffices ∀ n : ℕ, P.length + Q.length ≤ n → polyEvalRing D P L = polyEvalRing D Q L from
    this _ le_rfl
  intro n
  induction n generalizing P Q with
  | zero => intro t; simp at t; rw [t.1,t.2]
  | succ n ih =>
    intro t
    rw [step P, step Q, h 0]
    by_cases b : P.length + Q.length = 0
    · simp at b; rw [b.1,b.2]
    rw [ih P.tail Q.tail (fun i => by simpa only [ce] using h (i+1))
      (by simp only [List.length_tail]; omega)]

theorem evalMap (q : PrimePower) (hL : χ.toFun L q = Int.ofNat q.val) (P : IntPoly) :
    χ.toFun (polyEvalRing D P L) q = polyEval P (Int.ofNat q.val) := by
  let _ := asRing D
  let f : R →+ ℤ := AddMonoidHom.mk' (fun a => χ.toFun a q)
    (fun a b => congrFun (χ.map_add a b) q)
  have hn (n : ℕ) : f (ringNMul D n D.one) = (n : ℤ) := by
    induction n with
    | zero => exact map_zero f
    | succ n ih =>
      change f (ringNMul D n D.one + D.one) = _
      rw [map_add, ih, show f D.one = 1 from congrFun χ.map_one q, Nat.cast_succ]
  have hz (c : ℤ) : χ.toFun (ringZMul D c D.one) q = c := by
    cases c with
    | ofNat n => exact hn n
    | negSucc n =>
      change f (-ringNMul D (n+1) D.one) = _
      rw [map_neg, hn]; omega
  induction P with
  | nil => exact congrFun χ.map_zero q
  | cons c P ih =>
    rw [polyEvalRing, χ.map_add, χ.map_mul, polyEval]
    change χ.toFun _ q + χ.toFun L q * χ.toFun _ q = _
    rw [hz, hL, ih]

theorem second : Pillar2TatePolynomialInjectivityAndArtinBoundary := by
  refine ⟨?_, ?_, ?_⟩
  · intro P h
    apply unique
    intro n
    simpa [two, PrimePower.val, polyEval, Int.ofNat_eq_natCast] using h (two n)
  · intro R D χ L h P Q
    have eq : χ.toFun (polyEvalRing D P L) = χ.toFun (polyEvalRing D Q L) → PolyEq P Q := by
      intro t
      apply unique
      intro n
      have a := congrFun t (two n)
      rw [evalMap D χ L _ (h _), evalMap D χ L _ (h _)] at a
      simpa [two, PrimePower.val, Int.ofNat_eq_natCast] using a
    exact ⟨⟨eq, fun t => congrArg χ.toFun (eqEval D L P Q t)⟩,
      ⟨fun t => eq (congrArg χ.toFun t), eqEval D L P Q⟩⟩
  · rintro ⟨P,h⟩
    have t : PolyEq P [1] := by
      apply unique
      intro n
      have e : (two n).val % 2 = 0 := by simp [two, PrimePower.val, pow_succ]
      have a := h (two n)
      rw [gaussPtCount, if_pos e] at a
      simpa [two, PrimePower.val, Int.ofNat_eq_natCast, polyEval] using a
    let q : PrimePower := ⟨3,1,⟨by decide, by
      intro d hd hlt
      obtain rfl : d = 2 := by omega
      decide⟩,by decide⟩
    have a := eqEval pcfRing (fun r => Int.ofNat r.val) P [1] t
    let idf : OMA.S_mo_196720.RingHom pcfRing pcfRing :=
      ⟨id,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    have b := congrFun (congrArg idf.toFun a) q
    rw [evalMap _ _ _ q rfl, evalMap _ _ _ q rfl, h] at b
    simp only [polyEval, mul_zero, add_zero] at b
    exact (by decide : gaussPtCount q ≠ 1) b

theorem lower (x : ℤ) (hx : 0 < x) (P : IntPoly) (h : ∀ i, 0 ≤ polyCoeff P i)
    (i : ℕ) : polyCoeff P i ≤ polyEval P x := by
  induction P generalizing i with
  | nil => simp [polyCoeff, polyEval]
  | cons c P ih =>
    have t : ∀ j, 0 ≤ polyCoeff P j := fun j => h (j+1)
    have z := (t 0).trans (ih t 0)
    have a : 0 ≤ c := h 0
    rw [polyEval]
    cases i with
    | zero => exact le_add_of_nonneg_right (mul_nonneg hx.le z)
    | succ i =>
      rw [polyCoeff]
      exact (ih t i).trans (by nlinarith [show 1 ≤ x by omega])

theorem third : Pillar3KernelNilradicalAndLefschetzTorsion := by
  intro R D χ L h
  have pos (q : PrimePower) : 0 < χ.toFun L q := by
    rw [h, Int.ofNat_eq_natCast, PrimePower.val]
    have hp := q.p_prime.1
    positivity
  have power (a : R) (n : ℕ) (q : PrimePower) :
      χ.toFun (ringPow D a n) q = χ.toFun a q ^ n := by
    induction n with
    | zero => rw [pow_zero]; exact congrFun χ.map_one q
    | succ n ih =>
      rw [ringPow, χ.map_mul, pow_succ']
      exact congrArg (χ.toFun a q * ·) ih
  have cancel (b a : R) (hb : ∀ q, 0 < χ.toFun b q) (e : D.mul b a = D.zero) :
      χ.toFun a = pcfRing.zero := by
    funext q
    have t := congrArg χ.toFun e
    rw [χ.map_mul, χ.map_zero] at t
    exact (mul_eq_zero.mp (show χ.toFun b q * χ.toFun a q = 0 from congrFun t q)).resolve_left
      (hb q).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a n e
    funext q
    have t := power a n q
    rw [e, χ.map_zero] at t
    exact eq_zero_of_pow_eq_zero t.symm
  · intro a n
    apply cancel
    intro q
    rw [power]
    exact pow_pos (pos q) _
  · intro a n
    apply cancel
    intro q
    induction n with
    | zero => rw [projClass, χ.map_one]; exact Int.one_pos
    | succ n ih =>
      rw [projClass, χ.map_add]
      exact add_pos ih (by rw [power]; exact pow_pos (pos q) _)
  · rintro P a ⟨hn,i,hi⟩
    apply cancel
    intro q
    rw [evalMap D χ L q (h q)]
    exact hi.trans_le (lower _ (by rw [← h]; exact pos q) P hn i)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_196720.main := by
  exact ⟨OMA_Helpers.first, OMA_Helpers.second, OMA_Helpers.third⟩
