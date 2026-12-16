import OMAStatements.S_mo_180795
import Mathlib

open OMA.S_mo_180795
namespace Aux180795

variable {R I M : Type} {A : CommRingData R} {C : FreeCoalg R A I}
  {B : RModData R A M} (D : RightComod A C M B) (L : NormalizedIntegral A C)

abbrev asRing (T : CommRingData R) : CommRing R :=
  letI : Zero R := ⟨T.zero⟩
  letI : One R := ⟨T.one⟩
  letI : Add R := ⟨T.add⟩
  letI : Neg R := ⟨T.neg⟩
  letI : Mul R := ⟨T.mul⟩
  CommRing.ofMinimalAxioms T.add_assoc T.zero_add T.add_left_neg
    T.mul_assoc T.mul_comm T.one_mul T.left_distrib

lemma mapZero (F : M → M) (h : ∀ x y, F (B.add x y) = B.add (F x) (F y)) :
    F B.zero = B.zero := by
  have e := h B.zero B.zero
  rw [B.zero_add] at e
  have t := congrArg (B.add (B.neg (F B.zero))) e
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at t
  exact t.symm

lemma invariant (m : M) : IsInvariant D (reynoldsOp D L m) := by
  intro f
  let F := fun x => evalMod A B f (D.coact x)
  have comp (l : List (M × I)) :
      F (evalMod A B L.intVal l) = coactApply A B D.coact f L.intVal l := by
    induction l with
    | nil => exact mapZero (B := B) F (D.coact_add f)
    | cons p l ih =>
      obtain ⟨x,i⟩ := p
      simp only [evalMod, coactApply, F, D.coact_add, D.coact_smul] at *
      rw [ih]
  let r := evalR A f C.unit
  have scale (l : List (M × I)) :
      evalMod A B (fun i => A.mul r (L.intVal i)) l =
        B.smul r (evalMod A B L.intVal l) := by
    induction l with
    | nil => exact (mapZero (B := B) _ (B.smul_add r)).symm
    | cons p l ih =>
      obtain ⟨x,i⟩ := p
      simp only [evalMod, B.smul_add, B.mul_smul, ih]
  unfold reynoldsOp
  rw [show evalMod A B f (D.coact (evalMod A B L.intVal (D.coact m))) = _ from
    comp (D.coact m), ← D.coact_coassoc]
  simp only [L.int_left_inv]
  exact scale _

lemma fixed (m : M) (h : IsInvariant D m) : reynoldsOp D L m = m := by
  unfold reynoldsOp
  rw [h, L.int_unit, B.one_smul]

lemma gm (T : CommRingData R) : Nonempty (NormalizedIntegral T (gmCoalg T)) := by
  let _ := asRing T
  refine ⟨⟨fun i => if i = 0 then T.one else T.zero, ?_, ?_⟩⟩
  · simp [gmCoalg, evalR, T.one_mul, T.add_comm T.one, T.zero_add]
  intro i f
  change 1 * (f i * (if i = 0 then (1 : R) else 0)) + 0 =
    (1 * f 0 + 0) * (if i = 0 then 1 else 0)
  by_cases h : i = 0 <;> simp [h]

lemma finiteGroup (T : CommRingData R) (n : Nat) (G : FinGroupData n)
    (hu : IsUnitRing T (natCastRing T n)) :
    ∃ E : FreeCoalg R T (Fin n),
      E.eps = finGroupCoalgEps T G ∧ E.comul = finGroupCoalgComul T G ∧
      E.unit = finGroupCoalgUnit T n ∧ Nonempty (NormalizedIntegral T E) := by
  let _ := asRing T
  let U := finGroupCoalgUnit T n
  let P := finGroupCoalgComul T G
  let e := finGroupCoalgEps T G
  let d := fun x y => G.mul (G.inv x) y
  have unitSum (f : Fin n → R) : evalR T f U = ∑ i, f i := by
    have aux (l : List (Fin n)) :
        evalR T f (l.map fun i => (i,T.one)) = (l.map f).sum := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        simp only [List.map_cons, evalR, T.one_mul, ih, List.sum_cons]
        rfl
    unfold U finGroupCoalgUnit
    rw [aux, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  have conv (i : Fin n) (f g : Fin n → R) :
      evalR2 T (fun jk => T.mul (f jk.1) (g jk.2)) (P i) =
      ∑ j, f j * g (d j i) := by
    have aux (l : List (Fin n)) :
        evalR2 T (fun jk => T.mul (f jk.1) (g jk.2))
          (l.map fun j => (j,d j i,T.one)) =
        (l.map fun j => f j * g (d j i)).sum := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        simp only [List.map_cons, evalR2, T.one_mul, ih, List.sum_cons]
        rfl
    change evalR2 T _ ((List.finRange n).map fun j => (j,d j i,T.one)) = _
    rw [aux, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  have cancel (x y) : G.mul x (d x y) = y := by
    unfold d
    rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]
  have undo (x y) : d x (G.mul x y) = y := by
    unfold d
    rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
  let perm (x) : Fin n ≃ Fin n := ⟨d x, G.mul x, cancel x, undo x⟩
  have de (x y) : d x y = G.one ↔ x = y := by
    constructor
    · intro h
      simpa [h, G.mul_one] using cancel x y
    · rintro rfl
      exact G.mul_left_inv _
  have ep (i) : e i = if i = G.one then (1 : R) else 0 := rfl
  have eo (i) : d G.one i = i := by simpa [G.one_mul] using cancel G.one i
  have prod (i j k) : d (G.mul i j) k = d j (d i k) := by
    apply (perm j).symm.injective
    apply (perm i).symm.injective
    change G.mul i (G.mul j _) = G.mul i (G.mul j _)
    rw [← G.mul_assoc, cancel, cancel, cancel]
  refine ⟨{ eps := e, comul := P, unit := U, eps_unit := ?_, comul_unit := ?_,
            counit_left := ?_, counit_right := ?_, coassoc := ?_ }, rfl, rfl, rfl, ?_⟩
  · rw [unitSum]
    change _ = (1 : R)
    simp [ep]
  · intro f g
    simp only [unitSum, conv]
    change _ = (∑ i, f i) * ∑ i, g i
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    exact congrArg (f i * ·) (Equiv.sum_comp (perm i) g)
  · intro i f
    rw [conv]
    simp [ep, ite_mul, eo]
  · intro i f
    rw [conv]
    simp [ep, de, mul_ite]
  · intro i f g h
    simp only [conv]
    rw [conv i (fun k => ∑ j, f j * g (d j k)) h, conv i f (fun k => ∑ j, g j * h (d j k))]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Fintype.sum_equiv (perm j)
    intro k
    change f j * g (d j k) * h (d k i) = f j * (g (d j k) * h (d (d j k) (d j i)))
    rw [← prod, cancel, mul_assoc]
  · obtain ⟨r, hr⟩ := hu
    refine ⟨⟨fun _ => r, ?_, ?_⟩⟩
    · change evalR T _ U = T.one
      have cast (k : Nat) : natCastRing T k = (k : R) := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [natCastRing, ih, Nat.cast_succ]
          rfl
      rw [unitSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← cast]
      exact hr
    · intro i f
      change evalR2 T (fun jk => T.mul (f jk.1) ((fun _ : Fin n => r) jk.2)) (P i) =
        T.mul (evalR T f U) r
      rw [conv i f (fun _ => r), unitSum]
      exact (Finset.sum_mul _ _ _).symm

def four : CommRingData (Fin 4) where
  zero := 0
  one := 1
  add := f4Add
  neg := id
  mul := f4Mul
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide

lemma quad [CommRing R] (hc : ∀ t : R, t + t = 0) (a b c d x y z : R)
    (det : a*d + b*c = 1) :
    (b*d*x+y+a*c*z)*(b*d*x+y+a*c*z) +
      (d*d*x+c*c*z)*(b*b*x+a*a*z) = y*y+x*z := by
  have sq (u v : R) : (u+v)*(u+v) = u*u+v*v := by
    rw [add_mul, mul_add, mul_add, mul_comm v u, ← add_assoc,
      add_assoc (u*u), hc, add_zero]
  have h := sq (a*d) (b*c)
  rw [det, one_mul] at h
  rw [sq, sq]
  calc
    _ = y*y + ((a*d)*(a*d)+(b*c)*(b*c))*(x*z) +
        ((b*d*x)*(b*d*x)+(b*d*x)*(b*d*x)) +
        ((a*c*z)*(a*c*z)+(a*c*z)*(a*c*z)) := by ring
    _ = _ := by rw [hc, hc, add_zero, add_zero, ← h, one_mul]

lemma quadFour (g : SL2F4) (w : Fin 4 × Fin 4 × Fin 4) :
    haboushQuad (sym2DualAct g w) = haboushQuad w := by
  let _ := asRing four
  exact quad (R := Fin 4) four.add_left_neg g.a g.b g.c g.d w.1 w.2.1 w.2.2 g.det_eq_one

lemma linear (g : SL2F4) (u v : Fin 4 × Fin 4 × Fin 4) :
    sym2Act g (v3Add u v) = v3Add (sym2Act g u) (sym2Act g v) := by
  have row {R : Type} [CommRing R] (a b x y z p q r : R) :
      a*a*(x+p)+a*b*(y+q)+b*b*(z+r) =
      (a*a*x+a*b*y+b*b*z)+(a*a*p+a*b*q+b*b*r) := by ring
  let _ := asRing four
  exact Prod.ext (row g.a g.b u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2)
    (Prod.ext rfl (row g.c g.d u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2))

lemma noFixed (v : Fin 4 × Fin 4 × Fin 4) (h : ∀ g : SL2F4, sym2Act g v = v) :
    v = (0,0,0) := by
  let a : SL2F4 := ⟨2,0,0,3,by decide⟩
  let b : SL2F4 := ⟨1,1,0,1,by decide⟩
  have test : ∀ x y z : Fin 4, sym2Act a (x,y,z) = (x,y,z) →
      sym2Act b (x,y,z) = (x,y,z) → (x,y,z) = (0,0,0) := by decide +revert
  exact test _ _ _ (h a) (h b)

end Aux180795
open Aux180795

theorem OMA.solution : type_of% @OMA.S_mo_180795.main := by
  refine ⟨?_, ⟨?_, gm _, ?_⟩, fun R T => ⟨gm T, finiteGroup T⟩,
    fun _ _ _ => rfl, fun _ _ => rfl, ?_, noFixed, ?_, quadFour, ?_, linear, by decide⟩
  · intro R I T E
    constructor
    · constructor
      · rintro ⟨L⟩
        exact ⟨L.intVal, L.int_unit, L.int_left_inv⟩
      · rintro ⟨l,h,k⟩
        exact ⟨⟨l,h,k⟩⟩
    intro L
    constructor
    · intro M B D
      exact ⟨D.coact_add _, D.coact_smul _, invariant D L, fixed D L⟩
    intro M N B F D H p
    have nat (m) : p.toFun (reynoldsOp D L m) = reynoldsOp H L (p.toFun m) :=
      (p.map_coact L.intVal m).symm
    refine ⟨nat, ?_⟩
    rintro ⟨s,hs⟩ y hy
    refine ⟨_, invariant D L (s.toFun y), ?_⟩
    rw [nat, hs, fixed H L y hy]
  · refine ⟨⟨fun _ => 1, by decide, ?_⟩⟩
    intro i f
    cases i
    change 1 * (f () * 1) + 0 = (1 * f () + 0) * 1
    simp
  · rintro ⟨r,h⟩
    have t := r.map_smul 2 1
    change r.toFun (2 * 1) = 2 * r.toFun 1 at t
    rw [h] at t
    omega
  · rintro ⟨s,hs,h⟩
    have t := hs 1
    rw [noFixed (s 1) (fun g => h g 1)] at t
    exact (by decide : (0 : Fin 4) ≠ 1) t
  · intro g
    have t : ∀ a b c d : Fin 4,
        (f4Add (f4Mul (f4Mul d d) 0) (f4Mul (f4Mul c c) 0),
         f4Add (f4Add (f4Mul (f4Mul b d) 0) 1) (f4Mul (f4Mul a c) 0),
         f4Add (f4Mul (f4Mul b b) 0) (f4Mul (f4Mul a a) 0)) = (0,1,0) := by decide
    exact t g.a g.b g.c g.d
  · have t : ∀ c x y z : Fin 4,
        haboushQuad (v3Smul c (x,y,z)) = f4Mul (f4Mul c c) (haboushQuad (x,y,z)) := by decide
    exact fun c w => t c w.1 w.2.1 w.2.2
