import OMAStatements.S_mo_264582

open OMA.S_mo_264582

namespace SignatureProof

variable {K : CommRing2} (A : RealAlg K)

private theorem az (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem an (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

private theorem cancel {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have t := congrArg (A.add (A.neg a)) h
  simp only [← A.add_assoc, A.neg_add_cancel, A.zero_add] at t
  exact t

private theorem invEq {a b : A.Carrier} (h : A.add a b = A.zero) : A.neg a = b :=
  cancel A ((an A a).trans h.symm)

private theorem nz : A.neg A.zero = A.zero := invEq A (A.zero_add _)

private theorem nn (a : A.Carrier) : A.neg (A.neg a) = a := invEq A (A.neg_add_cancel a)

private theorem four (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b c, A.add_assoc c, ← A.add_assoc]

private theorem na (a b : A.Carrier) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply invEq A
  rw [four, an, an, A.zero_add]

private theorem mz (a : A.Carrier) : A.mul a A.zero = A.zero := by
  apply cancel A (a := A.mul a A.zero)
  rw [← A.left_distrib, A.zero_add, az]

private theorem zm (a : A.Carrier) : A.mul A.zero a = A.zero := by
  apply cancel A (a := A.mul A.zero a)
  rw [← A.right_distrib, A.zero_add, az]

private theorem mn (a b : A.Carrier) : A.mul a (A.neg b) = A.neg (A.mul a b) := by
  symm
  apply invEq A
  rw [← A.left_distrib, an, mz]

private theorem nm (a b : A.Carrier) : A.mul (A.neg a) b = A.neg (A.mul a b) := by
  symm
  apply invEq A
  rw [← A.right_distrib, an, zm]

private theorem sn (r : K.Carrier) (a : A.Carrier) :
    A.smul r (A.neg a) = A.neg (A.smul r a) := by
  symm
  apply invEq A
  rw [← A.smul_add, an, A.smul_zero]

private theorem half (a : A.Carrier) : A.smul K.half (A.add a a) = a := by
  rw [A.smul_add, ← A.add_smul, K.half_add_half, A.one_smul]

private theorem vanish {a : A.Carrier} (h : A.neg a = a) : a = A.zero := by
  have t := A.neg_add_cancel a
  rw [h] at t
  exact (half A a).symm.trans ((congrArg (A.smul K.half) t).trans (A.smul_zero _))

private def cx (A : RealAlg K) : RealStarAlg K where
  Carrier := A.Carrier × A.Carrier
  zero := (A.zero, A.zero)
  one := (A.one, A.zero)
  add x y := (A.add x.1 y.1, A.add x.2 y.2)
  neg x := (A.neg x.1, A.neg x.2)
  mul x y := (A.add (A.mul x.1 y.1) (A.neg (A.mul x.2 y.2)),
              A.add (A.mul x.1 y.2) (A.mul x.2 y.1))
  smul r x := (A.smul r x.1, A.smul r x.2)
  add_assoc a b c := Prod.ext (A.add_assoc _ _ _) (A.add_assoc _ _ _)
  add_comm a b := Prod.ext (A.add_comm _ _) (A.add_comm _ _)
  zero_add a := Prod.ext (A.zero_add _) (A.zero_add _)
  neg_add_cancel a := Prod.ext (A.neg_add_cancel _) (A.neg_add_cancel _)
  mul_assoc a b c := by
    apply Prod.ext <;>
      simp only [A.right_distrib, A.left_distrib, nm, mn, na, A.mul_assoc]
    · rw [four, A.add_comm (A.neg (A.mul a.2 (A.mul b.2 c.1)))]
    · rw [four, A.add_comm (A.neg (A.mul a.2 (A.mul b.2 c.2)))]
  one_mul a := by
    apply Prod.ext <;> simp only [A.one_mul, zm, nz, az]
  mul_one a := by
    apply Prod.ext <;> simp only [A.mul_one, mz, nz, az, A.zero_add]
  left_distrib a b c := by
    apply Prod.ext <;> simp only [A.left_distrib, na] <;> exact four A _ _ _ _
  right_distrib a b c := by
    apply Prod.ext <;> simp only [A.right_distrib, na] <;> exact four A _ _ _ _
  smul_zero r := Prod.ext (A.smul_zero r) (A.smul_zero r)
  smul_add r a b := Prod.ext (A.smul_add r _ _) (A.smul_add r _ _)
  add_smul r s a := Prod.ext (A.add_smul r s _) (A.add_smul r s _)
  mul_smul r s a := Prod.ext (A.mul_smul r s _) (A.mul_smul r s _)
  one_smul a := Prod.ext (A.one_smul _) (A.one_smul _)
  smul_mul_left r a b := by
    apply Prod.ext <;> simp only [A.smul_mul_left, A.smul_add, sn]
  smul_mul_right r a b := by
    apply Prod.ext <;> simp only [A.smul_mul_right, A.smul_add, sn]
  J x := (A.neg x.2, x.1)
  tau x := (x.1, A.neg x.2)
  J_add a b := Prod.ext (na A _ _) rfl
  J_smul r a := Prod.ext (sn A r _).symm rfl
  J_sq a := rfl
  J_mul_left a b := by
    apply Prod.ext <;> simp only [nm, na] <;> exact A.add_comm _ _
  J_mul_right a b := by
    apply Prod.ext <;> simp only [mn, na]
  tau_zero := Prod.ext rfl (nz A)
  tau_one := Prod.ext rfl (nz A)
  tau_add a b := Prod.ext rfl (na A _ _)
  tau_neg a := rfl
  tau_mul a b := by
    apply Prod.ext <;> simp only [nm, mn, nn, na]
  tau_smul r a := Prod.ext rfl (sn A r _).symm
  tau_J a := Prod.ext (nn A (A.neg a.2)).symm rfl
  tau_invol a := Prod.ext rfl (nn A _)

private def fixed (B : RealStarAlg K) : RealAlg K where
  Carrier := { b : B.Carrier // B.tau b = b }
  zero := ⟨B.zero, B.tau_zero⟩
  one := ⟨B.one, B.tau_one⟩
  add x y := ⟨B.add x.1 y.1, by rw [B.tau_add, x.2, y.2]⟩
  neg x := ⟨B.neg x.1, by rw [B.tau_neg, x.2]⟩
  mul x y := ⟨B.mul x.1 y.1, by rw [B.tau_mul, x.2, y.2]⟩
  smul r x := ⟨B.smul r x.1, by rw [B.tau_smul, x.2]⟩
  add_assoc a b c := Subtype.ext (B.add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (B.add_comm a.1 b.1)
  zero_add a := Subtype.ext (B.zero_add a.1)
  neg_add_cancel a := Subtype.ext (B.neg_add_cancel a.1)
  mul_assoc a b c := Subtype.ext (B.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (B.one_mul a.1)
  mul_one a := Subtype.ext (B.mul_one a.1)
  left_distrib a b c := Subtype.ext (B.left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (B.right_distrib a.1 b.1 c.1)
  smul_zero r := Subtype.ext (B.smul_zero r)
  smul_add r a b := Subtype.ext (B.smul_add r a.1 b.1)
  add_smul r s a := Subtype.ext (B.add_smul r s a.1)
  mul_smul r s a := Subtype.ext (B.mul_smul r s a.1)
  one_smul a := Subtype.ext (B.one_smul a.1)
  smul_mul_left r a b := Subtype.ext (B.smul_mul_left r a.1 b.1)
  smul_mul_right r a b := Subtype.ext (B.smul_mul_right r a.1 b.1)

private def unitIso (A : RealAlg K) : RealAlgIso (fixed (cx A)) A := by
  have im : ∀ x : (fixed (cx A)).Carrier, x.1.2 = A.zero := by
    intro x
    exact vanish A (congrArg Prod.snd x.2)
  exact
    { toHom :=
        { toFun := fun x => x.1.1
          map_zero := rfl
          map_one := rfl
          map_add := fun _ _ => rfl
          map_neg := fun _ => rfl
          map_mul := fun x y => by
            change A.add (A.mul x.1.1 y.1.1) (A.neg (A.mul x.1.2 y.1.2)) = A.mul x.1.1 y.1.1
            rw [im x, zm, nz, az]
          map_smul := fun _ _ => rfl }
      invHom :=
        { toFun := fun a => ⟨(a, A.zero), Prod.ext rfl (nz A)⟩
          map_zero := rfl
          map_one := rfl
          map_add := fun _ _ => Subtype.ext (Prod.ext rfl (A.zero_add A.zero).symm)
          map_neg := fun _ => Subtype.ext (Prod.ext rfl (nz A).symm)
          map_mul := fun a b => by
            apply Subtype.ext
            change (A.mul a b, A.zero) = (cx A).mul (a, A.zero) (b, A.zero)
            simp only [cx, zm, mz, nz, az]
          map_smul := fun r _ => Subtype.ext (Prod.ext rfl (A.smul_zero r).symm) }
      left_inv := fun x => Subtype.ext (Prod.ext rfl (im x).symm)
      right_inv := fun _ => rfl }

private def isoOfInv {D B : RealStarAlg K} (f : RealStarAlgHom D B)
    (g : B.Carrier → D.Carrier)
    (hl : ∀ a, g (f.toFun a) = a) (hr : ∀ b, f.toFun (g b) = b) :
    RealStarAlgIso D B where
  toHom := f
  invHom :=
    { toFun := g
      map_zero := by rw [← f.map_zero, hl]
      map_one := by rw [← f.map_one, hl]
      map_add := fun x y => by rw [← hl (D.add (g x) (g y)), f.map_add, hr, hr]
      map_neg := fun x => by rw [← hl (D.neg (g x)), f.map_neg, hr]
      map_mul := fun x y => by rw [← hl (D.mul (g x) (g y)), f.map_mul, hr, hr]
      map_smul := fun r x => by rw [← hl (D.smul r (g x)), f.map_smul, hr]
      map_J := fun x => by rw [← hl (D.J (g x)), f.map_J, hr]
      map_tau := fun x => by rw [← hl (D.tau (g x)), f.map_tau, hr] }
  left_inv := hl
  right_inv := hr

variable (B : RealStarAlg K)

private theorem jz : B.J B.zero = B.zero := by
  apply cancel B.toRealAlg (a := B.J B.zero)
  rw [← B.J_add, B.zero_add, az]

private theorem jn (a : B.Carrier) : B.J (B.neg a) = B.neg (B.J a) := by
  symm
  apply invEq B.toRealAlg
  rw [← B.J_add, an, jz]

private def joinParts (B : RealStarAlg K) : RealStarAlgHom (cx (fixed B)) B where
  toFun p := B.add p.1.1 (B.J p.2.1)
  map_zero := by
    change B.add B.zero (B.J B.zero) = B.zero
    rw [jz, B.zero_add]
  map_one := by
    change B.add B.one (B.J B.zero) = B.one
    rw [jz, az]
  map_add p q := by
    dsimp only [cx, fixed]
    rw [B.J_add, four]
  map_neg p := by
    dsimp only [cx, fixed]
    rw [jn, na]
  map_mul p q := by
    dsimp only [cx, fixed]
    rw [B.right_distrib, B.left_distrib, B.left_distrib]
    simp only [B.J_mul_left, B.J_mul_right, B.J_sq, B.J_add]
    rw [four, B.add_comm (B.neg (B.mul p.2.1 q.2.1))]
  map_smul r p := by
    simp only [cx, fixed, B.J_smul, B.smul_add]
  map_J p := by
    dsimp only [cx, fixed]
    rw [B.J_add, B.J_sq, B.add_comm]
  map_tau p := by
    dsimp only [cx, fixed]
    rw [B.tau_add, p.1.2, B.tau_J, p.2.2, jn]

private def counitIso (B : RealStarAlg K) : RealStarAlgIso (cx (fixed B)) B := by
  let re : B.Carrier → (fixed B).Carrier := fun b =>
    ⟨B.smul K.half (B.add b (B.tau b)), by
      rw [B.tau_smul, B.tau_add, B.tau_invol, B.add_comm]⟩
  let im : B.Carrier → (fixed B).Carrier := fun b =>
    ⟨B.smul K.half (B.J (B.add (B.tau b) (B.neg b))), by
      rw [B.tau_smul, B.tau_J, B.tau_add, B.tau_invol, B.tau_neg,
          ← jn, na, nn, B.add_comm]⟩
  refine isoOfInv (joinParts B) (fun b => (re b, im b)) ?_ ?_
  · intro p
    apply Prod.ext <;> apply Subtype.ext
    · change B.smul K.half (B.add (B.add p.1.1 (B.J p.2.1))
               (B.tau (B.add p.1.1 (B.J p.2.1)))) = p.1.1
      rw [B.tau_add, p.1.2, B.tau_J, p.2.2, four, an, az, half]
    · change B.smul K.half (B.J (B.add (B.tau (B.add p.1.1 (B.J p.2.1)))
               (B.neg (B.add p.1.1 (B.J p.2.1))))) = p.2.1
      rw [B.tau_add, p.1.2, B.tau_J, p.2.2, na, four, an, B.zero_add,
          B.J_add, jn, B.J_sq, nn, half]
  · intro b
    change B.add (B.smul K.half (B.add b (B.tau b)))
                 (B.J (B.smul K.half (B.J (B.add (B.tau b) (B.neg b))))) = b
    rw [B.J_smul, B.J_sq, na, nn, ← B.smul_add, B.add_comm (B.neg (B.tau b)) b,
        four, an, az, half]

private def matrices (A : RealAlg K) : RealAlg K where
  Carrier := Fin 2 → Fin 2 → A.Carrier
  zero := fun _ _ => A.zero
  one := fun i j => if i = j then A.one else A.zero
  add M N i j := A.add (M i j) (N i j)
  neg M i j := A.neg (M i j)
  mul M N i j := A.add (A.mul (M i 0) (N 0 j)) (A.mul (M i 1) (N 1 j))
  smul r M i j := A.smul r (M i j)
  add_assoc M N P := funext fun _ => funext fun _ => A.add_assoc _ _ _
  add_comm M N := funext fun _ => funext fun _ => A.add_comm _ _
  zero_add M := funext fun _ => funext fun _ => A.zero_add _
  neg_add_cancel M := funext fun _ => funext fun _ => A.neg_add_cancel _
  mul_assoc M N P := by
    funext i j
    simp only [A.right_distrib, A.left_distrib, A.mul_assoc]
    exact four A _ _ _ _
  one_mul M := by
    funext i j
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> simp [A.one_mul, zm, az, A.zero_add]
  mul_one M := by
    funext i j
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl <;> simp [A.mul_one, mz, az, A.zero_add]
  left_distrib M N P := by
    funext i j
    simp only [A.left_distrib]
    exact four A _ _ _ _
  right_distrib M N P := by
    funext i j
    simp only [A.right_distrib]
    exact four A _ _ _ _
  smul_zero r := funext fun _ => funext fun _ => A.smul_zero r
  smul_add r M N := funext fun _ => funext fun _ => A.smul_add r _ _
  add_smul r s M := funext fun _ => funext fun _ => A.add_smul r s _
  mul_smul r s M := funext fun _ => funext fun _ => A.mul_smul r s _
  one_smul M := funext fun _ => funext fun _ => A.one_smul _
  smul_mul_left r M N := by
    funext i j
    simp only [A.smul_mul_left, A.smul_add]
  smul_mul_right r M N := by
    funext i j
    simp only [A.smul_mul_right, A.smul_add]

private def generators (A : RealAlg K) : CliffordGen K 1 1 (matrices A) := by
  let e : Fin 2 → Fin 2 → A.Carrier := fun i j =>
    if i = j then (if i = 0 then A.one else A.neg A.one) else A.zero
  let d : Fin 2 → Fin 2 → A.Carrier := fun i j =>
    if i = j then A.zero else (if i = 0 then A.one else A.neg A.one)
  refine ⟨fun _ => e, fun _ => d, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    funext i j
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [matrices, e, A.one_mul, zm, mz, az, A.zero_add, nm, nn]
  · intro k
    funext i j
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [matrices, d, A.one_mul, zm, mz, az, A.zero_add, nm, nz]
  · intro i j h
    exact False.elim (h (Subsingleton.elim i j))
  · intro i j h
    exact False.elim (h (Subsingleton.elim i j))
  · intro a b
    funext i j
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [matrices, e, d, A.one_mul, zm, mz, az, A.zero_add, nm, nn, an]

private def comparison (F : CompatibleKK K cx) (B : RealStarAlg K) :
    AbIso (F.KKR B (cx (ScalarAlg K))) (F.KKO (fixed B) (ScalarAlg K)) := by
  let u := counitIso B
  let v : AbIso (F.KKR (cx (fixed B)) (cx (ScalarAlg K))) (F.KKR B (cx (ScalarAlg K))) :=
    F.KKR_iso_left u
  let w := F.compat (fixed B) (ScalarAlg K)
  exact
    { toFun := fun x => w.invFun (v.invFun x)
      invFun := fun y => v.toFun (w.toFun y)
      map_add := fun x y => by rw [v.inv_add, w.inv_add]
      inv_add := fun x y => by rw [w.map_add, v.map_add]
      left_inv := fun x => by rw [w.right_inv, v.right_inv]
      right_inv := fun x => by rw [v.left_inv, w.left_inv] }

private theorem invariant {x y : Nat × Nat} (h : PeriodEquiv x y) :
    (x.1 + 7 * x.2) % 8 = (y.1 + 7 * y.2) % 8 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | step11 p q => omega
  | step80 p q => omega

private theorem reducePos (m : Nat) : PeriodEquiv (m, 0) (m % 8, 0) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 8
    · rw [Nat.mod_eq_of_lt h]
      exact PeriodEquiv.refl _
    · have step := PeriodEquiv.step80 (m - 8) 0
      rw [show m - 8 + 8 = m by omega] at step
      have t := ih (m - 8) (by omega)
      rw [show (m - 8) % 8 = m % 8 by omega] at t
      exact step.trans t

private theorem reducePair (p q : Nat) : PeriodEquiv (p, q) ((p + 7 * q) % 8, 0) := by
  induction q generalizing p with
  | zero => exact reducePos p
  | succ q ih =>
    rw [show p + 7 * (q + 1) = p + 7 + 7 * q by omega]
    exact (PeriodEquiv.step80 p (q + 1)).symm.trans
      ((PeriodEquiv.step11 (p + 7) q).trans (ih (p + 7)))

private def field3 : CommRing2 where
  Carrier := Fin 3
  zero := 0
  one := 1
  half := 2
  add a b := a + b
  neg a := -a
  mul a b := a * b
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  half_add_half := by decide

private theorem nonsquare : NoSqrtNegOne field3 := by
  change ∀ x : Fin 3, x * x ≠ -(1 : Fin 3)
  decide

private theorem realSquare (a : A.Carrier) :
    A.add (A.mul a a) (A.neg (A.mul A.zero A.zero)) = A.mul a a := by
  rw [zm, nz, az]

private theorem imaginarySquare :
    (A.add (A.mul A.zero A.zero) (A.neg (A.mul A.one A.one)),
     A.add (A.mul A.zero A.one) (A.mul A.one A.zero)) = (A.neg A.one, A.zero) := by
  simp only [zm, A.one_mul, A.zero_add]

private theorem realValues (h : NoSqrtNegOne K) (p : Nat)
    (f : RealSpaceCarrier K p 0) (hf : realSpaceTau K p 0 f = f)
    (x : Fin p → K.Carrier) (y : Fin 0 → K.Carrier) :
    (f x y).2 = K.zero ∧ cMul K (f x y) (f x y) ≠ (K.neg K.one, K.zero) := by
  have hy : (fun k : Fin 0 => K.neg (y k)) = y := funext fun k => Fin.elim0 k
  have t := congrArg Prod.snd (congrFun (congrFun hf x) y)
  dsimp only [realSpaceTau] at t
  rw [hy] at t
  have hz : (f x y).2 = K.zero := vanish (ScalarAlg K) t
  refine ⟨hz, fun hs => h (f x y).1 ?_⟩
  have u := congrArg Prod.fst hs
  dsimp only [cMul] at u
  rw [hz] at u
  exact (realSquare (ScalarAlg K) (f x y).1).symm.trans u

private theorem oddValues (K : CommRing2) (p q : Nat) (hq : 1 ≤ q) :
    ∃ (f : RealSpaceCarrier K p q) (x : Fin p → K.Carrier) (y : Fin q → K.Carrier),
      realSpaceTau K p q f = f ∧ cMul K (f x y) (f x y) = (K.neg K.one, K.zero) := by
  let k : Fin q := ⟨0, hq⟩
  refine ⟨fun _ y => (K.zero, y k), fun _ => K.zero, fun _ => K.one, ?_, ?_⟩
  · funext x y
    exact Prod.ext rfl (nn (ScalarAlg K) (y k))
  · exact imaginarySquare (ScalarAlg K)

end SignatureProof

open SignatureProof

theorem OMA.solution : type_of% @OMA.S_mo_264582.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, field3, nonsquare⟩⟩
  · intro K
    refine ⟨cx, fixed, fun A => ⟨unitIso A⟩, fun B => ⟨counitIso B⟩, ?_,
      ⟨matrices (ScalarAlg K), ⟨generators (ScalarAlg K)⟩⟩, fun F B => ⟨comparison F B⟩⟩
    intro p q A C
    refine ⟨fun j => (C.pos j, A.zero), fun k => (A.zero, C.negGen k), ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      simp only [cx, C.pos_sq, zm, mz, nz, az]
    · intro k
      simp only [cx, C.neg_sq, zm, mz, nn, A.zero_add]
    · intro j
      exact Prod.ext rfl (nz A)
    · intro k
      exact Prod.ext (nz A).symm rfl
    · intro j k
      simp only [cx, zm, mz, nz, az, A.zero_add, C.mixed_anti]
  · intro p q
    exact ⟨(p + 7 * q) % 8, Nat.mod_lt _ (by decide), rfl, reducePair p q⟩
  · intro p q r s
    constructor
    · exact fun h => invariant h
    · intro h
      have t := reducePair p q
      rw [h] at t
      exact t.trans (reducePair r s).symm
  · intro K h
    exact ⟨realValues h, oddValues K⟩
