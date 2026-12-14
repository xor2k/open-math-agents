import OMAStatements.S_mo_130848
import Mathlib

open OMA.S_mo_130848 Finset
namespace Bars
variable {k : Type} [Field k] {X Y Z W : LenGrVec k} {a b : ℤ}

instance (V : GrVec k) : Zero V.carrier := ⟨V.zero⟩
instance (V : GrVec k) : Add V.carrier := ⟨V.add⟩
instance (V : GrVec k) : Neg V.carrier := ⟨V.neg⟩
instance (V : GrVec k) : AddCommGroup V.carrier where
  add := V.add
  zero := V.zero
  neg := V.neg
  add_assoc := V.add_assoc
  add_comm := V.add_comm
  zero_add := V.zero_add
  add_zero := V.add_zero
  neg_add_cancel := V.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

abbrev Mat (X Y : LenGrVec k) := ∀ j n : ℕ, (X n).carrier →+ (Y j).carrier

def mul (G : Mat Y Z) (F : Mat X Y) : Mat X Z :=
  fun j n => ∑ i ∈ Ico j (n+1), (G j i).comp (F i n)

lemma app (G : Mat Y Z) (F : Mat X Y) (j n) (x : (X n).carrier) :
    mul G F j n x = ∑ i ∈ Ico j (n+1), G j i (F i n x) := by
  simp [mul, AddMonoidHom.finsetSum_apply]

lemma assoc (H : Mat Z W) (G : Mat Y Z) (F : Mat X Y) :
    mul (mul H G) F = mul H (mul G F) := by
  funext j n
  apply AddMonoidHom.ext
  intro x
  simp only [app, map_sum]
  exact (sum_Ico_Ico_comm j (n+1) (fun i l => H j i (G i l (F l n x)))).symm

lemma al (G H : Mat Y Z) (F : Mat X Y) :
    mul (G + H) F = mul G F + mul H F := by
  ext j n x
  simp [app, sum_add_distrib]

lemma ar (G : Mat Y Z) (F H : Mat X Y) :
    mul G (F + H) = mul G F + mul G H := by
  ext j n x
  simp [app, sum_add_distrib]

lemma sl (G H : Mat Y Z) (F : Mat X Y) :
    mul (G - H) F = mul G F - mul H F := by
  ext j n x
  simp [app, sum_sub_distrib]

lemma sr (G : Mat Y Z) (F H : Mat X Y) :
    mul G (F - H) = mul G F - mul G H := by
  ext j n x
  simp [app, sum_sub_distrib]

lemma zl (F : Mat X Y) : mul (0 : Mat Y Z) F = 0 := by
  ext j n x
  simp [app]

lemma zr (F : Mat Y Z) : mul F (0 : Mat X Y) = 0 := by
  ext j n x
  simp [app]

def v (F : TriMap X Y a) : Mat X Y := fun j n =>
  if h : j ≤ n then
    ⟨⟨(F.block j n h).fn, (F.block j n h).map_zero⟩, (F.block j n h).map_add⟩
  else 0

lemma ve (F : TriMap X Y a) {j n} (h : j ≤ n) (x) :
    v F j n x = (F.block j n h).fn x := by simp [v,h]

lemma eqv {F : TriMap X Y a} {G : TriMap X Y b} :
    TriEq F G ↔ v F = v G := by
  constructor
  · intro e
    ext j n x
    by_cases h : j ≤ n
    · rw [ve _ h, ve _ h, e]
    · simp [v,h]
  · intro e j n h x
    rw [← ve _ h, ← ve _ h, e]

lemma vsum {V U : GrVec k} (m : ℕ) (f : ℕ → GrLin V U a) (x) :
    (grLinSum m f).fn x = ∑ i ∈ range m, (f i).fn x := by
  induction m with
  | zero => rw [sum_range_zero]; rfl
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    rfl

lemma vc (G : TriMap Y Z b) (F : TriMap X Y a) :
    v (triComp G F) = mul (v G) (v F) := by
  ext j n x
  rw [app]
  by_cases h : j ≤ n
  · rw [ve _ h, sum_Ico_eq_sum_range, show n+1-j = n-j+1 by omega]
    unfold triComp
    rw [vsum]
    apply sum_congr rfl
    intro m hm
    have e : j+m ≤ n := by simp at hm; omega
    rw [dif_pos e, ve _ e, ve _ (Nat.le_add_right j m)]
    rfl
  · simp [v,h,Ico_eq_empty_of_le (show n+1 ≤ j by omega)]

lemma va (F G : TriMap X Y a) : v (triAdd F G) = v F + v G := by
  ext j n x
  by_cases h : j ≤ n
  · simp only [Pi.add_apply, AddMonoidHom.add_apply, ve _ h]; rfl
  · simp [v,h]

lemma vz : v (triZero X Y a) = 0 := by
  ext j n x
  by_cases h : j ≤ n
  · rw [ve _ h]; rfl
  · simp [v,h]

lemma diag (G : Mat Y Z) (F : Mat X Y) (n) (x) :
    mul G F n n x = G n n (F n n x) := by simp [app]

lemma vd (f : ∀ n, GrLin (X n) (Y n) a) (n) (x) :
    v (triDiag f) n n x = (f n).fn x := by
  rw [ve _ le_rfl]
  simp [triDiag]

lemma off (f : ∀ n, GrLin (X n) (Y n) a) {j n} (h : j ≠ n) (x) :
    v (triDiag f) j n x = 0 := by
  by_cases e : j ≤ n
  · rw [ve _ e]
    simp [triDiag,h,grLinZero]; rfl
  · simp [v,e]

lemma dl (f : ∀ n, GrLin (Y n) (Z n) b) (F : TriMap X Y a) (j n) (x) :
    mul (v (triDiag f)) (v F) j n x = (f j).fn (v F j n x) := by
  rw [app, sum_eq_single j, vd]
  · intro i _ ne
    exact off f ne.symm _
  · intro e
    have h : ¬ j ≤ n := by simp at e; omega
    rw [show v F j n x = 0 by simp [v,h], map_zero]

lemma dr (G : TriMap Y Z b) (f : ∀ n, GrLin (X n) (Y n) a) (j n) (x) :
    mul (v G) (v (triDiag f)) j n x = v G j n ((f n).fn x) := by
  rw [app, sum_eq_single n, vd]
  · intro i _ ne
    rw [off f ne, map_zero]
  · intro e
    have h : ¬ j ≤ n := by simp at e; omega
    simp [v,h]

lemma il (F : TriMap X Y a) : mul (v (triId Y)) (v F) = v F := by
  ext j n x
  exact dl (fun i => grLinId (Y i)) F j n x

lemma ir (F : TriMap X Y a) : mul (v F) (v (triId X)) = v F := by
  ext j n x
  exact dr F (fun i => grLinId (X i)) j n x

lemma vi (X : LenGrVec k) (n) (x) : v (triId X) n n x = x :=
  vd (fun i => grLinId (X i)) n x

def sm (V : GrVec k) (c : k) : V.carrier →+ V.carrier :=
  ⟨⟨V.smul c, V.smul_zero_right c⟩, V.smul_add c⟩

def minus (F G : TriMap X Y a) : TriMap X Y a where
  block j n h := {
    fn := fun x => (F.block j n h).fn x - (G.block j n h).fn x
    map_zero := by rw [(F.block j n h).map_zero, (G.block j n h).map_zero, sub_self]; rfl
    map_add := by
      intro x y
      rw [(F.block j n h).map_add, (G.block j n h).map_add]
      exact add_sub_add_comm _ _ _ _
    map_smul := by
      intro c x
      rw [(F.block j n h).map_smul, (G.block j n h).map_smul]
      exact (map_sub (sm (Y j) c) _ _).symm
    map_hom := fun m x e => by
      rw [sub_eq_add_neg]
      exact (Y j).isHom_add _ _ _ ((F.block j n h).map_hom m x e)
        ((Y j).isHom_neg _ _ ((G.block j n h).map_hom m x e)) }

lemma vm (F G : TriMap X Y a) : v (minus F G) = v F - v G := by
  ext j n x
  by_cases h : j ≤ n
  · simp only [Pi.sub_apply, AddMonoidHom.sub_apply, ve _ h]; rfl
  · simp [v,h]

def step (D : TriMap Y X 0) (N : TriMap Y Y 0) (L : TriMap Y X 0) : TriMap Y X 0 :=
  triAdd D (triComp L N)

lemma step_eq (D : TriMap Y X 0) (N : TriMap Y Y 0)
    (hn : ∀ n x, v N n n x = 0) (L R : TriMap Y X 0) (n : ℕ)
    (e : ∀ i < n, ∀ j, v L j i = v R j i) (j) :
    v (step D N L) j n = v (step D N R) j n := by
  apply AddMonoidHom.ext
  intro x
  simp only [step, va, vc, Pi.add_apply, AddMonoidHom.add_apply, app]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases h : i = n
  · subst i; rw [hn, map_zero, map_zero]
  · rw [e i (by simp at hi; omega)]

lemma fixed (D : TriMap Y X 0) (N : TriMap Y Y 0)
    (hn : ∀ n x, v N n n x = 0) :
    ∃ L : TriMap Y X 0, v L = v D + mul (v L) (v N) := by
  let T := step D N
  let R := fun m : ℕ => T^[m] D
  have rs (m) : R (m+1) = T (R m) := Function.iterate_succ_apply' T m D
  have stable (m n : ℕ) (h : n ≤ m) (j) : v (R m) j n = v (R n) j n := by
    induction n using Nat.strong_induction_on generalizing m j with
    | h n ih =>
      cases n with
      | zero =>
        cases m with
        | zero => rfl
        | succ m =>
          rw [rs]
          change v (step D N _) j 0 = v D j 0
          apply AddMonoidHom.ext
          intro x
          simp [step,va,vc,app]
          apply sum_eq_zero
          intro i hi
          have : i = 0 := by simp at hi; omega
          subst i
          rw [hn,map_zero]
      | succ n =>
        cases m with
        | zero => omega
        | succ m =>
          rw [rs, rs n]
          apply step_eq D N hn
          intro i hi l
          exact (ih i hi m (by omega) l).trans (ih i hi n (by omega) l).symm
  let L : TriMap Y X 0 := ⟨fun j n h => (R n).block j n h⟩
  have col (j n) : v L j n = v (R n) j n := by
    by_cases h : j ≤ n <;> simp [v,L,h]
  refine ⟨L, ?_⟩
  rw [← vc, ← va (a := 0)]
  funext j n
  rw [col, ← stable (n+1) n (by omega), rs]
  apply step_eq D N hn
  intro i hi l
  rw [col, stable n i (by omega)]

lemma left (F : TriMap X Y 0) (d : DiagInv F) :
    ∃ L : TriMap Y X 0, mul (v L) (v F) = v (triId X) := by
  let D := triDiag d.inv
  let N := minus (triId Y) (triComp F D)
  have hn (n x) : v N n n x = 0 := by
    unfold N D
    rw [vm,vc,Pi.sub_apply,Pi.sub_apply,AddMonoidHom.sub_apply,vi,diag,vd,
      ve F le_rfl,d.right_inv,sub_self]
  obtain ⟨L,h⟩ := fixed D N hn
  have e : mul (mul (v L) (v F)) (v D) = v D := by
    unfold N at h
    rw [vm,vc,sr,ir,← assoc] at h
    rw [add_comm, sub_add_eq_add_sub, eq_sub_iff_add_eq] at h
    exact add_left_cancel h
  refine ⟨L, ?_⟩
  rw [← vc] at e ⊢
  ext j n x
  have t := congrArg (fun M : Mat Y X => M j n ((F.block n n le_rfl).fn x)) e
  dsimp only [D] at t
  rw [dr, d.left_inv] at t
  rw [t]
  have u := dr (triId X) d.inv j n ((F.block n n le_rfl).fn x)
  rw [il,d.left_inv] at u
  exact u

def unitDiag (F : TriMap X X 0) (e : ∀ n x, v F n n x = x) : DiagInv F where
  inv n := grLinId (X n)
  left_inv n x := by simpa only [grLinId,ve F le_rfl] using e n x
  right_inv n x := by simpa only [grLinId,ve F le_rfl] using e n x

lemma inverse (F : TriMap X Y 0) (d : DiagInv F) :
    ∃ L : TriMap Y X 0, mul (v L) (v F) = v (triId X) ∧
      mul (v F) (v L) = v (triId Y) := by
  obtain ⟨L,h⟩ := left F d
  have e (n y) : (L.block n n le_rfl).fn y = (d.inv n).fn y := by
    have t := congrArg (fun M : Mat X X => M n n ((d.inv n).fn y)) h
    rw [diag,vi,ve F le_rfl,d.right_inv,ve L le_rfl] at t
    exact t
  let dl' : DiagInv L := {
    inv := fun n => F.block n n le_rfl
    left_inv := fun n y => by rw [e,d.right_inv]
    right_inv := fun n x => by rw [e,d.left_inv] }
  obtain ⟨R,r⟩ := left L dl'
  have t : v F = v R := by
    calc
      _ = mul (v (triId Y)) (v F) := (il F).symm
      _ = _ := by rw [← r,assoc,h,ir]
  exact ⟨L,h,by rw [t,r]⟩

lemma iso {A : BarAInf X} {B : BarAInf Y} (F : BarAInfHom A B) (d : DiagInv F.map) :
    ∃ G : BarAInfHom B A,
      TriEq (triComp F.map G.map) (triId Y) ∧
      TriEq (triComp G.map F.map) (triId X) ∧
      ∀ H : BarAInfHom B A, TriEq (triComp F.map H.map) (triId Y) → TriEq H.map G.map := by
  obtain ⟨L,l,r⟩ := inverse F.map d
  have c := eqv.mp F.comm
  rw [vc,vc] at c
  have t := congrArg (fun M : Mat X Y => mul (mul (v L) M) (v L)) c
  rw [← assoc,l,il,assoc,assoc,r,ir] at t
  refine ⟨⟨L,eqv.mpr (by rw [vc,vc,t])⟩,eqv.mpr (by rw [vc]; exact r),
    eqv.mpr (by rw [vc]; exact l),?_⟩
  intro H u
  rw [eqv,vc] at u
  apply eqv.mpr
  change v H.map = v L
  calc
    _ = mul (v (triId X)) (v H.map) := (il _).symm
    _ = _ := by rw [← l,assoc,u,ir]

def join {A : BarAInf X} {B : BarAInf Y} {C : BarAInf Z}
    (G : BarAInfHom B C) (F : BarAInfHom A B) : BarAInfHom A C where
  map := triComp G.map F.map
  comm := by
    have g := eqv.mp G.comm
    have f := eqv.mp F.comm
    simp only [vc] at g f
    rw [eqv,vc,vc,vc,assoc,f,← assoc,g,assoc,vc]

set_option maxHeartbeats 1500000 in
lemma transfer (D E : TriMap X X 1) (I : TriMap Y X 0) (P : TriMap X Y 0)
    (H : TriMap X X (-1))
    (sq : mul (v D + v E) (v D + v E) = 0)
    (dd : mul (v D) (v D) = 0)
    (di : mul (v D) (v I) = 0)
    (pd : mul (v P) (v D) = 0)
    (pi' : mul (v P) (v I) = v (triId Y))
    (hi : mul (v H) (v I) = 0)
    (ht : mul (v D) (v H) + mul (v H) (v D) = v (triId X) - mul (v I) (v P))
    (strict : ∀ n x, v E n n x = 0) :
    ∃ (B : TriMap Y Y 1) (F : TriMap Y X 0) (G : TriMap X Y 0),
      mul (v B) (v B) = 0 ∧
      mul (v F) (v B) = mul (v D + v E) (v F) ∧
      mul (v G) (v D + v E) = mul (v B) (v G) ∧
      mul (v G) (v F) = v (triId Y) ∧
      (∀ n x, v B n n x = 0) ∧ (∀ n x, v F n n x = v I n n x) ∧
      (∀ n x, v G n n x = v P n n x) := by
  let T : TriMap X X 0 := triAdd (triId X) (triComp H E)
  have tv : v T = v (triId X) + mul (v H) (v E) := by unfold T; rw [va,vc]
  have td (n x) : v T n n x = x := by
    rw [tv,Pi.add_apply,Pi.add_apply,AddMonoidHom.add_apply,vi,diag,strict,map_zero,add_zero]
  obtain ⟨U,ut,tu⟩ := inverse T (unitDiag T td)
  have ud (n x) : v U n n x = x := by
    have e := congrArg (fun M : Mat X X => M n n x) ut
    rw [diag,td,vi] at e
    exact e
  let Q : TriMap X Y 1 := triComp P (triComp E U)
  have qv : v Q = mul (v P) (mul (v E) (v U)) := by unfold Q; rw [vc,vc]
  have qt : mul (v Q) (v T) = mul (v P) (v E) := by rw [qv,assoc,assoc,ut,ir]
  have ed : mul (v E) (v D + v E) = -mul (v D) (v E) := by
    rw [al,ar,dd,zero_add] at sq
    exact neg_eq_of_add_eq_zero_right sq |>.symm
  have move : mul (v T) (v D + v E) =
      mul (v D) (v T) + mul (v I) (mul (v Q) (v T)) := by
    rw [qt,tv,al,ar,il,il,assoc,ed,ar,ir]
    have w := congrArg (fun M : Mat X X => mul M (v E)) ht
    rw [al,sl,il,assoc,assoc,assoc] at w
    have negmul (A : Mat X X) : mul (v H) (-A) = -mul (v H) A := by
      simpa only [zero_sub,zr] using sr (v H) (0 : Mat X X) A
    rw [negmul,eq_sub_of_add_eq w]
    abel
  have mu : mul (v D + v E) (v U) =
      mul (v U) (v D + mul (v I) (v Q)) := by
    have w := congrArg (fun M : Mat X X => mul (v U) (mul M (v U))) move
    rw [assoc,← assoc (v U),ut,al,al,assoc (v D),tu,ir,assoc (v I),assoc (v Q),tu,ir,
      ar,← vc D U,← vc E U,il,il,vc,vc] at w
    rw [al]
    exact w
  let B : TriMap Y Y 1 := triComp Q I
  have bv : v B = mul (v Q) (v I) := vc Q I
  have qzero : mul (v Q) (v D) + mul (v B) (v Q) = 0 := by
    have qu : v Q = mul (mul (v P) (v D + v E)) (v U) := by
      rw [ar,pd,zero_add,assoc,qv]
    rw [bv,assoc,← ar]
    nth_rw 1 [qu]
    rw [assoc,← mu,← assoc,assoc (v P),sq,zr,zl]
  have bs : mul (v B) (v B) = 0 := by
    have t := congrArg (fun M : Mat X Y => mul M (v I)) qzero
    rw [al,assoc,di,zr,zero_add,assoc,← bv,zl] at t
    exact t
  let R : TriMap X Y 0 := minus P (triComp Q H)
  have rv : v R = v P - mul (v Q) (v H) := by unfold R; rw [vm,vc]
  have ri : mul (v R) (v I) = v (triId Y) := by
    rw [rv,sl,pi',assoc,hi,zr,sub_zero]
  have rd : mul (v R) (v D) + v Q = mul (v B) (v R) := by
    have w := congrArg (fun M : Mat X X => mul (v Q) M) ht
    rw [ar,sr,ir,← assoc,← assoc (v Q) (v I),← bv] at w
    rw [eq_neg_of_add_eq_zero_left qzero] at w
    have ng (A : Mat X Y) : mul (-A) (v H) = -mul A (v H) := by
      simpa only [zero_sub,zl] using sl (0 : Mat X Y) A (v H)
    rw [ng,assoc] at w
    rw [rv,sl,pd,assoc,sr,eq_sub_of_add_eq' w]
    abel
  have qd (n x) : v Q n n x = 0 := by rw [qv,diag,diag,strict,map_zero]
  refine ⟨B,triComp U I,triComp R T,bs,?_,?_,?_,?_,?_,?_⟩
  · rw [vc,assoc,← assoc (v D + v E),mu,assoc,al,di,zero_add,assoc,← bv]
  · rw [vc,assoc,move,ar,← assoc (v R) (v I),ri,← assoc (v R) (v D),
      ← vc Q T,il,vc,← al,rd,assoc]
  · rw [vc,vc,assoc,← assoc (v T),tu,il,ri]
  · intro n x; rw [bv,diag,qd]
  · intro n x; rw [vc,diag,ud]
  · intro n x
    rw [vc,diag,td,rv,Pi.sub_apply,Pi.sub_apply,AddMonoidHom.sub_apply,diag,qd,sub_zero]

lemma dz (g : ∀ n, GrLin (Y n) (Z n) b) (f : ∀ n, GrLin (X n) (Y n) a)
    (e : ∀ n x, (g n).fn ((f n).fn x) = (Z n).zero) :
    mul (v (triDiag g)) (v (triDiag f)) = 0 := by
  ext j n x
  rw [dl]
  by_cases h : j = n
  · subst j; rw [vd,e]; rfl
  · rw [off f h]; exact (g j).map_zero

lemma model (S : BarSDR X Y) (P : StrictPert S) :
    ∃ (M : BarAInf Y) (F : BarAInfHom M (perturbedAInf S P))
      (G : BarAInfHom (perturbedAInf S P) M),
      IsMinimal M ∧ TriEq (triComp G.map F.map) (triId Y) ∧
      (∀ n y, (F.map.block n n le_rfl).fn y = (S.i n).fn y) ∧
      (∀ n x, (G.map.block n n le_rfl).fn x = (S.p n).fn x) := by
  have sq := eqv.mp P.pert_sq
  rw [vc,va,vz] at sq
  have pi' : mul (v (triDiag S.p)) (v (triDiag S.i)) = v (triId Y) := by
    ext j n x
    rw [dl]
    by_cases h : j = n
    · subst j; rw [vd,S.p_i,vi]
    · rw [off S.i h,show v (triId Y) j n x = 0 from off (fun i => grLinId (Y i)) h x]
      exact (S.p j).map_zero
  have ht : mul (v (triDiag S.dX)) (v (triDiag S.h)) +
      mul (v (triDiag S.h)) (v (triDiag S.dX)) =
      v (triId X) - mul (v (triDiag S.i)) (v (triDiag S.p)) := by
    ext j n x
    simp only [Pi.add_apply,Pi.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,dl]
    by_cases h : j = n
    · subst j; rw [vd,vd,vd,vi,sub_eq_add_neg]; exact S.homotopy n x
    · rw [off S.h h,off S.dX h,off S.p h,
        show v (triId X) j n x = 0 from off (fun i => grLinId (X i)) h x]
      change (S.dX j).fn (X j).zero + (S.h j).fn (X j).zero =
        0 - (S.i j).fn (Y j).zero
      rw [(S.dX j).map_zero,(S.h j).map_zero,(S.i j).map_zero]
      change (0 : (X j).carrier) + 0 = 0 - 0
      simp
  obtain ⟨B,F,G,bs,fc,gc,gf,bm,fi,gp⟩ := transfer _ _ _ _ _ sq
    (dz _ _ S.dX_sq) (dz _ _ S.dX_i) (dz _ _ S.p_dX) pi' (dz _ _ S.h_i) ht
    (fun n x => by rw [ve _ le_rfl]; exact P.strict_diag n x)
  let M : BarAInf Y := ⟨B,eqv.mpr (by rw [vc,vz,bs])⟩
  refine ⟨M,⟨F,?_⟩,⟨G,?_⟩,?_,?_,?_,?_⟩
  · rw [eqv,vc,vc]; unfold perturbedAInf; rw [va]; exact fc
  · rw [eqv,vc,vc]; unfold perturbedAInf; rw [va]; exact gc
  · intro n x; rw [← ve _ le_rfl]; exact bm n x
  · rw [eqv,vc]; exact gf
  · intro n x; change (F.block n n _).fn x = _
    rw [← ve _ le_rfl,fi,vd]
  · intro n x; change (G.block n n _).fn x = _
    rw [← ve _ le_rfl,gp,vd]

def space (k : Type) [Field k] : GrVec k where
  carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  isHom := fun _ _ => True
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_zero_right := mul_zero
  smul_add := mul_add
  isHom_zero := fun _ => trivial
  isHom_add := fun _ _ _ _ _ => trivial
  isHom_neg := fun _ _ _ => trivial

def family (k : Type) [Field k] : LenGrVec k := fun _ => space k

def retract (k : Type) [Field k] : BarSDR (family k) (family k) where
  dX _ := grLinZero _ _ _
  i _ := grLinId _
  p _ := grLinId _
  h _ := grLinZero _ _ _
  dX_sq _ _ := rfl
  dX_i _ _ := rfl
  p_dX _ _ := rfl
  p_i _ _ := rfl
  homotopy _ x := by
    change (0 : k) + 0 = (x : k) + -x
    simp
    rfl
  h_sq _ _ := rfl
  h_i _ _ := rfl
  p_h _ _ := rfl

def delta (k : Type) [Field k] : TriMap (family k) (family k) 1 where
  block j n _ := if j = 0 ∧ n = 2 then
    ⟨fun x => x,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => trivial⟩
    else grLinZero _ _ _

lemma vanish {j n : ℕ} (h : ¬ (j = 0 ∧ n = 2)) (x : (family k n).carrier) :
    v (delta k) j n x = 0 := by
  by_cases e : j ≤ n
  · rw [ve _ e]; simp [delta,h,grLinZero]; rfl
  · simp [v,e]

def perturb (k : Type) [Field k] : StrictPert (retract k) where
  delta := delta k
  strict_diag n x := by rw [← ve _ le_rfl]; exact vanish (by omega) _
  pert_sq := by
    have d : v (triDiag (retract k).dX) = 0 := by
      ext j n x
      by_cases h : j = n
      · subst j; rw [vd]; rfl
      · exact off _ h _
    rw [eqv,vc,va,d,zero_add,vz]
    ext j n x
    rw [app]
    apply sum_eq_zero
    intro i _
    by_cases h : i = 0
    · exact vanish (by omega) _
    · rw [vanish (j := i) (by omega),map_zero]

def ident (A : BarAInf X) : BarAInfHom A A :=
  ⟨triId X,eqv.mpr (by rw [vc,vc,il,ir])⟩

end Bars
open Bars

theorem OMA.solution : type_of% @OMA.S_mo_130848.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k _ X Y A B F d
    exact iso F d
  · intro k _ X Y A M N F G d
    obtain ⟨L,l,r,_⟩ := iso (Bars.join G F) d
    exact ⟨Bars.join G F,L,fun _ _ _ _ => rfl,l,r⟩
  · intro k _ X Y S P
    obtain ⟨M,F,G,m,gf,fi,gp⟩ := model S P
    refine ⟨M,F,G,m,gf,fi,gp,?_⟩
    intro N K h
    let J := Bars.join G K
    have e (n y) : v J.map n n y = y := by
      change v (triComp G.map K.map) n n y = _
      rw [vc,Bars.diag,ve G.map le_rfl,ve K.map le_rfl,gp,h]
    obtain ⟨L,l,r,_⟩ := iso J (unitDiag J.map e)
    refine ⟨J,L,fun _ _ _ _ => rfl,?_,l,r⟩
    intro n y
    rw [← ve _ le_rfl,e]
  · intro k _
    let A := perturbedAInf (retract k) (perturb k)
    refine ⟨family k,family k,retract k,perturb k,A,Bars.ident A,Bars.ident A,?_,?_,?_,?_⟩
    · intro n x
      change (family k n).add _ _ = _
      rw [(perturb k).strict_diag,(family k n).add_zero]
      rw [← ve _ le_rfl,vd]
      rfl
    · exact eqv.mpr (by rw [vc]; exact il _)
    · intro x
      change (0 : k) + (0 : k) = 0
      exact zero_add _
    · refine ⟨(1 : k),?_⟩
      change (0 : k) + 1 ≠ 0
      simp
