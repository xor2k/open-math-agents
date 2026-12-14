import OMAStatements.S_mo_332759

open OMA.S_mo_332759

namespace Reduction

def base (n : Nat) : SimplexHom 0 n :=
  ⟨fun _ => 0, fun _ _ _ => Nat.le_refl _⟩

def edge {n : Nat} (a : SimplexHom 0 n) : SimplexHom 1 n where
  toFun i := if i.val = 0 then 0 else a.toFun 0
  mono i j h := by
    by_cases hi : i.val = 0
    · simp [hi]
    · have hj : j.val ≠ 0 := fun e => hi (Nat.eq_zero_of_le_zero (e ▸ h))
      simp [hi, hj]

lemma hom_ext {m n} {a b : SimplexHom m n} (h : a.toFun = b.toFun) : a = b := by
  cases a
  cases b
  cases h
  rfl

lemma endpoint {n : Nat} (a : SimplexHom 0 n) :
    (edge a).comp delta0 = a := by
  have h : ((edge a).comp delta0).toFun = a.toFun := by
    funext i
    have e : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    rw [e]
    rfl
  exact hom_ext h

variable {C : Cat} {X : SimplicialObj C} {Y : C.Obj}

def restrict (c : SimplicialCocone X Y) : TruncatedFork X Y :=
  ⟨c.leg 0, (c.compat delta0).trans (c.compat delta1).symm⟩

def extend (f : TruncatedFork X Y) : SimplicialCocone X Y where
  leg n := C.comp f.leg0 (X.map (base n))
  compat {m n} a := by
    rw [C.comp_assoc, ← X.map_comp]
    let b := a.comp (base m)
    have h := congrArg (fun t => C.comp t (X.map (edge b))) f.coeq
    rw [C.comp_assoc, C.comp_assoc, ← X.map_comp, ← X.map_comp, endpoint] at h
    exact h

variable (F : SimplicialSSet)

def evalDiag : SSetHom (coendRealization F) (diagSSet F) where
  toFun {k} := Quot.lift (fun r : CoendRaw F k => (F.face r.coord).toFun r.val)
    (by
      intro a b h
      cases h with
      | step α x β => exact (F.face_comp α β k x).symm)
  natural {m n} a := by
    refine Quot.ind (fun r => ?_)
    exact (F.face_comp r.coord a m ((F.level _).map a r.val)).trans
      (congrArg (fun x => (F.face a).toFun x) ((F.face r.coord).natural a r.val))

def insertDiag : SSetHom (diagSSet F) (coendRealization F) where
  toFun {k} x := Quot.mk (CoendRel F k) ⟨k, x, SimplexHom.id k⟩
  natural {m n} a x :=
    Quot.sound (CoendRel.step a ((F.level n).map a x) (SimplexHom.id m))

def path {k p : Nat} (s : BKRepSimplex F p k) :
    SimplexHom p (s.nerve.obj 0) :=
  (s.nerve.mor (i := 0) (j := Fin.last k) (Nat.zero_le k)).comp s.anchor

lemma path_eq {m k p : Nat} (a : SimplexHom m k) (s : BKRepSimplex F p k) :
    (s.nerve.mor (i := 0) (j := a.toFun 0) (Nat.zero_le _)).comp
      (path F (( (bkReplacement F).level p).map a s)) = path F s := by
  let i := a.toFun 0
  let j := a.toFun (Fin.last m)
  have h : i.val ≤ j.val := a.mono _ _ (Nat.zero_le m)
  have t : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  unfold path
  rw [s.nerve.mor_comp (i := 0) (j := j) (l := Fin.last k) (Nat.zero_le _) t,
      s.nerve.mor_comp (i := 0) (j := i) (l := j) (Nat.zero_le _) h]
  rfl

def aug : SimplicialSSetHom (bkReplacement F) F where
  comp p := {
    toFun := fun s => (F.face (path F s)).toFun s.val
    natural := by
      intro m k a s
      let b := s.nerve.mor (i := 0) (j := a.toFun 0) (Nat.zero_le _)
      let c := path F (((bkReplacement F).level p).map a s)
      change (F.face c).toFun ((F.level _).map a ((F.face b).toFun s.val)) =
        (F.level p).map a ((F.face (path F s)).toFun s.val)
      refine ((F.face c).natural a ((F.face b).toFun s.val)).trans ?_
      apply congrArg ((F.level p).map a)
      exact (F.face_comp b c k s.val).symm.trans
        (congrArg (fun d => (F.face d).toFun s.val) (path_eq F a s))
  }
  comm {p q} a k s := F.face_comp (path F s) a k s.val

def forget : SSetHom (truncatedCoeq (bkReplacement F)) (bkHocolim F) where
  toFun {k} := Quot.lift (fun s : BKRepSimplex F 0 k => BKSimplex.mk s.nerve s.val)
    (by intro a b h; cases h; rfl)
  natural _ := Quot.ind (fun _ => rfl)

def sectionBK {k : Nat} (s : BKSimplex F k) :
    (truncatedCoeq (bkReplacement F)).simplex k :=
  Quot.mk (CoeqRel (bkReplacement F) k) (BKRepSimplex.mk s.nerve (base _) s.val)

lemma recover {k : Nat} (x : (truncatedCoeq (bkReplacement F)).simplex k) :
    sectionBK F ((forget F).toFun x) = x := by
  revert x
  refine Quot.ind (fun s => ?_)
  change BKRepSimplex F 0 k at s
  obtain ⟨σ, a, v⟩ := s
  have h := Quot.sound (CoeqRel.step (G := bkReplacement F) (k := k)
    (BKRepSimplex.mk σ (edge a) v))
  change Quot.mk (CoeqRel (bkReplacement F) k)
    (BKRepSimplex.mk σ ((edge a).comp delta0) v) = _ at h
  rw [endpoint] at h
  exact h.symm

def liftBK : SSetHom (bkHocolim F) (truncatedCoeq (bkReplacement F)) where
  toFun := sectionBK F
  natural {m n} a x := by
    have h := recover F ((truncatedCoeq (bkReplacement F)).map a (sectionBK F x))
    rw [(forget F).natural] at h
    exact h

def induced : SSetHom (truncatedCoeq (bkReplacement F)) (truncatedCoeq F) where
  toFun {k} := Quot.lift (fun s => Quot.mk (CoeqRel F k) (((aug F).comp 0).toFun s))
    (by
      intro a b h
      cases h with
      | step x =>
        rw [(aug F).comm delta0, (aug F).comm delta1]
        exact Quot.sound (CoeqRel.step (((aug F).comp 1).toFun x)))
  natural {m n} a := Quot.ind (fun s =>
    congrArg (Quot.mk (CoeqRel F m)) (((aug F).comp 0).natural a s))

def compareBK : SSetHom (bkHocolim F) (truncatedCoeq F) where
  toFun x := (induced F).toFun ((liftBK F).toFun x)
  natural a x := by
    rw [(liftBK F).natural, (induced F).natural]

def colors : SimplicialSSet where
  level p := {
    simplex := fun _ => Fin (p + 1) → Bool
    map := fun _ x => x
    map_id := fun _ _ => rfl
    map_comp := fun _ _ _ => rfl
  }
  face a := {
    toFun := fun x i => x (a.toFun i)
    natural := fun _ _ => rfl
  }
  face_id _ _ _ := rfl
  face_comp _ _ _ _ := rfl

lemma connected (x y : (truncatedCoeq colors).simplex 1) : x = y := by
  revert x y
  refine Quot.ind (fun x => Quot.ind (fun y => ?_))
  change Fin 1 → Bool at x y
  let z : Fin 2 → Bool := fun i => if i.val = 0 then y 0 else x 0
  have hx : (colors.face delta0).toFun (n := 1) z = x := by
    funext i
    have e : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    rw [e]
    rfl
  have hy : (colors.face delta1).toFun (n := 1) z = y := by
    funext i
    have e : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    rw [e]
    rfl
  exact (congrArg (Quot.mk (CoeqRel colors 1)) hx.symm).trans
    ((Quot.sound (CoeqRel.step (G := colors) (k := 1) z)).trans (congrArg (Quot.mk (CoeqRel colors 1)) hy))

def point (b : Bool) : BKSimplex colors 1 :=
  ⟨{
    obj := fun _ => 0
    mor := fun _ => SimplexHom.id 0
    mor_id := fun _ => rfl
    mor_comp := fun _ _ => rfl
  }, fun _ => b⟩

end Reduction

open Reduction

theorem OMA.solution : type_of% @OMA.S_mo_332759.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C X Y
    refine ⟨restrict, extend, fun _ => rfl, ?_, ?_⟩
    · intro c
      have h : (extend (restrict c)).leg = c.leg := funext fun n => c.compat (base n)
      cases c
      exact SimplicialCocone.mk.injEq _ _ _ _ |>.mpr h
    · intro f
      have h : base 0 = SimplexHom.id 0 := by
        apply hom_ext
        funext i
        exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm
      have e : (restrict (extend f)).leg0 = f.leg0 := by
        change C.comp f.leg0 (X.map (base 0)) = _
        rw [h, X.map_id, C.comp_id]
      cases f
      exact TruncatedFork.mk.injEq _ _ _ _ |>.mpr e
  · intro F
    refine ⟨evalDiag F, insertDiag F, fun k x => F.face_id k k x, ?_⟩
    intro k
    refine Quot.ind (fun r => ?_)
    exact Quot.sound (CoendRel.step r.coord r.val (SimplexHom.id k))
  · intro F
    refine ⟨aug F, forget F, liftBK F, compareBK F, fun _ _ => rfl,
      fun _ => recover F, ?_⟩
    intro k s
    exact congrArg (fun x => (induced F).toFun (n := k) x)
      (recover F (Quot.mk (CoeqRel (bkReplacement F) k) s))
  · refine ⟨colors, connected, ?_, ?_⟩
    · refine ⟨(insertDiag colors).toFun (n := 1) (fun _ => false),
        (insertDiag colors).toFun (n := 1) (fun _ => true), ?_⟩
      intro h
      have e : false = true := congrArg (fun x => (evalDiag colors).toFun (n := 1) x 0) h
      cases e
    · refine ⟨sectionBK colors (point false), sectionBK colors (point true), ?_⟩
      intro h
      have e : false = true := congrArg
        (fun x => BKSimplex.val ((forget colors).toFun (n := 1) x) 0) h
      cases e
