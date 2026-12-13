import OMAStatements.S_mo_503994
import Mathlib.Data.List.Perm.Basic

open OMA.S_mo_503994
namespace DualPaths
variable {Q : OMA.S_mo_503994.Quiver} {R : Type}

lemma unitP {u v : Q.V} (p : Path Q u v) : p.comp (.nil u) = p := by
  induction p <;> simp [Path.comp, *]

lemma assoc {u v w z : Q.V} (p : Path Q w z) (q : Path Q v w) (r : Path Q u v) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  induction p <;> simp [Path.comp, *]

lemma revComp {u v w : Q.V} (p : Path Q v w) (q : Path Q u v) :
    (p.comp q).rev = q.rev.comp p.rev := by
  induction p <;> simp [Path.comp, Path.rev, unitP, assoc, *]

lemma interchange {A B D : Type} (x : List A) (y : List B) (f : A → B → List D) :
    (x.flatMap fun a => y.flatMap (f a)).Perm
      (y.flatMap fun b => x.flatMap fun a => f a b) := by
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.flatMap_cons]
    refine (List.Perm.append_left _ ih).trans ?_
    clear ih
    induction y with
    | nil => simp
    | cons b y h =>
      simp only [List.flatMap_cons, List.append_assoc]
      apply List.Perm.append_left
      exact (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ h)

variable [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]

lemma coeff {x y : PathLin Q R} (h : x.Perm y) (p : AnyPath Q) :
    evalCoeff x p = evalCoeff y p := by
  unfold evalCoeff
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, sumR, ih]
  | swap =>
    simp only [List.map_cons, sumR]
    rw [← add_assoc, ← add_assoc, add_comm (ite _ _ _) (ite _ _ _)]
  | trans _ _ ih j => exact ih.trans j

omit [DecidableEq Q.A] in
lemma term (a b : R × AnyPath Q) :
    opPathLin (mulTerm a b) = mulTerm (Q := Q.op) (b.1, opAnyPath b.2) (a.1, opAnyPath a.2) := by
  obtain ⟨r,u,v,p⟩ := a
  obtain ⟨s,w,z,q⟩ := b
  by_cases e : z = u
  · subst z
    simp [opPathLin, mulTerm, opAnyPath, revComp, mul_comm]
  · simp [opPathLin, mulTerm, opAnyPath, e, Ne.symm e]

omit [DecidableEq Q.A] in
lemma prodP (x y : PathLin Q R) :
    (opPathLin (mulPathLin x y)).Perm (mulPathLin (opPathLin y) (opPathLin x)) := by
  unfold mulPathLin opPathLin
  simp only [List.map_flatMap, List.flatMap_map]
  refine (interchange x y (fun a b => opPathLin (mulTerm a b))).trans ?_
  simp only [term, List.Perm.refl]

omit [CommRing R] [DecidableEq Q.V] in
lemma splitD (r : R) (a : Q.A) {u v w : Q.V} (p : Path Q v w) (q : Path Q u v)
    (t : Path Q w u) :
    cyclicDerivAux r a (p.comp q) t =
      cyclicDerivAux r a p (q.comp t) ++ cyclicDerivAux r a q (t.comp p) := by
  induction p with
  | nil => simp [Path.comp, cyclicDerivAux, unitP]
  | cons b p ih =>
    simp only [Path.comp, cyclicDerivAux, ih, assoc]
    split <;> simp [← assoc]

omit [CommRing R] [DecidableEq Q.V] in
lemma aux (r : R) (a : Q.A) {u v : Q.V} (p : Path Q u v) (t : Path Q v u) :
    (opPathLin (cyclicDerivAux r a p t)).Perm
      (cyclicDerivAux (Q := Q.op) r a p.rev t.rev) := by
  induction p with
  | nil => simp [Path.rev, cyclicDerivAux, opPathLin]
  | cons b p ih =>
    rw [Path.rev, splitD]
    have h := ih (t.comp (.cons b (.nil _)))
    rw [revComp] at h
    simp only [Path.rev, Path.comp] at h
    simp only [cyclicDerivAux, Path.comp, opPathLin, opAnyPath]
    by_cases e : b = a
    · simp only [if_pos e, List.map_cons]
      simp only [revComp]
      apply List.Perm.trans _ List.perm_append_comm
      exact List.Perm.cons _ h
    · simp only [if_neg e, List.append_nil]
      exact h

omit [CommRing R] [DecidableEq Q.V] in
lemma deriv (W : Potential Q R) (a : Q.A) :
    (opPathLin (cyclicDerivPot a W)).Perm
      (cyclicDerivPot (Q := Q.op) a (opPotential W)) := by
  simp only [opPathLin, cyclicDerivPot, opPotential, List.map_flatMap, List.flatMap_map]
  apply List.Perm.flatMap_left
  intro t _
  simpa only [Path.rev, opPathLin] using aux t.1 a t.2.2 (.nil _)

variable {S : Q.V → RMod R} {W : Potential Q R}

omit [DecidableEq Q.A] in
lemma permEval (N : Rep Q R S) (u v : Q.V) (x : (S u).carrier)
    {l k : PathLin Q R} (h : l.Perm k) :
    N.evalLinAt u v l x = N.evalLinAt u v k x := by
  unfold Rep.evalLinAt
  induction h with
  | nil => rfl
  | trans _ _ i j => exact i.trans j
  | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap =>
    simp only [List.foldr_cons]
    split_ifs <;> try rfl
    rw [← (S v).add_assoc, ← (S v).add_assoc, (S v).add_comm ((S v).smul _ _) ((S v).smul _ _)]

def rightEval (F : ∀ {u v : Q.V}, Path Q u v → (S v).carrier → (S u).carrier)
    (u v : Q.V) (L : PathLin Q R) (x : (S v).carrier) : (S u).carrier :=
  L.foldr (fun t acc =>
    if h : t.2.1 = u then
      if k : t.2.2.1 = v then
        (S u).add ((S u).smul t.1 (h ▸ F t.2.2.2 (k ▸ x))) acc
      else acc
    else acc) (S u).zero

omit [DecidableEq Q.A] in
lemma bridge (N : Rep Q.op R S)
    (F : ∀ {u v : Q.V}, Path Q u v → (S v).carrier → (S u).carrier)
    (h : ∀ {u v : Q.V} (p : Path Q u v) x, N.evalPath p.rev x = F p x)
    (u v : Q.V) (L : PathLin Q R) (x : (S v).carrier) :
    N.evalLinAt v u (opPathLin L) x = rightEval (S := S) F u v L x := by
  unfold Rep.evalLinAt rightEval opPathLin
  induction L with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨r,i,j,p⟩ := t
    simp only [List.map_cons, List.foldr_cons, ih]
    simp only [opAnyPath]
    by_cases e : i = u
    · subst i
      by_cases d : j = v
      · subst j
        simp [h]
      · simp [d]
    · simp [e]

omit [DecidableEq Q.V] [DecidableEq Q.A] in
lemma evComp (N : Rep Q R S) {u v w : Q.V} (q : Path Q v w) (p : Path Q u v)
    (x : (S u).carrier) : N.evalPath (q.comp p) x = N.evalPath q (N.evalPath p x) := by
  induction q <;> simp [Path.comp, Rep.evalPath, *]

lemma recover (M : RightJacMod Q R W S) {u v : Q.V} (p : Path Q u v) (x : (S v).carrier) :
    (rightJacModToOpRep M).evalPath p.rev x = M.actR p x := by
  induction p with
  | nil => simp [Path.rev, Rep.evalPath, M.actR_nil]
  | cons a p ih =>
    rw [Path.rev, evComp, ih, Rep.evalPath, Rep.evalPath]
    have h := M.actR_comp (.cons a (.nil _)) p x
    simp only [Path.comp] at h
    exact h.symm

def forward (M : RightJacMod Q R W S) : JacRep Q.op R (opPotential W) S where
  toRep := rightJacModToOpRep M
  jac_zero a x := by
    rw [← permEval _ _ _ _ (deriv W a), bridge _ _ (recover M)]
    exact M.jac_zero a x

omit [DecidableEq Q.V] [DecidableEq Q.A] in
lemma linear (N : Rep Q R S) {u v : Q.V} (p : Path Q u v) :
    (∀ x y, N.evalPath p ((S u).add x y) = (S v).add (N.evalPath p x) (N.evalPath p y)) ∧
    (∀ r x, N.evalPath p ((S u).smul r x) = (S v).smul r (N.evalPath p x)) := by
  induction p with
  | nil => simp [Rep.evalPath]
  | cons a p ih => simp [Rep.evalPath, ih.1, ih.2, N.arrMap_add, N.arrMap_smul]

def backward (N : JacRep Q.op R (opPotential W) S) : RightJacMod Q R W S where
  actR p x := N.evalPath p.rev x
  actR_add p x y := (linear N.toRep p.rev).1 x y
  actR_smul p r x := (linear N.toRep p.rev).2 r x
  actR_nil v x := by simp [Path.rev, Rep.evalPath]
  actR_comp q p x := by rw [revComp, evComp]
  jac_zero a x := by
    have h := N.jac_zero a x
    rw [← permEval _ _ _ _ (deriv W a), bridge _ (fun p y => N.evalPath p.rev y)
      (fun _ _ => rfl)] at h
    exact h

lemma backForward (M : RightJacMod Q R W S) : backward (forward M) = M := by
  have e : @(backward (forward M)).actR = @M.actR := by
    funext u v p x
    exact recover M p x
  generalize backward (forward M) = K at *
  cases M
  cases K
  cases e
  rfl

lemma forwardBack (N : JacRep Q.op R (opPotential W) S) : forward (backward N) = N := by
  have e : (forward (backward N)).arrMap = N.arrMap := by
    funext a x
    change N.evalPath (Path.cons (Q := Q) a (.nil _)).rev x = _
    simp [Path.rev, Path.comp, Rep.evalPath]
  generalize forward (backward N) = K at *
  obtain ⟨⟨_,_,_⟩,_⟩ := N
  obtain ⟨⟨_,_,_⟩,_⟩ := K
  cases e
  rfl

lemma compZero (C : LinCat R) {X Y Z : C.Obj} (g : (C.Hom Y Z).carrier) :
    C.comp g (C.Hom X Y).zero = (C.Hom X Z).zero := by
  let M := C.Hom X Z
  let z := C.comp g (C.Hom X Y).zero
  have h : z = M.add z z := by
    unfold z M
    rw [← C.comp_add_right, (C.Hom X Y).zero_add]
  calc
    z = M.add M.zero z := (M.zero_add z).symm
    _ = M.add (M.neg z) (M.add z z) := by rw [← M.add_assoc, M.neg_add_cancel]
    _ = M.zero := by rw [← h, M.neg_add_cancel]

section
variable (C : LinCat R) (T : Q.V → C.Obj)
  (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier)

omit [DecidableEq Q.A] in
lemma preLin (u v : Q.V) (L : PathLin Q R) {X : C.Obj} (g : (C.Hom (T v) X).carrier) :
    rightEval (S := fun i => C.Hom (T i) X)
      (fun p y => C.comp y (evalEndPath C T phi p)) u v L g =
      C.comp g (evalEndLin C T phi u v L) := by
  unfold rightEval evalEndLin
  induction L with
  | nil => exact (compZero C g).symm
  | cons t l ih =>
    obtain ⟨r,i,j,p⟩ := t
    simp only [List.foldr_cons, ih]
    by_cases e : i = u
    · subst i
      by_cases d : j = v
      · subst j
        simp [C.comp_add_right, C.comp_smul_right]
      · simp [d]
    · simp [e]

def preMod (h : ∀ a : Q.A,
    evalEndLin C T phi (Q.tgt a) (Q.src a) (cyclicDerivPot a W) =
      (C.Hom (T (Q.tgt a)) (T (Q.src a))).zero) (X : C.Obj) :
    RightJacMod Q R W (fun v => C.Hom (T v) X) where
  actR p g := C.comp g (evalEndPath C T phi p)
  actR_add _ _ _ := C.comp_add_left _ _ _
  actR_smul _ _ _ := C.comp_smul_left _ _ _
  actR_nil v x := by rw [evalEndPath, C.comp_id]
  actR_comp q p x := by
    induction q with
    | nil => simp [Path.comp, evalEndPath, C.comp_id]
    | cons a q ih => rw [Path.comp, evalEndPath, evalEndPath, C.comp_assoc, ih, C.comp_assoc]
  jac_zero a x := by
    exact (preLin C T phi (Q.tgt a) (Q.src a) (cyclicDerivPot a W) x).trans
      (by rw [h, compZero])
end

def exampleRep (R : Type) [CommRing R] :
    JacRep quiver3.op R (opPotential (pot3 R)) (space3 R) where
  arrMap a := by
    cases a
    · exact fun x => x
    · exact fun _ => (0 : R)
    · exact fun _ => PUnit.unit
  arrMap_add a x y := by
    cases a
    · rfl
    · exact (zero_add (0 : R)).symm
    · rfl
  arrMap_smul a r x := by
    cases a
    · rfl
    · exact (mul_zero r).symm
    · rfl
  jac_zero a x := by
    simp only [cyclicDerivPot, opPotential, pot3, cycle3, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, Path.rev, Path.comp, cyclicDerivAux, List.append_nil]
    cases a <;> simp only [↓reduceIte, reduceCtorEq, Rep.evalLinAt, List.foldr_cons,
      List.foldr_nil, Rep.evalPath, ↓reduceDIte]
    · change (1 : R) * 0 + 0 = 0
      rw [one_mul, zero_add]
    · rfl
    · change (1 : R) * 0 + 0 = 0
      rw [one_mul, zero_add]

end DualPaths

open DualPaths

theorem OMA.solution : type_of% @OMA.S_mo_503994.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q R _ _ _ x y p
    exact coeff (prodP x y) p
  · intro Q R _ _ _ W a p
    exact coeff (deriv W a) p
  · intro Q R _ _ _ W S
    exact ⟨forward, backward, fun _ => rfl, fun _ _ _ _ _ => rfl, backForward, forwardBack⟩
  · intro Q R _ _ _ W C T phi h X
    refine ⟨preMod C T phi h X, ?_⟩
    intro a g
    change C.comp g (evalEndPath C T phi (.cons a (.nil _))) = _
    rw [evalEndPath, evalEndPath, C.comp_id]
  · intro R _
    refine ⟨?_, ?_, ?_, exampleRep R, fun _ => rfl⟩ <;>
      simp [cyclicDerivPot, pot3, cycle3, cyclicDerivAux, Path.comp,
        pathGammaBeta, pathAlphaGamma, pathBetaAlpha]
