import OMAStatements.S_mo_395093
import Mathlib.Algebra.Group.MinimalAxioms

open OMA.S_mo_395093

namespace BraidProof

abbrev asGroup (A : Grp) : Group A.carrier :=
  letI : Mul A.carrier := ⟨A.mul⟩
  letI : Inv A.carrier := ⟨A.inv⟩
  letI : One A.carrier := ⟨A.one⟩
  Group.ofLeftAxioms A.mul_assoc A.one_mul A.mul_left_inv

lemma cancel (A : Grp) (x y : A.carrier) :
    A.mul (A.inv x) (A.mul x y) = y := by
  rw [← A.mul_assoc, A.mul_left_inv, A.one_mul]

def selfModule (A : Grp) : CrossedModule :=
  letI := asGroup A
  { H := A
    G := A
    bd := ⟨id, fun _ _ => rfl⟩
    act := fun x y => x * y * x⁻¹
    act_one := by
      intro h
      change (1 : A.carrier) * h * 1⁻¹ = h
      rw [one_mul, show (1 : A.carrier)⁻¹ = 1 from by simpa only [mul_one] using inv_mul_cancel (1 : A.carrier), mul_one]
    act_mul := by
      intro x y z
      change (x * y) * z * (x * y)⁻¹ = x * (y * z * y⁻¹) * x⁻¹
      simp only [mul_inv_rev, mul_assoc]
    act_hom := by
      intro x y z
      change x * (y * z) * x⁻¹ = x * y * x⁻¹ * (x * z * x⁻¹)
      simp [mul_assoc]
    equivariant := fun _ _ => rfl
    peiffer := fun _ _ => rfl }

lemma interchange (M : CrossedModule) (a b c d : TwoMor M)
    (ha : a.tgt = b.src) (hc : c.tgt = d.src) :
    (a.hcomp c).tgt = (b.hcomp d).src ∧
    (b.vcomp a).hcomp (d.vcomp c) = (b.hcomp d).vcomp (a.hcomp c) := by
  constructor
  · simp only [TwoMor.hcomp, ← ha, ← hc, TwoMor.tgt, M.bd.map_mul,
      M.equivariant, M.G.mul_assoc, cancel]
  · simp only [TwoMor.hcomp, TwoMor.vcomp, ← ha, TwoMor.tgt, M.act_mul,
      M.peiffer, M.act_hom, M.H.mul_assoc, cancel]

lemma central (M : CrossedModule) (x y : M.H.carrier) (h : M.bd.toFun x = M.G.one) :
    M.H.mul x y = M.H.mul y x := by
  have e := M.peiffer x y
  rw [h, M.act_one] at e
  have t := congrArg (fun z => M.H.mul z x) e
  let _ := asGroup M.H
  change y * x = x * y * x⁻¹ * x at t
  change x * y = y * x
  simpa [mul_assoc] using t.symm

lemma permExt {n} {p q : Perm n} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  have k : p.invFun = q.invFun := by
    funext x
    calc
      _ = p.invFun (q.toFun (q.invFun x)) := by rw [q.right_inv]
      _ = _ := by rw [← h, p.left_inv]
  cases p
  cases q
  exact by cases funext h; cases k; rfl

def swapVal (n i x : Nat) :=
  if x = i ∧ i + 1 < n then i + 1 else if x = i + 1 ∧ i + 1 < n then i else x

lemma val_adj (n i : Nat) (x : Fin n) :
    ((adjTrans n i).toFun x).val = swapVal n i x.val := by
  simp only [adjTrans, swapVal]
  split_ifs <;> rfl

lemma move (n i x : Nat) :
    (x = i ∧ i + 1 < n ∧ swapVal n i x = i + 1) ∨
    (x = i + 1 ∧ i + 1 < n ∧ swapVal n i x = i) ∨
    ((i + 1 ≥ n ∨ (x ≠ i ∧ x ≠ i + 1)) ∧ swapVal n i x = x) := by
  unfold swapVal
  split_ifs <;> omega

lemma far (n i j : Nat) (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Perm.comp (adjTrans n i) (adjTrans n j) = Perm.comp (adjTrans n j) (adjTrans n i) := by
  apply permExt
  intro x
  apply Fin.ext
  simp only [Perm.comp, val_adj, swapVal]
  split_ifs <;> omega

lemma braid (n i : Nat) (h : i + 2 < n) :
    Perm.comp (Perm.comp (adjTrans n i) (adjTrans n (i + 1))) (adjTrans n i) =
      Perm.comp (Perm.comp (adjTrans n (i + 1)) (adjTrans n i)) (adjTrans n (i + 1)) := by
  apply permExt
  intro x
  apply Fin.ext
  simp only [Perm.comp, val_adj]
  let f := swapVal n i
  let g := swapVal n (i + 1)
  have a := move n i x.val
  have b := move n (i + 1) (f x.val)
  have c := move n i (g (f x.val))
  have d := move n (i + 1) x.val
  have e := move n i (g x.val)
  have k := move n (i + 1) (f (g x.val))
  simp only [f, g] at b c e k
  omega

lemma appendEval (n : Nat) (u v : List Nat) :
    evalWord n (u ++ v) = Perm.comp (evalWord n v) (evalWord n u) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.cons_append, evalWord, ih, evalWord]
    rfl

lemma soundStep {n : Nat} {u v : List Nat} (s : Braid2Step n u v) :
    evalWord n u = evalWord n v := by
  cases s with
  | r3 l r i h =>
    simp only [appendEval]
    exact congrArg (fun p => Perm.comp (evalWord n r) (Perm.comp p (evalWord n l)))
      (braid n i h)
  | far l r i j h =>
    simp only [appendEval]
    exact congrArg (fun p => Perm.comp (evalWord n r) (Perm.comp p (evalWord n l)))
      (far n i j h).symm

lemma tailPath : Braid2Path 4 [1,0,1,2,1,0] [2,1,2,0,1,2] := by
  refine .step (.r3 [1,0] [0] 1 (by decide)) ?_
  refine .step (.far [1] [1,2,0] 0 2 (by decide)) ?_
  refine .step (.far [1,2,0,1] [] 2 0 (by decide)) ?_
  refine .step (.r3 [1,2] [2] 0 (by decide)) ?_
  exact .step (.r3 [] [0,1,2] 1 (by decide)) (.refl _)

def shift (k : Int) (p : Int × Int × Int) := (p.1 + k, p.2)
def flipSign (p : Int × Int × Int) := (-p.1, p.2)

end BraidProof

open BraidProof

theorem OMA.solution : type_of% @OMA.S_mo_395093.main := by
  refine ⟨fun M => ⟨interchange M, central M, fun g h =>
    ⟨M.act g h, M.equivariant g h⟩⟩, ⟨?_, ?_, ?_, far, braid⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun G => ⟨selfModule G, rfl⟩
  · intro n
    refine ⟨fun p => ⟨p.invFun, p.toFun, p.right_inv, p.left_inv⟩,
      fun _ _ _ => rfl, fun _ => rfl, fun p => permExt p.left_inv⟩
  · exact fun n i => permExt (adjTrans n i).left_inv
  · intro n u v path
    induction path with
    | refl => rfl
    | step s _ ih => exact (soundStep s).trans ih
  · refine ⟨[1,0,1,2,1,0], [0,1,2,0,1,0], by decide,
      .r3 [] [2,1,0] 0 (by decide), tailPath,
      .far [0,1] [1,0] 0 2 (by decide), ?_⟩
    exact .step (.far [0,1] [1,0] 2 0 (by decide))
      (.step (.r3 [] [2,1,0] 0 (by decide)) tailPath)
  · refine ⟨shift 1, shift (-1), fun _ => rfl, ?_, ?_,
      ⟨(0,0,0), by decide⟩, ⟨(0,0,0), by decide⟩⟩
    · rintro ⟨x,y,z⟩
      exact Prod.ext (by change x + 1 + (-1) = x; omega) rfl
    · rintro ⟨x,y,z⟩
      exact Prod.ext (by change x + (-1) + 1 = x; omega) rfl
  · refine ⟨flipSign, fun _ => rfl, ?_, ⟨(1,0,0), by decide⟩⟩
    rintro ⟨x,y,z⟩
    exact Prod.ext (Int.neg_neg x) rfl
