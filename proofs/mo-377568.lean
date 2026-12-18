import OMAStatements.S_mo_377568
import Mathlib.Data.Nat.Find

namespace OMA.S_mo_377568.Sol

private lemma mulZero (R : IntDomain) (a : R.carrier) : R.mul a R.zero = R.zero := by
  let b := R.mul a R.zero
  have h : R.add b b = b := (R.left_distrib a R.zero R.zero).symm.trans
    (congrArg (R.mul a) (R.zero_add _))
  have e := congrArg (R.add (R.neg b)) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at e
  exact e

private lemma single (R : IntDomain) (t : Nat → R.carrier) (d : Nat)
    (ht : ∀ i, i ≠ d → t i = R.zero) (n : Nat) :
    finSum R n t = if d < n then t d else R.zero := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih]
    by_cases h : n = d
    · subst n
      simp [R.zero_add]
    · rw [ht n h, R.add_zero]
      split <;> split <;> first | rfl | omega

private lemma topCoeff {R : IntDomain} (f : Poly R) (h : f.coeff 0 ≠ R.zero) :
    ∃ d, f.coeff d ≠ R.zero ∧ ∀ i, d < i → f.coeff i = R.zero := by
  classical
  obtain ⟨N, hN⟩ := f.finite_support
  let P := fun i => f.coeff i ≠ R.zero
  refine ⟨Nat.findGreatest P N, Nat.findGreatest_spec (P := P) (Nat.zero_le N) h, ?_⟩
  intro i hi
  by_cases hiN : i ≤ N
  · exact Classical.byContradiction (Nat.findGreatest_is_greatest hi hiN)
  · exact hN i (by omega)

private lemma constantUnit (R : IntDomain) (u : PolyUnit R) :
    ∃ c : Units R, PolyEq u.val (constPolyUnit R c).val := by
  have h := u.val_inv 0
  change R.add R.zero (R.mul (u.val.coeff 0) (u.inv.coeff 0)) = R.one at h
  rw [R.zero_add] at h
  obtain ⟨d, hd, fd⟩ := topCoeff u.val (by
    intro he
    rw [he, R.mul_comm, mulZero] at h
    exact R.zero_ne_one h)
  obtain ⟨e, he, ge⟩ := topCoeff u.inv (by
    intro hz
    rw [hz, mulZero] at h
    exact R.zero_ne_one h)
  let t := fun i => R.mul (u.val.coeff i) (u.inv.coeff (d + e - i))
  have ht : ∀ i, i ≠ d → t i = R.zero := by
    intro i hi
    unfold t
    by_cases hlt : i < d
    · rw [ge _ (by omega), mulZero]
    · rw [fd i (by omega), R.mul_comm, mulZero]
  have hp := u.val_inv (d + e)
  change finSum R (d + e + 1) t = _ at hp
  rw [single R t d ht, if_pos (by omega)] at hp
  unfold t at hp
  rw [show d + e - d = e by omega] at hp
  have hde : d + e = 0 := by
    cases hs : d + e with
    | zero => rfl
    | succ k =>
      rw [hs] at hp
      exact False.elim ((R.mul_eq_zero _ _ hp).elim hd he)
  refine ⟨⟨u.val.coeff 0, u.inv.coeff 0, h⟩, ?_⟩
  intro k
  cases k with
  | zero => rfl
  | succ m => exact fd _ (by omega)

private lemma motivic : IsMotHomotopyFiberSeq (MotMap.id ptMot) gmBasepointMap := by
  intro R
  let p := gmBasepointMap.app R
  let b : HofibObj p := ⟨(), Units.one R, rfl, rfl⟩
  have hc : ∀ n, constPt (GmMot.eval R) n = Units.one R := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => exact ih
  refine ⟨fun n _ => (hc n).symm, fun _ => Quot.mk (HofibRel p) b, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro a c _
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep c
    rfl
  · intro y
    obtain ⟨⟨x, e, hs, ht⟩, rfl⟩ := Quot.exists_rep y
    change e = Units.one R at ht
    subst e
    exact ⟨Quot.mk (PathRel ptKan) (), rfl⟩

private lemma vertex (a b : BZ.obj 0) : a = b := by
  change BZSimplex 0 at a b
  cases a with | mk f hf =>
    cases b with | mk g hg =>
      have h : f = g := by
        funext i
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi, hf, hg]
      subst g
      rfl

private def wind (e : BZ.obj 1) : Int := e.val ⟨1, by omega⟩

private lemma triangle (s : BZ.obj 2) :
    wind (BZ.face ⟨1, by omega⟩ s) =
      wind (BZ.face ⟨2, by omega⟩ s) + wind (BZ.face ⟨0, by omega⟩ s) := by
  change s.val ⟨2, by omega⟩ - s.val ⟨0, by omega⟩ =
    (s.val ⟨1, by omega⟩ - s.val ⟨0, by omega⟩) +
    (s.val ⟨2, by omega⟩ - s.val ⟨1, by omega⟩)
  omega

private lemma wind_zero : wind (BZ.degen ⟨0, by omega⟩ BZ.pt) = 0 := rfl

private def winding : Pi1 BZ → Int :=
  Quot.lift (fun l => wind l.edge) (by
    intro a b ⟨s, h2, h1, h0⟩
    have h := triangle s
    rw [h1, h2, h0, wind_zero] at h
    omega)

private lemma obstruction (T : ComplexRealization) :
    ¬ IsHomotopyFiberSeq (T.realizeMap (MotMap.id ptMot)) (T.realizeMap gmBasepointMap) := by
  rintro ⟨hc, c, _, _, sur⟩
  let E := T.realizeObj ptMot
  let B := T.realizeObj GmMot
  let p : PointedMap E B := T.realizeMap gmBasepointMap
  let f : PointedMap B BZ := T.realize_Gm_to_BZ
  have hp (a : E.obj 1) : p.toFun 1 a = B.degen ⟨0, by omega⟩ B.pt := by
    have h := hc 1 a
    rw [T.realize_id] at h
    exact h
  let w : Pi0Hofib p → Int := Quot.lift (fun x => wind (f.toFun 1 x.pathB)) (by
    intro x y ⟨a, s, _, _, h2, h0, h1⟩
    have h := triangle (f.toFun 2 s)
    rw [← f.map_face, ← f.map_face, ← f.map_face, h1, h2, h0,
      hp, f.map_degen, f.map_pt, wind_zero, Int.zero_add] at h
    exact h)
  let l : Loop BZ := ⟨⟨fun i => if i.val = 0 then 0 else 1, rfl⟩, vertex _ _, vertex _ _⟩
  obtain ⟨z, hz⟩ := T.realize_Gm_pi1_surj (Quot.mk (LoopRel BZ) l)
  obtain ⟨b, rfl⟩ := Quot.exists_rep z
  have hb : wind (f.toFun 1 b.edge) = 1 := congrArg winding hz
  let x : HofibObj p := ⟨E.pt, b.edge, b.src_eq.trans p.map_pt.symm, b.tgt_eq⟩
  let y : HofibObj p := ⟨E.pt, B.degen ⟨0, by omega⟩ B.pt,
    (B.face_degen_succ ⟨0, by omega⟩ B.pt).trans p.map_pt.symm,
    B.face_degen_eq ⟨0, by omega⟩ B.pt⟩
  obtain ⟨u, hu⟩ := sur (Quot.mk (HofibRel p) x)
  obtain ⟨v, hv⟩ := sur (Quot.mk (HofibRel p) y)
  have he := congrArg w (hu.symm.trans ((congrArg c (T.realize_pt.1 u v)).trans hv))
  change wind (f.toFun 1 b.edge) = wind (f.toFun 1 (B.degen ⟨0, by omega⟩ B.pt)) at he
  rw [hb, f.map_degen, f.map_pt, wind_zero] at he
  contradiction

private def origin (n : Nat) : BZ.obj n := ⟨fun _ => 0, rfl⟩

private def Family (A : Type) (n : Nat) :=
  {x : (A → Bool) → BZ.obj n // ∀ b : Bool, x (fun _ => b) = origin n}

private def drop {A : Type} {n : Nat} (i : Fin (n + 2)) (x : Family A (n + 1)) :
    Family A n :=
  ⟨fun t => BZ.face i (x.val t), fun b => congrArg (BZ.face i) (x.property b)⟩

private def repeatAt {A : Type} {n : Nat} (i : Fin (n + 1)) (x : Family A n) :
    Family A (n + 1) :=
  ⟨fun t => BZ.degen i (x.val t), fun b => congrArg (BZ.degen i) (x.property b)⟩

private lemma fill {A : Type} (i j : Fin 3)
    (h : ∀ a b : BZ.obj 1, ∃ s : BZ.obj 2, BZ.face i s = a ∧ BZ.face j s = b)
    (x y : Family A 1) :
    ∃ z : Family A 2, drop i z = x ∧ drop j z = y := by
  classical
  have aux (t : A → Bool) : ∃ s : BZ.obj 2,
      (∀ b, t = (fun _ => b) → s = origin 2) ∧
      BZ.face i s = x.val t ∧ BZ.face j s = y.val t := by
    by_cases ht : ∃ b, t = (fun _ => b)
    · obtain ⟨b, rfl⟩ := ht
      exact ⟨origin 2, fun _ _ => rfl, (x.property b).symm, (y.property b).symm⟩
    · obtain ⟨s, hs⟩ := h (x.val t) (y.val t)
      exact ⟨s, fun b hb => (ht ⟨b, hb⟩).elim, hs⟩
  let z : Family A 2 := ⟨fun t => (aux t).choose,
    fun b => (aux (fun _ => b)).choose_spec.1 b rfl⟩
  exact ⟨z, Subtype.ext (funext fun t => (aux t).choose_spec.2.1),
    Subtype.ext (funext fun t => (aux t).choose_spec.2.2)⟩

private def space (A : Type) : PointedKan where
  obj := Family A
  face := drop
  degen := repeatAt
  face_face := fun i j x hij =>
    Subtype.ext (funext fun t => BZ.face_face i j (x.val t) hij)
  face_degen_eq := fun i x =>
    Subtype.ext (funext fun t => BZ.face_degen_eq i (x.val t))
  face_degen_succ := fun i x =>
    Subtype.ext (funext fun t => BZ.face_degen_succ i (x.val t))
  pt := ⟨fun _ => origin 0, fun _ => rfl⟩
  fill2_0 := fun x y _ => fill _ _ (fun a b => BZ.fill2_0 a b (vertex _ _)) x y
  fill2_1 := fun x y _ => fill _ _ (fun a b => BZ.fill2_1 a b (vertex _ _)) x y
  fill2_2 := fun x y _ => fill _ _ (fun a b => BZ.fill2_2 a b (vertex _ _)) x y

private def push {A C : Type} (g : A → C) : PointedMap (space A) (space C) where
  toFun := fun _ x => ⟨fun t => x.val (fun a => t (g a)), x.property⟩
  map_face := fun _ _ => rfl
  map_degen := fun _ _ => rfl
  map_pt := rfl

private def evaluate {A : Type} (t : A → Bool) : PointedMap (space A) BZ where
  toFun := fun _ x => x.val t
  map_face := fun _ _ => rfl
  map_degen := fun _ _ => rfl
  map_pt := rfl

private lemma loopExt {K : PointedKan} {a b : Loop K} (h : a.edge = b.edge) : a = b := by
  cases a
  cases b
  simp only at h
  subst h
  rfl

private lemma pointSpace : IsContractible (space Unit) := by
  have unique (n : Nat) (x y : (space Unit).obj n) : x = y := by
    apply Subtype.ext
    funext t
    have ht : t = fun _ => t () := by funext u; cases u; rfl
    exact (congrArg x.val ht).trans ((x.property (t ())).trans
      ((y.property (t ())).symm.trans (congrArg y.val ht.symm)))
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    exact congrArg _ (unique 0 x y)
  · intro a b
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    exact congrArg _ (loopExt (unique 1 x.edge y.edge))

private lemma evalSurj {A : Type} (t : A → Bool) (a b : A) (h : t a ≠ t b)
    (z : Pi1 BZ) : ∃ x, mapPi1 (evaluate t) x = z := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep z
  let e : Family A 1 := ⟨fun u => if u a = u b then origin 1 else l.edge,
    fun _ => if_pos rfl⟩
  have v (x : (space A).obj 0) : x = (space A).pt :=
    Subtype.ext (funext fun _ => vertex _ _)
  let m : Loop (space A) := ⟨e, v _, v _⟩
  refine ⟨Quot.mk (LoopRel (space A)) m, ?_⟩
  apply congrArg (Quot.mk (LoopRel BZ))
  apply loopExt
  exact if_neg h

private def integers : IntDomain where
  carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  zero_ne_one := by decide
  mul_eq_zero := fun _ _ h => Int.mul_eq_zero.mp h

private def test (u : Units integers) : Bool := @BEq.beq Int _ u.val 1

private def realization : ComplexRealization where
  realizeObj := fun X => space ((X.eval integers).obj 0)
  realizeMap := fun f => push ((f.app integers).toFun 0)
  realize_id := fun _ _ _ => rfl
  realize_comp := fun _ _ _ _ => rfl
  realize_pt := pointSpace
  realize_Gm_to_BZ := evaluate test
  realize_Gm_pi1_surj := evalSurj test (Units.one integers)
    ⟨(-1 : Int), (-1 : Int), rfl⟩ (by decide)

end OMA.S_mo_377568.Sol

open OMA.S_mo_377568 OMA.S_mo_377568.Sol

theorem OMA.solution : type_of% @OMA.S_mo_377568.main :=
  ⟨constantUnit, fun _ _ _ h => h 0, motivic, obstruction,
    fun T => ⟨ptMot, ptMot, GmMot, MotMap.id ptMot, gmBasepointMap, motivic, obstruction T⟩,
    ⟨realization⟩⟩
