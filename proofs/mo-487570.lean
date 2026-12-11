import OMAStatements.S_mo_487570
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Tactic.Abel

namespace OMA.S_mo_487570_Proof

open OMA.S_mo_487570

universe u

private lemma zero_of_add {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    (f : X → Y) (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hf 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma d_zero {R : Type u} [Ring R] (C : CochainComplex R) (k : Int) :
    C.d k 0 = 0 :=
  zero_of_add (C.d k) (C.d_add k)

private lemma cohomology_id {R : Type u} [Ring R] (C : CochainComplex R) (k : Int)
    (q : Cohomology C k) : cohomologyMap (CochainMap.id C) k q = q := by
  induction q using Quot.ind with
  | _ x => rfl

private lemma cohomology_comp {R : Type u} [Ring R] {C D E : CochainComplex R}
    (g : CochainMap D E) (f : CochainMap C D) (k : Int) (q : Cohomology C k) :
    cohomologyMap (g.comp f) k q = cohomologyMap g k (cohomologyMap f k q) := by
  induction q using Quot.ind with
  | _ x => rfl

private lemma cohomology_homotopy {R : Type u} [Ring R] {C D : CochainComplex R}
    {f g : CochainMap C D} (h : ChainHomotopy f g) (k : Int) (q : Cohomology C k) :
    cohomologyMap f k q = cohomologyMap g k q := by
  obtain ⟨j, rfl⟩ : ∃ j : Int, k = j + 1 := ⟨k - 1, (sub_add_cancel k 1).symm⟩
  induction q using Quot.ind with
  | _ x =>
    apply Quot.sound
    refine ⟨j, rfl, h.hom j x.val, ?_⟩
    have heq := h.homotopy_eq j x.val
    rw [x.property, zero_of_add (h.hom (j + 1)) (h.hom_add (j + 1)), add_zero] at heq
    exact heq.symm

private lemma part2 (A : InvRingSys.{u}) (K M : InvComplex A) (f : InvComplexMap K M)
    (hf : IsLevelwiseHomotopyEquiv f) : IsInvQuasiIso f := by
  intro n k
  rcases hf n with ⟨g, ⟨hgf⟩, ⟨hfg⟩⟩
  have left : Function.LeftInverse (cohomologyMap g k) (cohomologyMap (f.level n) k) := by
    intro x
    rw [← cohomology_comp, cohomology_homotopy hgf, cohomology_id]
  have right : Function.RightInverse (cohomologyMap g k) (cohomologyMap (f.level n) k) := by
    intro x
    rw [← cohomology_comp, cohomology_homotopy hfg, cohomology_id]
  exact ⟨left.injective, right.surjective⟩

private abbrev restrictComplex {S R : Type u} [Ring S] [Ring R] (ρ : S →+* R)
    (C : CochainComplex R) : CochainComplex S where
  obj := C.obj
  addCommGroup := C.addCommGroup
  module k := Module.compHom (C.obj k) ρ
  d := C.d
  d_add := C.d_add
  d_smul k r x := C.d_smul k (ρ r) x
  d_comp_d := C.d_comp_d

private def castObj {R : Type u} [Ring R] (C : CochainComplex R)
    {i j : Int} (e : i = j) (x : C.obj i) : C.obj j :=
  e ▸ x

private lemma cast_add {R : Type u} [Ring R] (C : CochainComplex R)
    {i j : Int} (e : i = j) (x y : C.obj i) :
    castObj C e (x + y) = castObj C e x + castObj C e y := by
  cases e
  rfl

private lemma cast_smul {R : Type u} [Ring R] (C : CochainComplex R)
    {i j : Int} (e : i = j) (r : R) (x : C.obj i) :
    castObj C e (r • x) = r • castObj C e x := by
  cases e
  rfl

private lemma cast_zero {R : Type u} [Ring R] (C : CochainComplex R)
    {i j : Int} (e : i = j) : castObj C e 0 = 0 := by
  cases e
  rfl

private lemma cast_neg {R : Type u} [Ring R] (C : CochainComplex R)
    {i j : Int} (e : i = j) (x : C.obj i) :
    castObj C e (-x) = -castObj C e x := by
  cases e
  rfl

private lemma cast_cancel {R : Type u} [Ring R] (C : CochainComplex R)
    {i j : Int} (e : i = j) (x : C.obj i) :
    castObj C e.symm (castObj C e x) = x := by
  cases e
  rfl

private lemma d_cast {R : Type u} [Ring R] (C : CochainComplex R)
    {i j : Int} (e : i = j) (x : C.obj i) :
    C.d j (castObj C e x) = castObj C (congrArg (· + 1) e) (C.d i x) := by
  cases e
  rfl

private abbrev disk {R : Type u} [Ring R] (C : CochainComplex R) : CochainComplex R where
  obj k := C.obj k × C.obj (k - 1)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d k x := (0, castObj C (add_sub_cancel_right k 1).symm x.1)
  d_add k x y := by
    exact Prod.ext (zero_add _).symm (cast_add C _ x.1 y.1)
  d_smul k r x := by
    exact Prod.ext (smul_zero r).symm (cast_smul C _ r x.1)
  d_comp_d k x := Prod.ext rfl (cast_zero C _)

private def diskMap {R : Type u} [Ring R] (C : CochainComplex R) : CochainMap (disk C) C where
  map k x := x.1 + castObj C (sub_add_cancel k 1) (C.d (k - 1) x.2)
  map_add k x y := by
    change x.1 + y.1 + castObj C _ (C.d (k - 1) (x.2 + y.2)) = _
    rw [C.d_add, cast_add]
    abel
  map_smul k r x := by
    change r • x.1 + castObj C _ (C.d (k - 1) (r • x.2)) = _
    rw [C.d_smul, cast_smul, smul_add]
  comm k x := by
    change C.d k (x.1 + castObj C (sub_add_cancel k 1) (C.d (k - 1) x.2)) =
      0 + castObj C (sub_add_cancel (k + 1) 1)
        (C.d ((k + 1) - 1) (castObj C (add_sub_cancel_right k 1).symm x.1))
    rw [C.d_add, d_cast, C.d_comp_d, cast_zero, add_zero, zero_add, d_cast, cast_cancel]

private lemma diskMap_zero {R : Type u} [Ring R] (C : CochainComplex R) (k : Int) :
    (diskMap C).map k 0 = 0 :=
  zero_of_add _ ((diskMap C).map_add k)

private abbrev product {R : Type u} [Ring R] (C D : CochainComplex R) :
    CochainComplex R where
  obj k := C.obj k × D.obj k
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d k x := (C.d k x.1, D.d k x.2)
  d_add k x y := Prod.ext (C.d_add k x.1 y.1) (D.d_add k x.2 y.2)
  d_smul k r x := Prod.ext (C.d_smul k r x.1) (D.d_smul k r x.2)
  d_comp_d k x := Prod.ext (C.d_comp_d k x.1) (D.d_comp_d k x.2)

private def inclusion {R : Type u} [Ring R] (C D : CochainComplex R) :
    CochainMap C (product C D) where
  map _ x := (x, 0)
  map_add _ _ _ := Prod.ext rfl (zero_add _).symm
  map_smul _ r _ := Prod.ext rfl (smul_zero r).symm
  comm k _ := Prod.ext rfl (d_zero D k)

private def projection {R : Type u} [Ring R] (C D : CochainComplex R) :
    CochainMap (product C D) C where
  map _ x := x.1
  map_add _ _ _ := rfl
  map_smul _ _ _ := rfl
  comm _ _ := rfl

private def trivialHomotopy {R : Type u} [Ring R] {C D : CochainComplex R}
    (f g : CochainMap C D) (h : ∀ k x, f.map k x = g.map k x) : ChainHomotopy f g where
  hom _ _ := 0
  hom_add _ _ _ := (zero_add _).symm
  hom_smul _ r _ := (smul_zero r).symm
  homotopy_eq k x := by rw [h, sub_self, d_zero, add_zero]

private lemma inclusion_equiv {R : Type u} [Ring R] (C D : CochainComplex R) :
    IsChainHomotopyEquiv (inclusion C (disk D)) := by
  refine ⟨projection C (disk D), ⟨trivialHomotopy _ _ (fun _ _ => rfl)⟩, ⟨?_⟩⟩
  refine
    { hom := fun k x => (0, (-castObj D (add_sub_cancel_right k 1) x.2.2, 0))
      hom_add := ?_
      hom_smul := ?_
      homotopy_eq := ?_ }
  · intro k x y
    refine Prod.ext (zero_add _).symm (Prod.ext ?_ (zero_add _).symm)
    change -castObj D _ (x.2.2 + y.2.2) = -castObj D _ x.2.2 + -castObj D _ y.2.2
    rw [cast_add, neg_add]
  · intro k r x
    refine Prod.ext (smul_zero r).symm (Prod.ext ?_ (smul_zero r).symm)
    change -castObj D _ (r • x.2.2) = r • -castObj D _ x.2.2
    rw [cast_smul, smul_neg]
  · intro k x
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change x.1 - x.1 = C.d k 0 + 0
      rw [sub_self, d_zero, add_zero]
    · change 0 - x.2.1 =
        0 + -castObj D (add_sub_cancel_right (k + 1) 1)
          (castObj D (add_sub_cancel_right (k + 1) 1).symm x.2.1)
      rw [zero_sub, zero_add, cast_cancel]
    · change 0 - x.2.2 =
        castObj D (add_sub_cancel_right k 1).symm (-castObj D (add_sub_cancel_right k 1) x.2.2) + 0
      rw [zero_sub, add_zero, cast_neg, cast_cancel]

private def replacementLevel {A : InvRingSys.{u}} (K : InvComplex A) :
    ∀ n : Nat, CochainComplex (A.ring n)
  | 0 => K.level 0
  | n + 1 => product (K.level (n + 1)) (disk (restrictComplex (A.map n) (replacementLevel K n)))

private def replacementInclusion {A : InvRingSys.{u}} (K : InvComplex A) :
    ∀ n : Nat, CochainMap (K.level n) (replacementLevel K n)
  | 0 => CochainMap.id (K.level 0)
  | n + 1 => inclusion (K.level (n + 1)) (disk (restrictComplex (A.map n) (replacementLevel K n)))

private def replacementTrans {A : InvRingSys.{u}} (K : InvComplex A) (n : Nat) (k : Int)
    (x : (replacementLevel K (n + 1)).obj k) : (replacementLevel K n).obj k :=
  let p : (K.level (n + 1)).obj k × (disk (restrictComplex (A.map n) (replacementLevel K n))).obj k := x
  (replacementInclusion K n).map k (K.trans n k p.1) +
    (diskMap (restrictComplex (A.map n) (replacementLevel K n))).map k p.2

private def replacement {A : InvRingSys.{u}} (K : InvComplex A) : InvComplex A where
  level := replacementLevel K
  trans := replacementTrans K
  trans_add n k := by
    let D := restrictComplex (A.map n) (replacementLevel K n)
    change ∀ x y : (K.level (n + 1)).obj k × (disk D).obj k, _
    intro x y
    change (replacementInclusion K n).map k (K.trans n k (x.1 + y.1)) +
      (diskMap D).map k (x.2 + y.2) =
      ((replacementInclusion K n).map k (K.trans n k x.1) + (diskMap D).map k x.2) +
      ((replacementInclusion K n).map k (K.trans n k y.1) + (diskMap D).map k y.2)
    rw [K.trans_add, (replacementInclusion K n).map_add, (diskMap D).map_add]
    abel
  trans_smul n k a := by
    let D := restrictComplex (A.map n) (replacementLevel K n)
    change ∀ x : (K.level (n + 1)).obj k × (disk D).obj k, _
    intro x
    have h : (diskMap D).map k (a • x.2) = A.map n a • (diskMap D).map k x.2 :=
      (diskMap D).map_smul k a x.2
    change (replacementInclusion K n).map k (K.trans n k (a • x.1)) +
      (diskMap D).map k (a • x.2) =
      A.map n a • ((replacementInclusion K n).map k (K.trans n k x.1) + (diskMap D).map k x.2)
    rw [K.trans_smul, (replacementInclusion K n).map_smul, h, smul_add]
  trans_d n k := by
    let D := restrictComplex (A.map n) (replacementLevel K n)
    change ∀ x : (K.level (n + 1)).obj k × (disk D).obj k, _
    intro x
    change D.d k ((replacementInclusion K n).map k (K.trans n k x.1) +
      (diskMap D).map k x.2) = _
    rw [D.d_add, (replacementInclusion K n).comm, K.trans_d, (diskMap D).comm]
    rfl

private def replacementMap {A : InvRingSys.{u}} (K : InvComplex A) :
    InvComplexMap K (replacement K) where
  level := replacementInclusion K
  comm_trans n k x := by
    change (replacementInclusion K n).map k (K.trans n k x) +
      (diskMap (restrictComplex (A.map n) (replacementLevel K n))).map k 0 = _
    rw [diskMap_zero, add_zero]

private lemma replacement_surjective {A : InvRingSys.{u}} (K : InvComplex A) :
    (replacement K).IsSurjective := by
  intro n k y
  let D := restrictComplex (A.map n) (replacementLevel K n)
  change (replacementLevel K n).obj k at y
  change ∃ x : (K.level (n + 1)).obj k × (disk D).obj k, replacementTrans K n k x = y
  refine ⟨(0, (y, 0)), ?_⟩
  change (replacementInclusion K n).map k (K.trans n k 0) +
    (y + castObj D (sub_add_cancel k 1) (D.d (k - 1) 0)) = y
  rw [zero_of_add (K.trans n k) (K.trans_add n k),
    zero_of_add _ ((replacementInclusion K n).map_add k), d_zero, cast_zero, add_zero, zero_add]

private lemma replacement_equiv {A : InvRingSys.{u}} (K : InvComplex A) :
    IsLevelwiseHomotopyEquiv (replacementMap K) := by
  intro n
  cases n with
  | zero =>
    change IsChainHomotopyEquiv (CochainMap.id (K.level 0))
    exact ⟨CochainMap.id _, ⟨trivialHomotopy _ _ (fun _ _ => rfl)⟩,
      ⟨trivialHomotopy _ _ (fun _ _ => rfl)⟩⟩
  | succ n =>
    exact inclusion_equiv (K.level (n + 1)) (restrictComplex (A.map n) (replacementLevel K n))

private lemma part1 (A : InvRingSys.{u}) (K : InvComplex A) :
    ∃ (M : InvComplex A) (f : InvComplexMap K M),
      M.IsSurjective ∧ IsLevelwiseHomotopyEquiv f ∧ IsInvQuasiIso f :=
  ⟨replacement K, replacementMap K, replacement_surjective K, replacement_equiv K,
    part2 A K (replacement K) (replacementMap K) (replacement_equiv K)⟩

private abbrev zeroDifferential : CochainComplex Int where
  obj _ := Int
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d _ _ := 0
  d_add _ _ _ := (zero_add _).symm
  d_smul _ r _ := (smul_zero r).symm
  d_comp_d _ _ := rfl

private abbrev zeroTransitions : InvComplex constIntRingSys where
  level _ := zeroDifferential
  trans _ _ _ := 0
  trans_add _ _ _ _ := (zero_add _).symm
  trans_smul n _ r _ := by
    change Int at r
    change (0 : Int) = r • (0 : Int)
    exact (smul_zero _).symm
  trans_d _ _ _ := rfl

private lemma obstruction (M : InvComplex constIntRingSys)
    (f : InvComplexMap zeroTransitions M) (hM : M.IsSurjective) : ¬ IsInvHomotopyEquiv f := by
  rintro ⟨g, ⟨hgf⟩, _⟩
  have heq := (hgf.level 0).homotopy_eq (-1) (1 : Int)
  change (g.level 0).map 0 ((f.level 0).map 0 (1 : Int)) - (1 : Int) =
    0 + (hgf.level 0).hom 0 0 at heq
  rw [zero_of_add ((hgf.level 0).hom 0) ((hgf.level 0).hom_add 0), add_zero] at heq
  have h := sub_eq_zero.mp heq
  obtain ⟨v, hv⟩ := hM 0 0 ((f.level 0).map 0 (1 : Int))
  have hc := g.comm_trans 0 0 v
  change (0 : Int) = (g.level 0).map 0 (M.trans 0 0 v) at hc
  rw [hv, h] at hc
  exact zero_ne_one hc

private lemma part3 :
    ∃ K : InvComplex constIntRingSys,
      (∀ (M : InvComplex constIntRingSys) (f : InvComplexMap K M),
        M.IsSurjective → ¬ IsInvHomotopyEquiv f) ∧
      (∃ (M : InvComplex constIntRingSys) (f : InvComplexMap K M),
        M.IsSurjective ∧ IsLevelwiseHomotopyEquiv f ∧ IsInvQuasiIso f ∧
        ¬ IsInvHomotopyEquiv f) := by
  refine ⟨zeroTransitions, obstruction, ?_⟩
  obtain ⟨M, f, hs, hh, hq⟩ := part1 constIntRingSys zeroTransitions
  exact ⟨M, f, hs, hh, hq, obstruction M f hs⟩

end OMA.S_mo_487570_Proof

theorem OMA.solution : type_of% @OMA.S_mo_487570.main :=
  ⟨OMA.S_mo_487570_Proof.part1, OMA.S_mo_487570_Proof.part2, OMA.S_mo_487570_Proof.part3⟩
