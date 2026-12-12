import OMAStatements.S_mo_445744
import Mathlib

namespace OMA.S_mo_445744

private theorem target_eq_source {C : StrictOmegaCat} {m k : Nat}
    (hm : IsMCat C m) (hk : m ≤ k) (x : C.Cell (k + 1)) :
    C.tgt k x = C.src k x :=
  (congrArg (C.tgt k) (hm k hk x)).trans (C.tgt_id k _)

private theorem collapse (C : StrictOmegaCat) (m : Nat) (hm : IsMCat C m) :
    (∀ u v : C.Cell m,
      (∃ x : C.Cell (m + 1), C.src m x = u ∧ C.tgt m x = v) ↔ u = v) ∧
    (∀ (u : C.Cell m) (x : C.Cell (m + 1)),
      C.src m x = u → C.tgt m x = u → x = C.idCell m u) ∧
    (∀ (k : Nat), m ≤ k → ∀ (u v : C.Cell (k + 1)),
      C.src k u = C.src k v →
      u = v ∧ ∃ x : C.Cell (k + 2),
        C.src (k + 1) x = u ∧ C.tgt (k + 1) x = v ∧
        ∀ y : C.Cell (k + 2), C.src (k + 1) y = u → C.tgt (k + 1) y = v → y = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    constructor
    · rintro ⟨x, hs, ht⟩
      exact hs.symm.trans ((target_eq_source hm (Nat.le_refl m) x).symm.trans ht)
    · rintro rfl
      exact ⟨C.idCell m u, C.src_id m u, C.tgt_id m u⟩
  · intro u x hs _
    exact (hm m (Nat.le_refl m) x).trans (congrArg (C.idCell m) hs)
  · intro k hk u v h
    have huv := (hm k hk u).trans ((congrArg (C.idCell k) h).trans (hm k hk v).symm)
    refine ⟨huv, C.idCell (k + 1) u, C.src_id (k + 1) u, (C.tgt_id (k + 1) u).trans huv, ?_⟩
    intro y hs _
    exact (hm (k + 1) (by omega) y).trans (congrArg (C.idCell (k + 1)) hs)

private def Bijection.asEquiv {A B : Type} (b : Bijection A B) : A ≃ B :=
  ⟨b.toFun, b.invFun, b.left_inv, b.right_inv⟩

private def Equiv.asBijection {A B : Type} (e : A ≃ B) : Bijection A B :=
  ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩

private def attachEquiv (T : SimplicialOrientalTower) (n k : Nat)
    (C : StrictOmegaCat) (hm : IsMCat C m) (hk : m ≤ k) :
    OmegaFunctor (T.skel n (k + 1)) C ≃
      {f : OmegaFunctor (T.skel n k) C //
        ∀ σ, T.hemiSrc n k σ C f = T.hemiTgt n k σ C f} :=
  (Bijection.asEquiv (T.attach_step n k C)).trans
    { toFun := fun ⟨⟨f, x⟩, h⟩ => ⟨f, fun σ =>
        (h σ).1.symm.trans ((target_eq_source hm hk (x σ)).symm.trans (h σ).2)⟩
      invFun := fun ⟨f, h⟩ => ⟨⟨f, fun σ => C.idCell k (T.hemiSrc n k σ C f)⟩,
        fun σ => ⟨C.src_id k _, (C.tgt_id k _).trans (h σ)⟩⟩
      left_inv := by
        rintro ⟨⟨f, x⟩, h⟩
        apply Subtype.ext
        exact Prod.ext rfl (funext fun σ =>
          (congrArg (C.idCell k) (h σ).1.symm).trans (hm k hk (x σ)).symm)
      right_inv := fun _ => Subtype.ext rfl }

private def aboveEquiv (T : SimplicialOrientalTower) (n k : Nat)
    (C : StrictOmegaCat) (hm : IsMCat C m) (hk : m ≤ k) :
    OmegaFunctor (T.skel n (k + 2)) C ≃ OmegaFunctor (T.skel n (k + 1)) C :=
  (attachEquiv T n (k + 1) C hm (by omega)).trans
    { toFun := Subtype.val
      invFun := fun f => ⟨f, fun σ =>
        (hm k hk _).trans
          ((congrArg (C.idCell k) (T.hemi_parallel_src n k σ C f)).trans (hm k hk _).symm)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }

private def towerEquiv (T : SimplicialOrientalTower) (n m : Nat)
    (C : StrictOmegaCat) (hm : IsMCat C m) :
    (d : Nat) → OmegaFunctor (T.skel n (m + d + 1)) C ≃
      OmegaFunctor (T.skel n (m + 1)) C
  | 0 => _root_.Equiv.refl _
  | d + 1 => (aboveEquiv T n (m + d) C hm (by omega)).trans (towerEquiv T n m C hm d)

private theorem cellular (T : SimplicialOrientalTower) (n m : Nat) (hn : m < n)
    (C : StrictOmegaCat) (hm : IsMCat C m) :
    Nonempty (Bijection (OmegaFunctor (T.O n) C)
      {f : OmegaFunctor (T.skel n m) C //
        ∀ σ : T.Simplex n (m + 1),
          f.comp (T.hem0 n m σ) = f.comp (T.hem1 n m σ)}) := by
  have hn' : m + (n - (m + 1)) + 1 = n := by omega
  have e : OmegaFunctor (T.skel n n) C ≃ OmegaFunctor (T.skel n (m + 1)) C := by
    simpa only [hn'] using towerEquiv T n m C hm (n - (m + 1))
  rw [← T.skel_top]
  refine ⟨Equiv.asBijection ((e.trans (attachEquiv T n m C hm (Nat.le_refl m))).trans ?_)⟩
  exact
    { toFun := fun ⟨f, h⟩ => ⟨f, fun σ => (T.hem_eq_iff n m σ C hm f).mp (h σ)⟩
      invFun := fun ⟨f, h⟩ => ⟨f, fun σ => (T.hem_eq_iff n m σ C hm f).mpr (h σ)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

private def constantZero {C : StrictOmegaCat} {n : Nat} (x : C.Cell 0) : Trunc0Simplex C n where
  v := fun _ => x
  e := fun _ _ _ => C.idCell 0 x
  e_src := fun _ _ _ => C.src_id 0 x
  e_tgt := fun _ _ _ => C.tgt_id 0 x

private theorem zeroSimplex (C : StrictOmegaCat) (hm : IsMCat C 0) (n : Nat) :
    Nonempty (Bijection (Trunc0Simplex C n) (C.Cell 0)) := by
  let z : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  refine ⟨⟨fun a => a.v z, constantZero, ?_, fun _ => rfl⟩⟩
  intro a
  have hv : ∀ i, a.v i = a.v z := by
    intro i
    by_cases h : i = z
    · rw [h]
    · have hzi : z.val < i.val := by
        have hne : i.val ≠ z.val := fun hv => h (Fin.ext hv)
        change i.val ≠ 0 at hne
        change 0 < i.val
        omega
      exact (a.e_tgt z i hzi).symm.trans
        ((target_eq_source hm (Nat.le_refl 0) _).trans (a.e_src z i hzi))
  have he : a.e = (constantZero (n := n) (a.v z)).e := by
    funext i j h
    exact (hm 0 (Nat.le_refl 0) _).trans (congrArg (C.idCell 0) ((a.e_src i j h).trans (hv i)))
  have hv' : a.v = (constantZero (n := n) (a.v z)).v := funext hv
  generalize constantZero (n := n) (a.v z) = b at he hv' ⊢
  cases a
  cases b
  cases he
  cases hv'
  rfl

private theorem tetrahedron (C : StrictOmegaCat) (hm : IsMCat C 2) :
    Nonempty (Bijection (Trunc2O3Diagram C)
      {d : BdryO3Diagram C // d.hemiNeg = d.hemiPos}) := by
  refine ⟨{
    toFun := fun a => ⟨a.bdry,
      a.cell3_src.symm.trans ((target_eq_source hm (Nat.le_refl 2) a.cell3).symm.trans a.cell3_tgt)⟩
    invFun := fun a => ⟨a.1, C.idCell 2 a.1.hemiNeg, C.src_id 2 _,
      (C.tgt_id 2 _).trans a.2⟩
    left_inv := ?_
    right_inv := fun _ => Subtype.ext rfl }⟩
  rintro ⟨d, x, hs, ht⟩
  have hx : C.idCell 2 d.hemiNeg = x :=
    (congrArg (C.idCell 2) hs.symm).trans (hm 2 (Nat.le_refl 2) x).symm
  cases hx
  rfl

private theorem compose_congr {C : StrictOmegaCat} {x y u v : C.Cell 1}
    (hx : x = u) (hy : y = v) {h : C.src 0 x = C.tgt 0 y}
    {h' : C.src 0 u = C.tgt 0 v} :
    C.comp 0 0 x y h = C.comp 0 0 u v h' := by
  subst u
  subst v
  rfl

private def spinePath {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n) (i : Nat) :
    (j : Nat) → (hij : i < j) → (hj : j ≤ n) →
      {a : C.Cell 1 //
        C.src 0 a = s.v ⟨i, by omega⟩ ∧ C.tgt 0 a = s.v ⟨j, by omega⟩}
  | 0, hij, _ => (Nat.not_lt_zero i hij).elim
  | j + 1, hij, hj =>
    let t : Fin n := ⟨j, by omega⟩
    if h : i < j then
      let p := spinePath s i j h (by omega)
      let hp := (s.step_src t).trans p.2.2.symm
      ⟨C.comp 0 0 (s.step t) p.1 hp,
        (C.src_comp_zero 0 _ _ hp).trans p.2.1,
        (C.tgt_comp_zero 0 _ _ hp).trans (s.step_tgt t)⟩
    else
      ⟨s.step t, (s.step_src t).trans (congrArg s.v (Fin.ext (by change j = i; omega))), s.step_tgt t⟩

private theorem spinePath_adj {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    (i : Nat) (hi : i + 1 ≤ n) :
    (spinePath s i (i + 1) (Nat.lt_succ_self i) hi).1 = s.step ⟨i, by omega⟩ := by
  simp [spinePath]

private theorem spinePath_next {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    (i j : Nat) (hij : i < j) (hj : j + 1 ≤ n)
    (h : C.src 0 (s.step ⟨j, by omega⟩) = C.tgt 0 (spinePath s i j hij (by omega)).1) :
    (spinePath s i (j + 1) (by omega) hj).1 =
      C.comp 0 0 (s.step ⟨j, by omega⟩) (spinePath s i j hij (by omega)).1 h := by
  simp [spinePath, hij]

private theorem spinePath_join {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    (i j k : Nat) (hij : i < j) (hjk : j < k) (hk : k ≤ n) :
    C.comp 0 0 (spinePath s j k hjk hk).1 (spinePath s i j hij (by omega)).1
      ((spinePath s j k hjk hk).2.1.trans (spinePath s i j hij (by omega)).2.2.symm) =
    (spinePath s i k (by omega) hk).1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j < k
    · let t : Fin n := ⟨k, by omega⟩
      let a := spinePath s i j hij (by omega)
      let b := spinePath s j k h (by omega)
      let c := spinePath s i k (by omega) (by omega)
      have hba := b.2.1.trans a.2.2.symm
      have htb := (s.step_src t).trans b.2.2.symm
      have htc := (s.step_src t).trans c.2.2.symm
      have hLeft := (C.src_comp_zero 0 (s.step t) b.1 htb).trans hba
      have hRight := htb.trans (C.tgt_comp_zero 0 b.1 a.1 hba).symm
      calc
        _ = C.comp 0 0 (C.comp 0 0 (s.step t) b.1 htb) a.1 hLeft :=
          compose_congr (spinePath_next s j k h hk htb) rfl
        _ = C.comp 0 0 (s.step t) (C.comp 0 0 b.1 a.1 hba) hRight :=
          C.comp_assoc 0 0 (s.step t) b.1 a.1 htb hba hLeft hRight
        _ = C.comp 0 0 (s.step t) c.1 htc :=
          compose_congr rfl (ih h (by omega))
        _ = _ := (spinePath_next s i k (by omega) hk htc).symm
    · have hj : j = k := by omega
      subst j
      let t : Fin n := ⟨k, by omega⟩
      let a := spinePath s i k hij (by omega)
      have hta := (s.step_src t).trans a.2.2.symm
      exact (compose_congr (spinePath_adj s k hk) rfl).trans
        (spinePath_next s i k hij hk hta).symm

private def toSpine {C : StrictOmegaCat} {n : Nat} (a : Trunc1Simplex C n) : SpineChain C n where
  v := a.v
  step i := a.e ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (Nat.lt_succ_self i.val)
  step_src i := a.e_src _ _ _
  step_tgt i := a.e_tgt _ _ _

private def fromSpine {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n) :
    Trunc1Simplex C n where
  v := s.v
  e i j h := (spinePath s i.val j.val h (Nat.le_of_lt_succ j.isLt)).1
  e_src i j h := (spinePath s i.val j.val h (Nat.le_of_lt_succ j.isLt)).2.1
  e_tgt i j h := (spinePath s i.val j.val h (Nat.le_of_lt_succ j.isLt)).2.2
  face i _ k hij hjk :=
    C.idCell 1 (spinePath s i.val k.val (hij.trans hjk) (Nat.le_of_lt_succ k.isLt)).1
  face_src i j k hij hjk :=
    (C.src_id 1 _).trans
      (spinePath_join s i.val j.val k.val hij hjk (Nat.le_of_lt_succ k.isLt)).symm
  face_tgt _ _ _ _ _ := C.tgt_id 1 _

private theorem path_toSpine {C : StrictOmegaCat} (hm : IsMCat C 1) {n : Nat}
    (a : Trunc1Simplex C n) (i j : Nat) (hij : i < j) (hj : j ≤ n) :
    (spinePath (toSpine a) i j hij hj).1 = a.e ⟨i, by omega⟩ ⟨j, by omega⟩ hij := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i < j
    · let u : Fin (n + 1) := ⟨i, by omega⟩
      let v : Fin (n + 1) := ⟨j, by omega⟩
      let w : Fin (n + 1) := ⟨j + 1, by omega⟩
      let t : Fin n := ⟨j, by omega⟩
      have hvw : v.val < w.val := Nat.lt_succ_self j
      let p := spinePath (toSpine a) i j h (by omega)
      have hp := ((toSpine a).step_src t).trans p.2.2.symm
      let f := a.face u v w h hvw
      calc
        _ = C.comp 0 0 ((toSpine a).step t) p.1 hp := spinePath_next (toSpine a) i j h hj hp
        _ = C.comp 0 0 (a.e v w hvw) (a.e u v h) ((a.e_src v w hvw).trans (a.e_tgt u v h).symm) :=
          compose_congr rfl (ih h (by omega))
        _ = C.src 1 f := (a.face_src u v w h hvw).symm
        _ = C.tgt 1 f := (target_eq_source hm (Nat.le_refl 1) f).symm
        _ = _ := a.face_tgt u v w h hvw
    · have hi : i = j := by omega
      subst i
      exact spinePath_adj (toSpine a) j hj

private theorem oneSimplex (C : StrictOmegaCat) (hm : IsMCat C 1) (n : Nat) :
    Nonempty (Bijection (Trunc1Simplex C n) (SpineChain C n)) := by
  refine ⟨⟨toSpine, fromSpine, ?_, ?_⟩⟩
  · intro a
    have hv : a.v = (fromSpine (toSpine a)).v := rfl
    have he : a.e = (fromSpine (toSpine a)).e := by
      funext i j h
      exact (path_toSpine hm a i.val j.val h (Nat.le_of_lt_succ j.isLt)).symm
    generalize fromSpine (toSpine a) = b at hv he ⊢
    have hf : a.face = b.face := by
      funext i j k hij hjk
      let u := a.face i j k hij hjk
      let v := b.face i j k hij hjk
      have ht : C.tgt 1 u = C.tgt 1 v :=
        (a.face_tgt i j k hij hjk).trans
          ((congrFun (congrFun (congrFun he i) k) (hij.trans hjk)).trans
            (b.face_tgt i j k hij hjk).symm)
      exact (hm 1 (Nat.le_refl 1) u).trans
        ((congrArg (C.idCell 1) ((target_eq_source hm (Nat.le_refl 1) u).symm.trans
           (ht.trans (target_eq_source hm (Nat.le_refl 1) v)))).trans
          (hm 1 (Nat.le_refl 1) v).symm)
    cases a
    cases b
    cases hv
    cases he
    cases hf
    rfl
  · intro s
    have hv : (toSpine (fromSpine s)).v = s.v := rfl
    have hs : (toSpine (fromSpine s)).step = s.step := by
      funext i
      exact spinePath_adj s i.val (by omega)
    generalize toSpine (fromSpine s) = t at hv hs ⊢
    cases s
    cases t
    cases hv
    cases hs
    rfl

private def bitCell (k : Nat) : Type :=
  {b : Bool // k < 2 → b = false}

private def bitSrc (k : Nat) (x : bitCell (k + 1)) : bitCell k :=
  ⟨if k < 2 then false else x.val, fun h => if_pos h⟩

private def bitId (k : Nat) (x : bitCell k) : bitCell (k + 1) :=
  ⟨x.val, fun h => x.property (by omega)⟩

private theorem bitSrc_id (k : Nat) (x : bitCell k) : bitSrc k (bitId k x) = x := by
  apply Subtype.ext
  change (if k < 2 then false else x.val) = x.val
  split
  · rename_i h
    exact (x.property h).symm
  · rfl

private def bitGlob : GlobularSet where
  Cell := bitCell
  src := bitSrc
  tgt := bitSrc
  idCell := bitId
  src_id := bitSrc_id
  tgt_id := bitSrc_id
  glob_src _ _ := rfl
  glob_tgt _ _ := rfl

private def bitComp (j d : Nat) (x y : bitCell (j + d + 1)) : bitCell (j + d + 1) := by
  refine ⟨if j < 2 then Bool.xor x.val y.val else x.val, ?_⟩
  intro h
  have hj : j < 2 := by omega
  simp [hj, x.property h, y.property h]

private theorem bitIterId (j d : Nat) (x : bitCell j) :
    (bitGlob.iterId j d x).val = x.val := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

private theorem bitIterTgt (j d : Nat) (hj : ¬ j < 2) (x : bitCell (j + d)) :
    (bitGlob.iterTgt j d x).val = x.val := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (bitGlob.iterTgt j d (bitSrc (j + d) x)).val = x.val
    rw [ih]
    simp [bitSrc, show ¬ j + d < 2 by omega]

private theorem bitSrc_comp (j d : Nat) (x y : bitCell (j + d + 2)) :
    bitSrc (j + d + 1) (bitComp j (d + 1) x y) =
      bitComp j d (bitSrc (j + d + 1) x) (bitSrc (j + d + 1) y) := by
  apply Subtype.ext
  by_cases h : j + d + 1 < 2 <;> by_cases hj : j < 2 <;>
    simp [bitSrc, bitComp, h, hj]

private def bitCategory : StrictOmegaCat where
  toGlobularSet := bitGlob
  comp j d x y _ := bitComp j d x y
  src_comp_zero j x y h := by
    apply Subtype.ext
    change (bitSrc j (bitComp j 0 x y)).val = (bitSrc j y).val
    by_cases hj : j < 2
    · simp [bitSrc, hj]
    · have hxy : (bitSrc j x).val = (bitSrc j y).val := congrArg Subtype.val h
      simpa [bitSrc, bitComp, hj] using hxy
  tgt_comp_zero j x y _ := by
    apply Subtype.ext
    change (bitSrc j (bitComp j 0 x y)).val = (bitSrc j x).val
    by_cases hj : j < 2 <;> simp [bitSrc, bitComp, hj]
  src_comp_succ j d x y _ _ := bitSrc_comp j d x y
  tgt_comp_succ j d x y _ _ := bitSrc_comp j d x y
  comp_id_left j d x _ := by
    apply Subtype.ext
    let y := bitGlob.iterTgt j (d + 1) x
    change (if j < 2 then Bool.xor (bitGlob.iterId j (d + 1) y).val x.val
      else (bitGlob.iterId j (d + 1) y).val) = x.val
    rw [bitIterId j (d + 1) y]
    by_cases hj : j < 2
    · rw [if_pos hj, y.property hj, Bool.false_xor]
    · exact (if_neg hj).trans (bitIterTgt j (d + 1) hj x)
  comp_id_right j d x _ := by
    apply Subtype.ext
    let y := bitGlob.iterSrc j (d + 1) x
    change (if j < 2 then Bool.xor x.val (bitGlob.iterId j (d + 1) y).val
      else x.val) = x.val
    rw [bitIterId j (d + 1) y]
    by_cases hj : j < 2
    · rw [if_pos hj, y.property hj, Bool.xor_false]
    · exact if_neg hj
  comp_assoc j d x y z _ _ _ _ := by
    apply Subtype.ext
    change (bitComp j d (bitComp j d x y) z).val = (bitComp j d x (bitComp j d y z)).val
    by_cases hj : j < 2
    · simp only [bitComp, if_pos hj]
      cases x.val <;> cases y.val <;> cases z.val <;> rfl
    · simp [bitComp, hj]
  comp_idCell _ _ _ _ _ _ := Subtype.ext rfl
  interchange_2 x1 x2 y1 y2 _ _ _ _ _ _ := by
    apply Subtype.ext
    change (bitComp 1 0 (bitComp 0 1 x1 y1) (bitComp 0 1 x2 y2)).val =
      (bitComp 0 1 (bitComp 1 0 x1 x2) (bitComp 1 0 y1 y2)).val
    simp only [bitComp, if_pos (by decide : 0 < 2), if_pos (by decide : 1 < 2)]
    cases x1.val <;> cases x2.val <;> cases y1.val <;> cases y2.val <;> rfl

private def zeroBit (k : Nat) : bitCell k := ⟨false, fun _ => rfl⟩

private def unequalDiagram : BdryO3Diagram bitCategory := by
  refine {
    v0 := zeroBit 0
    v1 := zeroBit 0
    v2 := zeroBit 0
    v3 := zeroBit 0
    e01 := zeroBit 1
    e02 := zeroBit 1
    e03 := zeroBit 1
    e12 := zeroBit 1
    e13 := zeroBit 1
    e23 := zeroBit 1
    f012 := ⟨true, by omega⟩
    f013 := zeroBit 2
    f023 := zeroBit 2
    f123 := zeroBit 2
    e01_src := ?_
    e01_tgt := ?_
    e02_src := ?_
    e02_tgt := ?_
    e03_src := ?_
    e03_tgt := ?_
    e12_src := ?_
    e12_tgt := ?_
    e13_src := ?_
    e13_tgt := ?_
    e23_src := ?_
    e23_tgt := ?_
    f012_src := ?_
    f012_tgt := ?_
    f013_src := ?_
    f013_tgt := ?_
    f023_src := ?_
    f023_tgt := ?_
    f123_src := ?_
    f123_tgt := ?_ } <;> rfl

private theorem separation :
    ∃ C : StrictOmegaCat, IsMCat C 2 ∧
      ∃ d : BdryO3Diagram C, d.hemiNeg ≠ d.hemiPos := by
  refine ⟨bitCategory, ?_, unequalDiagram, ?_⟩
  · intro k hk x
    apply Subtype.ext
    change x.val = (bitSrc k x).val
    simp [bitSrc, show ¬ k < 2 by omega]
  · intro h
    have hh := congrArg (fun x : bitCell 2 => x.val) h
    change true = false at hh
    cases hh

end OMA.S_mo_445744

open OMA.S_mo_445744 in
theorem OMA.solution : type_of% @OMA.S_mo_445744.main := by
  exact ⟨collapse, cellular, zeroSimplex, oneSimplex, tetrahedron, separation⟩
