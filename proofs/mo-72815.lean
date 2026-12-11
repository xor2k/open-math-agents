import OMAStatements.S_mo_72815
import Mathlib.Data.Nat.ModEq

namespace OMA.Sol_mo_72815

open OMA.S_mo_72815

private def cycPrev {N : Nat} (hN : 0 < N) (j : Fin N) : Fin N :=
  ⟨(j.val + (N - 1)) % N, Nat.mod_lt _ hN⟩

private theorem cycNext_cycPrev {N : Nat} (hN : 0 < N) (j : Fin N) :
    cycNext hN (cycPrev hN j) = j := by
  apply Fin.ext
  show ((j.val + (N - 1)) % N + 1) % N = j.val
  rw [Nat.mod_add_mod]
  have h : j.val + (N - 1) + 1 = j.val + N := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private theorem cycPrev_cycNext {N : Nat} (hN : 0 < N) (i : Fin N) :
    cycPrev hN (cycNext hN i) = i := by
  apply Fin.ext
  show ((i.val + 1) % N + (N - 1)) % N = i.val
  rw [Nat.mod_add_mod]
  have h : i.val + 1 + (N - 1) = i.val + N := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem cycShift_val {N : Nat} (hN : 0 < N) (m : Nat) (i : Fin N) :
    (cycShift hN m i).val = (i.val + m) % N := by
  induction m with
  | zero => simp [cycShift, Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    show ((cycShift hN m i).val + 1) % N = (i.val + (m + 1)) % N
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

private theorem cycShift_N {N : Nat} (hN : 0 < N) (i : Fin N) :
    cycShift hN N i = i := by
  apply Fin.ext
  rw [cycShift_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem rmod_add_zero {R : CommRingData} (M : RMod R) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem rmod_smul_comm {R : CommRingData} (M : RMod R)
    (r s : R.Carrier) (x : M.Carrier) :
    M.smul r (M.smul s x) = M.smul s (M.smul r x) := by
  rw [← M.mul_smul, R.mul_comm, M.mul_smul]

private theorem rModHom_ext {R : CommRingData} {M N : RMod R} {f g : RModHom R M N}
    (h : f.toFun = g.toFun) : f = g := by
  rcases f with ⟨f1, a1, b1, c1⟩
  rcases g with ⟨g1, a2, b2, c2⟩
  simp only at h; subst h; rfl

private theorem parHom_ext {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    {P Q : ParObj R t hN} {f g : ParHom P Q}
    (h : ∀ i, (f.comp i).toFun = (g.comp i).toFun) : f = g := by
  rcases f with ⟨c1, m1⟩
  rcases g with ⟨c2, m2⟩
  have hc : c1 = c2 := funext (fun i => rModHom_ext (h i))
  subst hc; rfl

private theorem orbHom_ext {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    {A B : OrbObj R t hN} {f g : OrbHom A B}
    (h : ∀ i, (f.comp i).toFun = (g.comp i).toFun) : f = g := by
  rcases f with ⟨c1, m1⟩
  rcases g with ⟨c2, m2⟩
  have hc : c1 = c2 := funext (fun i => rModHom_ext (h i))
  subst hc; rfl

private theorem parObj_ext {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (P Q : ParObj R t hN) (hp : P.piece = Q.piece)
    (ht : ∀ i x, (congrArg (fun E => (E (cycNext hN i)).Carrier) hp) ▸ (P.trans i).toFun x =
      (Q.trans i).toFun ((congrArg (fun E => (E i).Carrier) hp) ▸ x)) : P = Q := by
  rcases P with ⟨p1, t1, c1⟩
  rcases Q with ⟨p2, t2, c2⟩
  dsimp only at hp ht
  subst hp
  have htr : t1 = t2 := by
    funext i
    apply rModHom_ext
    funext x
    exact ht i x
  subst htr; rfl

private theorem orbObj_ext {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A B : OrbObj R t hN) (hp : A.piece = B.piece)
    (hu : ∀ s j, (congrArg (fun E => (E j).Carrier) hp) ▸ A.uOp.toFun s j =
      B.uOp.toFun (fun i => (congrArg (fun E => (E i).Carrier) hp) ▸ s i) j) : A = B := by
  rcases A with ⟨p1, u1, d1, n1⟩
  rcases B with ⟨p2, u2, d2, n2⟩
  dsimp only at hp hu
  subst hp
  have huop : u1 = u2 := by
    apply rModHom_ext
    funext s j
    exact hu s j
  subst huop; rfl

private theorem embed_self {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (i : Fin N) (x : (E i).Carrier) : embed E i x i = x := by
  simp [embed]

private theorem embed_ne {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    {i j : Fin N} (h : i ≠ j) (x : (E i).Carrier) : embed E i x j = (E j).zero := by
  simp [embed, h]

private theorem embed_cast {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    {i j : Fin N} (h : i = j) (x : (E i).Carrier) : embed E i x j = h ▸ x := by
  subst h; exact embed_self E i x

private theorem embed_zero {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (i : Fin N) : embed E i (E i).zero = (directSum E).zero := by
  funext j
  by_cases h : i = j
  · subst h; simp [embed, directSum]
  · simp [embed, directSum, h]

private theorem embed_add {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (i : Fin N) (x y : (E i).Carrier) :
    embed E i ((E i).add x y) = (directSum E).add (embed E i x) (embed E i y) := by
  funext j
  by_cases h : i = j
  · subst h; simp [embed, directSum]
  · simp [embed, directSum, h, (E j).zero_add]

private theorem embed_smul {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (i : Fin N) (r : R.Carrier) (x : (E i).Carrier) :
    embed E i ((E i).smul r x) = (directSum E).smul r (embed E i x) := by
  funext j
  by_cases h : i = j
  · subst h; simp [embed, directSum]
  · simp [embed, directSum, h, (E j).smul_zero]

private theorem map_embed_comm {R : CommRingData} {N : Nat} {E F : Fin N → RMod R}
    (φ : ∀ i, RModHom R (E i) (F i)) (i : Fin N) (x : (E i).Carrier) :
    (fun j => (φ j).toFun (embed E i x j)) = embed F i ((φ i).toFun x) := by
  funext j
  by_cases h : i = j
  · subst h; simp [embed]
  · simp [embed, h, (φ j).map_zero]

private theorem cast_helper {N : Nat} (C : Fin N → Type) (v : ∀ i, C i) {a b : Fin N}
    (h : a = b) (y : C a) (e : v a = y) : v b = h ▸ y := by
  subst h; exact e

private def fTrans {R : CommRingData} {N : Nat} (hN : 0 < N) (E : Fin N → RMod R)
    (tr : ∀ i : Fin N, RModHom R (E i) (E (cycNext hN i)))
    (s : (directSum E).Carrier) : (directSum E).Carrier := fun j =>
  (cycNext_cycPrev hN j) ▸ (tr (cycPrev hN j)).toFun (s (cycPrev hN j))

private theorem fTrans_next {R : CommRingData} {N : Nat} (hN : 0 < N) (E : Fin N → RMod R)
    (tr : ∀ i : Fin N, RModHom R (E i) (E (cycNext hN i)))
    (s : (directSum E).Carrier) (i : Fin N) :
    fTrans hN E tr s (cycNext hN i) = (tr i).toFun (s i) := by
  unfold fTrans
  generalize cycNext_cycPrev hN (cycNext hN i) = hh
  revert hh
  rw [cycPrev_cycNext]
  intro hh
  rfl

private def F_obj {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (P : ParObj R t hN) : OrbObj R t hN where
  piece := P.piece
  uOp := {
    toFun := fTrans hN P.piece P.trans
    map_zero := by
      funext j
      obtain ⟨i, rfl⟩ : ∃ i, cycNext hN i = j := ⟨_, cycNext_cycPrev hN j⟩
      rw [fTrans_next]
      exact (P.trans i).map_zero
    map_add := fun s₁ s₂ => by
      funext j
      obtain ⟨i, rfl⟩ : ∃ i, cycNext hN i = j := ⟨_, cycNext_cycPrev hN j⟩
      show fTrans hN P.piece P.trans ((directSum P.piece).add s₁ s₂) (cycNext hN i) =
        (P.piece _).add (fTrans hN P.piece P.trans s₁ (cycNext hN i))
          (fTrans hN P.piece P.trans s₂ (cycNext hN i))
      rw [fTrans_next, fTrans_next, fTrans_next]
      exact (P.trans i).map_add _ _
    map_smul := fun r s => by
      funext j
      obtain ⟨i, rfl⟩ : ∃ i, cycNext hN i = j := ⟨_, cycNext_cycPrev hN j⟩
      show fTrans hN P.piece P.trans ((directSum P.piece).smul r s) (cycNext hN i) =
        (P.piece _).smul r (fTrans hN P.piece P.trans s (cycNext hN i))
      rw [fTrans_next, fTrans_next]
      exact (P.trans i).map_smul _ _
  }
  uOp_deg1 i x j hj := by
    obtain ⟨i', rfl⟩ : ∃ i', cycNext hN i' = j := ⟨_, cycNext_cycPrev hN j⟩
    show fTrans hN P.piece P.trans (embed P.piece i x) (cycNext hN i') = _
    have hne : i ≠ i' := by
      intro h; subst h; exact hj rfl
    rw [fTrans_next, embed_ne P.piece hne]
    exact (P.trans i').map_zero
  uOp_pow_N s := by
    have hiter : ∀ (k : Nat) (i : Fin N),
        iterFun (fTrans hN P.piece P.trans) k s (cycShift hN k i) =
        parIter hN P.piece P.trans k i (s i) := by
      intro k
      induction k with
      | zero => intro i; rfl
      | succ k ih =>
        intro i
        show fTrans hN P.piece P.trans (iterFun (fTrans hN P.piece P.trans) k s)
            (cycNext hN (cycShift hN k i)) = (P.trans (cycShift hN k i)).toFun
              (parIter hN P.piece P.trans k i (s i))
        rw [fTrans_next, ih i]
    funext j
    have hcyc := cycShift_N hN j
    exact (cast_helper (fun i => (P.piece i).Carrier)
      (iterFun (fTrans hN P.piece P.trans) N s) hcyc _ (hiter N j)).trans
      (P.cycle_eq_t j (s j) hcyc)

private def gTrans {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A : OrbObj R t hN) (i : Fin N) : RModHom R (A.piece i) (A.piece (cycNext hN i)) where
  toFun x := A.uOp.toFun (embed A.piece i x) (cycNext hN i)
  map_zero := by
    rw [embed_zero, A.uOp.map_zero]
    rfl
  map_add x y := by
    rw [embed_add, A.uOp.map_add]
    rfl
  map_smul r x := by
    rw [embed_smul, A.uOp.map_smul]
    rfl

private def G_obj {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A : OrbObj R t hN) : ParObj R t hN where
  piece := A.piece
  trans := gTrans A
  cycle_eq_t i x h := by
    have hiter : ∀ (k : Nat),
        iterFun A.uOp.toFun k (embed A.piece i x) =
        embed A.piece (cycShift hN k i) (parIter hN A.piece (gTrans A) k i x) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        show A.uOp.toFun (iterFun A.uOp.toFun k (embed A.piece i x)) =
          embed A.piece (cycNext hN (cycShift hN k i))
            ((gTrans A (cycShift hN k i)).toFun (parIter hN A.piece (gTrans A) k i x))
        rw [ih]
        funext j
        by_cases hj : cycNext hN (cycShift hN k i) = j
        · subst hj
          rw [embed_self]
          rfl
        · rw [embed_ne A.piece hj]
          exact A.uOp_deg1 (cycShift hN k i) _ j (Ne.symm hj)
    have e1 := congrFun (hiter N) i
    rw [A.uOp_pow_N, embed_cast A.piece h] at e1
    have e2 : (A.piece i).smul t (embed A.piece i x i) = (A.piece i).smul t x := by
      rw [embed_self]
    exact e1.symm.trans e2

private def sumTrunc {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (s : (directSum E).Carrier) : Nat → (directSum E).Carrier
  | 0 => (directSum E).zero
  | k + 1 =>
    if hk : k < N then (directSum E).add (sumTrunc E s k) (embed E ⟨k, hk⟩ (s ⟨k, hk⟩))
    else sumTrunc E s k

private theorem sumTrunc_spec {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (s : (directSum E).Carrier) :
    ∀ (k : Nat) (i : Fin N),
      sumTrunc E s k i = if i.val < k then s i else (E i).zero := by
  intro k
  induction k with
  | zero =>
    intro i
    rw [if_neg (Nat.not_lt_zero _)]
    rfl
  | succ k ih =>
    intro i
    by_cases hk : k < N
    · have hs : sumTrunc E s (k+1) =
          (directSum E).add (sumTrunc E s k) (embed E ⟨k, hk⟩ (s ⟨k, hk⟩)) := by
        simp only [sumTrunc, dif_pos hk]
      rw [hs]
      change (E i).add (sumTrunc E s k i) (embed E ⟨k, hk⟩ (s ⟨k, hk⟩) i) = _
      rw [ih i]
      by_cases hlt : i.val < k
      · have hne : (⟨k, hk⟩ : Fin N) ≠ i := by
          intro heq; rw [← heq] at hlt; exact Nat.lt_irrefl _ hlt
        rw [if_pos hlt, embed_ne E hne, rmod_add_zero, if_pos (by omega)]
      · rw [if_neg hlt]
        by_cases heq : i.val = k
        · have hfin : (⟨k, hk⟩ : Fin N) = i := Fin.ext heq.symm
          subst hfin
          rw [embed_self, (E _).zero_add, if_pos (Nat.lt_succ_self k)]
        · have hne : (⟨k, hk⟩ : Fin N) ≠ i := by
            intro h; exact heq (congrArg Fin.val h).symm
          rw [embed_ne E hne, (E i).zero_add, if_neg (by omega)]
    · have hs : sumTrunc E s (k+1) = sumTrunc E s k := by
        simp only [sumTrunc, dif_neg hk]
      rw [hs, ih i]
      have hi := i.isLt
      by_cases hlt : i.val < k
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]

private theorem sumTrunc_N {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (s : (directSum E).Carrier) : sumTrunc E s N = s := by
  funext i
  rw [sumTrunc_spec E s N i, if_pos i.isLt]

private theorem uOp_eval {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A : OrbObj R t hN) (s : (directSum A.piece).Carrier) (i : Fin N) :
    A.uOp.toFun s (cycNext hN i) =
      A.uOp.toFun (embed A.piece i (s i)) (cycNext hN i) := by
  have htrunc : ∀ k : Nat,
      A.uOp.toFun (sumTrunc A.piece s k) (cycNext hN i) =
      if i.val < k then
        A.uOp.toFun (embed A.piece i (s i)) (cycNext hN i)
      else (A.piece (cycNext hN i)).zero := by
    intro k
    induction k with
    | zero =>
      rw [if_neg (Nat.not_lt_zero _)]
      show A.uOp.toFun (directSum A.piece).zero _ = _
      rw [A.uOp.map_zero]
      rfl
    | succ k ih =>
      by_cases hk : k < N
      · have hs : sumTrunc A.piece s (k+1) =
            (directSum A.piece).add (sumTrunc A.piece s k)
              (embed A.piece ⟨k, hk⟩ (s ⟨k, hk⟩)) := by
          simp only [sumTrunc, dif_pos hk]
        rw [hs, A.uOp.map_add]
        change (A.piece _).add (A.uOp.toFun (sumTrunc A.piece s k) (cycNext hN i))
          (A.uOp.toFun (embed A.piece ⟨k, hk⟩ (s ⟨k, hk⟩)) (cycNext hN i)) = _
        rw [ih]
        by_cases heq : i.val = k
        · have hfin : (⟨k, hk⟩ : Fin N) = i := Fin.ext heq.symm
          subst hfin
          rw [if_neg (Nat.lt_irrefl _), (A.piece _).zero_add, if_pos (Nat.lt_succ_self k)]
        · have hne : cycNext hN i ≠ cycNext hN ⟨k, hk⟩ := by
            intro h
            apply heq
            have h1 := congrArg (cycPrev hN) h
            rw [cycPrev_cycNext, cycPrev_cycNext] at h1
            exact congrArg Fin.val h1
          rw [A.uOp_deg1 ⟨k, hk⟩ _ _ hne, rmod_add_zero]
          by_cases hlt : i.val < k
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      · have hs : sumTrunc A.piece s (k+1) = sumTrunc A.piece s k := by
          simp only [sumTrunc, dif_neg hk]
        rw [hs, ih]
        have hp := i.isLt
        rw [if_pos (by omega), if_pos (by omega)]
  have hN1 := htrunc N
  rw [sumTrunc_N, if_pos i.isLt] at hN1
  exact hN1

private theorem G_F_obj {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (P : ParObj R t hN) : G_obj (F_obj P) = P := by
  refine parObj_ext (G_obj (F_obj P)) P rfl (fun i x => ?_)
  exact (fTrans_next hN P.piece P.trans (embed P.piece i x) i).trans
    (congrArg (P.trans i).toFun (embed_self P.piece i x))

private theorem F_G_obj {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A : OrbObj R t hN) : F_obj (G_obj A) = A := by
  refine orbObj_ext (F_obj (G_obj A)) A rfl (fun s j => ?_)
  obtain ⟨i, rfl⟩ : ∃ i, cycNext hN i = j := ⟨_, cycNext_cycPrev hN j⟩
  exact (fTrans_next hN A.piece (gTrans A) s i).trans (uOp_eval A s i).symm

private def F_hom {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    {P Q : ParObj R t hN} (f : ParHom P Q) : OrbHom (F_obj P) (F_obj Q) where
  comp := f.comp
  comm_u s j := by
    obtain ⟨i, rfl⟩ : ∃ i, cycNext hN i = j := ⟨_, cycNext_cycPrev hN j⟩
    exact (congrArg (f.comp (cycNext hN i)).toFun (fTrans_next hN P.piece P.trans s i)).trans
      ((f.comm i (s i)).trans
        (fTrans_next hN Q.piece Q.trans (fun k => (f.comp k).toFun (s k)) i).symm)

private def G_hom {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    {A B : OrbObj R t hN} (φ : OrbHom A B) : ParHom (G_obj A) (G_obj B) where
  comp := φ.comp
  comm i x :=
    (φ.comm_u (embed A.piece i x) (cycNext hN i)).trans
      (congrArg (fun v => B.uOp.toFun v (cycNext hN i)) (map_embed_comm φ.comp i x))

private theorem F_hom_full {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (P Q : ParObj R t hN) (φ : OrbHom (F_obj P) (F_obj Q)) :
    ∃ f : ParHom P Q, F_hom f = φ := by
  refine ⟨{
    comp := φ.comp
    comm := fun i x => ?_
  }, orbHom_ext (fun _ => rfl)⟩
  have e := φ.comm_u (embed P.piece i x) (cycNext hN i)
  have e2 : (fun k => (φ.comp k).toFun (embed P.piece i x k)) =
      embed Q.piece i ((φ.comp i).toFun x) := map_embed_comm φ.comp i x
  have e3 : (P.trans i).toFun x =
      fTrans hN P.piece P.trans (embed P.piece i x) (cycNext hN i) :=
    ((fTrans_next hN P.piece P.trans (embed P.piece i x) i).trans
      (congrArg (P.trans i).toFun (embed_self P.piece i x))).symm
  have e4 : fTrans hN Q.piece Q.trans (embed Q.piece i ((φ.comp i).toFun x)) (cycNext hN i) =
      (Q.trans i).toFun ((φ.comp i).toFun x) :=
    (fTrans_next hN Q.piece Q.trans _ i).trans
      (congrArg (Q.trans i).toFun (embed_self Q.piece i _))
  exact ((congrArg (φ.comp (cycNext hN i)).toFun e3).trans e).trans
    ((congrArg (fun v => fTrans hN Q.piece Q.trans v (cycNext hN i)) e2).trans e4)

private def uFun {R : CommRingData} (t : R.Carrier) (N : Nat) (hN : 0 < N) (E : RMod R)
    (s : Fin N → E.Carrier) (j : Fin N) : E.Carrier :=
  if j.val = 0 then E.smul t (s ⟨N - 1, by omega⟩)
    else s ⟨j.val - 1, by omega⟩

private theorem uFun_iter {R : CommRingData} (t : R.Carrier) (N : Nat) (hN : 0 < N) (E : RMod R)
    (s : Fin N → E.Carrier) : ∀ (k : Nat), k ≤ N → ∀ (j : Fin N),
    iterFun (uFun t N hN E) k s j =
      if hjk : j.val < k then E.smul t (s ⟨j.val + N - k, by omega⟩)
      else s ⟨j.val - k, by omega⟩ := by
  intro k hk
  induction k with
  | zero =>
    intro j
    simp only [iterFun, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  | succ k ih =>
    intro j
    have hstep : iterFun (uFun t N hN E) (k+1) s j = uFun t N hN E (iterFun (uFun t N hN E) k s) j := rfl
    rw [hstep]
    by_cases hj0 : j.val = 0
    · have h2 : uFun t N hN E (iterFun (uFun t N hN E) k s) j
          = E.smul t (iterFun (uFun t N hN E) k s ⟨N - 1, by omega⟩) := by
        simp only [uFun, if_pos hj0]
      rw [h2, ih (by omega) ⟨N - 1, by omega⟩]
      have hnot : ¬ (N - 1 < k) := by omega
      rw [dif_neg hnot, dif_pos (by omega)]
      congr 2
      ext
      simp only
      omega
    · have h2 : uFun t N hN E (iterFun (uFun t N hN E) k s) j
          = iterFun (uFun t N hN E) k s ⟨j.val - 1, by omega⟩ := by
        simp only [uFun, if_neg hj0]
      rw [h2, ih (by omega) ⟨j.val - 1, by omega⟩]
      by_cases hjk : j.val < k + 1
      · have h1 : j.val - 1 < k := by omega
        rw [dif_pos h1, dif_pos hjk]
        congr 2
        ext
        simp only
        omega
      · have h1 : ¬ j.val - 1 < k := by omega
        rw [dif_neg h1, dif_neg hjk]
        congr 1
        ext
        simp only
        omega

private theorem part2_pullback (R : CommRingData) (t : R.Carrier) (N : Nat) (hN : 0 < N)
    (E : RMod R) :
    ∃ A : OrbObj R t hN,
      ∃ h : A.piece = (fun _ => E),
        ∀ (s : Fin N → E.Carrier) (j : Fin N),
          (congrArg RMod.Carrier (congrFun h j)) ▸
            (A.uOp.toFun (fun i => (congrArg RMod.Carrier (congrFun h i)).symm ▸ s i) j) =
          if j.val = 0 then E.smul t (s ⟨N - 1, by omega⟩)
          else s ⟨j.val - 1, by omega⟩ := by
  refine ⟨{
    piece := fun _ => E
    uOp := {
      toFun := uFun t N hN E
      map_zero := by
        funext j
        dsimp only [uFun, directSum]
        split
        · exact E.smul_zero t
        · rfl
      map_add := fun s₁ s₂ => by
        funext j
        dsimp only [uFun, directSum]
        split
        · exact E.smul_add t _ _
        · rfl
      map_smul := fun r s => by
        funext j
        dsimp only [uFun, directSum]
        split
        · exact rmod_smul_comm E t r _
        · rfl
    }
    uOp_deg1 := fun i x j hj => by
      dsimp only [uFun]
      split
      next hj0 =>
        have hne : i ≠ ⟨N - 1, by omega⟩ := by
          intro heq
          apply hj
          apply Fin.ext
          rw [heq]
          show j.val = (N - 1 + 1) % N
          have h1 : N - 1 + 1 = N := by omega
          rw [h1, Nat.mod_self, hj0]
        rw [embed_ne (fun _ => E) hne x, E.smul_zero]
      next hj0 =>
        have hne : i ≠ ⟨j.val - 1, by omega⟩ := by
          intro heq
          apply hj
          apply Fin.ext
          rw [heq]
          show j.val = (j.val - 1 + 1) % N
          have h1 : j.val - 1 + 1 = j.val := by omega
          rw [h1, Nat.mod_eq_of_lt j.isLt]
        rw [embed_ne (fun _ => E) hne x]
    uOp_pow_N := fun s => by
      funext j
      show iterFun (uFun t N hN E) N s j = _
      rw [uFun_iter t N hN E s N (Nat.le_refl N) j, dif_pos j.isLt]
      congr 2
      ext
      simp only
      omega
  }, rfl, fun _ _ => rfl⟩

private def twMap {R : CommRingData} (t : R.Carrier) {N : Nat} (E : RMod R) (k : Fin N)
    (i : Fin N) : RModHom R E E where
  toFun := fun x => if i = k then E.smul t x else x
  map_zero := by split <;> [exact E.smul_zero t; rfl]
  map_add := fun x y => by split <;> [exact E.smul_add t x y; rfl]
  map_smul := fun r x => by split <;> [exact rmod_smul_comm E t r x; rfl]

private theorem tw_par {R : CommRingData} (t : R.Carrier) {N : Nat} (hN : 0 < N) (E : RMod R)
    (k : Fin N) : ∀ (m : Nat) (_ : m ≤ N) (i : Fin N) (x : E.Carrier),
      parIter hN (fun _ => E) (twMap t E k) m i x =
      if ∃ r < m, cycShift hN r i = k then E.smul t x else x := by
  intro m hm i x
  induction m with
  | zero => simp [parIter]
  | succ m ih =>
    have hstep : parIter hN (fun _ => E) (twMap t E k) (m+1) i x =
        (twMap t E k (cycShift hN m i)).toFun (parIter hN (fun _ => E) (twMap t E k) m i x) := rfl
    rw [hstep, ih (by omega)]
    by_cases hcur : cycShift hN m i = k
    · have hnot : ¬ ∃ r < m, cycShift hN r i = k := by
        rintro ⟨r, hr, hreq⟩
        have heq1 := congrArg Fin.val hcur
        have heq2 := congrArg Fin.val hreq
        rw [cycShift_val] at heq1 heq2
        have hmod : (i.val + m) % N = (i.val + r) % N := heq1.trans heq2.symm
        have h3 : m % N = r % N := Nat.ModEq.add_left_cancel' i.val hmod
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
        omega
      have hyes : ∃ r < m + 1, cycShift hN r i = k := ⟨m, Nat.lt_succ_self m, hcur⟩
      rw [if_neg hnot, if_pos hyes]
      show (if cycShift hN m i = k then E.smul t x else x) = _
      rw [if_pos hcur]
    · by_cases hex : ∃ r < m, cycShift hN r i = k
      · obtain ⟨r, hr, hreq⟩ := hex
        have hyes : ∃ r < m + 1, cycShift hN r i = k := ⟨r, by omega, hreq⟩
        rw [if_pos ⟨r, hr, hreq⟩, if_pos hyes]
        show (if cycShift hN m i = k then _ else _) = _
        rw [if_neg hcur]
      · have hnot : ¬ ∃ r < m + 1, cycShift hN r i = k := by
          rintro ⟨r, hr, hreq⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heqr
          · exact hex ⟨r, hlt, hreq⟩
          · subst heqr; exact hcur hreq
        rw [if_neg hex, if_neg hnot]
        show (if cycShift hN m i = k then _ else _) = _
        rw [if_neg hcur]

private theorem part3_twist (R : CommRingData) (t : R.Carrier) (N : Nat) (hN : 0 < N)
    (E : RMod R) (k : Fin N) :
    ∃ P : ParObj R t hN,
      ∃ h : P.piece = (fun _ => E),
        ∀ (i : Fin N) (x : E.Carrier),
          (congrArg RMod.Carrier (congrFun h (cycNext hN i))) ▸
            (P.trans i).toFun ((congrArg RMod.Carrier (congrFun h i)).symm ▸ x) =
          if i = k then E.smul t x else x := by
  refine ⟨{
    piece := fun _ => E
    trans := twMap t E k
    cycle_eq_t := fun i x h => by
      have hconst : ∀ {a b : Fin N} (hab : a = b) (y : E.Carrier),
          (hab ▸ y : (fun _ => E) b |>.Carrier) = y := by
        intro a b hab y; subst hab; rfl
      rw [hconst h, tw_par t hN E k N (Nat.le_refl N) i x]
      have hex : ∃ r < N, cycShift hN r i = k := by
        refine ⟨(k.val + N - i.val) % N, Nat.mod_lt _ hN, ?_⟩
        apply Fin.ext
        rw [cycShift_val]
        have hi := i.isLt
        have hk := k.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : i.val + (k.val + N - i.val) = k.val + 1 * N := by omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      rw [if_pos hex]
  }, rfl, fun _ _ => rfl⟩

end OMA.Sol_mo_72815

theorem OMA.solution : type_of% @OMA.S_mo_72815.main := by
  intro R t N hN
  refine ⟨?_, OMA.Sol_mo_72815.part2_pullback R t N hN, OMA.Sol_mo_72815.part3_twist R t N hN⟩
  refine ⟨OMA.Sol_mo_72815.F_obj, OMA.Sol_mo_72815.G_obj,
    @OMA.Sol_mo_72815.F_hom R t N hN, @OMA.Sol_mo_72815.G_hom R t N hN, ?_⟩
  refine ⟨OMA.Sol_mo_72815.G_F_obj, OMA.Sol_mo_72815.F_G_obj,
    fun P => OMA.Sol_mo_72815.orbHom_ext (fun _ => rfl),
    fun g f => OMA.Sol_mo_72815.orbHom_ext (fun _ => rfl),
    fun A => OMA.Sol_mo_72815.parHom_ext (fun _ => rfl),
    fun g f => OMA.Sol_mo_72815.parHom_ext (fun _ => rfl),
    fun P Q f₁ f₂ h => OMA.Sol_mo_72815.parHom_ext (fun i => by
      have := congrArg (fun φ => (φ.comp i).toFun) h
      exact this),
    OMA.Sol_mo_72815.F_hom_full⟩
