import OMAStatements.S_mo_142539
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_142539

namespace MooreProof

local instance carrierGroup (G : AbGroup) : AddCommGroup G.Carrier :=
  letI : Add G.Carrier := ⟨G.add⟩
  letI : Zero G.Carrier := ⟨G.zero⟩
  letI : Neg G.Carrier := ⟨G.neg⟩
  { AddGroup.ofLeftAxioms G.add_assoc G.zero_add G.neg_add_cancel with
    add_comm := G.add_comm }

private lemma signAdd (G : AbGroup) (i : ℕ) (x y : G.Carrier) :
    altSign G i (G.add x y) = G.add (altSign G i x) (altSign G i y) := by
  unfold altSign
  split
  · rfl
  · exact neg_add x y

private lemma signNext (G : AbGroup) (i : ℕ) (x : G.Carrier) :
    altSign G (i+1) x = -altSign G i x := by
  unfold altSign
  split <;> split
  · omega
  · exact (neg_neg x).symm
  · rfl
  · omega

private lemma sumEq (G : AbGroup) (n : ℕ) (f : Fin n → G.Carrier) :
    finSum G n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum, show G.zero = (0 : G.Carrier) from rfl]
  | succ n ih =>
    rw [finSum, ih, Fin.sum_univ_castSucc]
    rfl

private lemma mapAlt {G H : AbGroup} (φ : G.Carrier → H.Carrier)
    (h : ∀ x y, φ (G.add x y) = H.add (φ x) (φ y)) (n : ℕ) (f : Fin n → G.Carrier) :
    φ (altSum G n f) = altSum H n (fun i => φ (f i)) := by
  let F : G.Carrier →+ H.Carrier := AddMonoidHom.mk' φ h
  unfold altSum
  rw [sumEq, sumEq]
  change F _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold altSign
  split
  · rfl
  · exact map_neg F _

private lemma altAdd (G : AbGroup) (n : ℕ) (f g : Fin n → G.Carrier) :
    altSum G n (fun i => G.add (f i) (g i)) = G.add (altSum G n f) (altSum G n g) := by
  unfold altSum
  simp only [sumEq, signAdd]
  exact Finset.sum_add_distrib

private lemma altZero (G : AbGroup) (n : ℕ) (f : Fin n → G.Carrier)
    (h : ∀ i, f i = G.zero) : altSum G n f = G.zero := by
  unfold altSum
  rw [sumEq]
  apply Finset.sum_eq_zero
  intro i _
  rw [h, altSign]
  split
  · rfl
  · exact neg_zero

private lemma adjacent (G : AbGroup) (n : ℕ) (f : Fin (n+2) → G.Carrier) (j : Fin (n+1))
    (h : ∀ i, i.val ≠ j.val → i.val ≠ j.val+1 → f i = G.zero)
    (e : f j.castSucc = f j.succ) : altSum G (n+2) f = G.zero := by
  unfold altSum
  rw [sumEq, ← Finset.sum_subset (Finset.subset_univ {j.castSucc, j.succ})]
  · have ne : j.castSucc ≠ j.succ := by
      intro eq
      have he : j.val = j.val + 1 := congrArg Fin.val eq
      omega
    rw [Finset.sum_pair ne, Fin.val_castSucc, Fin.val_succ, e, signNext]
    exact add_neg_cancel _
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [h i (fun v => hi.1 (Fin.ext v)) (fun v => hi.2 (Fin.ext v)), altSign]
    split
    · rfl
    · exact neg_zero

private lemma altLast (G : AbGroup) (n : ℕ) (f : Fin (n+1) → G.Carrier) :
    altSum G (n+1) f =
      G.add (altSum G n (fun i => f i.castSucc)) (altSign G n (f (Fin.last n))) := rfl

private lemma doubleAlt (G : AbGroup) (n : ℕ) (F : Fin (n+1) → Fin n → G.Carrier)
    (h : ∀ i j : Fin n, i.val ≤ j.val → F j.succ i = F i.castSucc j) :
    altSum G (n+1) (fun p => altSum G n (F p)) = G.zero := by
  induction n with
  | zero => exact altZero G 1 _ (fun _ => rfl)
  | succ n ih =>
    rw [altLast]
    have step := ih (fun i j => F i.castSucc j.castSucc)
      (fun i j hij => h i.castSucc j.castSucc hij)
    have edge : (fun i : Fin (n+1) => F i.castSucc (Fin.last n)) = F (Fin.last (n+1)) :=
      funext fun i => (h i (Fin.last n) (Nat.le_of_lt_succ i.isLt)).symm
    have splitSum : ∀ p : Fin (n+1), altSum G (n+1) (F p.castSucc) =
        G.add (altSum G n (fun q => F p.castSucc q.castSucc))
          (altSign G n (F (Fin.last (n+1)) p)) := by
      intro p
      rw [altLast, ← edge]
    simp only [splitSum]
    rw [altAdd, step, G.zero_add, signNext, mapAlt (altSign G n) (signAdd G n)]
    exact add_neg_cancel _

private lemma deltaExt {k m : ℕ} {a b : DeltaHom k m} (h : ∀ i, a.fn i = b.fn i) :
    a = b := by
  cases a
  cases b
  simp only [DeltaHom.mk.injEq]
  exact funext h

private lemma faceVal (n : ℕ) (i : Fin (n+2)) (x : Fin (n+1)) :
    ((coface n i).fn x).val = if x.val < i.val then x.val else x.val+1 := by
  dsimp [coface]
  split <;> rfl

private lemma genVal (n : ℕ) (j : Fin (n+1)) (x : Fin (n+2)) :
    ((codegen n j).fn x).val = if x.val ≤ j.val then x.val else x.val-1 := by
  dsimp [codegen]
  split <;> rfl

private lemma faces (n : ℕ) (i j : Fin (n+2)) (h : i.val ≤ j.val) :
    DeltaHom.comp (coface (n+1) j.succ) (coface n i) =
    DeltaHom.comp (coface (n+1) i.castSucc) (coface n j) := by
  apply deltaExt
  intro x
  apply Fin.ext
  simp only [DeltaHom.comp, faceVal, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

private lemma collapses (n : ℕ) (j : Fin (n+1)) : IsDegenerate (codegen n j) := by
  refine ⟨j, Fin.ext ?_⟩
  simp only [genVal]
  split_ifs <;> omega

private lemma factor {n m : ℕ} (a : DeltaHom (n+1) m) (ha : IsDegenerate a) :
    ∃ (j : Fin (n+1)) (b : DeltaHom n m), a = DeltaHom.comp b (codegen n j) := by
  obtain ⟨j, hj⟩ := ha
  refine ⟨j, DeltaHom.comp a (coface n j.castSucc), deltaExt ?_⟩
  intro x
  change a.fn x = a.fn ((coface n j.castSucc).fn ((codegen n j).fn x))
  by_cases e : x.val = j.val
  · have ex : x = j.castSucc := Fin.ext e
    have ey : (coface n j.castSucc).fn ((codegen n j).fn x) = j.succ := by
      apply Fin.ext
      simp only [faceVal, genVal, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    rw [ey, ex]
    exact hj
  · apply congrArg a.fn
    apply Fin.ext
    simp only [faceVal, genVal, Fin.val_castSucc]
    split_ifs <;> omega

private lemma otherFace (n : ℕ) (j : Fin (n+1)) (i : Fin (n+2))
    (h : i.val ≠ j.val) (h' : i.val ≠ j.val+1) :
    IsDegenerate (DeltaHom.comp (codegen n j) (coface n i)) := by
  by_cases lt : i.val < j.val
  · refine ⟨⟨j.val-1, by omega⟩, Fin.ext ?_⟩
    simp only [DeltaHom.comp, genVal, faceVal]
    split_ifs <;> omega
  · refine ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
    simp only [DeltaHom.comp, genVal, faceVal]
    split_ifs <;> omega

private lemma sameFace (n : ℕ) (j : Fin (n+1)) :
    DeltaHom.comp (codegen n j) (coface n j.castSucc) =
    DeltaHom.comp (codegen n j) (coface n j.succ) := by
  apply deltaExt
  intro x
  apply Fin.ext
  simp only [DeltaHom.comp, genVal, faceVal, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

private lemma vanish (A : CosimplicialAb) {k : ℕ} {a : (A.obj k).Carrier}
    (ha : IsNormalisedCochain A k a) {m : ℕ} (α : DeltaHom k m) (h : IsDegenerate α) :
    A.map α a = (A.obj m).zero := by
  cases k with
  | zero => exact Fin.elim0 h.choose
  | succ k =>
    obtain ⟨j, β, rfl⟩ := factor α h
    rw [A.map_comp, ha j, A.map_zero]

private lemma preserves (A : CosimplicialAb) (k : ℕ) (a : (A.obj k).Carrier)
    (ha : IsNormalisedCochain A k a) :
    IsNormalisedCochain A (k+1) (cochainDiff A k a) := by
  intro j
  unfold cochainDiff
  rw [mapAlt _ (A.map_add (codegen k j))]
  apply adjacent _ _ _ j
  · intro i h h'
    rw [← A.map_comp]
    exact vanish A ha _ (otherFace k j i h h')
  · rw [← A.map_comp, ← A.map_comp, sameFace]

private lemma square (A : CosimplicialAb) (k : ℕ) (a : (A.obj k).Carrier) :
    cochainDiff A (k+1) (cochainDiff A k a) = (A.obj (k+2)).zero := by
  unfold cochainDiff
  simp only [mapAlt _ (A.map_add _)]
  apply doubleAlt
  intro i j h
  rw [← A.map_comp, ← A.map_comp, faces k i j h]

private def toN (A : CosimplicialAb) (k : ℕ) (Φ : TotCochain A k) : NormCochain A k :=
  ⟨Φ.eval k (DeltaHom.id k), by
    cases k with
    | zero => trivial
    | succ k =>
      intro j
      rw [← Φ.natural]
      exact Φ.vanish_degen _ (codegen k j) (collapses k j)⟩

private def fromN (A : CosimplicialAb) (k : ℕ) (a : NormCochain A k) : TotCochain A k where
  eval _ α := A.map α a.val
  vanish_degen _ α h := vanish A a.property α h
  natural γ α := A.map_comp γ α a.val

private lemma recover (A : CosimplicialAb) (k : ℕ) (Φ : TotCochain A k) :
    fromN A k (toN A k Φ) = Φ := by
  cases Φ with
  | mk f v nat =>
    simp only [fromN, toN, TotCochain.mk.injEq]
    funext m α
    exact (nat α (DeltaHom.id k)).symm

private lemma diffEval (A : CosimplicialAb) {k : ℕ} (Φ : TotCochain A k)
    (m : ℕ) (α : DeltaHom (k+1) m) :
    totDiffEval A Φ m α = A.map α (cochainDiff A k (toN A k Φ).val) := by
  unfold totDiffEval cochainDiff
  rw [mapAlt _ (A.map_add α)]
  apply congrArg (altSum _ _)
  funext i
  rw [Φ.natural]
  exact congrArg (A.map α) (Φ.natural (coface k i) (DeltaHom.id k))

private def row (M : CosimpSimpAb) (q : ℕ) : CosimplicialAb where
  obj p := M.obj p q
  map α x := M.cmap α x
  map_zero α := M.cmap_zero α
  map_add α := M.cmap_add α
  map_id p := M.cmap_id p q
  map_comp γ α := M.cmap_comp γ α

private lemma horizontal (M : CosimpSimpAb) (p q : ℕ) (x : (M.obj p q).Carrier) :
    IsHorizNorm M p q x ↔ IsNormalisedCochain (row M q) p x := by
  cases p <;> rfl

private lemma commute (M : CosimpSimpAb) (p : ℕ) {q r : ℕ} (β : DeltaHom r q)
    (x : (M.obj p q).Carrier) :
    hDiff M p r (M.smap β x) = M.smap β (hDiff M p q x) := by
  unfold hDiff
  rw [mapAlt _ (M.smap_add (p := p+1) β)]
  exact congrArg (altSum _ _) (funext fun i => M.cmap_smap (coface p i) β x)

private lemma hVert (M : CosimpSimpAb) (p q : ℕ) (x : (M.obj p q).Carrier)
    (h : IsVertNorm M p q x) : IsVertNorm M (p+1) q (hDiff M p q x) := by
  cases q with
  | zero => trivial
  | succ q =>
    intro i
    rw [← commute, h i]
    exact altZero _ _ _ (fun j => M.cmap_zero (coface p j))

private lemma vHoriz (M : CosimpSimpAb) (p q : ℕ) (x : (M.obj p (q+1)).Carrier)
    (h : IsHorizNorm M p (q+1) x) : IsHorizNorm M p q (vDiff M p q x) := by
  cases p with
  | zero => trivial
  | succ p =>
    intro j
    unfold vDiff
    rw [M.cmap_smap, h j, M.smap_zero]

private lemma vFaces (M : CosimpSimpAb) (p q : ℕ) (x : (M.obj p (q+2)).Carrier)
    (h : IsVertNorm M p (q+2) x) (j : Fin (q+2)) :
    M.smap (coface q j) (vDiff M p (q+1) x) = (M.obj p q).zero := by
  unfold vDiff
  have e := faces q ⟨0, Nat.zero_lt_succ (q+1)⟩ j (Nat.zero_le _)
  rw [← M.smap_comp]
  erw [← e, M.smap_comp, h j, M.smap_zero]

private def free (S : Type) : AbGroup where
  Carrier := FreeAbelianGroup S
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel

private lemma universal (S : Type) : IsFreeAbOn S (free S) FreeAbelianGroup.of := by
  intro H f
  refine ⟨FreeAbelianGroup.lift f, map_add _, FreeAbelianGroup.lift_apply_of f, ?_⟩
  intro ψ h e x
  let F : FreeAbelianGroup S →+ H.Carrier := AddMonoidHom.mk' ψ h
  exact FreeAbelianGroup.lift_unique f F e

private def linearize (X : CosimplicialSet) : CosimplicialAb where
  obj n := free (X.obj n)
  map α := FreeAbelianGroup.map (X.map α)
  map_zero α := map_zero (FreeAbelianGroup.map (X.map α))
  map_add α := map_add (FreeAbelianGroup.map (X.map α))
  map_id n x := by
    have e : X.map (DeltaHom.id n) = id := funext (X.map_id n)
    rw [e]
    exact FreeAbelianGroup.map_id_apply x
  map_comp γ α x := by
    have e : X.map (DeltaHom.comp γ α) = X.map γ ∘ X.map α := funext (X.map_comp γ α)
    rw [e]
    exact FreeAbelianGroup.map_comp_apply x

private abbrev vertices : CosimplicialSet where
  obj n := Option (Fin (n+1))
  map α s := s.map α.fn
  map_id _ s := by cases s <;> rfl
  map_comp _ _ s := by cases s <;> rfl

private lemma singleton : ∃ t₀ : TotSet vertices, ∀ t, t = t₀ := by
  refine ⟨⟨fun _ => none, fun _ => rfl⟩, ?_⟩
  rintro ⟨f, h⟩
  have base : f 0 = none := by
    cases e : f 0 with
    | none => rfl
    | some a =>
      have ha : a = (0 : Fin 1) := Fin.ext (show a.val = 0 by omega)
      have he := (h (coface 0 0)).trans (h (coface 0 1)).symm
      rw [e, ha] at he
      exact False.elim (by
        change (some (1 : Fin 2)) = some 0 at he
        exact (by decide : (1 : Fin 2) ≠ 0) (Option.some.inj he))
  simp only [TotSet.mk.injEq]
  funext n
  let α : DeltaHom 0 n := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have e := h α
  rw [base] at e
  exact e.symm

private lemma lowDiff (A : CosimplicialAb) (a : (A.obj 0).Carrier) :
    cochainDiff A 0 a = A.map (coface 0 0) a + -A.map (coface 0 1) a := by
  change (A.obj 1).add ((A.obj 1).add (A.obj 1).zero (A.map (coface 0 0) a))
    ((A.obj 1).neg (A.map (coface 0 1) a)) = _
  rw [(A.obj 1).zero_add]
  rfl

private lemma nonzero : ∃ c : NormCochain (linearize vertices) 1,
    c.val ≠ ((linearize vertices).obj 1).zero := by
  let a : ((linearize vertices).obj 0).Carrier :=
    FreeAbelianGroup.of (some (0 : Fin 1))
  refine ⟨⟨_, preserves (linearize vertices) 0 a (by trivial)⟩, ?_⟩
  change cochainDiff (linearize vertices) 0 a ≠ 0
  rw [lowDiff]
  intro eq
  have e := add_neg_eq_zero.mp eq
  change FreeAbelianGroup.map (vertices.map (coface 0 0)) (FreeAbelianGroup.of (some (0 : Fin 1))) =
    FreeAbelianGroup.map (vertices.map (coface 0 1)) (FreeAbelianGroup.of (some (0 : Fin 1))) at e
  rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply] at e
  have bad := FreeAbelianGroup.of_injective e
  change some (1 : Fin 2) = some 0 at bad
  exact (by decide : (1 : Fin 2) ≠ 0) (Option.some.inj bad)

private lemma cocycle (X : CosimplicialSet) (A : CosimplicialAb)
    (ι : ∀ n, X.obj n → (A.obj n).Carrier)
    (h : ∀ m n (α : DeltaHom m n) x, ι n (X.map α x) = A.map α (ι m x))
    (t : TotSet X) : cochainDiff A 0 (ι 0 (t.val 0)) = (A.obj 1).zero := by
  rw [lowDiff, ← h, ← h, t.natural, t.natural]
  exact add_neg_cancel _

end MooreProof

open MooreProof

theorem OMA.solution : type_of% @OMA.S_mo_142539.main := by
  refine ⟨?_, ?_, cocycle, ?_⟩
  · intro A
    refine ⟨preserves A, square A, ?_, ?_⟩
    · intro k Φ
      constructor
      · intro m α h
        rw [diffEval]
        exact vanish A (preserves A k _ (toN A k Φ).property) α h
      · intro m m' γ α
        rw [diffEval, diffEval, A.map_comp]
    · intro k
      refine ⟨toN A k, fromN A k, recover A k, ?_, fun _ => rfl, ?_, ?_⟩
      · intro a
        exact Subtype.ext (A.map_id k a.val)
      · intro a b ab h m α
        change A.map α ab.val = _
        rw [h, A.map_add]
        rfl
      · intro Φ
        rw [diffEval, A.map_id]
  · intro M
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q
      exact ⟨fun u => ⟨u.val, u.property.2, u.property.1⟩,
        fun v => ⟨v.val, v.property.2, v.property.1⟩,
        fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · intro p q x hh hv
      refine ⟨(horizontal M (p+1) q _).mpr ?_, hVert M p q x hv⟩
      exact preserves (row M q) p x ((horizontal M p q x).mp hh)
    · intro p q x hh hv
      refine ⟨vHoriz M p q x hh, ?_⟩
      cases q with
      | zero => trivial
      | succ q =>
        intro i
        exact vFaces M p q x hv i.succ
    · intro p q x
      exact square (row M q) p x
    · intro p q x hv
      exact vFaces M p q x hv 0
    · intro p q x
      exact commute M p (coface q 0) x
  · refine ⟨vertices, linearize vertices, fun _ => FreeAbelianGroup.of, ?_,
      fun n => universal (vertices.obj n), MooreProof.singleton, nonzero⟩
    intro m n α x
    exact (FreeAbelianGroup.map_of_apply (f := vertices.map α) x).symm
