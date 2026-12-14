import OMAStatements.S_mo_348267
import Mathlib

open OMA.S_mo_348267
namespace Aux348

lemma sumL (l : List ℕ) : listSum l = l.sum := by
  induction l <;> simp_all [listSum]

def col (l : List ℕ) (j : ℕ) := l.countP (fun x => j+1 ≤ x)
def tri (x : ℕ) := x * (x-1) / 2

lemma triS (x : ℕ) : tri (x+1) = tri x + x := by
  cases x with
  | zero => rfl
  | succ x =>
    simp only [tri, Nat.add_sub_cancel]
    have : (x+1+1)*(x+1) = (x+1)*x + 2*(x+1) := by ring
    omega

lemma cols (l : List ℕ) (m : ℕ) :
    listSum ((partConjAux l m).map tri) = ∑ j ∈ Finset.range m, tri (col l j) := by
  simp only [sumL]
  induction m <;> simp_all [partConjAux, Finset.sum_range_succ, col]

lemma bound (l : List ℕ) {x : ℕ} (h : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [listMax]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

lemma wide (l : List ℕ) (m : ℕ) (h : listMax l ≤ m) :
    dimBGL l = ∑ j ∈ Finset.range m, tri (col l j) := by
  change listSum ((partConjAux l (listMax l)).map tri) = _
  rw [cols]
  apply Finset.sum_subset (Finset.range_mono h)
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  have z : col l j = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    have := bound l hx
    simp
    omega
  rw [z]
  rfl

lemma area (l : List ℕ) (m : ℕ) (h : listMax l ≤ m) :
    ∑ j ∈ Finset.range m, col l j = listSum l := by
  induction l with
  | nil => simp [col, listSum]
  | cons x l ih =>
    rw [listMax, max_le_iff] at h
    have e : ∀ j, col (x::l) j = (if j < x then 1 else 0) + col l j := by
      intro j
      simp [col, List.countP_cons, add_comm]
    simp_rw [e]
    rw [Finset.sum_add_distrib, ih h.2, listSum, ← Finset.sum_filter]
    have he : (Finset.range m).filter (· < x) = Finset.range x := by
      ext i
      simp
      omega
    simp [he]

lemma offset (l : List ℕ) (i : ℕ) :
    aGLAux (i+1) l = aGLAux i l + listSum l := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    rw [aGLAux, aGLAux, ih (i+1), listSum]
    ring

lemma pTail {x : ℕ} {l : List ℕ} (h : IsPartition (x::l)) :
    IsPartition l ∧ listMax l ≤ x := by
  induction l generalizing x with
  | nil => simp [IsPartition, listMax]
  | cons y l ih =>
    rw [IsPartition] at h
    exact ⟨h.2.2, max_le h.1 ((ih h.2.2).2.trans h.1)⟩

lemma dim (l : List ℕ) (h : IsPartition l) : dimBGL l = aGL l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨p,b⟩ := pTail h
    have E : dimBGL (x::l) = dimBGL l + listSum l := by
      rw [wide _ x (by simpa [listMax] using b), wide l x b, ← area l x b, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j+1 ≤ x := Finset.mem_range.mp hj
      simp [col, Nat.succ_le_iff.mp hj', triS]
    rw [E, ih p, aGL, aGL, aGLAux, offset l 0, zero_mul, zero_add]

lemma both (l t : List ℕ) (i : ℕ) :
    listSum (partAdd l t) = listSum l + listSum t ∧
    aGLAux i (partAdd l t) = aGLAux i l + aGLAux i t := by
  induction l generalizing t i with
  | nil => simp [partAdd, listSum, aGLAux]
  | cons x l ih =>
    cases t with
    | nil => simp [partAdd, listSum, aGLAux]
    | cons y t =>
      simp only [partAdd, listSum, aGLAux, (ih t (i+1)).1, (ih t (i+1)).2]
      constructor <;> ring

lemma scale (l : List ℕ) (d i : ℕ) :
    listSum (partScale d l) = d * listSum l ∧
    aGLAux i (partScale d l) = d * aGLAux i l := by
  unfold partScale
  induction l generalizing i with
  | nil => simp [listSum, aGLAux]
  | cons x l ih =>
    simp only [List.map_cons, listSum, aGLAux, (ih (i+1)).1, (ih (i+1)).2]
    constructor <;> ring

lemma param (P : GLParam) :
    listSum (glUnipSupport P) = paramRank P ∧ aGL (glUnipSupport P) = paramUnipA P := by
  induction P with
  | nil => constructor <;> rfl
  | cons a t ih =>
    obtain ⟨d,l⟩ := a
    rw [glUnipSupport, paramRank, paramUnipA, (both _ _ 0).1, (scale l d 0).1, ih.1]
    exact ⟨rfl, ((both _ _ 0).2.trans (congrArg₂ Nat.add (scale l d 0).2 ih.2))⟩

lemma degree (n q : ℕ) (_hq : 1 ≤ q) (ho : q % 2 = 1) :
    2 * (q ^ n - 1) * ((q ^ n + 1) / 2) = q ^ (2 * n) - 1 ∧
    2 * (q ^ n + 1) * ((q ^ n - 1) / 2) = q ^ (2 * n) - 1 := by
  have hh : q ^ n % 2 = 1 := by rw [Nat.pow_mod, ho, one_pow]; rfl
  rw [mul_comm 2 n, pow_mul]
  generalize q^n = x at *
  have e : (x-1)*(x+1) = x^2-1 := by
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    exact Nat.eq_sub_of_add_eq (by ring)
  rw [← e, mul_comm 2 (x-1), mul_assoc, show 2*((x+1)/2) = x+1 by omega,
    mul_comm 2 (x+1), mul_assoc, show 2*((x-1)/2) = x-1 by omega, mul_comm (x+1)]
  exact ⟨rfl,rfl⟩

lemma ins (x : ℕ) (l : List ℕ) : (insertAsc x l).Perm (x::l) := by
  induction l with
  | nil => exact .refl _
  | cons y l ih =>
    rw [insertAsc]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

lemma perm (l : List ℕ) : (sortAsc l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact (ins x _).trans (ih.cons x)

lemma ordIns (x : ℕ) (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    (insertAsc x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertAsc]
  | cons y l ih =>
    rw [insertAsc]
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    split
    next hx => exact List.pairwise_cons.mpr ⟨by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hx
      · exact hx.trans (a z hz), h⟩
    next hx =>
      refine List.pairwise_cons.mpr ⟨?_,ih b⟩
      intro z hz
      rcases List.mem_cons.mp ((ins x l).mem_iff.mp hz) with rfl|hz
      · omega
      · exact a z hz

lemma ord (l : List ℕ) : (sortAsc l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact ordIns _ _ ih

lemma strict (l : List ℕ) : IsStrictInc l ↔ l.Pairwise (· < ·) := by
  induction l with
  | nil => simp [IsStrictInc]
  | cons x l ih =>
    cases l with
    | nil => simp [IsStrictInc]
    | cons y t =>
      rw [IsStrictInc, ih]
      conv_rhs => rw [List.pairwise_cons]
      constructor
      · rintro ⟨a,b⟩
        refine ⟨?_, b⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact a
        · exact a.trans ((List.pairwise_cons.mp b).1 z hz)
      · exact fun h => ⟨h.1 _ (by simp), h.2⟩

lemma slen (S : SymB) (v : IsValidSymB S) :
    S.top.length + S.bot.length = 2*((S.top.length + S.bot.length - 1)/2)+1 := by
  unfold IsValidSymB at v
  omega

lemma fam (S T : SymB) (h : SameFamily S T) :
    S.top.length + S.bot.length = T.top.length + T.bot.length ∧
    listSum S.top + listSum S.bot = listSum T.top + listSum T.bot := by
  have p := (perm (S.top ++ S.bot)).symm.trans (h.symm ▸ perm (T.top ++ T.bot) :
    (sortAsc (S.top ++ S.bot)).Perm (T.top ++ T.bot))
  simpa [sumL] using And.intro p.length_eq p.sum_eq

lemma fa (S T : SymB) (h : SameFamily S T) : symA S = symA T := by
  unfold symA
  rw [(fam S T h).1, show sortAsc (S.top ++ S.bot) = _ from h]

lemma plus (l : List ℕ) : listSum (l.map (· + 1)) = listSum l + l.length := by
  induction l <;> simp_all [listSum]; omega

lemma pplus (l : List ℕ) :
    2 * pairMinSum (l.map (· + 1)) + l.length =
      2 * pairMinSum l + l.length*l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : (l.map (· + 1)).map (fun y => min (x+1) y) =
        (l.map (fun y => min x y)).map (· + 1) := by
      simp only [List.map_map]
      congr 1
      funext y
      simp [min_add_add_right]
    rw [List.map_cons, pairMinSum, e, plus, List.length_map, pairMinSum, List.length_cons]
    nlinarith

lemma zeroP (l : List ℕ) : pairMinSum (0::l) = pairMinSum l := by
  have z : listSum (l.map (fun y => min 0 y)) = 0 := by
    induction l <;> simp_all [listSum]
  rw [pairMinSum, z, zero_add]

lemma ss (a b : List ℕ) :
    sortAsc ((0 :: a.map (· + 1)) ++ (0 :: b.map (· + 1))) =
    0 :: 0 :: (sortAsc (a ++ b)).map (· + 1) := by
  apply List.Perm.eq_of_pairwise' (ord _)
  · simp [List.pairwise_map, ord]
  · apply (perm _).trans
    apply List.Perm.cons
    apply List.perm_middle.trans
    apply List.Perm.cons
    rw [← List.map_append]
    exact (perm _).symm.map _

lemma shift (S : SymB) (v : IsValidSymB S) :
    IsValidSymB (symShift S) ∧ symRank (symShift S) = symRank S ∧
    symA (symShift S) = symA S := by
  have h := slen S v
  let k := (S.top.length + S.bot.length - 1)/2
  have hk : S.top.length + S.bot.length = 2*k+1 := h
  have e : (S.top.length + 1 + (S.bot.length + 1) - 1)/2 = k+1 := by omega
  refine ⟨?_,?_,?_⟩
  · simp only [IsValidSymB, strict] at v
    simp [IsValidSymB, symShift, strict, List.pairwise_map, v.1, v.2.1, v.2.2.1, v.2.2.2]
  · simp only [symRank, symShift, List.length_cons, List.length_map, listSum, zero_add, plus, e]
    change _ = _ - k*k
    rw [show (k+1)*(k+1) = k*k + (S.top.length + S.bot.length) by rw [hk]; ring]
    omega
  · let l := sortAsc (S.top ++ S.bot)
    have hl : l.length = 2*k+1 := (perm _).length_eq.trans (by rw [List.length_append, hk])
    have pp := pplus l
    rw [hl] at pp
    have pe : pairMinSum (l.map (· + 1)) = pairMinSum l + k*(2*k+1) := by nlinarith
    simp only [symA, symShift, List.length_cons, List.length_map, e, ss, zeroP]
    change pairMinSum (l.map (· + 1)) - basePairMinSum (k+1) = pairMinSum l - basePairMinSum k
    rw [pe, basePairMinSum, Nat.add_sub_add_right]

lemma splitP (l : List ℕ) : (evenElems l ++ oddElems l).Perm l := by
  induction l using evenElems.induct with
  | case1 => exact .refl _
  | case2 x => exact .refl _
  | case3 x y l ih =>
    rw [evenElems, oddElems, List.cons_append]
    exact .cons _ (List.perm_middle.trans (.cons _ ih))

lemma ev (l : List ℕ) (h : l.Pairwise (· ≤ ·)) (c : ∀ x, l.count x ≤ 2) :
    IsStrictInc (evenElems l) := by
  induction l using evenElems.induct with
  | case1 => trivial
  | case2 x => trivial
  | case3 x y l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    obtain ⟨d,f⟩ := List.pairwise_cons.mp b
    have t := ih f (by
      intro z
      specialize c z
      simp only [List.count_cons] at c
      omega)
    rw [evenElems]
    cases l with
    | nil => trivial
    | cons z l =>
      have xy := a y (by simp)
      have yz := d z (by simp)
      have xz : x < z := by
        by_contra hn
        have ey : y = x := by omega
        have ez : z = x := by omega
        subst y z
        specialize c x
        simp at c
      cases l <;> rw [evenElems] <;> exact ⟨xz,t⟩

lemma tailOdd (l : List ℕ) : oddElems l = evenElems l.tail := by
  induction l using evenElems.induct with
  | case1 => rfl
  | case2 x => rfl
  | case3 x y l ih =>
    cases l with
    | nil => rfl
    | cons z l => rw [oddElems, List.tail_cons, evenElems, ih]; rfl

lemma od (l : List ℕ) (h : l.Pairwise (· ≤ ·)) (c : ∀ x, l.count x ≤ 2) :
    IsStrictInc (oddElems l) := by
  rw [tailOdd]
  cases l with
  | nil => trivial
  | cons x l =>
    rw [List.tail_cons]
    apply ev _ (List.pairwise_cons.mp h).2
    intro z
    specialize c z
    rw [List.count_cons] at c
    omega

lemma inter (l : List ℕ) (h : l.Pairwise (· ≤ ·)) (p : l.length % 2 = 1) :
    (evenElems l).length = (oddElems l).length + 1 ∧
    IsInterleaved (evenElems l) (oddElems l) := by
  induction l using evenElems.induct with
  | case1 => simp at p
  | case2 x => exact ⟨rfl,trivial⟩
  | case3 x y l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    obtain ⟨d,f⟩ := List.pairwise_cons.mp b
    simp only [List.length_cons] at p
    obtain ⟨len,hi⟩ := ih f (by omega)
    rw [evenElems, oddElems]
    refine ⟨by simp [len], ?_⟩
    cases l with
    | nil => simp at p
    | cons z l =>
      have xy := a y (by simp)
      have yz := d z (by simp)
      cases l <;> rw [evenElems, IsInterleaved] <;> exact ⟨xy,yz,hi⟩

lemma spec (S : SymB) (v : IsValidSymB S) :
    IsSpecialSymB (specializeSym S) ∧ SameFamily S (specializeSym S) ∧
    symRank (specializeSym S) = symRank S ∧ symA (specializeSym S) = symA S := by
  let l := sortAsc (S.top ++ S.bot)
  have pl : l.Perm (S.top ++ S.bot) := perm _
  have famS : SameFamily S (specializeSym S) := by
    change l = sortAsc (evenElems l ++ oddElems l)
    exact List.Perm.eq_of_pairwise' (ord _) (ord _) ((perm _).trans (splitP l)).symm
  have H := fam _ _ famS
  refine ⟨?_, famS, ?_, (fa _ _ famS).symm⟩
  · have c : ∀ x, l.count x ≤ 2 := by
      intro x
      rw [pl.count_eq, List.count_append]
      have one (t : List ℕ) (ht : IsStrictInc t) : t.count x ≤ 1 :=
        List.nodup_iff_count_le_one.mp (((strict t).mp ht).imp (fun h => ne_of_lt h)) x
      exact Nat.add_le_add (one _ v.1) (one _ v.2.1)
    have p : l.length % 2 = 1 := by
      rw [pl.length_eq, List.length_append, slen S v]
      omega
    obtain ⟨len,i⟩ := inter l (ord _) p
    refine ⟨⟨ev l (ord _) c, od l (ord _) c, ?_, ?_⟩, len, i⟩
    · exact len.symm ▸ Nat.lt_succ_self _
    · change ((evenElems l).length - (oddElems l).length) % 2 = 1
      omega
  · unfold symRank
    rw [H.1, H.2]

open Matrix
variable {n k r : ℕ}

lemma fs (f : Fin n → ℤ) : finSum n f = ∑ i, f i := by
  unfold finSum
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ih]

def M (A : RectMat n k) : Matrix (Fin n) (Fin k) ℤ := Matrix.of A

lemma eqM (A B : RectMat n k) : matEq A B ↔ M A = M B :=
  ⟨fun h => Matrix.ext h, fun h i j => congrArg (fun X => X i j) h⟩

lemma mulM (A : RectMat n k) (B : RectMat k r) :
    M (matMul A B) = M A * M B := by
  ext i j
  exact fs (fun a => A i a * B a j)

lemma idM : M (matId n) = 1 := by
  ext i j
  simp [M, matId, Matrix.one_apply]

def e (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2*n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

def D (A : Mat (2*n)) := (M A).submatrix (e n) (e n)

lemma eqD (A B : Mat (2*n)) : matEq A B ↔ D A = D B := by
  rw [eqM]
  constructor
  · exact fun h => congrArg (fun X => X.submatrix (e n) (e n)) h
  · intro h
    ext i j
    obtain ⟨i,rfl⟩ := (e n).surjective i
    obtain ⟨j,rfl⟩ := (e n).surjective j
    exact congrArg (fun X => X i j) h

lemma mulD (A B : Mat (2*n)) : D (matMul A B) = D A * D B := by
  unfold D
  rw [mulM]
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply]
  exact ((e n).sum_comp (fun a => M A (e n i) a * M B a (e n j))).symm

lemma ei (i : Fin n) : (e n (.inl i)).val = i.val := rfl
lemma ej (i : Fin n) : (e n (.inr i)).val = n + i.val := rfl

lemma uni (B : Mat n) : D (siegelUnip B) = fromBlocks 1 (M B) 0 1 := by
  ext (i|i) (j|j) <;>
    simp [D, M, siegelUnip, ei, ej, Matrix.one_apply, Nat.not_le_of_lt, i.isLt, j.isLt]

lemma form (n : ℕ) : D (sympForm n) = fromBlocks 0 1 (-1) 0 := by
  ext (i|i) (j|j) <;>
    simp [D, M, sympForm, ei, ej, Matrix.one_apply, i.isLt, j.isLt, Fin.ext_iff] <;>
    split_ifs <;> first | rfl | omega

lemma levi (g h : Mat n) : D (siegelLevi g h) = fromBlocks (M g) 0 0 (M h)ᵀ := by
  ext (i|i) (j|j) <;>
    simp [D, M, siegelLevi, ei, ej, i.isLt, j.isLt]

lemma tr (A : RectMat n k) : M (matTrans A) = (M A)ᵀ := rfl
lemma trD (A : Mat (2*n)) : D (matTrans A) = (D A)ᵀ := rfl

lemma sym (B : Mat n) : IsSymMat B ↔
    matEq (matMul (matTrans (siegelUnip B)) (matMul (sympForm n) (siegelUnip B))) (sympForm n) := by
  rw [IsSymMat, eqM, tr, eqD, mulD, mulD, trD, uni, form]
  simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, ← sub_eq_add_neg, sub_eq_zero]

lemma law (A B : Mat n) :
    matEq (matMul (siegelUnip A) (siegelUnip B)) (siegelUnip (matAdd A B)) := by
  rw [eqD, mulD, uni, uni, uni]
  simp [fromBlocks_multiply, add_comm (M B) (M A)]
  rfl

lemma conjL (g h B : Mat n) (H : matEq (matMul g h) (matId n)) :
    matEq (matMul (siegelLevi g h) (matMul (siegelUnip B) (siegelLevi h g)))
      (siegelUnip (matMul g (matMul B (matTrans g)))) := by
  rw [eqM, mulM, idM] at H
  rw [eqD, mulD, mulD, levi, levi, uni, uni, mulM, mulM, tr]
  simp [fromBlocks_multiply, H, ← Matrix.transpose_mul]

lemma gram (X : RectMat n k) :
    IsSymMat (gramMat X) ∧ HasRankLe (gramMat X) k ∧ HasRankLe (gramMat X) n := by
  refine ⟨?_, ⟨X, matTrans X, fun _ _ => rfl⟩, ⟨matId n, gramMat X, ?_⟩⟩
  · simp [IsSymMat, eqM, tr, gramMat, mulM]
  · rw [eqM, mulM, idM, one_mul]

lemma tight (h : k ≤ n) (hr : r < k) :
    ¬ HasRankLe (gramMat (stdRankWitness n k)) r := by
  rintro ⟨U,V,H⟩
  let f := Fin.castLE h
  have E : (1 : Matrix (Fin k) (Fin k) ℤ) =
      (M U).submatrix f id * (M V).submatrix id f := by
    ext i j
    specialize H (f i) (f j)
    simp [gramMat, matMul, matTrans, stdRankWitness, f, fs, ← Fin.ext_iff] at H
    simpa [Matrix.mul_apply, M, Matrix.one_apply, f] using H
  have L := (Matrix.rank_mul_le_left ((M U).submatrix f id) ((M V).submatrix id f)).trans
    (Matrix.rank_le_card_width _)
  rw [← E, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at L
  exact hr.not_ge L

def partDec : (l : List ℕ) → Decidable (IsPartition l)
  | [] => isTrue trivial
  | [x] => inferInstanceAs (Decidable (0 < x))
  | x::y::l => by
    rw [IsPartition]
    letI := partDec (y::l)
    infer_instance

lemma finiteSp (n : ℕ) (l : List ℕ) : IsSpPartition n l ↔
    IsPartition l ∧ listSum l = 2*n ∧
    ∀ x ∈ l, x % 2 = 1 → listCount x l % 2 = 0 := by
  refine ⟨fun h => ⟨h.1,h.2.1,fun x _ => h.2.2 x⟩, ?_⟩
  rintro ⟨p,s,c⟩
  refine ⟨p,s,fun x hx => ?_⟩
  by_cases h : x ∈ l
  · exact c x h hx
  · have z : listCount x l = 0 := by
      clear p s c
      induction l with
      | nil => rfl
      | cons y l ih =>
        simp at h
        simp [listCount, ih h.2, Ne.symm h.1]
    rw [z]

end Aux348

open Aux348

local instance (l : List ℕ) : Decidable (IsPartition l) := partDec l

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_348267.main := by
  refine ⟨shift, fa, spec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => sym, fun _ => law,
    fun _ => conjL, fun _ _ => gram, fun _ _ _ => tight, dim,
    fun l t => (both l t 0).2, param, ?_, degree⟩
  · intro S T h
    have e : specializeSym S = specializeSym T := by
      unfold specializeSym
      unfold SameFamily at h
      rw [h]
    unfold symToSpUnipSupport
    rw [e]
  rotate_left 6
  · intro l t
    have h : l.headD 0 ≤ listSum l := by cases l <;> simp [listSum]
    simp [glLevel, glBlockTrueLevel, paramRank, maxDeg1Head, unipTrueLevel] at h ⊢
    omega
  all_goals
    simp only [sp1SpecialSymbols, sp2AllUnipSymbols, sp2SpecialSymbols,
      sp3AllUnipSymbols, sp3SpecialSymbols, sp4SpecialSymbols, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true, IsSpecialSymB,
      IsValidSymB, IsStrictInc, IsInterleaved, finiteSp]
    repeat' apply And.intro
    all_goals decide +kernel
