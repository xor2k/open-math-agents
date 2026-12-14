import OMAStatements.S_mo_100747
import Mathlib

open OMA.S_mo_100747
namespace QuiverProof
variable {n : ℕ} {D : AffineDiagram n}

lemma sums (f : Fin n → ℤ) : intSum f = ∑ i, f i := by
  have aux (k : ℕ) (h : k ≤ n) :
      intSumAux k n h f = ∑ i : Fin k, f (i.castLE h) := by
    induction k with
    | zero => simp [intSumAux]
    | succ k ih => rw [intSumAux, ih, Fin.sum_univ_castSucc]; rfl
  exact aux n le_rfl

def F (c : ℤ) (r : Fin n → Fin n → Bool) (x y : Fin n → ℤ) :=
  c * intSum (fun i => x i * y i) -
    intSum (fun i => intSum (fun j => if r i j then x i * y j else 0))

variable (c : ℤ) (r : Fin n → Fin n → Bool) (x y z : Fin n → ℤ) (a b : ℤ)

lemma left : F c r (fun i => a * x i + b * y i) z =
    a * F c r x z + b * F c r y z := by
  simp only [F, sums, add_mul, mul_assoc, ite_add_zero, ← mul_ite_zero,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma right : F c r z (fun i => a * x i + b * y i) =
    a * F c r z x + b * F c r z y := by
  simp only [F, sums, mul_add, mul_left_comm (z _) a, mul_left_comm (z _) b,
    ite_add_zero, ← mul_ite_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma row (u : Fin n) : F c r (basisVec u) x =
    c * x u - intSum (fun j => if r u j then x j else 0) := by
  have h (i j : Fin n) : (if r i j then basisVec u i * x j else 0) =
      if i = u then (if r i j then x j else 0) else 0 := by
    by_cases e : i = u <;> simp [basisVec, e]
  unfold F
  simp_rw [sums, h]
  rw [Finset.sum_comm]
  simp [basisVec, ite_mul]

lemma symmE (o : Orientation D) :
    eulerForm o x y + eulerForm o y x = cartanForm D x y := by
  unfold eulerForm cartanForm
  simp only [sums, mul_comm (y _) (x _)]
  rw [Finset.sum_comm (f := fun i j => if o.arrow i j then x j * y i else 0)]
  have h (i j : Fin n) : (if o.arrow i j then x i * y j else 0) +
      (if o.arrow j i then x i * y j else 0) =
      if D.adj i j then x i * y j else 0 := by
    have := o.arrow_edge i j
    have := o.arrow_edge j i
    have := o.arrow_orient i j
    have := D.adj_symm i j
    split_ifs <;> grind
  simp_rw [← h, Finset.sum_add_distrib]
  ring

def orient (D : AffineDiagram n) (p : Fin n → ℕ) : Orientation D where
  arrow i j := D.adj i j && decide (p i < p j ∨ p i = p j ∧ i < j)
  arrow_edge := by simp; tauto
  arrow_orient := by
    intro i j h
    have ne : i ≠ j := by rintro rfl; simp [D.adj_irrefl] at h
    simp [← D.adj_symm i j, h]
    omega

lemma symC (D : AffineDiagram n) : cartanForm D x y = cartanForm D y x := by
  let o := orient D (fun _ => 0)
  rw [← symmE x y o, ← symmE y x o, add_comm]

lemma nullC (D : AffineDiagram n) : cartanForm D x (deltaVec D) = 0 := by
  have h (i : Fin n) : intSum (fun j => if D.adj i j then x i * deltaVec D j else 0) =
      2 * (x i * deltaVec D i) := by
    simp only [deltaVec, ← mul_ite_zero, sums, ← Finset.mul_sum]
    rw [← sums, ← D.delta_balanced]
    ring
  unfold cartanForm
  simp_rw [h, sums, ← Finset.mul_sum, sub_self]

lemma unitF (u v : Fin n) : F c r (basisVec u) (basisVec v) =
    c * basisVec v u - (if r u v then 1 else 0) := by
  rw [row, sums]
  have h (j : Fin n) : (if r u j then basisVec v j else 0) =
      if j = v then (if r u j then (1 : ℤ) else 0) else 0 := by
    by_cases e : j = v <;> simp [basisVec, e]
  simp_rw [h]
  simp

lemma diag (D : AffineDiagram n) (u : Fin n) :
    cartanForm D (basisVec u) (basisVec u) = 2 := by
  change F 2 D.adj _ _ = _
  simp [unitF, basisVec, D.adj_irrefl]

lemma emb (D : AffineDiagram n) (v : Fin n) :
    vertexEmbed D v a b = fun i => a * deltaVec D i + (b-a) * basisVec v i := by
  funext i
  unfold vertexEmbed
  ring

lemma ee (o : Orientation D) (v : Fin n) (s t : ℤ) :
    eulerForm o (vertexEmbed D v a b) (vertexEmbed D v s t) =
    (b-a)*(t-s) + eulerForm o (basisVec v) (deltaVec D) * (b*s-a*t) := by
  have h := symmE (basisVec v) (deltaVec D) o
  rw [nullC] at h
  have hd := symmE (deltaVec D) (deltaVec D) o
  rw [nullC] at hd
  have he := symmE (basisVec v) (basisVec v) o
  rw [diag] at he
  have h1 : eulerForm o (basisVec v) (basisVec v) = 1 := by omega
  have h2 : eulerForm o (deltaVec D) (deltaVec D) = 0 := by omega
  have h3 : eulerForm o (deltaVec D) (basisVec v) =
      -eulerForm o (basisVec v) (deltaVec D) := by omega
  have eq (X Y : Fin n → ℤ) : eulerForm o X Y = F 1 o.arrow X Y := by
    simp [F, eulerForm]
  rw [eq]
  rw [emb, emb, left, right, right]
  simp only [← eq]
  rw [h1, h2, h3]
  ring

lemma pair (o : Orientation D) (v : Fin n) :
    eulerForm o (basisVec v) (fun i => deltaVec D i - basisVec v i) =
      D.delta v - outDeltaSum o v - 1 ∧
    eulerForm o (fun i => deltaVec D i - basisVec v i) (basisVec v) =
      outDeltaSum o v - D.delta v - 1 := by
  have h : eulerForm o (basisVec v) (deltaVec D) =
      D.delta v - outDeltaSum o v := by
    simpa [F, eulerForm, deltaVec, outDeltaSum] using row 1 o.arrow (deltaVec D) v
  have p := ee 0 1 o v 1 0
  have q := ee 1 0 o v 0 1
  rw [h] at p q
  unfold vertexEmbed at p q
  simp at p q
  constructor
  · rw [p]; ring
  · rw [q]; ring

lemma criterion (o : Orientation D) (v : Fin n) :
    HasKroneckerEulerPairing o v ↔ outDeltaSum o v = D.delta v - (1 : ℤ) ∨
      outDeltaSum o v = D.delta v + (1 : ℤ) := by
  unfold HasKroneckerEulerPairing
  have ⟨p,q⟩ := pair o v
  dsimp
  omega

lemma leaf (o : Orientation D) (v w : Fin n)
    (h : ∀ u, D.adj v u = true ↔ u = w) :
    outDeltaSum o v = 0 ∨ outDeltaSum o v = 2 * (D.delta v : ℤ) := by
  have eq (u : Fin n) : o.arrow v u = true ↔ D.adj v u = true ∧ o.arrow v w = true := by
    have := o.arrow_edge v u
    rw [h] at this ⊢
    grind
  unfold outDeltaSum
  rw [D.delta_balanced]
  by_cases e : o.arrow v w = true
  · right; simp [eq, e]
  · left; simp [eq, e, sums]

lemma inj (D : AffineDiagram n) (v : Fin n) (s t : ℤ)
    (h : vertexEmbed D v a b = vertexEmbed D v s t) : a = s ∧ b = t := by
  obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
    by_contra! hn
    have e (i : Fin n) : D.adj v i = false := by rw [hn i, D.adj_irrefl]
    have bal := D.delta_balanced v
    simp [e, sums] at bal
    have := D.delta_pos v
    omega
  have l := congrFun h w
  simp [vertexEmbed, basisVec, hw, deltaVec] at l
  have ha : a = s := by have := D.delta_pos w; omega
  subst s
  simpa [vertexEmbed, basisVec] using congrFun h v

def six : AffineDiagram 7 :=
  ⟨adjE6Hat, by decide, by decide, deltaE6Hat, by decide, by decide⟩
def seven : AffineDiagram 8 :=
  ⟨adjE7Hat, by decide, by decide, deltaE7Hat, by decide, by decide⟩
def eight : AffineDiagram 9 :=
  ⟨adjE8Hat, by decide, by decide, deltaE8Hat, by decide, by decide⟩

def good (D : AffineDiagram n) (v w : Fin n) : Prop :=
  D.delta v = 1 ∨ (D.adj v w = true ∧ D.delta v = D.delta w + 1)

lemma possible (v : Fin n) (h : ∃ w, good D v w) :
    ∃ o : Orientation D, HasKroneckerEulerPairing o v := by
  obtain ⟨w, hw⟩ := h
  rcases hw with e | ⟨e, d⟩
  · let o := orient D (fun i => if i = v then 1 else 0)
    refine ⟨o, (criterion o v).mpr (.inl ?_)⟩
    have hh (i : Fin n) : o.arrow v i = false := by
      by_cases hi : i = v <;> simp [o, orient, hi, D.adj_irrefl]
    simp [outDeltaSum, hh, sums, e]
  · have ne : v ≠ w := by rintro rfl; omega
    let o := orient D (fun i => if i = v then 1 else if i = w then 2 else 0)
    refine ⟨o, (criterion o v).mpr (.inl ?_)⟩
    have hh (i : Fin n) : o.arrow v i = true ↔ i = w := by
      by_cases hi : i = v
      · simp [hi, ne, o, orient, D.adj_irrefl]
      by_cases hj : i = w <;> simp [o, orient, hi, hj, ne.symm, e]
    simp [outDeltaSum, hh, sums, d]

lemma sevenPair (o : Orientation seven) :
    (eulerForm o (basisVec 7) (fun i => deltaVec seven i - basisVec 7 i) = -3 ∧
     eulerForm o (fun i => deltaVec seven i - basisVec 7 i) (basisVec 7) = 1) ∨
    (eulerForm o (basisVec 7) (fun i => deltaVec seven i - basisVec 7 i) = 1 ∧
     eulerForm o (fun i => deltaVec seven i - basisVec 7 i) (basisVec 7) = -3) := by
  have ⟨p,q⟩ := pair o 7
  have := leaf o 7 3 (by decide)
  have : seven.delta 7 = 2 := rfl
  omega

lemma eightBad (o : Orientation eight) (v : Fin 9) (hv : 5 < v.val) :
    ¬ HasKroneckerEulerPairing o v := by
  rw [criterion]
  have cases : v = 6 ∨ v = 7 ∨ v = 8 := by omega
  rcases cases with rfl | rfl | rfl
  · have h : (2 : ℤ) ∣ outDeltaSum o 6 := by
      unfold outDeltaSum
      rw [sums]
      apply Finset.dvd_sum
      intro i _
      split
      · next he =>
          have heven : ∀ j, eight.adj 6 j = true → (2 : ℤ) ∣ (eight.delta j : ℤ) := by decide
          exact heven i (o.arrow_edge _ _ he)
      · exact dvd_zero _
    have : eight.delta 6 = 4 := rfl
    omega
  · have := leaf o 7 6 (by decide)
    have : eight.delta 7 = 2 := rfl
    omega
  · have := leaf o 8 5 (by decide)
    have : eight.delta 8 = 3 := rfl
    omega

lemma reflL (D : AffineDiagram n) (u : Fin n) :
    cartanForm D (weylReflect D u x) y =
    cartanForm D x y - cartanForm D x (basisVec u) * cartanForm D (basisVec u) y := by
  simpa only [one_mul, neg_mul, ← sub_eq_add_neg, weylReflect] using!
    left 2 D.adj x (basisVec u) y 1 (-cartanForm D x (basisVec u))

lemma reflections (D : AffineDiagram n) (u : Fin n) :
    weylReflect D u (weylReflect D u x) = x ∧
    cartanForm D (weylReflect D u x) (weylReflect D u y) = cartanForm D x y ∧
    weylReflect D u (deltaVec D) = deltaVec D := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    rw [weylReflect, reflL, diag, weylReflect]
    ring
  · rw [symC, reflL, symC y, reflL, symC (basisVec u) (weylReflect D u x), reflL, diag,
        symC (basisVec u) y]
    ring
  · funext i
    rw [weylReflect, symC, nullC]
    ring

lemma edge (u v : Fin n) (h : D.adj u v = true) :
    weylReflect D u (weylReflect D v (basisVec u)) = basisVec v := by
  have ne : u ≠ v := by rintro rfl; simp [D.adj_irrefl] at h
  have e : cartanForm D (basisVec u) (basisVec v) = -1 := by
    change F 2 D.adj _ _ = _
    simp [unitF, basisVec, ne, h]
  funext i
  rw [weylReflect, reflL, diag, symC (basisVec v), e, weylReflect, e]
  ring

lemma linear (D : AffineDiagram n) (u : Fin n) :
    weylReflect D u (fun i => a * x i + b * y i) =
    fun i => a * weylReflect D u x i + b * weylReflect D u y i := by
  funext i
  unfold weylReflect
  unfold cartanForm
  have h := left 2 D.adj x y (basisVec u) a b
  unfold F at h
  rw [h]
  ring

lemma step (u v : Fin n) (h : D.adj u v = true) :
    weylReflect D u (weylReflect D v (vertexEmbed D u a b)) = vertexEmbed D v a b := by
  rw [emb, linear, linear, (reflections (deltaVec D) (deltaVec D) D v).2.2,
    (reflections (deltaVec D) (deltaVec D) D u).2.2, edge u v h, emb]

lemma iso (D : AffineDiagram n) (l : List (Fin n)) :
    cartanForm D (weylWord D l x) (weylWord D l y) = cartanForm D x y := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [weylWord, weylWord, (reflections _ _ D u).2.1, ih]

lemma app (D : AffineDiagram n) (l m : List (Fin n)) :
    weylWord D (l ++ m) x = weylWord D l (weylWord D m x) := by
  induction l with
  | nil => rfl
  | cons u l ih => simp only [List.cons_append, weylWord, ih]

lemma path (u v : Fin n) (p : List (Fin n)) (hp : IsAdjPath D p)
    (hu : p.head? = some u) (hv : p.getLast? = some v) :
    weylWord D (pathWeylWord p) (vertexEmbed D u a b) = vertexEmbed D v a b := by
  induction p generalizing u with
  | nil => simp at hu
  | cons i l ih =>
    simp at hu
    subst u
    cases l with
    | nil => simp at hv; subst v; rfl
    | cons j l =>
      rw [IsAdjPath] at hp
      rw [pathWeylWord, app]
      simp only [weylWord, step a b i j hp.1]
      exact ih j hp.2 rfl (by simpa using hv)

end QuiverProof
open QuiverProof

theorem OMA.solution : type_of% @OMA.S_mo_100747.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n D o
    refine ⟨fun x y => symmE x y o, ?_⟩
    intro v
    refine ⟨fun a b => inj a b D v, ?_, ?_, ?_, criterion o v, ?_⟩
    · funext i
      simp [vertexEmbed]
    · intro a b s t
      rw [← symmE _ _ o, ee, ee, kroneckerCartan]
      ring
    · intro a b s t
      rw [ee, kroneckerEuler]
      ring
    · intro w hw hd
      have := leaf o v w hw
      rw [criterion]
      constructor
      · omega
      · intro i j k l h g
        have ⟨p,q⟩ := pair o v
        omega
  · refine ⟨six, seven, eight, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, ?_, ?_, sevenPair, ?_⟩
    · have h : ∀ v, ∃ w, good six v w := by unfold good; decide
      exact fun v => possible v (h v)
    · intro v
      constructor
      · rintro ⟨o, ho⟩ he
        have e : v = 7 := by omega
        subst v
        unfold HasKroneckerEulerPairing at ho
        dsimp at ho
        have := sevenPair o
        omega
      · have h : ∀ v : Fin 8, v.val ≠ 7 → ∃ w, good seven v w := by unfold good; decide
        exact fun hv => possible v (h v hv)
    · intro v
      constructor
      · rintro ⟨o, ho⟩
        exact le_of_not_gt fun h => eightBad o v h ho
      · have h : ∀ v : Fin 9, v.val ≤ 5 → ∃ w, good eight v w := by unfold good; decide
        exact fun hv => possible v (h v hv)
  · intro n D
    refine ⟨fun u x y => reflections x y D u, fun u v => edge u v, ?_⟩
    intro u v p hp hu hv
    exact ⟨fun x y => iso x y D _, fun a b => QuiverProof.path a b u v p hp hu hv⟩
  · intro D h _
    have hp : IsAdjPath D [0,1,2,3,7] := by
      simp only [IsAdjPath, h]
      decide
    exact ⟨_, fun a b => QuiverProof.path a b _ _ _ hp rfl rfl⟩
  · intro D h _ v
    let p : Fin 9 → List (Fin 9) :=
      ![[0], [0,1], [0,1,2], [0,1,2,3], [0,1,2,3,4], [0,1,2,3,4,5],
        [0,1,2,3,4,5,6], [0,1,2,3,4,5,6,7], [0,1,2,3,4,5,8]]
    have hp : IsAdjPath D (p v) := by
      fin_cases v <;> simp [p, IsAdjPath, h] <;> decide
    have hu : ∀ i, (p i).head? = some 0 := by unfold p; decide
    have hv : ∀ i, (p i).getLast? = some i := by unfold p; decide
    exact ⟨_, fun a b => QuiverProof.path a b _ _ _ hp (hu v) (hv v)⟩
