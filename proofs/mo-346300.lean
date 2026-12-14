import OMAStatements.S_mo_346300
import Mathlib

open OMA.S_mo_346300
namespace Deform
variable {W : WeightMonoid} {R : Type} [CommRing R] [DecidableEq W.Λ]
  {V : W.Λ → RMod R}

lemma sz (M : RMod R) (r : R) : M.smul r M.zero = M.zero := by
  calc
    _ = M.smul r (M.smul 0 M.zero) := by rw [M.zero_smul]
    _ = _ := by rw [← M.mul_smul, mul_zero, M.zero_smul]

lemma app (w : W.Λ) (x y : HomSum W V) :
    evalAt w (x ++ y) = (V w).add (evalAt w x) (evalAt w y) := by
  induction x with
  | nil => exact ((V w).zero_add _).symm
  | cons t x ih =>
    simp only [List.cons_append, evalAt, List.foldr_cons] at *
    split <;> simp only [ih, (V w).add_assoc]

lemma factor {ι : Type} (w : W.Λ) (r : R) (l : List ι)
    (f g : ι → HomSum W V)
    (h : ∀ i ∈ l, evalAt w (f i) = (V w).smul r (evalAt w (g i))) :
    evalAt w (l.flatMap f) = (V w).smul r (evalAt w (l.flatMap g)) := by
  induction l with
  | nil => exact (sz _ _).symm
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, app, app, (V w).smul_add,
      h i (by simp), ih (fun j hj => h j (by simp [hj]))]

lemma component (w : W.Λ) (r : R) (l : List W.Λ)
    (f g : ∀ i, (V i).carrier)
    (h : w ∈ l → f w = (V w).smul r (g w)) :
    evalAt w (V := V) (l.map fun i => ⟨i, f i⟩) =
      (V w).smul r (evalAt w (V := V) (l.map fun i => ⟨i, g i⟩)) := by
  induction l with
  | nil => exact (sz _ _).symm
  | cons i l ih =>
    specialize ih (fun hw => h (by simp [hw]))
    by_cases e : i = w
    · subst i
      simp only [evalAt, List.map_cons, List.foldr_cons, dite_true,
        (V w).smul_add, h (by simp)] at *
      rw [ih]
    · simp [evalAt, e] at ih ⊢
      exact ih

variable (A : WeightDecompAlg W R) (q : R)

lemma homComm (a b w : W.Λ) (x : (A.V a).carrier) (y : (A.V b).carrier) :
    evalAt w (mulHom A q a b x y) = evalAt w (mulHom A q b a y x) := by
  unfold mulHom
  rw [component (V := A.V) w (q ^ (W.chi a + W.chi b - W.chi w)) _ _
        (fun i => A.proj a b i x y) (by intro; rfl),
      A.mul_comm_hom, Nat.add_comm (W.chi a)]
  exact (component _ _ _ _ _ (by intro; rfl)).symm

lemma homAssoc (a b c w : W.Λ) (x : (A.V a).carrier) (y : (A.V b).carrier)
    (z : (A.V c).carrier) :
    evalAt w (mulSum A q (mulHom A q a b x y) [⟨c,z⟩]) =
    evalAt w (mulSum A q [⟨a,x⟩] (mulHom A q b c y z)) := by
  simp only [mulSum, mulHom, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  have H := congrArg ((A.V w).smul (q ^ (W.chi a + W.chi b + W.chi c - W.chi w)))
    (A.mul_assoc_hom a b c w x y z)
  refine Eq.trans ?_ (H.trans ?_)
  · apply factor
    intro i hi
    apply component
    intro hw
    rw [A.proj_smul_left, ← (A.V w).mul_smul, ← pow_add]
    have := A.chi_le _ _ _ hi
    have := A.chi_le _ _ _ hw
    congr 2
    omega
  · symm
    apply factor
    intro i hi
    apply component
    intro hw
    rw [A.proj_smul_right, ← (A.V w).mul_smul, ← pow_add]
    have := A.chi_le _ _ _ hi
    have := A.chi_le _ _ _ hw
    congr 2
    omega

lemma left (x y z : HomSum W A.V) :
    mulSum A q (x ++ y) z = mulSum A q x z ++ mulSum A q y z := by
  simp [mulSum]

lemma right (w : W.Λ) (x y z : HomSum W A.V) :
    evalAt w (mulSum A q x (y ++ z)) =
    (A.V w).add (evalAt w (mulSum A q x y)) (evalAt w (mulSum A q x z)) := by
  induction x with
  | nil => exact ((A.V w).zero_add _).symm
  | cons t x ih =>
    change evalAt w (mulSum A q ([t] ++ x) _) = (A.V w).add
      (evalAt w (mulSum A q ([t] ++ x) y)) (evalAt w (mulSum A q ([t] ++ x) z))
    simp only [left, app, ih]
    simp only [mulSum, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_append, app, (A.V w).add_assoc]
    congr 1
    exact (show ∀ a b c, (A.V w).add a ((A.V w).add b c) =
      (A.V w).add b ((A.V w).add a c) from fun a b c => by
        rw [← (A.V w).add_assoc, (A.V w).add_comm a b, (A.V w).add_assoc]) _ _ _

lemma empty (x : HomSum W A.V) : mulSum A q x [] = [] := by simp [mulSum]

lemma comm (w : W.Λ) (x y : HomSum W A.V) :
    evalAt w (mulSum A q x y) = evalAt w (mulSum A q y x) := by
  induction x using List.reverseRecOn with
  | nil => rw [empty]; rfl
  | append_singleton x t ih =>
    rw [left, app, right, ih]
    congr 1
    clear ih
    induction y with
    | nil => rw [empty]; rfl
    | cons u y ih =>
      change evalAt w (mulSum A q [t] ([u] ++ y)) = evalAt w (mulSum A q ([u] ++ y) [t])
      rw [right, left, app, ih]
      simp [mulSum, homComm A q t.1 u.1 w t.2 u.2]

lemma assoc (w : W.Λ) (x y z : HomSum W A.V) :
    evalAt w (mulSum A q (mulSum A q x y) z) =
    evalAt w (mulSum A q x (mulSum A q y z)) := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x t ih =>
    rw [left, left, app, left, app, ih]
    congr 1
    clear ih
    induction y using List.reverseRecOn with
    | nil => rw [empty]; rfl
    | append_singleton y u ih =>
      have dist (v l : HomSum W A.V) :
          mulSum A q [t] (v ++ l) = mulSum A q [t] v ++ mulSum A q [t] l := by simp [mulSum]
      rw [dist, left, app, left, right, ih]
      congr 1
      clear ih
      induction z using List.reverseRecOn with
      | nil => simp only [empty]
      | append_singleton z v ih =>
        rw [right, show mulSum A q [u] (z ++ [v]) = mulSum A q [u] z ++ mulSum A q [u] [v]
          by simp [mulSum], right, ih]
        congr 1
        simpa [mulSum] using homAssoc A q t.1 u.1 v.1 w t.2 u.2 v.2

lemma unit (x : HomSum W A.V) :
    mulSum A q (oneSum A) x = x ∧ mulSum A q x (oneSum A) = x := by
  induction x with
  | nil => simp [mulSum]
  | cons t x ih =>
    simp [oneSum, mulSum, mulHom, A.decomp_zero_left, A.decomp_zero_right,
      W.chi_zero, A.proj_one_left, A.proj_one_right, RMod.one_smul] at ih ⊢

lemma scale (x y : HomSum W A.V) :
    scaleSum A q (mulSum A q x y) = mulSum A 1 (scaleSum A q x) (scaleSum A q y) := by
  simp only [scaleSum, mulSum, mulHom, List.map_flatMap, List.flatMap_map,
    Function.comp_def, List.map_map]
  apply congrArg (fun f => x.flatMap f)
  funext t
  apply congrArg (fun f => y.flatMap f)
  funext u
  apply List.map_congr_left
  intro i hi
  simp only [one_pow, one_mul, A.proj_smul_left, A.proj_smul_right,
    ← RMod.mul_smul, ← pow_add, Nat.add_sub_of_le (A.chi_le _ _ _ hi)]

lemma inv (r : R) (h : q * r = 1) (x : HomSum W A.V) :
    scaleSum A q (scaleSum A r x) = x := by
  simp [scaleSum, Function.comp_def, ← RMod.mul_smul, ← mul_pow, h, RMod.one_smul]

lemma single (w : W.Λ) (l : List W.Λ) (f : ∀ i, (V i).carrier)
    (h : l.count w = 1) :
    evalAt w (V := V) (l.map fun i => ⟨i, f i⟩) = f w := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    by_cases e : i = w
    · subst i
      simp [List.count_cons_self] at h
      have aux : evalAt w (V := V) (l.map fun j => ⟨j, f j⟩) = (V w).zero := by
        simpa only [RMod.zero_smul] using
          (component (V := V) w 0 l f f (fun hw => ((List.count_eq_zero.mp h) hw).elim))
      simp [evalAt] at aux ⊢
      rw [aux, RMod.add_zero]
    · rw [List.count_cons_of_ne e] at h
      simpa [evalAt, e] using ih h

lemma limit (a b : W.Λ) (x : (A.V a).carrier) (y : (A.V b).carrier)
    (w : W.Λ) (ne : w ≠ W.add a b) :
    evalAt w (mulHom A 0 a b x y) = (A.V w).zero := by
  unfold mulHom
  have H := component (V := A.V) w 0 (A.decomp a b)
    (fun i => (A.V i).smul ((0 : R) ^ (W.chi a + W.chi b - W.chi i)) (A.proj a b i x y))
    (fun i => A.proj a b i x y) (by
      intro hw
      have := A.chi_le a b w hw
      have hn := mt (A.top_unique a b w hw) ne
      rw [zero_pow (by omega)])
  exact H.trans ((A.V w).zero_smul _)

def tri (n : ℕ) := ((List.range n).map (fun i => n - i)).sum

lemma twice (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : tri (n+1) = n+1 + tri n := by
      simp [tri, List.range_succ_eq_map, Function.comp_def]
    rw [e, Nat.mul_add, ih]
    ring

lemma degree (n : ℕ) :
    (sl2BasisOfDeg n).length = (n+1)*(n+1) ∧
    ∀ b ∈ sl2BasisOfDeg n, b.deg = n := by
  constructor
  · cases n with
    | zero => rfl
    | succ m =>
      simp only [sl2BasisOfDeg, List.length_append, List.length_flatMap,
        List.length_map, List.length_range]
      change tri (m+1+1) + tri (m+1) = _
      have h : (m+1+1)*(m+1+1+1) + (m+1)*(m+1+1) = 2*((m+1+1)*(m+1+1)) := by ring
      have := twice (m+1+1)
      have := twice (m+1)
      omega
  · cases n <;> simp [sl2BasisOfDeg, List.mem_flatMap, List.mem_map, SL2Basis.deg]
    grind [SL2Basis.deg]

lemma coeff (x y : SL2Lin R) (b : SL2Basis) :
    sl2Coeff (x ++ y) b = sl2Coeff x b + sl2Coeff y b := by
  induction x with
  | nil => simp [sl2Coeff]
  | cons t x ih =>
    simp only [List.cons_append, sl2Coeff, List.foldr_cons] at *
    split <;> simp [ih, add_assoc]

lemma zeros (x : SL2Lin R) (b : SL2Basis) :
    sl2Coeff (x.map fun t => ((0 : R), t.2)) b = 0 := by
  induction x <;> simp_all [sl2Coeff]

lemma reduce (a j k d : ℕ) (b : SL2Basis) :
    sl2Coeff (reduceSL2 (0 : R) a j k d) b =
    if (if d < a then SL2Basis.aSide (a-d-1) (j+d) (k+d)
        else SL2Basis.dSide (j+a) (k+a) (d-a)) = b then 1 else 0 := by
  induction a generalizing j k d with
  | zero => simp [reduceSL2, sl2Coeff]
  | succ a ih =>
    cases d with
    | zero => simp [reduceSL2, sl2Coeff]
    | succ d =>
      rw [reduceSL2, coeff, ih]
      simp only [zero_mul, zeros, add_zero, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
      have h (x y : ℕ) : x + 1 + y = x + y.succ := by omega
      simp only [h]

def back (m : SegreMon) : SL2Basis :=
  if m.f2 < m.e1 then .aSide (m.e1-m.f2-1) m.f2 m.e2
  else .dSide m.e1 m.f1 (m.f2-m.e1)

lemma ext (x y : SegreMon) (a : x.e1 = y.e1) (b : x.e2 = y.e2)
    (c : x.f1 = y.f1) (d : x.f2 = y.f2) : x = y := by
  cases x; cases y; congr

lemma seg (x y : SL2Basis) :
    sl2ToSegre (mulSL2Limit x y) = (sl2ToSegre x).mul (sl2ToSegre y) := by
  cases x <;> cases y <;> simp only [mulSL2Limit] <;> split <;>
    apply ext <;> simp only [sl2ToSegre, SegreMon.mul] <;> omega

end Deform

open Deform

theorem OMA.solution : type_of% @OMA.S_mo_346300.main := by
  refine ⟨?_, ?_, ?_, degree, ?_, ?_, ?_, ?_⟩
  · intro W R _ _ A q
    refine ⟨fun x y z w => assoc A q w x y z, fun x y w => comm A q w x y, ?_⟩
    intro x w
    rw [(unit A q x).1, (unit A q x).2]
    exact ⟨rfl, rfl⟩
  · intro W R _ _ A u v h
    constructor
    · intro x y w
      rw [scale A u x y]
    · intro x w
      rw [inv A v u ((mul_comm v u).trans h), inv A u v h]
      exact ⟨rfl, rfl⟩
  · intro W R _ _ A a b x y
    refine ⟨?_, limit A a b x y⟩
    unfold mulHom
    rw [single _ _ _ (A.top_count a b), W.chi_add, Nat.sub_self, pow_zero, RMod.one_smul]
  · intro R _ q b
    simp [mulSL2, genA, genB, genC, genD, genOne, mulSL2Basis, reduceSL2, sl2Coeff]
    split_ifs <;> ring
  · intro R _ x y b
    cases x <;> cases y <;> exact reduce _ _ _ _ _
  · refine ⟨back, ?_, ?_, seg⟩
    · intro b
      cases b with
      | aSide i j k => simp [back, sl2ToSegre, show j < i + 1 + j by omega]
      | dSide j k l => simp [back, sl2ToSegre, show ¬ j + l < j by omega]
    · intro m
      have := m.bal
      unfold back
      split <;> apply Deform.ext <;> simp only [sl2ToSegre] <;> omega
  · intro R _
    refine ⟨by simp [sl2Eq, sl2Grad], ?_⟩
    intro h a b c d he hg
    simp [sl2Grad] at hg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hg
    simp [sl2Eq, h] at he
