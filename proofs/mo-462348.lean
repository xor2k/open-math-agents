import OMAStatements.S_mo_462348
import Mathlib

open OMA.S_mo_462348
namespace Helpers
variable {n : ℕ}

lemma app (l k : List (Fin (n+1))) (v : Fin (n+1) → ℤ) :
    applyWord (l ++ k) v = applyWord l (applyWord k v) := by
  induction l <;> simp [applyWord, *]

lemma len (m : ℕ) (h : m ≤ n+1) : (ascPrefix n m h).length = m := by
  induction m <;> simp [ascPrefix, *]

lemma conjNeg (m : ℕ) (h : m ≤ n) (v : Fin (n+1) → ℤ) :
    let l := ascPrefix n m (by omega)
    let w := applyWord l.reverse v
    applyWord l (fun a => if a.val = m then -w a else w a) =
      fun a => if a = 0 then -v a else v a := by
  induction m with
  | zero => simp [ascPrefix, applyWord, ← Fin.val_eq_zero_iff]
  | succ m ih =>
    refine Eq.trans ?_ (ih (by omega))
    simp only [ascPrefix, List.reverse_append, List.reverse_singleton, List.singleton_append,
      app, applyWord]
    congr 1
    funext a
    simp only [simpleRefl, dif_pos (show m < n by omega), Fin.ext_iff]
    split_ifs <;> first | omega | (congr 2 <;> omega) | (congr 2; exact Fin.ext (by dsimp; omega))

lemma act (v : Fin (n+1) → ℤ) (a : Fin (n+1)) :
    applyWord (weylWord n) v a = if a = 0 then -v a else v a := by
  rw [← congrFun (conjNeg n (le_refl n) v) a]
  simp only [weylWord, app, applyWord, simpleRefl, Fin.val_last, lt_self_iff_false,
    ↓reduceDIte]
  congr 2
  funext b
  split_ifs with h k k
  · rw [h]
  · exact False.elim (k (by simp [h]))
  · exact False.elim (h (Fin.ext k))
  · rfl

lemma coord (r : Fin (2*n+1)) (a : Fin (n+1)) :
    convexRoot n r a = if a = 0 then 1 else if r.val+1 = a.val then -1
      else if r.val+a.val = 2*n+1 then 1 else 0 := by
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  unfold convexRoot
  split_ifs <;> simp only [rootBasis, Fin.ext_iff, Fin.val_zero] <;> split_ifs <;> omega

lemma leading {v : Fin (n+1) → ℤ} (h : isPosRootB v) :
    ∃ a, v a = 1 ∧ ∀ b, b < a → v b = 0 := by
  rcases h with ⟨a,rfl⟩ | ⟨a,b,hab,rfl|rfl⟩
  all_goals
    refine ⟨a, ?_, ?_⟩
    · simp only [rootBasis]; split_ifs <;> omega
    · intro c hc
      simp only [rootBasis]
      split_ifs <;> omega

lemma inversion (v : Fin (n+1) → ℤ) (h : isPosRootB v)
    (k : isPosRootB (negRoot (applyWord (weylWord n) v))) :
    ∃ r, v = convexRoot n r := by
  have hn : v 0 ≠ 0 := by
    intro hz
    obtain ⟨a,ha,la⟩ := leading h
    obtain ⟨b,hb,lb⟩ := leading k
    simp only [negRoot, act, hz, neg_zero, neg_neg] at hb lb
    rcases lt_trichotomy a b with l|l|l
    · specialize lb a l
      split_ifs at lb <;> simp_all
    · subst b
      split_ifs at hb <;> simp_all
    · specialize la b l
      split_ifs at hb <;> simp_all
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  rcases h with ⟨a,rfl⟩ | ⟨a,b,hab,rfl|rfl⟩
  all_goals
    have ha : a = 0 := by
      by_contra e
      simp only [rootBasis] at hn
      split_ifs at hn <;> omega
    subst a
  · exact ⟨⟨n, by omega⟩, by simp [convexRoot]⟩
  · refine ⟨⟨b.val-1, by omega⟩, ?_⟩
    rw [convexRoot, dif_pos (by dsimp; omega)]
    have he : (⟨b.val-1+1, by omega⟩ : Fin (n+1)) = b := by apply Fin.ext; dsimp; omega
    simp only [he]
  · refine ⟨⟨2*n+1-b.val, by omega⟩, ?_⟩
    rw [convexRoot, dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
    funext c
    simp only [rootBasis, Fin.ext_iff]
    split_ifs <;> omega

variable (r s : Fin (2*n+1))

lemma pos : isPosRootB (convexRoot n r) := by
  unfold convexRoot
  split
  · exact Or.inr ⟨0, ⟨r.val+1, by omega⟩, by change 0 < r.val+1; omega, Or.inl rfl⟩
  split
  · exact Or.inl ⟨0,rfl⟩
  · exact Or.inr ⟨0, ⟨2*n+1-r.val, by omega⟩, by change 0 < 2*n+1-r.val; omega, Or.inr rfl⟩

lemma pairSum (h : r.val+s.val = 2*n) :
    (fun a => convexRoot n r a + convexRoot n s a) =
      fun a => 2 * rootBasis (0 : Fin (n+1)) a := by
  funext a
  simp only [coord, rootBasis]
  split_ifs <;> omega

lemma inner (hrs : r < s) :
    rootInner (convexRoot n r) (convexRoot n s) =
      if r.val+s.val = 2*n then 0 else 1 := by
  unfold rootInner
  conv_lhs => arg 2; ext a; lhs; unfold convexRoot
  by_cases h : r.val < n <;> by_cases k : r.val = n <;>
    simp only [h, ↓reduceDIte] <;> (try simp only [k, ↓reduceDIte]) <;>
    simp only [rootBasis, sub_mul, add_mul, ite_mul, zero_mul,
      one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] <;>
    simp only [coord, Fin.ext_iff, Fin.val_zero] <;> split_ifs <;> first | contradiction | omega

set_option maxHeartbeats 1000000 in
lemma support (u v : Fin (2*n+1)) (l : r < u) (m : u ≤ v) (k : v < s)
    (e : (fun a => convexRoot n u a + convexRoot n v a) =
      fun a => convexRoot n r a + convexRoot n s a) :
    r.val+s.val = 2*n ∧ u.val+v.val = 2*n := by
  have H (a : Fin (n+1)) (ha : a.val ≠ 0) := congrFun e a
  have t : r.val+s.val = 2*n := by
    rcases lt_trichotomy (r.val+s.val) (2*n) with h|h|h
    · have f := H ⟨r.val+1, by omega⟩ (by dsimp; omega)
      simp only [coord, Fin.ext_iff, Fin.val_zero] at f
      split_ifs at f <;> first | contradiction | omega
    · exact h
    · have f := H ⟨2*n+1-s.val, by omega⟩ (by dsimp; omega)
      simp only [coord, Fin.ext_iff, Fin.val_zero] at f
      split_ifs at f <;> first | contradiction | omega
  refine ⟨t, ?_⟩
  replace e := e.trans (pairSum r s t)
  rcases lt_trichotomy (u.val+v.val) (2*n) with h|h|h
  · have f := congrFun e ⟨u.val+1, by omega⟩
    simp only [coord, rootBasis, Fin.ext_iff, Fin.val_zero] at f
    split_ifs at f <;> first | contradiction | omega
  · exact h
  · have f := congrFun e ⟨2*n+1-v.val, by omega⟩
    simp only [coord, rootBasis, Fin.ext_iff, Fin.val_zero] at f
    split_ifs at f <;> first | contradiction | omega

def L (i : Fin n) : Fin (2*n+1) := ⟨n-1-i.val, by omega⟩
def R (i : Fin n) : Fin (2*n+1) := ⟨n+1+i.val, by omega⟩
def M (n : ℕ) : Fin (2*n+1) := ⟨n, by omega⟩

lemma casesIdx : (∃ i, r = L i) ∨ r = M n ∨ ∃ i, r = R i := by
  unfold L M R
  rcases lt_trichotomy r.val n with h|h|h
  · exact Or.inl ⟨⟨n-1-r.val, by omega⟩, Fin.ext (by dsimp; omega)⟩
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr ⟨⟨r.val-(n+1), by omega⟩, Fin.ext (by dsimp; omega)⟩)

variable {A : Type*} (z : A) (x y : Fin n → A)

lemma leftE (i : Fin n) : eucToSchubert z x y (L i) = y i := by
  unfold eucToSchubert L
  rw [dif_pos (by dsimp; omega)]
  exact congrArg y (Fin.ext (by dsimp; omega))

lemma rightE (i : Fin n) : eucToSchubert z x y (R i) = x i := by
  unfold eucToSchubert R
  rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
  exact congrArg x (Fin.ext (by dsimp; omega))

lemma midE : eucToSchubert z x y (M n) = z := by simp [eucToSchubert, M]

variable [Ring A]

lemma diag (p b : A) :
    (∀ r : Fin (2*n+1), (hr : r.val < n) →
      let E := eucToSchubert z x y
      E ⟨2*n-r.val, by omega⟩ * E r = E r * E ⟨2*n-r.val, by omega⟩ +
      (1-p*p) * (∑ u : Fin (2*n+1), if _hu : r.val < u.val ∧ u.val < n then
        E u * E ⟨2*n-u.val, by omega⟩ else 0) + b * (E (M n) * E (M n))) ↔
    ∀ i, x i * y i = y i * x i + (1-p*p) *
      (∑ j, if j < i then y j * x j else 0) + b * (z*z) := by
  let E := eucToSchubert z x y
  have mir (i : Fin n) : (⟨2*n-(L i).val, by unfold L; dsimp; omega⟩ : Fin (2*n+1)) = R i :=
    Fin.ext (by unfold L R; dsimp; omega)
  have sm (i : Fin n) :
      (∑ u : Fin (2*n+1), if _hu : (L i).val < u.val ∧ u.val < n then
        E u * E ⟨2*n-u.val, by omega⟩ else 0) =
      ∑ j, if j < i then y j * x j else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image (@L n))) ?_).symm.trans ?_
    · intro u _ hu
      split
      · exfalso
        apply hu
        exact Finset.mem_image.mpr ⟨⟨n-1-u.val, by omega⟩, Finset.mem_univ _,
          Fin.ext (by unfold L; dsimp; omega)⟩
      · rfl
    · rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> first | rfl | (simp only [L, Fin.lt_def] at *; omega) | simp only [mir, E, leftE, rightE]
      · intro a _ c _ h
        simp only [L, Fin.mk.injEq] at h
        omega
  constructor
  · intro h i
    have t := h (L i) (by unfold L; dsimp; omega)
    dsimp only at t
    unfold E at sm
    simpa only [sm, mir, leftE, rightE, midE] using t
  · intro h r hr
    obtain ⟨i,rfl⟩ : ∃ i, r = L i :=
      ⟨⟨n-1-r.val, by omega⟩, Fin.ext (by unfold L; dsimp; omega)⟩
    unfold E at sm
    simpa only [sm, mir, leftE, rightE, midE] using h i

variable {q p b : A}

lemma flipEq (c : isCentralScalar q) (d : q*p = 1) (a t : A) :
    a = q*t ↔ t = p*a := by
  constructor
  · intro h
    rw [h, ← mul_assoc, ← c p, d, one_mul]
  · intro h
    rw [h, ← mul_assoc, d, one_mul]

lemma equivRel (c : isCentralScalar q) (d : q*p = 1) :
    satisfiesOddQuantumEuclidean q p b z x y ↔
    satisfiesSchubertCellB p b (eucToSchubert z x y) := by
  unfold satisfiesSchubertCellB
  constructor
  · rintro ⟨zx,zy,yy,xy,xx,eq⟩
    refine ⟨?_, (diag z x y p b).mpr eq⟩
    intro a t h k
    rcases casesIdx a with ⟨i,rfl⟩|rfl|⟨i,rfl⟩ <;>
      rcases casesIdx t with ⟨j,rfl⟩|rfl|⟨j,rfl⟩ <;>
      simp only [L,R,M,Fin.lt_def] at h k <;> try omega
    all_goals simp only [leftE,rightE,midE]
    · exact yy j i (by omega)
    · exact zy i
    · exact xy j i (by omega)
    · exact (flipEq c d _ _).mp (zx j)
    · exact (flipEq c d _ _).mp (xx i j (by omega))
  · rintro ⟨h,e⟩
    refine ⟨?_,?_,?_,?_,?_,(diag z x y p b).mp e⟩
    · intro i
      apply (flipEq c d _ _).mpr
      simpa only [midE,rightE] using h (M n) (R i) (by simp [M,R]; omega) (by simp only [M,R]; omega)
    · intro i
      simpa only [midE,leftE] using h (L i) (M n) (by simp only [L,M,Fin.lt_def]; omega)
        (by simp only [L,M]; omega)
    · intro i j ij
      simpa only [leftE] using h (L j) (L i) (by simp only [L,Fin.lt_def]; omega)
        (by simp only [L]; omega)
    · intro i j ij
      simpa only [leftE,rightE] using h (L j) (R i) (by simp only [L,R,Fin.lt_def]; omega)
        (by simp only [L,R]; omega)
    · intro i j ij
      apply (flipEq c d _ _).mpr
      simpa only [rightE] using h (R i) (R j) (by simp only [R,Fin.lt_def]; omega)
        (by simp only [R]; omega)

lemma pass {a u v : A} (_cp : isCentralScalar p) (cq : isCentralScalar q)
    (h : a*u = p*(u*a)) (k : a*v = q*(v*a)) :
    a*(u*v) = (p*q)*((u*v)*a) := by
  rw [← mul_assoc, h, mul_assoc, mul_assoc u, k, ← mul_assoc u q, ← cq u]
  simp only [mul_assoc]

lemma back {a u v : A} (cp : isCentralScalar p)
    (h : u*a = p*(a*u)) (k : v*a = p*(a*v)) :
    (u*v)*a = (p*p)*(a*(u*v)) := by
  rw [mul_assoc, k, ← mul_assoc u p, ← cp u, mul_assoc, ← mul_assoc u, h]
  simp only [mul_assoc]

set_option maxHeartbeats 800000 in
lemma radius (c : isCentralScalar q) (f : isCentralScalar p) (g : isCentralScalar b)
    (d : q*p = 1) (h : satisfiesOddQuantumEuclidean q p b z x y) :
    z * quantumRadius p b z x y = quantumRadius p b z x y * z ∧
    (∀ i, y i * quantumRadius p b z x y = quantumRadius p b z x y * y i) ∧
    (∀ i, x i * quantumRadius p b z x y = quantumRadius p b z x y * x i) := by
  obtain ⟨zx,zy,yy,xy,xx,eq⟩ := h
  let C := 1-p*p
  have fc : isCentralScalar C := by
    intro a
    unfold C
    rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, f a, ← mul_assoc, f a, mul_assoc]
  have move (t : A) (ct : isCentralScalar t) (a u : A) : a*(t*u) = t*(a*u) := by
    rw [← mul_assoc, ← ct a, mul_assoc]
  have pq : p*q = 1 := (f q).trans d
  constructor
  · have hz : z * (∑ j, y j*x j) = (∑ j, y j*x j)*z := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simpa only [pq, one_mul] using pass f c (zy j) (zx j)
    change z * (b*(z*z)+C*_) = _
    unfold quantumRadius
    rw [mul_add, add_mul, move b g, move C fc, hz]
    simp only [C, mul_assoc]
  suffices H : ∀ i, y i * quantumRadius p b z x y = quantumRadius p b z x y * y i ∧
      x i * quantumRadius p b z x y = quantumRadius p b z x y * x i from
    ⟨fun i => (H i).1, fun i => (H i).2⟩
  intro i
  let S := ∑ j, if j < i then y j*x j else 0
  let T := ∑ j, if i < j then y j*x j else 0
  let B := b*(z*z)+C*S
  have dec : quantumRadius p b z x y = B+C*(y i*x i)+C*T := by
    have e : (∑ j, y j*x j) = S + y i*x i + T := by
      unfold S T
      conv_rhs => arg 1; arg 2; rw [← Finset.sum_ite_eq' Finset.univ i (fun j => y j*x j) |>.trans (if_pos (Finset.mem_univ _))]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j i with l|l|l <;> simp [*, ne_of_lt, ne_of_gt] <;> intro <;> omega
    unfold quantumRadius B C
    rw [e, mul_add, mul_add, ← add_assoc, ← add_assoc]
  have rel : x i*y i = y i*x i+B := by
    unfold B S C
    rw [eq]
    ac_rfl
  have xt : x i*T = T*x i := by
    unfold T
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with l
    · simpa only [pq, one_mul] using pass f c (xy i j l.ne) (xx i j l)
    · simp
  have yt : y i*T = T*y i := by
    unfold T
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with l
    · simpa only [pq, one_mul] using pass f c (yy i j l)
        ((flipEq c d _ _).mpr (xy j i l.ne'))
    · simp
  have xs : x i*S = (p*p)*(S*x i) := by
    unfold S
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with l
    · exact pass f f (xy i j l.ne') ((flipEq c d _ _).mp (xx j i l))
    · simp
  have sy : S*y i = (p*p)*(y i*S) := by
    unfold S
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with l
    · exact back f (yy j i l) (xy j i l.ne)
    · simp
  have pp : isCentralScalar (p*p) := by
    intro a
    rw [mul_assoc, f a, ← mul_assoc, f a, mul_assoc]
  have xb : x i*B = (p*p)*(B*x i) := by
    have t := (flipEq c d _ _).mp (zx i)
    unfold B
    rw [mul_add, move b g, move C fc, pass f f t t, xs, move (p*p) pp, move (p*p) pp C,
      add_mul, mul_add]
    simp only [mul_assoc]
  have byy : B*y i = (p*p)*(y i*B) := by
    unfold B
    rw [add_mul, mul_assoc, mul_assoc C, back f (zy i) (zy i), sy, move (p*p) pp b,
      move (p*p) pp C, mul_add (y i), move b g (y i), move C fc (y i), mul_add]
  rw [dec]
  constructor
  · rw [mul_add, mul_add, add_mul, add_mul, move C fc, move C fc, yt, byy,
      mul_assoc C (y i*x i), mul_assoc (y i) (x i), rel]
    unfold C
    noncomm_ring
  · rw [mul_add, mul_add, add_mul, add_mul, move C fc, move C fc, xt, xb,
      ← mul_assoc (x i) (y i), rel]
    unfold C
    noncomm_ring

end Helpers
open Helpers

theorem OMA.solution : type_of% @OMA.S_mo_462348.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, ?_, inversion⟩
    · simp [weylWord, len]
      omega
    · intro v
      exact ⟨by simp [act], fun a ha => by simp [act, ha]⟩
    · intro r
      refine ⟨pos r, ?_⟩
      funext a
      rw [act]
      by_cases h : a = 0
      · simp [negRoot, h, coord]
      · have t := congrFun (pairSum r ⟨2*n-r.val, by omega⟩ (by dsimp; omega)) a
        simp only [rootBasis, if_neg h, mul_zero] at t
        rw [if_neg h]
        exact eq_neg_of_add_eq_zero_left t
  · intro n r s h
    refine ⟨fun e => ⟨by rw [inner r s h, if_pos e], pairSum r s e⟩,
      fun e => by rw [inner r s h, if_neg e], ?_⟩
    intro u v l m k
    exact ⟨support r s u v l m k, fun ⟨a,b⟩ => (pairSum u v b).trans (pairSum r s a).symm⟩
  · intro A inst n q p b c d
    refine ⟨fun z x y => equivRel z x y c d, ?_, ?_⟩
    · intro E
      funext r
      rcases casesIdx r with ⟨i,rfl⟩|rfl|⟨i,rfl⟩
      · exact leftE _ _ _ i
      · exact midE _ _ _
      · exact rightE _ _ _ i
    · intro z x y
      exact ⟨midE z x y, funext (rightE z x y), funext (leftE z x y)⟩
  · intro A inst n q p b z x y
    exact radius z x y
