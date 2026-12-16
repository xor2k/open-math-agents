import OMAStatements.S_mo_490916
import Mathlib

open OMA.S_mo_490916 Finset
namespace MatrixCount

lemma sm (n : ℕ) (f : ℕ → ℤ) : sumInt n f = ∑ i ∈ range n, f i := by
  induction n <;> simp [sumInt, sum_range_succ, *]

lemma ts (n : ℕ) : tri (n+1) = tri n + n := by
  cases n with
  | zero => rfl
  | succ n => simp only [tri, Nat.add_sub_cancel]; rw [show (n+1+1)*(n+1) =
      (n+1)*n + 2*(n+1) by ring]; omega

lemma ta (n m : ℕ) : tri (n+m) = tri n + tri m + n*m := by
  induction m with
  | zero => simp [tri]
  | succ m ih => rw [← Nat.add_assoc, ts, ts, ih]; ring

lemma high (q : ℤ) (n m : ℕ) (h : n < m) : qBinom q n m = 0 := by
  induction n generalizing m with
  | zero => cases m <;> first | omega | rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => rw [qBinom, ih _ (by omega), ih m (by omega)]; ring

lemma pas (q : ℤ) (n m : ℕ) : qBinom q (n+1) (m+1) =
    q^(m+1)*qBinom q n (m+1)+qBinom q n m := by rw [qBinom]

lemma flag (q : ℤ) (n m j : ℕ) :
    qBinom q n m * qBinom q (n-m) j = qBinom q n (m+j) * qBinom q (m+j) m := by
  induction n generalizing m j with
  | zero => cases m <;> simp [qBinom, Nat.succ_add]
  | succ n ih =>
    cases m with
    | zero => simp [qBinom]
    | succ m =>
      cases j with
      | zero =>
        have diag : ∀ t, qBinom q t t = 1 := by
          intro t
          induction t with
          | zero => rfl
          | succ t ht => rw [qBinom, high q t _ (by omega), ht]; ring
        simp only [Nat.add_zero, diag]; rw [show ∀ i, qBinom q i 0 = 1 from fun i => by rw [qBinom]]
      | succ j =>
        by_cases h : n < m+1
        · rw [high q (n+1) (m+1+(j+1)) (by omega), high q (n+1-(m+1)) (j+1) (by omega)]
          ring
        rw [qBinom, Nat.succ_sub_succ_eq_sub, show n-m = n-(m+1)+1 by omega,
          qBinom, show m+1+(j+1) = (m+(j+1))+1 by omega,
          pas q n, pas q (m+(j+1)) m]
        have u := ih m (j+1)
        rw [show n-m = n-(m+1)+1 by omega, pas q (n-(m+1))] at u
        have v := ih (m+1) (j+1)
        have w := ih (m+1) j
        rw [show m+1+(j+1) = m+(j+1)+1 by omega] at v
        rw [show m+1+j = m+(j+1) by omega] at w
        -- expand the last factor only for the lower Pascal term
        rw [← pas q (m+(j+1)) m, add_mul, add_mul, mul_assoc (q^(m+(j+1)+1)), ← v, pas q (m+(j+1)) m,
          pow_succ q (m+(j+1)), pow_add q m (j+1)]
        simp only [pow_succ] at *
        linear_combination u + (q^m*q) * w

def term (q x y : ℤ) (n m : ℕ) :=
  (-y)^m * q^tri m * qBinom q n m * x^(n-m)

lemma expansion (q x y : ℤ) (n : ℕ) :
    ∑ m ∈ range (n+1), term q x y n m = prodInt n (fun j => x-y*q^j) := by
  induction n generalizing y with
  | zero => simp [term, tri, qBinom, prodInt]
  | succ n ih =>
    have shift : ∀ t, prodInt (t+1) (fun j => x-y*q^j) =
        (x-y)*prodInt t (fun j => x-(y*q)*q^j) := by
      intro t
      induction t with
      | zero => simp [prodInt]
      | succ t ht => rw [prodInt, ht, prodInt, pow_succ]; ring
    rw [shift, ← ih, sub_mul, mul_sum, mul_sum]
    let f := fun m => term q x y (n+1) m
    let g := fun m => term q x (y*q) n m
    have step : ∀ m ∈ range (n+1), f (m+1) = x*g (m+1) - y*g m := by
      intro m hm
      simp only [f,g,term,pas q n,ts, Nat.succ_sub_succ_eq_sub,
        ← neg_mul, mul_pow, pow_add]
      by_cases h : n = m
      · subst m
        rw [high q n (n+1) (by omega)]
        simp only [pow_succ]; ring
      rw [show n-m = n-(m+1)+1 by have := mem_range.mp hm; omega, pow_succ x]
      simp only [pow_succ]; ring
    have e : f 0 = x*g 0 := by simp [f,g,term,qBinom,tri,pow_succ,mul_comm]
    have z : g (n+1) = 0 := by simp [g,term,high q n (n+1) (by omega)]
    change ∑ m ∈ range (n+1+1), f m = (∑ m ∈ range (n+1), x*g m) - ∑ m ∈ range (n+1), y*g m
    rw [sum_range_succ', sum_congr rfl step, sum_sub_distrib, e]
    have eq := sum_range_succ' (fun m => x*g m) (n+1)
    rw [sum_range_succ (fun m => x*g m) (n+1), z] at eq
    linarith

lemma cancel (q : ℤ) (r : ℕ) (h : 1 ≤ r) :
    sumInt (r+1) (fun m => (-1:ℤ)^m*q^tri m*qBinom q r m) = 0 := by
  have z : ∀ t, prodInt (t+1) (fun j => (1:ℤ)-1*q^j) = 0 := by
    intro t
    induction t with
    | zero => simp [prodInt]
    | succ t ih => rw [prodInt, ih, zero_mul]
  cases r with
  | zero => omega
  | succ t => simpa [sm, term] using (expansion q 1 1 (t+1)).trans (z t)

lemma triangle (f : ℕ → ℕ → ℤ) (n : ℕ) :
    ∑ m ∈ range (n+1), ∑ j ∈ range (n-m+1), f m j =
    ∑ r ∈ range (n+1), ∑ m ∈ range (r+1), f m (r-m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun r => ∑ m ∈ range (r+1), f m (r-m)),
      ← ih, sum_range_succ (fun m => f m (n+1-m)), ← add_assoc, ← sum_add_distrib]
    simp only [Nat.sub_self, Nat.zero_add, sum_range_one, add_left_inj]
    apply sum_congr rfl
    intro m hm
    rw [sum_range_succ, show n+1-m = n-m+1 by have := mem_range.mp hm; omega]

lemma exps (n m : ℕ) (h : m ≤ n) :
    m*(n-1) = tri n - tri (n-m) + tri m ∧ tri (n-m) ≤ tri n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, ta]
  cases m with
  | zero => simp [tri]
  | succ m =>
    rw [show m+1+t-1 = m+t by omega, Nat.mul_add, ts]
    have e : 2*tri m + m = m*m := by
      clear h
      induction m with
      | zero => rfl
      | succ i ih => rw [ts]; nlinarith
    constructor
    · nlinarith [Nat.sub_add_cancel (show tri t ≤ tri m + m + tri t + (m+1)*t by omega)]
    · omega

def weight (q : ℤ) (n m : ℕ) := (-1:ℤ)^m*q^(tri n-tri (n-m))*qBinom q n m
def coeff (q : ℤ) (n m : ℕ) := q^(m*(n-1))*qBinom q n m

lemma conv (q : ℤ) (k n : ℕ) :
    sumInt (n+1) (fun m => coeff q n m * matAvoidPoly q (k+1) (n-m)) =
      matAvoidPoly q k n := by
  simp only [sm, matAvoidPoly, mul_sum]
  erw [triangle (fun m j => coeff q n m * (weight q (n-m) j * matAvoidPoly q k (n-m-j))) n]
  rw [sum_range_succ']
  have zero : ∀ r ∈ range n, (∑ m ∈ range (r+1+1), coeff q n m *
      (weight q (n-m) (r+1-m) * matAvoidPoly q k (n-m-(r+1-m)))) = 0 := by
    intro r hr
    have H := cancel q (r+1) (by omega)
    rw [sm] at H
    let C := weight q n (r+1)*matAvoidPoly q k (n-(r+1))
    rw [← mul_zero C, ← H, mul_sum]
    apply sum_congr rfl
    intro m hm
    have a := mem_range.mp hm
    have b := mem_range.mp hr
    have d := flag q n m (r+1-m)
    rw [show m+(r+1-m) = r+1 by omega] at d
    have t := exps n m (by omega)
    have u := (exps (n-m) (r+1-m) (by omega)).2
    have e : n-m-(r+1-m) = n-(r+1) := by omega
    rw [e] at u
    have s : (-1:ℤ)^(r+1-m) = (-1:ℤ)^(r+1)*(-1:ℤ)^m := by
      rw [← pow_add, show r+1+m = r+1-m+2*m by omega, pow_add, pow_mul]
      norm_num
    unfold C coeff weight
    rw [e,s]
    have p : q^(m*(n-1))*q^(tri (n-m)-tri (n-(r+1))) =
        q^(tri n-tri (n-(r+1)))*q^tri m := by rw [← pow_add, ← pow_add]; congr 1; omega
    have h := congrArg₂ (· * ·) p d
    linear_combination (-1:ℤ)^(r+1)*(-1:ℤ)^m*matAvoidPoly q k (n-(r+1)) * h
  rw [sum_eq_zero zero]
  simp [coeff, weight, qBinom]

lemma unique (q : ℤ) (F : ℕ → ℕ → ℤ) (base : ∀ n, F 0 n = q^(n*n))
    (recF : ∀ k n, sumInt (n+1) (fun m => coeff q n m * F (k+1) (n-m)) = F k n)
    (k n : ℕ) : F k n = matAvoidPoly q k n := by
  induction k generalizing n with
  | zero => rw [base, matAvoidPoly]
  | succ k ih =>
    induction n using Nat.strong_induction_on with
    | h n hn =>
      have e := (recF k n).trans ((ih n).trans (conv q k n).symm)
      rw [sm, sm, sum_range_succ', sum_range_succ'] at e
      have u : ∀ m ∈ range n, coeff q n (m+1)*F (k+1) (n-(m+1)) =
          coeff q n (m+1)*matAvoidPoly q (k+1) (n-(m+1)) := by
        intro m hm
        rw [hn _ (by have := mem_range.mp hm; omega)]
      rw [sum_congr rfl u, add_right_inj] at e
      simpa [coeff, qBinom] using e

lemma gl (q : ℤ) (n : ℕ) : matAvoidPoly q 1 n = glOrder q n := by
  unfold glOrder
  have E := expansion q (q^n) 1 n
  simp only [one_mul] at E
  rw [← E, matAvoidPoly, sm]
  apply sum_congr rfl
  intro m hm
  rw [matAvoidPoly]
  unfold term
  have h := exps n m (by have := mem_range.mp hm; omega)
  have e : tri n - tri (n-m) + (n-m)*(n-m) = tri m + n*(n-m) := by
    have H := mem_range.mp hm
    have a := ta (n-m) m
    rw [Nat.sub_add_cancel (by omega)] at a
    have b : n = n-m+m := by omega
    have c : n*(n-m) = (n-m+m)*(n-m) := congrArg (· * (n-m)) b
    nlinarith [Nat.sub_add_cancel h.2]
  have p := congrArg (fun i : ℕ => q^i) e
  rw [pow_add, pow_add, pow_mul q n] at p
  linear_combination (-1:ℤ)^m*qBinom q n m * p

lemma eu (k n : ℕ) : matAvoidPoly 1 k n = (1-(k:ℤ))^n := by
  induction k generalizing n with
  | zero => simp [matAvoidPoly]
  | succ k ih =>
    have p : ∀ t, prodInt t (fun j => (1-(k:ℤ))-1*(1:ℤ)^j) = (1-((k+1:ℕ):ℤ))^t := by
      intro t
      induction t with
      | zero => simp [prodInt]
      | succ t ht => rw [prodInt, ht, pow_succ]; push_cast; simp only [one_pow]; ring
    simpa [matAvoidPoly, sm, ih, term] using (expansion 1 (1-k) 1 n).trans (p n)

lemma low (q : ℤ) (k : ℕ) :
    matAvoidPoly q k 1 = q-k ∧
    2*matAvoidPoly q k 2 = 2*q^4-2*k*q^3+((k:ℤ)^2-3*k)*q^2+((k:ℤ)^2+k)*q := by
  have z : ∀ t, matAvoidPoly q t 0 = 1 := by
    intro t
    induction t <;> simp [matAvoidPoly, sumInt, qBinom, *]
  induction k with
  | zero => norm_num [matAvoidPoly]
  | succ k ih =>
    norm_num [matAvoidPoly, sumInt, tri, qBinom, z, ih.1]
    constructor
    · ring
    · linear_combination ih.2

section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def ev (l a d b c : K) : ℤ := if (a-l)*(d-l) = b*c then 1 else 0

def mass (f : K → K → K → K → ℤ) := ∑ a, ∑ d, ∑ b, ∑ c, f a d b c

lemma fiber (l a d : K) :
    ∑ b, ∑ c, ev l a d b c = (Fintype.card K:ℤ)-1 +
      (if (a-l)*(d-l) = 0 then (Fintype.card K:ℤ) else 0) := by
  let t := (a-l)*(d-l)
  have h (b : K) : ∑ c, ev l a d b c = 1 +
      if b = 0 then (if t = 0 then (Fintype.card K:ℤ) else 0)-1 else 0 := by
    by_cases hb : b = 0
    · subst b
      by_cases ht : (a-l)*(d-l) = 0 <;> simp [ev,t,ht]
    have eq (c : K) : (a-l)*(d-l) = b*c ↔ t/b = c := by
      rw [div_eq_iff hb, mul_comm c]
    simp [ev,eq,hb]
  simp_rw [h]
  rw [sum_add_distrib]
  simp [t]
  ring

lemma single (l : K) :
    mass (ev l) = (Fintype.card K:ℤ)^3 + (Fintype.card K:ℤ)^2 - Fintype.card K := by
  let Q : ℤ := Fintype.card K
  have row (a : K) : ∑ d, ∑ b, ∑ c, ev l a d b c =
      Q*(Q-1) + Q + if a=l then Q^2-Q else 0 := by
    simp_rw [fiber]
    rw [sum_add_distrib]
    by_cases h : a = l <;> simp [mul_eq_zero,sub_eq_zero,h,Q] <;> ring
  unfold mass
  simp_rw [row]
  rw [sum_add_distrib]
  simp [Q]
  ring

omit [Fintype K] [DecidableEq K] in
lemma traceEq {l u a d b c : K} (h : l ≠ u) (e : (a-l)*(d-l) = b*c) :
    (a-u)*(d-u) = b*c ↔ d = l+u-a := by
  constructor
  · intro f
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (l-u)*(d-(l+u-a)) = 0 by linear_combination f - e)).resolve_left
    exact sub_ne_zero.mpr h
  · rintro rfl
    linear_combination e

lemma pair (l u : K) (h : l ≠ u) :
    mass (fun a d b c => ev l a d b c * ev u a d b c) =
      (Fintype.card K:ℤ)^2 + Fintype.card K := by
  have aux (a d b c : K) : ev l a d b c * ev u a d b c =
      if d=l+u-a then ev l a d b c else 0 := by
    by_cases e : (a-l)*(d-l) = b*c
    · simp [ev,e,traceEq h e]
    · simp [ev,e]
  unfold mass
  simp_rw [aux, ← ite_sum_zero, sum_ite_eq', mem_univ, if_true, fiber]
  let Q : ℤ := Fintype.card K
  have g (a : K) : (if (a-l)*(l+u-a-l) = 0 then Q else 0) =
      (if a=l then Q else 0) + if a=u then Q else 0 := by
    simp only [show l+u-a-l = u-a by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    by_cases e : a=l
    · subst a; simp [h]
    · simp [e,eq_comm]
  change ∑ a : K, (Q-1 + if (a-l)*(l+u-a-l) = 0 then Q else 0) = _
  simp_rw [g, sum_add_distrib]
  simp [Q]
  ring

def av (S : List K) (a d b c : K) : ℤ :=
  if ∃ l ∈ S, (a-l)*(d-l) = b*c then 0 else 1

omit [Fintype K] in
lemma avStep (l : K) (S : List K) (a d b c : K) :
    av (l::S) a d b c = av S a d b c - ev l a d b c * av S a d b c := by
  by_cases e : (a-l)*(d-l) = b*c <;> simp [av,ev,e]

omit [Fintype K] in
lemma noThird (l u : K) (S : List K) (h : l ≠ u)
    (hl : ∀ v ∈ S, l ≠ v) (hu : ∀ v ∈ S, u ≠ v) (a d b c : K) :
    ev l a d b c * (ev u a d b c * av S a d b c) = ev l a d b c * ev u a d b c := by
  by_cases e : (a-l)*(d-l) = b*c
  · by_cases f : (a-u)*(d-u) = b*c
    · have z : ¬∃ v ∈ S, (a-v)*(d-v) = b*c := by
        rintro ⟨v,hv,g⟩
        apply hu v hv
        exact add_left_cancel (sub_left_inj.mp (((traceEq h e).mp f).symm.trans
          ((traceEq (hl v hv) e).mp g)))
      simp [av,z]
    · simp [ev,f]
  · simp [ev,e]

omit [Field K] [DecidableEq K] in
lemma massSub (f g : K → K → K → K → ℤ) :
    mass (fun a d b c => f a d b c - g a d b c) = mass f - mass g := by
  simp [mass,sum_sub_distrib]

lemma restricted (l : K) (S : List K) (hl : ∀ v ∈ S, l ≠ v) (hs : NoDup S) :
    mass (fun a d b c => ev l a d b c * av S a d b c) =
    (Fintype.card K:ℤ)^3 + (Fintype.card K:ℤ)^2 - Fintype.card K -
      S.length*((Fintype.card K:ℤ)^2+Fintype.card K) := by
  induction S with
  | nil => simpa [av] using single l
  | cons u S ih =>
    rw [NoDup] at hs
    have h := hl u (by simp)
    have t : ∀ v ∈ S, l ≠ v := fun v hv => hl v (by simp [hv])
    simp_rw [avStep, mul_sub, noThird l u S h t hs.1]
    rw [massSub (fun a d b c => ev l a d b c * av S a d b c)
      (fun a d b c => ev l a d b c * ev u a d b c), ih t hs.2, pair l u h, List.length_cons]
    push_cast
    ring

lemma avoid (S : List K) (hs : NoDup S) :
    mass (av S) = matAvoidPoly (Fintype.card K) S.length 2 := by
  induction S with
  | nil => simp [mass,av,matAvoidPoly]; ring
  | cons l S ih =>
    rw [NoDup] at hs
    rw [show av (l::S) = _ from funext fun a => funext fun d => funext fun b =>
      funext fun c => avStep l S a d b c, massSub (av S)
      (fun a d b c => ev l a d b c * av S a d b c), restricted l S hs.1 hs.2,
      ih hs.2, List.length_cons]
    have x := (low (Fintype.card K) S.length).2
    have y := (low (Fintype.card K) (S.length+1)).2
    push_cast at y
    linarith
end

lemma fold (q : ℕ) (f : Fin q → ℕ) :
    (((finList q).map f).foldl (· + ·) 0 : ℕ) = ∑ i, f i := by
  have aux (l : List ℕ) (a : ℕ) : l.foldl (· + ·) a = a + l.sum := by
    induction l generalizing a <;> simp [*,add_assoc]
  rw [aux, zero_add]
  induction q with
  | zero => simp [finList]
  | succ q ih => rw [finList, List.map_cons, List.map_map, List.sum_cons, ih, Fin.sum_univ_succ]; rfl

lemma cnt (q : ℕ) (p : Fin q → Bool) :
    countBool p (finList q) = ∑ i, if p i then 1 else 0 := by
  rw [← fold]
  have aux (l : List (Fin q)) (a : ℕ) :
      (l.map (fun i => if p i then 1 else 0)).foldl (· + ·) a = a + countBool p l := by
    induction l generalizing a <;> simp [countBool, *,add_assoc]
  rw [aux,zero_add]

lemma mc {q : ℕ} (p : Mat2 q → Bool) :
    (countMat2 p : ℤ) = ∑ a, ∑ d, ∑ b, ∑ c, if p (a,b,c,d) then (1:ℤ) else 0 := by
  simp only [countMat2,fold,cnt]
  push_cast
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s := univ) (t := univ) (f := fun d b => ∑ c, if p (a,b,c,d) then (1:ℤ) else 0)]
  apply sum_congr rfl
  intro b _
  exact sum_comm

abbrev fieldOf {q : ℕ} (F : ConcreteFinField q) : Field (Fin q) :=
  letI : Add (Fin q) := ⟨F.add⟩
  letI : Mul (Fin q) := ⟨F.mul⟩
  letI : Zero (Fin q) := ⟨F.zero⟩
  letI : One (Fin q) := ⟨F.one⟩
  letI : Neg (Fin q) := ⟨F.neg⟩
  letI : Inv (Fin q) := ⟨fun x => if x = F.zero then F.zero else F.inv x⟩
  Field.ofMinimalAxioms (Fin q) F.add_assoc
    (fun a => (F.add_comm _ _).trans (F.add_zero a))
    (fun a => (F.add_comm _ _).trans (F.add_neg a))
    F.mul_assoc F.mul_comm (fun a => (F.mul_comm _ _).trans (F.mul_one a))
    (fun a ha => by
      change F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
      change a ≠ F.zero at ha
      rw [if_neg ha, F.mul_inv a ha])
    (by change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero; simp)
    F.left_distrib ⟨F.zero,F.one,F.zero_ne_one⟩

def test {K : Type} [Field K] (a b c d l : K) := (a-l)*(d-l) = b*c
lemma testEq {K : Type} [Field K] (a b c d l : K) :
    (a-l)*(d-l)-b*c = 0 ↔ test a b c d l := sub_eq_zero

lemma concrete {q : ℕ} (F : ConcreteFinField q) :
    (∀ S, NoDup S → (countAvoid2 F S : ℤ) = matAvoidPoly q S.length 2) ∧
    ∀ l u, (countEig2 F l : ℤ) = (q:ℤ)^3 + (q:ℤ)^2 - q ∧
    (l ≠ u → (countEigPair2 F l u : ℤ) = (q:ℤ)^2 + q) := by
  let : Field (Fin q) := fieldOf F
  have E (a b c d l : Fin q) : isEigenvalue2 F (a,b,c,d) l = true ↔
      test a b c d l := by
    simp only [isEigenvalue2, beq_iff_eq]
    exact testEq a b c d l
  constructor
  · intro S hs
    rw [countAvoid2, mc]
    have A := avoid S hs
    rw [Fintype.card_fin] at A
    rw [← A]
    unfold mass
    refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun c _ => ?_
    simp only [av,Bool.not_eq_true', ← Bool.not_eq_true,List.any_eq_true,E,test,ite_not]
    split_ifs <;> rfl
  intro l u
  constructor
  · rw [countEig2, mc]
    simpa only [mass,ev,E,test,Fintype.card_fin] using single l
  intro h
  rw [countEigPair2, mc]
  have helper (P Q : Prop) [Decidable P] [Decidable Q] :
      (if P then (1:ℤ) else 0)*(if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
    split_ifs <;> simp_all only [mul_zero,zero_mul,one_mul] <;> tauto
  simpa only [mass,ev,E,test,helper,Bool.and_eq_true,Fintype.card_fin] using pair l u h

lemma oneCount {q : ℕ} (S : List (Fin q)) (hs : NoDup S) :
    (countAvoid1 S : ℤ) = matAvoidPoly q S.length 1 := by
  have nd : S.Nodup := by
    induction S with
    | nil => simp
    | cons l S ih =>
      rw [NoDup] at hs
      exact List.nodup_cons.mpr ⟨fun h => hs.1 l h rfl, ih hs.2⟩
  rw [(low _ _).1, countAvoid1, cnt]
  push_cast
  have e (i : Fin q) :
      (if (!(S.any fun l => i == l)) then (1:ℤ) else 0) =
      1 - if i ∈ S.toFinset then 1 else 0 := by
    by_cases h : i ∈ S <;> simp [← Bool.not_eq_true,List.any_eq_true,h]
  simp_rw [e, sum_sub_distrib]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp [List.toFinset_card_of_nodup nd]

lemma zn {K : Type} (R : Field K) : R.zero ≠ R.one := zero_ne_one

lemma witness (q : ℕ) [Fact q.Prime] : Nonempty (ConcreteFinField q) := by
  let e := Fintype.equivOfCardEq (α := Fin q) (β := ZMod q) (by simp [ZMod.card])
  let R := e.field
  exact ⟨⟨R.zero,R.one,R.add,R.neg,R.mul,R.inv,
    zn R,
    R.add_comm,R.add_assoc,R.add_zero,fun a => (R.add_comm _ _).trans (R.neg_add_cancel a),
    R.mul_comm,R.mul_assoc,R.mul_one,R.left_distrib,R.mul_inv_cancel⟩⟩

end MatrixCount

open MatrixCount

theorem OMA.solution : type_of% @OMA.S_mo_490916.main := by
  refine ⟨⟨witness 2, witness 3⟩, fun q F S h => ⟨oneCount S h, (concrete F).1 S h⟩,
    fun q F => (concrete F).2, cancel, conv, MatrixCount.unique, ?_, low, ?_, ?_⟩
  · intro q n
    refine ⟨gl q n, ?_⟩
    rw [matAvoidPoly]
    simp_rw [gl]
  · intro q
    have h := low q 2
    norm_num at h
    exact ⟨h.1, by linarith [h.2]⟩
  · intro k n
    refine ⟨eu k n, fun hn => ?_, ?_⟩
    · simpa [zero_pow (show n ≠ 0 by omega)] using eu 1 n
    · simpa using eu 2 n
