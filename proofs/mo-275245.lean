import OMAStatements.S_mo_275245
import Mathlib

open OMA.S_mo_275245
namespace Groth

variable {O P Q G : Type} {C : O → O → O → Prop} {D : P → P → P → Prop}
  {E : Q → Q → Q → Prop} [AddCommGroup G]

abbrev Exact (C : O → O → O → Prop) (f : O → G) :=
  ∀ a b c, C a b c → f c = f a + f b

lemma sep {x y : K0 O C}
    (h : ∀ (T : Type) [AddCommGroup T] (f : O → T) (hf : Exact C f),
      k0Lift f hf x = k0Lift f hf y) : x = y := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound h

lemma scale (z : ℤ) (x : G) : zsmulGroup z x = z • x := by
  have hn (n : ℕ) : nsmulGroup n x = n • x := by
    induction n with
    | zero => simp [nsmulGroup]
    | succ n ih => rw [nsmulGroup, ih, succ_nsmul]
  cases z with
  | ofNat n => simp [zsmulGroup, hn]
  | negSucc n => rw [zsmulGroup, hn, negSucc_zsmul]

variable {f : O → G} (hf : Exact C f)

lemma gen (a : O) : k0Lift f hf (k0Class a) = f a := by
  change evalFree f [(1,a)] = _
  simp [evalFree, scale]

instance : Zero (K0 O C) := ⟨k0Zero⟩
instance : Add (K0 O C) := ⟨k0Add⟩
instance : Neg (K0 O C) := ⟨k0Neg⟩

lemma plus (x y : K0 O C) :
    k0Lift f hf (x + y) = k0Lift f hf x + k0Lift f hf y := by
  induction x using Quot.ind with
  | _ l =>
    induction y using Quot.ind with
    | _ m =>
      change evalFree f (l ++ m) = evalFree f l + evalFree f m
      induction l with
      | nil => simp [evalFree]
      | cons a l ih => simp [evalFree, ih, add_assoc]

lemma minus (x : K0 O C) : k0Lift f hf (-x) = -k0Lift f hf x := by
  induction x using Quot.ind with
  | _ l =>
    change evalFree f (negFree l) = -evalFree f l
    induction l with
    | nil => simp [evalFree, negFree]
    | cons a l ih => simp [negFree, evalFree, scale, ih, add_comm]

lemma nilval : k0Lift f hf (0 : K0 O C) = 0 := rfl

instance groupK : AddCommGroup (K0 O C) where
  nsmul := k0Nsmul
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul := zsmulRec
  add_assoc x y z := by
    apply sep
    intros
    simp only [plus, add_assoc]
  add_comm x y := by
    apply sep
    intros
    simp only [plus, add_comm]
  zero_add x := by
    apply sep
    intros
    simp only [plus, nilval, zero_add]
  add_zero x := by
    apply sep
    intros
    simp only [plus, nilval, add_zero]
  neg_add_cancel x := by
    apply sep
    intros
    simp only [plus, minus, nilval, neg_add_cancel]

lemma tri {a b c : O} (h : C a b c) :
    k0Class (Cone := C) c = k0Class a + k0Class b := by
  apply sep
  intro T _ g hg
  rw [plus, gen, gen, gen, hg a b c h]

def liftK (f : O → G) (h : Exact C f) : K0 O C →+ G :=
  AddMonoidHom.mk' (k0Lift f h) (plus h)

lemma onGen (a : O) : liftK f hf (k0Class a) = f a := gen hf a

def rep (C : O → O → O → Prop) (l : List (ℤ × O)) : K0 O C :=
  Quot.mk (K0Rel O C) l

lemma uniqueK (g : K0 O C →+ G) (h : ∀ a, g (k0Class a) = f a)
    (x : K0 O C) : g x = k0Lift f hf x := by
  induction x using Quot.ind with
  | _ l =>
    change g (rep C l) = evalFree f l
    induction l with
    | nil => exact map_zero g
    | cons a l ih =>
      obtain ⟨z,a⟩ := a
      have e : rep C ((z,a)::l) =
          z • k0Class (Cone := C) a + rep C l := by
        apply sep
        intro T _ p hp
        change evalFree p ((z,a)::l) = liftK p hp (z • k0Class a + rep C l)
        rw [map_add, map_zsmul, onGen, evalFree, scale]
        rfl
      rw [e, map_add, map_zsmul, h, ih, evalFree, scale]

lemma agree (g k : K0 O C → G)
    (hg : ∀ x y, g (x+y) = g x + g y)
    (hk : ∀ x y, k (x+y) = k x + k y)
    (h : ∀ a, g (k0Class a) = k (k0Class a)) (x : K0 O C) : g x = k x := by
  have he : Exact C (fun a => k (k0Class a)) := by
    intro a b c t
    dsimp only
    rw [tri t, hk]
  exact (uniqueK he (AddMonoidHom.mk' g hg) h x).trans
    (uniqueK he (AddMonoidHom.mk' k hk) (fun _ => rfl) x).symm

lemma shiftK (s : O → O) (z : O) (hz : C z z z) (hs : ∀ a, C a (s a) z) (a : O) :
    k0Class (Cone := C) (s a) = -k0Class a := by
  have h : k0Class (Cone := C) z = 0 := by
    exact add_left_cancel ((tri hz).symm.trans (add_zero _).symm)
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans ((tri (hs a)).symm.trans h))

lemma bilift (m : O → P → Q)
    (l : ∀ a b c x, C a b c → E (m a x) (m b x) (m c x))
    (r : ∀ a x y z, D x y z → E (m a x) (m a y) (m a z)) :
    ∃ B : K0 O C →+ K0 P D →+ K0 Q E,
      ∀ a x, B (k0Class a) (k0Class x) = k0Class (m a x) := by
  let u (a : O) : K0 P D →+ K0 Q E :=
    liftK (fun x => k0Class (m a x)) (fun x y z t => tri (r a x y z t))
  have hu (a x) : u a (k0Class x) = k0Class (m a x) := onGen _ _
  have he : Exact C u := by
    intro a b c t
    ext x
    apply agree (u c) (u a + u b : K0 P D →+ K0 Q E) (map_add _) (map_add _)
    intro y
    simp only [AddMonoidHom.add_apply, hu, tri (l a b c y t)]
  exact ⟨liftK u he, fun a x => by rw [onGen, hu]⟩

lemma completion {N : Type} [AddCommMonoid N] {R : N → N → N → Prop}
    (hr : ∀ a b, R a b (a+b)) (j : N → G) (hj : Exact R j)
    (inj : Function.Injective j) (diff : ∀ x, ∃ a b, x = j a - j b) :
    ∃ (t : K0 N R →+ G) (s : G → K0 N R),
      (∀ x, s (t x) = x) ∧ (∀ y, t (s y) = y) ∧ ∀ a, t (k0Class a) = j a := by
  choose p q h using diff
  let k : N → K0 N R := k0Class
  have hk (a b) : k (a+b) = k a + k b := tri (hr a b)
  have ja (a b) : j (a+b) = j a + j b := hj _ _ _ (hr a b)
  let s (x : G) := k (p x) - k (q x)
  have hs (a b) : s (j a - j b) = k a - k b := by
    let x := j a - j b
    have e : p x + b = a + q x := by
      apply inj
      rw [ja, ja]
      exact sub_eq_sub_iff_add_eq_add.mp (h x).symm
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← hk, ← hk, e])
  have sa (x y) : s (x+y) = s x + s y := by
    rw [h x, h y, hs, hs, sub_add_sub_comm, ← ja, ← ja, hs, hk, hk, sub_add_sub_comm]
  refine ⟨liftK j hj, s, ?_, ?_, onGen hj⟩
  · intro x
    apply agree (fun y => s (liftK j hj y)) (fun y => y)
    · intros; simp only [map_add, sa]
    · intros; rfl
    · intro a
      have jz : j 0 = 0 := map_zero (AddMonoidHom.mk' j ja)
      have kz : k 0 = 0 := map_zero (AddMonoidHom.mk' k hk)
      rw [onGen]
      simpa only [jz, kz, sub_zero] using hs a 0
  · intro y
    change liftK j hj (k0Class (p y) - k0Class (q y)) = y
    rw [map_sub, onGen, onGen, ← h y]

lemma sumN (n : ℕ) (u : Fin n → ℕ) : sumFinNat n u = ∑ i, u i := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => rw [sumFinNat, ih, Fin.sum_univ_castSucc]; rfl

lemma sumZ (n : ℕ) (u : Fin n → ℤ) : sumFinInt n u = ∑ i, u i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, ih, Fin.sum_univ_castSucc]; rfl

lemma system (r : ℕ) :
    IsExactEndoSystem (VecCone r) (MatCone r) (matApply r) (matId r) (matComp r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M a b c h i
    unfold VecCone at h
    simp [matApply, sumN, h, mul_add, Finset.sum_add_distrib]
  · intro M N P h x i
    unfold MatCone at h
    simp [matApply, sumN, h, add_mul, Finset.sum_add_distrib]
  · intro x
    funext i
    simp [matApply, matId, sumN]
  · intro M N x
    funext i
    simp only [matApply, matComp, sumN, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  · intro M N P L h i j
    unfold MatCone at h
    simp [matComp, sumN, h, add_mul, Finset.sum_add_distrib]
  · intro L M N P h i j
    unfold MatCone at h
    simp [matComp, sumN, h, mul_add, Finset.sum_add_distrib]

lemma azero {A B : Type} [AddCommGroup A] [AddCommGroup B] {u : A → B}
    (h : ∀ x y, u (x+y) = u x + u y) : u 0 = 0 :=
  map_zero (AddMonoidHom.mk' u h)

end Groth
open Groth

theorem OMA.solution : type_of% @OMA.S_mo_275245.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro A B _ _ d e f hd he hf
    constructor
    · intro h
      have hh (a b) : f (d a) + (e (f a) + e (e b)) = 0 := by
        simpa only [coneDiff, he] using congrArg Prod.snd (h (a,b))
      refine ⟨fun a => congrArg Prod.fst (h (a,0)), ?_, ?_⟩
      · intro b
        simpa [azero hd, azero he, azero hf] using hh 0 b
      · intro a
        simpa [azero he] using hh a 0
    · rintro ⟨h,k,l⟩ ⟨a,b⟩
      simp [coneDiff, h, he, k, l]
  · intro A _ d hd p
    simp [coneDiff, coneIdHomotopy, azero hd, add_comm p.1]
  · intro O C
    refine ⟨add_assoc, add_comm, fun x => ⟨zero_add x, neg_add_cancel x⟩,
      fun _ _ _ h => tri h, shiftK, ?_⟩
    intro G _ f hf
    exact ⟨gen hf, plus hf, fun g h hg _ _ => uniqueK hf (AddMonoidHom.mk' g hg) h⟩
  · intro O P C D m u c h
    obtain ⟨r,l,idm,cm,cl,cr⟩ := h
    obtain ⟨A, ha⟩ := bilift m (fun a b d x t => l a b d t x) r
    obtain ⟨B, hb⟩ := bilift c cl cr
    have unit (x : K0 O C) : A (k0Class u) x = x := by
      apply agree (A (k0Class u)) (fun y => y) (map_add _) (fun _ _ => rfl)
      intro a
      rw [ha, idm]
    refine ⟨fun a => A a, fun a => B a, ha, hb, fun a => map_add (A a),
      ?_, unit, ?_, ?_, ?_⟩
    · intro a b x
      exact congrArg (fun g : K0 O C →+ K0 O C => g x) (map_add A a b)
    · intro a b x
      apply agree (fun y => A (B y b) x) (fun y => A y (A b x))
      · intros; simp only [map_add, AddMonoidHom.add_apply]
      · intros; simp only [map_add, AddMonoidHom.add_apply]
      intro F
      apply agree (fun y => A (B (k0Class F) y) x) (fun y => A (k0Class F) (A y x))
      · intros; simp only [map_add, AddMonoidHom.add_apply]
      · intros; simp only [map_add, AddMonoidHom.add_apply]
      intro H
      apply agree (A (B (k0Class F) (k0Class H)))
        (fun y => A (k0Class F) (A (k0Class H) y)) (map_add _)
      · intros; simp only [map_add]
      intro y
      rw [hb, ha, ha, ha, cm]
    · intro s z hz hs x
      change A (k0Class s) x = -x
      apply agree (A (k0Class s)) (fun y => -y) (map_add _)
      · intros; simp [add_comm]
      intro y
      rw [ha, shiftK (m s) z hz hs]
    · intro x hx n hn hzero
      apply hx n hn
      change n • (k0Class (Cone := D) u) = 0 at hzero
      change n • x = 0
      have e := congrArg (fun y => A y x) hzero
      simpa only [map_nsmul, AddMonoidHom.nsmul_apply, unit, map_zero,
        AddMonoidHom.zero_apply] using e
  · intro r
    refine ⟨system r, ?_⟩
    let j (v : Fin r → ℕ) (i : Fin r) : ℤ := v i
    let k (M : Fin r → Fin r → ℕ) (i l : Fin r) : ℤ := M i l
    obtain ⟨t,s,st,ts,ht⟩ := completion (R := VecCone r)
      (fun _ _ _ => rfl) j
      (by intro a b c h; funext i; simp [j, h i])
      (by intro a b h; funext i; simpa [j] using congrFun h i)
      (by
        intro v
        refine ⟨fun i => (v i).toNat, fun i => (-v i).toNat, ?_⟩
        funext i
        simp only [Pi.sub_apply, j]
        omega)
    obtain ⟨T,S,ST,TS,hT⟩ := completion (R := MatCone r)
      (fun _ _ _ _ => rfl) k
      (by intro a b c h; funext i l; simp [k, h i l])
      (by intro a b h; funext i l; simpa [k] using congrFun (congrFun h i) l)
      (by
        intro M
        refine ⟨fun i l => (M i l).toNat, fun i l => (-M i l).toNat, ?_⟩
        funext i l
        simp only [Pi.sub_apply, k]
        omega)
    refine ⟨t,s,T,S,st,ts,ST,TS,?_,?_⟩
    · intro M v
      rw [ht, hT, ht]
      funext i
      simp [j, k, matApply, matVecInt, sumN, sumZ]
    · intro M N
      rw [hT, hT, hT]
      funext i l
      simp [k, matComp, matMulInt, sumN, sumZ]
  · let C := fun (_ _ _ : Unit) => True
    let D := fun (_ _ _ : Unit) => False
    refine ⟨Unit, Unit, C, D, fun _ x => x, (), fun _ _ => (), ?_, ?_, ?_⟩
    · simp [IsExactEndoSystem, C, D]
    · intro x
      change x = (0 : K0 Unit C)
      apply agree (fun y => y) (fun _ => (0 : K0 Unit C)) (fun _ _ => rfl)
        (by intros; simp)
      intro a
      have e := tri (C := C) (a := a) (b := a) (c := a) trivial
      exact add_left_cancel (e.symm.trans (add_zero _).symm)
    · have h : Exact D (fun _ => (1 : ℤ)) := by intro a b c t; exact t.elim
      intro e
      have u := congrArg (k0Lift _ h) e
      rw [gen] at u
      change (1 : ℤ) = 0 at u
      exact one_ne_zero u
