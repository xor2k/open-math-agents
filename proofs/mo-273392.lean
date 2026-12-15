import OMAStatements.S_mo_273392
import Mathlib

open OMA.S_mo_273392
open OMA.S_mo_273392 (singleton isEmpty)
namespace Help273
abbrev RingD := OMA.S_mo_273392.CommRing
abbrev V (n : Nat) := Fin n → Bool
def E {n : Nat} : V n := fun _ => false
variable {n r : Nat} (R : RingD) {A B : V n} {g : Fin n → Nat × Nat}

lemma az (x : R.Carrier) : R.add x R.zero = x := by rw [R.add_comm, R.zero_add]

lemma cancel {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have t := congrArg (R.add (R.neg a)) h
  rwa [← R.add_assoc, ← R.add_assoc, R.add_comm (R.neg a), R.add_neg,
    R.zero_add, R.zero_add] at t

lemma mz (x : R.Carrier) : R.mul x R.zero = R.zero := by
  apply cancel R (a := R.mul x R.zero)
  rw [← R.left_distrib, R.zero_add, az]

lemma zm (x : R.Carrier) : R.mul R.zero x = R.zero := by rw [R.mul_comm, mz]

lemma sz (k : Nat) (x : R.Carrier) : rsign R k x = R.zero ↔ x = R.zero := by
  unfold rsign
  split
  · rfl
  constructor
  · intro h
    simpa only [h, az] using R.add_neg x
  · rintro rfl
    simpa only [R.zero_add] using R.add_neg R.zero

lemma empty : subsetCard A = 0 ↔ A = E := by
  induction n with
  | zero => exact iff_of_true rfl (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [subsetCard, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨h,t⟩
      funext i
      cases i using Fin.cases with
      | zero => split at h <;> simp_all [Help273.E]
      | succ i => exact congrFun t i
    · rintro rfl
      exact ⟨by simp [Help273.E],rfl⟩

lemma sub : isSub A B = true ↔ ∀ i, A i = true → B i = true := by
  induction n with
  | zero => exact iff_of_true rfl (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [isSub, Bool.and_eq_true, ih, Fin.forall_fin_succ]
    apply and_congr_left'
    change ((!A 0 || B 0) = true) ↔ _
    cases A 0 <;> simp

lemma dis : isDisjoint A B = true ↔ ∀ i, A i = true → B i = false := by
  induction n with
  | zero => exact iff_of_true rfl (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [isDisjoint, Bool.and_eq_true, ih, Fin.forall_fin_succ]
    apply and_congr_left'
    change (!(A 0 && B 0)) = true ↔ _
    cases A 0 <;> simp

lemma basis (A B : V n) : extBasis R A B = if B = A then R.one else R.zero := by
  have h : (isSub A B && isSub B A) = true ↔ B = A := by
    rw [Bool.and_eq_true, sub, sub]
    constructor
    · rintro ⟨h,k⟩
      exact funext fun i => Bool.eq_iff_iff.mpr ⟨k i,h i⟩
    · rintro rfl
      simp
  simp only [extBasis,h]

lemma card (h : isDisjoint A B = true) :
    subsetCard (boolUnion A B) = subsetCard A + subsetCard B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [isDisjoint, Bool.and_eq_true] at h
    rw [subsetCard, subsetCard, subsetCard, show (fun i : Fin n => boolUnion A B i.succ) =
      boolUnion (fun i => A i.succ) (fun i => B i.succ) from rfl, ih h.2]
    have t := h.1
    unfold boolUnion
    simp only [Fin.mk_zero] at t ⊢
    by_cases ha : A 0 = true <;> by_cases hb : B 0 = true <;>
      simp [ha,hb] at t ⊢ <;> omega

lemma deg0 : ∀ {m} (f : Fin m → Nat × Nat), biDegP f E = 0 ∧ biDegQ f E = 0 := by
    intro m f
    induction m with
    | zero => exact ⟨rfl,rfl⟩
    | succ m ih =>
      simp [biDegP,biDegQ, E]
      exact ih (fun i => f i.succ)

lemma sing (g : Fin n → Nat × Nat) (i : Fin n) :
    subsetCard (singleton i) = 1 ∧ biDegP g (singleton i) = (g i).1 ∧
    biDegQ g (singleton i) = (g i).2 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have t := deg0 (fun i : Fin n => g i.succ)
      have e : subsetCard (E (n := n)) = 0 := empty.mpr rfl
      simp [subsetCard,biDegP,biDegQ,OMA.S_mo_273392.singleton,Fin.succ_ne_zero]
      exact ⟨e,t⟩
    | succ i =>
      simp [subsetCard,biDegP,biDegQ,OMA.S_mo_273392.singleton,Ne.symm (Fin.succ_ne_zero i)]
      exact ih (fun j => g j.succ) i

lemma peel (h : A ≠ E) : ∃ (i : Fin n) (B : V n),
    isDisjoint (singleton i) B = true ∧ boolUnion (singleton i) B = A ∧
    subsetCard A = 1 + subsetCard B := by
  obtain ⟨i,hi⟩ : ∃ i, A i = true := by
    by_contra! t
    exact h (funext fun i => Bool.eq_false_iff.mpr (t i))
  let B := boolDiff A (singleton i)
  have f : isDisjoint (singleton i) B = true := by
    rw [dis]
    intro j hj
    simp [B,boolDiff,hj]
  have u : boolUnion (singleton i) B = A := by
    funext j
    by_cases hj : j = i <;> simp [boolUnion,B,boolDiff,OMA.S_mo_273392.singleton,hj,hi]
  exact ⟨i,B,f,u,by rw [← u,card f,(sing (fun _ => (0,0)) i).1]⟩

lemma kl (g : Fin n → Nat × Nat) (B : V n) : koszulCount g E B = 0 := by
  have z : ∀ {m} (f : Fin m → Nat × Nat), oddCount f E = 0 := by
    intro m f
    induction m with
    | zero => rfl
    | succ m ih =>
      simp [oddCount,E]
      exact ih _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [koszulCount]
    change (if _ then oddCount (fun i : Fin n => g i.succ) E else 0) +
      koszulCount (fun i : Fin n => g i.succ) E (fun i => B i.succ) = 0
    simp [z,ih]

lemma kr (g : Fin n → Nat × Nat) (A : V n) : koszulCount g A E = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [koszulCount,E]
    exact ih _ _

lemma prim (g : Fin n → Nat × Nat) (u : ExtAlg R n) :
    IsPrimitive g u ↔ ∀ S, subsetCard S ≠ 1 → u S = R.zero := by
  have ee : ∀ S : V n, isEmpty S = true ↔ S = E := by
    intro S
    simp [OMA.S_mo_273392.isEmpty,empty]
  have l (S : V n) : boolUnion E S = S := by funext i; simp [boolUnion,E]
  have k (S : V n) : boolUnion S E = S := by funext i; simp [boolUnion,E]
  have dl (S : V n) : isDisjoint E S = true := dis.mpr (by simp [E])
  have dr (S : V n) : isDisjoint S E = true := dis.mpr (by simp [E])
  constructor
  · intro h S hs
    by_cases t : S = E
    · subst S
      have a := h E E
      simp only [extComul,dl,kl,l,extInl,extInr,ee,if_true] at a
      apply cancel R (a := u E)
      rw [az]
      exact a.symm
    obtain ⟨i,B,f,v,c⟩ := peel t
    have ne : singleton i ≠ E := fun e => by
      have := (sing g i).1
      rw [empty.mpr e] at this
      contradiction
    have nb : B ≠ E := fun e => hs (by rw [c,empty.mpr e])
    simpa only [extComul,f,if_true,v,extInl,extInr,ee,ne,nb,if_false,R.zero_add,sz]
      using h (singleton i) B
  · intro h A B
    have z := h E (by rw [empty.mpr rfl]; decide)
    unfold extComul extInl extInr
    by_cases a : A = E
    · subst A
      simp only [dl,kl,l,if_true,ee,z,ite_self,R.zero_add]
      rfl
    by_cases b : B = E
    · subst B
      simp only [dr,kr,k,if_true,ee,a,if_false,az]
      rfl
    simp only [ee,a,b,if_false,R.zero_add]
    split
    · rename_i f
      apply (sz R _ _).mpr
      apply h
      rw [card f]
      have := mt empty.mp a
      have := mt empty.mp b
      omega
    · rfl

lemma sumZ (f : V n → R.Carrier) (h : ∀ i, f i = R.zero) : sumBool R n f = R.zero := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [sumBool,ih _ (fun _ => h _),ih _ (fun _ => h _),R.zero_add]

def cons (b : Bool) (S : V n) : V (n+1) := Fin.cases b S

lemma delta (f : V n → R.Carrier) (T : V n) (h : ∀ i, i ≠ T → f i = R.zero) :
    sumBool R n f = f T := by
  induction n with
  | zero =>
    rw [sumBool]
    exact congrArg f (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have eq : cons (T 0) (fun i => T i.succ) = T := by
      funext i
      cases i using Fin.cases <;> simp [cons]
    have a (b : Bool) (hb : b ≠ T 0) : sumBool R n (fun S => f (cons b S)) = R.zero := by
      apply sumZ
      intro i
      exact h _ (fun e => hb (congrFun e 0))
    have c : sumBool R n (fun S => f (cons (T 0) S)) = f T := by
      rw [ih _ (fun i => T i.succ),eq]
      intro i hi
      apply h
      intro e
      exact hi (funext fun j => by simpa [cons] using congrFun e j.succ)
    rw [sumBool]
    cases t : T 0
    · rw [t] at c
      exact (congrArg₂ R.add c (a true (by simp [t]))).trans (az R _)
    · rw [t] at c
      exact (congrArg₂ R.add (a false (by simp [t])) c).trans (R.zero_add _)

variable {R} (d : HopfDiff R g r)

lemma linear {m : Nat} (F : V m → ExtAlg R n) (A : V n) :
    d.toFun (fun S => sumBool R m (fun i => F i S)) A =
      sumBool R m (fun i => d.toFun (F i) A) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumBool]
    exact (d.map_add _ _ A).trans (congrArg₂ R.add
      (ih (fun i => F (cons false i))) (ih (fun i => F (cons true i))))

lemma expand (u : ExtAlg R n) (A : V n) :
    sumBool R n (fun S => R.mul (d.toFun (extBasis R S) A) (u S)) = d.toFun u A := by
  have t := linear d (fun i => extScale (u i) (extBasis R i)) A
  have eq : (fun S => sumBool R n (fun i => extScale (u i) (extBasis R i) S)) = u := by
    funext S
    rw [delta R _ S]
    · simp [extScale,basis,R.mul_comm (u S),R.one_mul]
    · intro i hi
      simp [extScale,basis,Ne.symm hi,mz]
  rw [eq] at t
  simp only [d.map_scale] at t
  rw [t]
  congr 1
  funext i
  exact R.mul_comm _ _

lemma preserve (u : ExtAlg R n) (h : IsPrimitive g u) : IsPrimitive g (d.toFun u) := by
  have unit (c : R.Carrier) (S : V n) :
      extScale c (extOne R n) S = if S = E then c else R.zero := by
    by_cases t : S = E <;> simp [extScale,extOne,basis,show (fun _ : Fin n => false) = E from rfl,
      t,R.mul_comm c,R.one_mul,zm]
  have z (c : R.Carrier) (S : V n) : d.toFun (extScale c (extOne R n)) S = R.zero := by
    rw [d.map_scale,d.map_one,mz]
  have p (A B : V n) : extComul g u A B =
      R.add (if B = E then u A else R.zero) (if A = E then u B else R.zero) := by
    simp [h A B,extInl,extInr,OMA.S_mo_273392.isEmpty,empty]
  intro A B
  rw [d.coderiv]
  congr 1
  · unfold tensorMapLeft extInl
    simp only [OMA.S_mo_273392.isEmpty,decide_eq_true_eq,empty]
    rw [expand d (fun S => extComul g u S B)]
    by_cases b : B = E
    · rw [if_pos b,show (fun S => extComul g u S B) = extAdd u (extScale (u B) (extOne R n))
        by funext S; simp only [p,b,if_true,extAdd,unit],d.map_add,z,az]
    · rw [if_neg b,show (fun S => extComul g u S B) = extScale (u B) (extOne R n)
        by funext S; simp only [p,b,if_false,R.zero_add,unit],z]
  · unfold tensorMapRight extInr
    simp only [OMA.S_mo_273392.isEmpty,decide_eq_true_eq,empty]
    by_cases a : A = E
    · have deg : totDeg g E = 0 := by
        simp [totDeg,deg0]
      rw [if_pos a,show extComul g u A = extAdd (extScale (u A) (extOne R n)) u
        by funext S; simp only [p,a,if_true,extAdd,unit],d.map_add,z,R.zero_add,a,deg]
      rfl
    · rw [if_neg a,show extComul g u A = extScale (u A) (extOne R n)
        by funext S; simp only [p,a,if_false,az,unit],z,sz]

lemma genzero (odd : ∀ i, ((g i).1 = 0 ∧ (g i).2 % 2 = 1) ∨
    ((g i).2 = 0 ∧ (g i).1 % 2 = 1)) (i : Fin n) (S : V n) :
    d.toFun (extGen R i) S = R.zero := by
  have p : IsPrimitive g (extGen R i) := by
    apply (prim R _ _).mpr
    intro T ht
    have ne : T ≠ singleton i := fun e => ht (e.symm ▸ (sing g i).1)
    simp [extGen,basis,ne]
  by_contra h
  have c : subsetCard S = 1 := by
    by_contra t
    exact h ((prim R _ _).mp (preserve d _ p) S t)
  obtain ⟨j,B,_,e,k⟩ := peel (A := S) (by intro t; rw [empty.mpr t] at c; contradiction)
  have b : B = E := empty.mp (by omega)
  have s : S = singleton j := by rw [← e,b]; funext l; simp [boolUnion,E]
  have sh := d.bideg_shift (singleton i) S h
  rw [s,(sing g i).2.1,(sing g i).2.2,(sing g j).2.1,(sing g j).2.2] at sh
  have := odd i
  have := odd j
  omega

lemma product (g : Fin n → Nat × Nat) (h : isDisjoint A B = true) :
    extMul (R := R) g (extBasis R A) (extBasis R B) =
      fun S => rsign R (koszulCount g A B) (extBasis R (boolUnion A B) S) := by
  funext S
  unfold extMul
  rw [delta R _ A]
  · rw [basis,if_pos rfl,R.one_mul]
    by_cases t : S = boolUnion A B
    · subst S
      have a : isSub A (boolUnion A B) = true := sub.mpr (by simp [boolUnion]; grind)
      have b : boolDiff (boolUnion A B) A = B := by
        funext i
        have := dis.mp h i
        unfold boolDiff boolUnion
        cases hi : A i <;> simp_all
      rw [if_pos a,b,basis,basis,if_pos rfl,if_pos rfl]
    · rw [basis R (boolUnion A B),if_neg t,(sz R _ _).mpr rfl]
      split
      · rename_i f
        have ne : boolDiff S A ≠ B := by
          rintro rfl
          apply t
          funext i
          have := sub.mp f i
          unfold boolUnion boolDiff
          cases hi : A i <;> simp_all
        rw [basis,if_neg ne,sz]
      · rfl
  · intro i hi
    simp [basis,hi,zm,sz]

lemma allzero (h : ∀ (i : Fin n) S, d.toFun (extGen R i) S = R.zero)
    (u : ExtAlg R n) (S : V n) : d.toFun u S = R.zero := by
  have base (T : V n) : ∀ X, d.toFun (extBasis R T) X = R.zero := by
    induction T using (measure (fun T : V n => subsetCard T)).wf.induction with
    | h T ih =>
      intro X
      by_cases t : T = E
      · subst T; exact d.map_one X
      obtain ⟨i,B,f,e,k⟩ := peel t
      have b := ih B (show subsetCard B < subsetCard T by omega)
      have a : ∀ Y, d.toFun (extBasis R (singleton i)) Y = R.zero := h i
      have v := d.leibniz (extBasis R (singleton i)) (extBasis R B) X
      rw [product g f,e] at v
      have zero : ∀ (k : Nat), rsign R k R.zero = R.zero := fun k => (sz R k _).mpr rfl
      conv_rhs at v =>
        unfold extMul
        rw [sumZ R _ (by intro j; simp [a,zm,zero]),sumZ R _ (by intro j; simp [b,mz,zero]),R.zero_add]
      unfold rsign at v
      split at v
      · exact v
      · let w := extBasis R T
        have eq : extAdd w (fun Y => R.neg (w Y)) = extScale R.zero w := by
          funext Y
          simp [extAdd,extScale,R.add_neg,zm]
        have q := d.map_add w (fun Y => R.neg (w Y)) X
        rw [eq,d.map_scale,zm,v,az] at q
        exact q.symm
  rw [← expand d]
  exact sumZ R _ (by intro i; rw [base,zm])

def F : RingD where
  Carrier := Bool
  zero := false
  one := true
  add := Bool.xor
  neg := id
  mul := Bool.and
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide

def G : Fin 2 → Nat × Nat := ![(0,1),(2,0)]
def D (u : ExtAlg F 2) : ExtAlg F 2 := extScale (u (OMA.S_mo_273392.singleton 0)) (extGen F 1)

lemma four (S : V 2) :
    S = E ∨ S = OMA.S_mo_273392.singleton 0 ∨ S = OMA.S_mo_273392.singleton 1 ∨ S = (fun _ => true) := by
  cases a : S 0 <;> cases b : S 1
  · left; funext i; fin_cases i <;> assumption
  · right; right; left; funext i; fin_cases i <;> assumption
  · right; left; funext i; fin_cases i <;> assumption
  · right; right; right; funext i; fin_cases i <;> assumption

def tab (a b c d : Bool) : ExtAlg F 2 :=
  fun S => if S 0 then (if S 1 then d else b) else (if S 1 then c else a)

lemma table (u : ExtAlg F 2) : ∃ a b c d, u = tab a b c d := by
  refine ⟨u E,u (singleton 0),u (singleton 1),u (fun _ => true),?_⟩
  funext S
  rcases four S with rfl|rfl|rfl|rfl <;> rfl

local instance : DecidableEq F.Carrier := inferInstanceAs (DecidableEq Bool)

set_option maxHeartbeats 2000000 in
def diff : HopfDiff F G 2 where
  toFun := D
  map_add := by
    intro u v S
    change ((u (OMA.S_mo_273392.singleton 0) ^^ v (OMA.S_mo_273392.singleton 0)) && extGen F 1 S) =
      ((u (OMA.S_mo_273392.singleton 0) && extGen F 1 S) ^^ (v (OMA.S_mo_273392.singleton 0) && extGen F 1 S))
    generalize u (OMA.S_mo_273392.singleton 0) = a
    generalize v (OMA.S_mo_273392.singleton 0) = b
    generalize extGen F 1 S = c
    cases a <;> cases b <;> cases c <;> rfl
  map_scale := by
    intro c u S
    exact F.mul_assoc c (u (OMA.S_mo_273392.singleton 0)) (extGen F 1 S)
  map_one := by intro S; rcases four S with rfl|rfl|rfl|rfl <;> rfl
  bideg_shift := by
    intro S T
    rcases four S with rfl|rfl|rfl|rfl <;> rcases four T with rfl|rfl|rfl|rfl <;> decide
  leibniz := by
    intro u v S
    obtain ⟨a,b,c,d,rfl⟩ := table u
    obtain ⟨e,f,g,h,rfl⟩ := table v
    rcases four S with rfl|rfl|rfl|rfl <;> revert a b c d e f g h <;> decide +kernel
  coderiv := by
    intro u A B
    obtain ⟨a,b,c,d,rfl⟩ := table u
    rcases four A with rfl|rfl|rfl|rfl <;> rcases four B with rfl|rfl|rfl|rfl <;>
      revert a b c d <;> decide +kernel

end Help273
open Help273

theorem OMA.solution : type_of% @OMA.S_mo_273392.main := by
  refine ⟨fun R n g u => prim R g u, fun _ _ _ _ d u => preserve d u, ?_, ?_⟩
  · intro R n g odd r _ d
    have h := genzero d odd
    have z := allzero d h
    refine ⟨h,z,?_⟩
    intro ne i u eq
    have t := eq (singleton i)
    rw [z,extGen,basis,if_pos rfl] at t
    exact ne t.symm
  · refine ⟨F,G,Help273.diff,(show true ≠ false by decide),rfl,rfl,?_,?_,?_⟩
    · intro u S
      change ((u (singleton 0) && false) && extGen F 1 S) = false
      cases u (singleton 0) <;> rfl
    · intro S
      rcases four S with rfl|rfl|rfl|rfl <;> rfl
    · intro h
      exact (show true ≠ false by decide) (h (OMA.S_mo_273392.singleton 1))
