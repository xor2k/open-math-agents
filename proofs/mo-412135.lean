import OMAStatements.S_mo_412135
import Mathlib.Tactic

namespace OMA.S_mo_412135.Work
noncomputable section

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma ns (n : ℕ) (x : A) : nscale n x = n • x := by
  induction n with
  | zero => simp [nscale]
  | succ n ih => rw [nscale, ih, succ_nsmul]

lemma mul (m n : ℕ) (x : A) : nscale (m*n) x = nscale m (nscale n x) := by
  simp only [ns, mul_smul]

lemma nz (n : ℕ) : nscale n (0 : A) = 0 := by simp [ns]

lemma mz (f : AddHom A B) : f.toFun 0 = 0 := by
  simpa using (f.map_add 0 0).symm

lemma ms (f : AddHom A B) (n : ℕ) (a : A) :
    f.toFun (nscale n a) = nscale n (f.toFun a) := by
  induction n with
  | zero => exact mz f
  | succ n ih => rw [nscale, f.map_add, ih, nscale]

lemma pos (n : ℕ) : fact n ≥ 1 := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

variable (D : DirSys)

def go (i : ℕ) (x : D.A i) (j : ℕ) (h : i ≤ j) : D.A j :=
  Nat.leRec (motive := fun j _ => D.A j) x (fun k _ => (D.step k).toFun) h

lemma base (i) (x : D.A i) : go D i x i le_rfl = x := by simp [go]

lemma nextGo (i) (x : D.A i) (j) (h : i ≤ j) :
    go D i x (j+1) (Nat.le.step h) = (D.step j).toFun (go D i x j h) := by
  unfold go
  rw [Nat.leRec_succ _ _ h]

lemma transGo (i) (x : D.A i) (j) (h : i ≤ j) (k) (e : j ≤ k) :
    go D j (go D i x j h) k e = go D i x k (h.trans e) := by
  induction e with
  | refl => exact base _ _ _
  | step e ih => rw [nextGo, nextGo D i x _ (h.trans e), ih]; omega

lemma addGo (i) (x y : D.A i) (j) (h : i ≤ j) :
    go D i (x+y) j h = go D i x j h + go D i y j h := by
  induction h with
  | refl => simp [base]
  | step h ih => rw [nextGo, ih, AddHom.map_add, nextGo, nextGo]; omega

def push (i j) (h : i ≤ j) : AddHom (D.A i) (D.A j) :=
  ⟨fun x => go D i x j h, fun x y => addGo D i x y j h⟩

def lift {C : Type} (f : ∀ i, D.A i → C)
    (hf : ∀ i x, f (i+1) ((D.step i).toFun x) = f i x) : Colim D → C :=
  Quot.lift (fun p => f p.1 p.2) (by
    have aux (i m) (x : D.A i) : f (i+m) (iterStep D i m x) = f i x := by
      induction m with
      | zero => rfl
      | succ m ih => exact (hf (i+m) _).trans ih
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨m,n,h,e⟩
    dsimp only at h e ⊢
    rw [← aux i m x, ← aux j n y, ← e]
    exact (show ∀ (u v : ℕ) (g : u = v) (b : D.A u), f u b = f v (g ▸ b) from
      fun u v g b => by cases g; rfl) _ _ h _)

lemma stepEq (i) (x : D.A i) :
    colimMk D (i+1) ((D.step i).toFun x) = colimMk D i x :=
  Quot.sound ⟨0,1,rfl,rfl⟩

lemma rep (i) (x : D.A i) (j) (h : i ≤ j) :
    colimMk D j (go D i x j h) = colimMk D i x := by
  induction h with
  | refl => rw [base]
  | step h ih => rw [nextGo, stepEq, ih]; omega

lemma later (i) (x y : D.A i) (e : colimMk D i x = colimMk D i y) :
    ∃ j, ∃ h : i ≤ j, go D i x j h = go D i y j h := by
  let P (k) (a : D.A k) := ∃ j, ∃ h : i ≤ j, ∃ g : k ≤ j, go D i x j h = go D k a j g
  have up (k) (a : D.A k) (j) (h : k+1 ≤ j) :
      go D (k+1) ((D.step k).toFun a) j h = go D k a j (by omega) := by
    simpa only [nextGo D k a k le_rfl, base] using
      transGo D k a (k+1) (Nat.le_succ k) j h
  have compat : ∀ k a, P (k+1) ((D.step k).toFun a) = P k a := by
    intro k a
    apply propext
    constructor
    · rintro ⟨j,h,g,t⟩
      rw [up] at t
      exact ⟨j,h,_,t⟩
    · rintro ⟨j,h,g,t⟩
      refine ⟨j+1, Nat.le.step h, Nat.succ_le_succ g, ?_⟩
      rw [up, nextGo D i x j h, nextGo D k a j g, t]
  have z : lift D P compat (colimMk D i x) := ⟨i,le_rfl,le_rfl,rfl⟩
  rw [e] at z
  change P i y at z
  obtain ⟨j,h,g,t⟩ := z
  exact ⟨j,h,t⟩

lemma two (x y : Colim D) : ∃ i, ∃ a b : D.A i, colimMk D i a = x ∧ colimMk D i b = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      exact ⟨max p.1 q.1, _, _, rep D p.1 p.2 _ (le_max_left _ _),
        rep D q.1 q.2 _ (le_max_right _ _)⟩

lemma same (i) (a b c d : D.A i)
    (e : colimMk D i a = colimMk D i c) (f : colimMk D i b = colimMk D i d) :
    colimMk D i (a+b) = colimMk D i (c+d) := by
  obtain ⟨j,h,t⟩ := later D i a c e
  obtain ⟨k,g,u⟩ := later D i b d f
  have v := congrArg (fun z => go D j z (max j k) (le_max_left _ _)) t
  have w := congrArg (fun z => go D k z (max j k) (le_max_right _ _)) u
  simp only [transGo] at v w
  rw [← rep D i (a+b) _ (h.trans (le_max_left j k)),
      ← rep D i (c+d) _ (h.trans (le_max_left j k)), addGo, addGo, v, w]

lemma sumExists (x y : Colim D) :
    ∃ z, ∀ i (a b : D.A i), colimMk D i a = x → colimMk D i b = y →
      colimMk D i (a+b) = z := by
  obtain ⟨j,c,d,rfl,rfl⟩ := two D x y
  refine ⟨colimMk D j (c+d), ?_⟩
  intro i a b e f
  rw [← rep D i (a+b) _ (le_max_left i j), ← rep D j (c+d) _ (le_max_right i j),
    addGo, addGo]
  apply same <;> rw [rep, rep] <;> assumption

def plus (x y : Colim D) := (sumExists D x y).choose

lemma plusMk (i) (a b : D.A i) :
    plus D (colimMk D i a) (colimMk D i b) = colimMk D i (a+b) :=
  ((sumExists D _ _).choose_spec i a b rfl rfl).symm

lemma zeroMk (i) : colimMk D i 0 = colimMk D 0 0 := by
  have e : go D 0 0 i (Nat.zero_le i) = 0 := mz (push D 0 i _)
  exact e ▸ rep D 0 0 i (Nat.zero_le i)

def minus : Colim D → Colim D :=
  lift D (fun i a => colimMk D i (-a)) (by
    intro i a
    have e : (D.step i).toFun (-a) = -(D.step i).toFun a := by
      apply eq_neg_of_add_eq_zero_left
      rw [← AddHom.map_add, neg_add_cancel, mz]
    rw [← e, stepEq])

instance cg : AddCommGroup (Colim D) :=
  mkAddCommGroup (colimMk D 0 0) (plus D) (minus D)
    (by
      intro x y z
      obtain ⟨i,a,b,rfl,rfl⟩ := two D x y
      induction z using Quot.ind with
      | _ p =>
        change plus D _ (colimMk D p.1 p.2) = plus D _ (plus D _ (colimMk D p.1 p.2))
        rw [← rep D i a _ (le_max_left i p.1), ← rep D i b _ (le_max_left i p.1),
          ← rep D p.1 p.2 _ (le_max_right i p.1)]
        simp only [plusMk, add_assoc])
    (by
      intro x
      obtain ⟨i,a,_,rfl,_⟩ := two D x x
      rw [← zeroMk D i, plusMk, zero_add])
    (by
      intro x
      obtain ⟨i,a,_,rfl,_⟩ := two D x x
      rw [← zeroMk D i, plusMk, add_zero])
    (by
      intro x
      obtain ⟨i,a,_,rfl,_⟩ := two D x x
      change plus D (colimMk D i (-a)) _ = _
      rw [plusMk, neg_add_cancel, zeroMk])
    (by
      intro x y
      obtain ⟨i,a,b,rfl,rfl⟩ := two D x y
      rw [plusMk, plusMk, add_comm])

lemma addMk (i) (a b : D.A i) :
    colimMk D i a + colimMk D i b = colimMk D i (a+b) := plusMk D i a b

def inc (i) : AddHom (D.A i) (Colim D) :=
  ⟨colimMk D i, fun a b => (addMk D i a b).symm⟩

lemma sc (i) (n) (a : D.A i) :
    nscale n (colimMk D i a) = colimMk D i (nscale n a) := (ms (inc D i) n a).symm

def desc (f : ∀ i, AddHom (D.A i) B)
    (hf : ∀ i x, (f (i+1)).toFun ((D.step i).toFun x) = (f i).toFun x) :
    AddHom (Colim D) B where
  toFun := lift D (fun i => (f i).toFun) hf
  map_add := by
    intro x y
    obtain ⟨i,a,b,rfl,rfl⟩ := two D x y
    rw [addMk]
    exact (f i).map_add a b

variable (s : ℕ)

lemma multiple (i d : ℕ) (hd : d ≥ 1) :
    ∃ j, i ≤ j ∧ d ∣ j+s+1 := by
  have h := Nat.mul_le_mul_right (i+s+1) hd
  erw [one_mul] at h
  exact ⟨d*(i+s+1)-s-1, by omega, i+s+1, by omega⟩

lemma kill (n d : ℕ) (h : d ∣ n) (x : A) (e : nscale d x = 0) :
    nscale n x = 0 := by
  obtain ⟨k,rfl⟩ := h
  erw [Nat.mul_comm, mul, e, nz]

lemma torsFree (d : ℕ) (hd : d ≥ 1) (x : Colim (scaledDirSys D s))
    (e : nscale d x = 0) : x = 0 := by
  let S := scaledDirSys D s
  obtain ⟨i,a,_,rfl,_⟩ := two S x x
  erw [sc] at e
  obtain ⟨j,h,t⟩ := later S i (nscale d a) 0 (e.trans (zeroMk S i).symm)
  obtain ⟨k,g,v⟩ := multiple s j d hd
  have w := congrArg (fun z => go S j z k g) t
  simp only [transGo] at w
  let f := push S i k (h.trans g)
  change f.toFun (nscale d a) = f.toFun 0 at w
  erw [ms, mz] at w
  erw [← rep S i a k (h.trans g), ← stepEq]
  have z : nscale (k+s+1) ((D.step k).toFun (f.toFun a)) = 0 := by
    apply kill _ d v
    erw [← ms, w, mz]
  exact (congrArg (colimMk S (k+1)) z).trans (zeroMk S _)

lemma bij (d : ℕ) (hd : d ≥ 1) :
    (∀ x y : Colim (scaledDirSys D s), nscale d x = nscale d y → x = y) ∧
    (∀ x : Colim (scaledDirSys D s), ∃ y, nscale d y = x) := by
  constructor
  · intro x y e
    apply sub_eq_zero.mp
    apply torsFree D s d hd
    simp only [ns, smul_sub, sub_eq_zero] at *
    exact e
  · intro x
    let S := scaledDirSys D s
    obtain ⟨i,a,_,rfl,_⟩ := two S x x
    obtain ⟨k,h,m,t⟩ := multiple s i d hd
    erw [← rep S i a k h, ← stepEq]
    let b := (D.step k).toFun (go S i a k h)
    refine ⟨colimMk S (k+1) (nscale m b), ?_⟩
    erw [sc]
    exact congrArg (colimMk S (k+1)) ((mul d m b).symm.trans
      (congrArg (fun n => nscale n b) t.symm))

lemma fac (i : ℕ) : fact (i+1+s) = (i+s+1)*fact (i+s) := by
  erw [show i+1+s = i+s+1 by omega, fact]

lemma square (i) (a : D.A i) :
    (scaledDirSys D s |>.step i).toFun (nscale (fact (i+s)) a) =
      nscale (fact (i+1+s)) ((D.step i).toFun a) := by
  change nscale (i+s+1) ((D.step i).toFun _) = _
  erw [ms, fac, mul]

def phi : AddHom (Colim D) (Colim (scaledDirSys D s)) :=
  desc D (fun i => AddHom.scale (fact (i+s)) (inc (scaledDirSys D s) i)) (by
    intro i a
    let S := scaledDirSys D s
    change nscale (fact (i+1+s)) (colimMk S (i+1) ((D.step i).toFun a)) =
      nscale (fact (i+s)) (colimMk S i a)
    erw [sc, sc, ← square, stepEq])

lemma action (i) (a : D.A i) :
    (phi D s).toFun (colimMk D i a) =
      colimMk (scaledDirSys D s) i (nscale (fact (i+s)) a) :=
  sc (scaledDirSys D s) i _ a

lemma squareGo (i) (a : D.A i) (j) (h : i ≤ j) :
    go (scaledDirSys D s) i (nscale (fact (i+s)) a) j h =
      nscale (fact (j+s)) (go D i a j h) := by
  induction h with
  | refl => erw [base, base]; rfl
  | step h ih => erw [nextGo _ _ _ _ h, ih, square, nextGo _ _ _ _ h]

lemma kernel (x : Colim D) : ((phi D s).toFun x = 0 ↔ IsTorsion x) ∧
    (IsTorsion x ↔ ∃ m, nscale (fact m) x = 0) := by
  have a : (phi D s).toFun x = 0 → ∃ m, nscale (fact m) x = 0 := by
    obtain ⟨i,b,_,rfl,_⟩ := two D x x
    erw [action]
    intro e
    let S := scaledDirSys D s
    obtain ⟨j,h,t⟩ := later S i _ 0 (e.trans (zeroMk S i).symm)
    have z : go S i 0 j h = 0 := mz (push S i j h)
    erw [z, squareGo] at t
    refine ⟨j+s, ?_⟩
    erw [← rep D i b j h, sc, t]
    exact zeroMk D j
  have b : IsTorsion x → (phi D s).toFun x = 0 := by
    rintro ⟨d,h,t⟩
    apply torsFree D s d h
    erw [← ms, t, mz]
  have c : (∃ m, nscale (fact m) x = 0) → IsTorsion x := by
    rintro ⟨m,h⟩
    exact ⟨_,pos m,h⟩
  exact ⟨⟨fun h => c (a h), b⟩, ⟨fun h => a (b h), c⟩⟩

variable (U : UniquelyDivisible)

lemma cancelU (d) (hd : d ≥ 1) (x y : U.V) (e : nscale d x = nscale d y) : x = y := by
  rw [← U.div_scale d hd x, e, U.div_scale]

def frac (ψ : AddHom (Colim D) U.V) (i) :
    AddHom ((scaledDirSys D s).A i) U.V where
  toFun a := U.div _ (pos (i+s)) (ψ.toFun (colimMk D i a))
  map_add := by
    intro x y
    apply cancelU U _ (pos (i+s))
    have ad (d) (u v : U.V) : nscale d (u+v) = nscale d u + nscale d v := by
      simp only [ns, smul_add]
    erw [ad, U.scale_div, U.scale_div, U.scale_div, ← addMk, ψ.map_add]

lemma fracEq (ψ : AddHom (Colim D) U.V) (i) (a : D.A i) :
    nscale (fact (i+s)) ((frac D s U ψ i).toFun a) = ψ.toFun (colimMk D i a) :=
  U.scale_div _ (pos _) _

def extend (ψ : AddHom (Colim D) U.V) : AddHom (Colim (scaledDirSys D s)) U.V :=
  desc _ (frac D s U ψ) (by
    intro i a
    apply cancelU U _ (pos (i+1+s))
    erw [fracEq, fac, mul, fracEq]
    change ψ.toFun (colimMk D (i+1) (nscale (i+s+1) ((D.step i).toFun a))) = _
    erw [← sc, ms, stepEq])

lemma factor (ψ : AddHom (Colim D) U.V) (x : Colim D) :
    (extend D s U ψ).toFun ((phi D s).toFun x) = ψ.toFun x := by
  obtain ⟨i,a,_,rfl,_⟩ := two D x x
  rw [action]
  change (frac D s U ψ i).toFun (nscale (fact (i+s)) a) = _
  erw [ms, fracEq]

lemma uniq (f g : AddHom (Colim (scaledDirSys D s)) U.V)
    (e : ∀ x, f.toFun ((phi D s).toFun x) = g.toFun ((phi D s).toFun x))
    (y : Colim (scaledDirSys D s)) : f.toFun y = g.toFun y := by
  obtain ⟨i,a,_,rfl,_⟩ := two _ y y
  apply cancelU U _ (pos (i+s))
  rw [← ms, ← ms]
  exact e (colimMk D i a)

def spec (T : AdditiveEndofunctor) (E : TSpectrum T) : TSpectrumHom E (scaledSpectrum E) where
  level n := AddHom.scale (fact n) (AddHom.id (E.E n))
  comm := by
    intro n x
    change nscale (n+1) ((E.σ n).toFun ((T.map (E.grp n) (E.grp n)
      (AddHom.scale (fact n) (AddHom.id (E.E n)))).toFun x)) =
      nscale (fact (n+1)) ((E.σ n).toFun x)
    erw [T.map_scale, T.map_id, ms, show fact (n+1) = (n+1)*fact n from rfl, mul]

def ev : AddHom (Colim (constDirSys A)) A :=
  desc _ (fun _ => AddHom.id A) (fun _ _ => rfl)

lemma evInj : Function.Injective (ev (A := A)).toFun := by
  intro x y e
  obtain ⟨i,a,b,rfl,rfl⟩ := two _ x y
  exact congrArg (colimMk (constDirSys A) i) (show a = b from e)

lemma inject (free : ∀ (d : ℕ), d ≥ 1 → ∀ a : A, nscale d a = 0 → a = 0)
    (x y : Colim (constDirSys A))
    (e : (phi _ s).toFun x = (phi _ s).toFun y) : x = y := by
  apply sub_eq_zero.mp
  have t : (phi (constDirSys A) s).toFun (x-y) = 0 := by
    apply add_right_cancel (b := (phi (constDirSys A) s).toFun y)
    rw [← AddHom.map_add, sub_add_cancel, zero_add, e]
  obtain ⟨d,h,z⟩ := (kernel _ s _).1.mp t
  apply evInj
  rw [mz]
  apply free d h
  rw [← ms, z, mz]

lemma missed (free : ∀ (d : ℕ), d ≥ 1 → ∀ a : A, nscale d a = 0 → a = 0)
    (a : A) (ha : ∀ b : A, nscale 2 b ≠ a) :
    ∃ y, ∀ x : Colim (constDirSys A), (phi _ s).toFun x ≠ y := by
  let z := colimMk (constDirSys A) 0 a
  obtain ⟨y,h⟩ := (bij (constDirSys A) s 2 (by decide)).2 ((phi _ s).toFun z)
  refine ⟨y, ?_⟩
  intro x e
  apply ha (ev.toFun x)
  rw [← ms]
  have t : nscale 2 x = z := by
    apply inject s free
    rw [ms,e,h]
  rw [t]
  rfl

section
local instance intG : AddCommGroup Int := intAddCommGroup

lemma intScale (d : ℕ) (x : Int) : nscale d x = (d : Int) * x := by
  induction d with
  | zero => change (0 : Int) = (0 : Int) * x; omega
  | succ d ih =>
    rw [nscale, ih]
    change (d : Int) * x + x = ((d : Int) + 1) * x
    rw [Int.add_mul, Int.one_mul]

lemma intFree (d : ℕ) (h : d ≥ 1) (a : Int) (e : nscale d a = 0) : a = 0 := by
  rw [intScale] at e
  exact (Int.mul_eq_zero.mp e).resolve_left (by omega)

lemma oddOne (a : Int) : nscale 2 a ≠ 1 := by rw [intScale]; omega
end

section
local instance modG (m : ℕ) : AddCommGroup (ModGroup m) := modAddCommGroup m

abbrev C (m : ℕ) := constDirSys (ModGroup m)

lemma valSc (m d : ℕ) (x : ModGroup m) :
    (nscale d x).val = (d*x.val) % (m+1) := by
  induction d with
  | zero => change 0 = (0*x.val) % (m+1); simp
  | succ d ih =>
    change ((nscale d x).val + x.val) % (m+1) = ((d+1)*x.val) % (m+1)
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]

lemma trivialScaled (m : ℕ) (y : Colim (scaledDirSys (C m) s)) : y = 0 := by
  apply torsFree _ s (m+1) (Nat.succ_pos m)
  obtain ⟨i,a,_,rfl,_⟩ := two _ y y
  rw [sc]
  have t : @nscale _ (modG m) (m+1) a = 0 := by
    apply Fin.ext
    erw [valSc]
    exact Nat.mul_mod_right _ _
  erw [t]
  exact zeroMk _ _

def unitAt (m : ℕ) (h : m ≥ 1) : Colim (C m) :=
  colimMk (C m) 0 (show ModGroup m from ⟨1,by omega⟩)

lemma survives (m : ℕ) (h : m ≥ 1) : nscale m (unitAt m h) ≠ 0 := by
  intro e
  have t := congrArg (ev (A := ModGroup m)).toFun e
  erw [ms, mz] at t
  have v := congrArg (fun x : ModGroup m => x.val) t
  erw [valSc] at v
  change (m*1) % (m+1) = 0 at v
  rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at v
  omega

lemma prodFree :
    ¬ @IsTorsion _ (piAddCommGroup (fun r => Colim (C (r+1))) (fun _ => cg _))
      (fun r => unitAt (r+1) (Nat.succ_pos r)) := by
  rintro ⟨d,h,e⟩
  let F := fun r => Colim (C (r+1))
  let G := fun r => cg (C (r+1))
  let u := fun r => unitAt (r+1) (Nat.succ_pos r)
  have coord (n r : ℕ) : (@nscale _ (piAddCommGroup F G) n u) r = nscale n (u r) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun z => z + u r) ih
  cases d with
  | zero => omega
  | succ d =>
    apply survives (d+1) h
    exact (coord (d+1) d).symm.trans (congrFun e d)
end
end
end OMA.S_mo_412135.Work

open OMA.S_mo_412135 OMA.S_mo_412135.Work

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_412135.main := by
  refine ⟨fun T E => ⟨spec T E, fun _ _ => rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro D s
    exact ⟨cg D, cg _, phi D s, addMk D, addMk (scaledDirSys D s), action D s,
      bij D s, fun U ψ => ⟨⟨extend D s U ψ, factor D s U ψ⟩, uniq D s U⟩, kernel D s⟩
  · intro s
    letI := intAddCommGroup
    let D := constDirSys Int
    exact ⟨cg D, cg _, phi D s, action D s, inject s intFree, missed s intFree 1 oddOne⟩
  · intro n s
    have h := pos n
    refine ⟨cg (C (fact n)), cg _, trivialScaled s (fact n),
      unitAt (fact n) h, ?_, survives (fact n) h⟩
    intro e
    apply survives (fact n) h
    erw [e, nz]
  · exact ⟨fun r => cg (C (r+1)), fun r => cg (scaledDirSys (C (r+1)) 0),
      fun r => phi (C (r+1)) 0, fun r => action (C (r+1)) 0,
      fun r _ => trivialScaled 0 (r+1) _, ⟨_, prodFree⟩⟩
