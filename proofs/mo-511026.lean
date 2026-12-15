import OMAStatements.S_mo_511026

open OMA.S_mo_511026

namespace Relative

variable {k : Type} [CommRing k] {A B X Y Z : CochainComplex k}

lemma extMap {R : Type} [Ring R] {A B : CochainComplex R} {f g : ChainMap A B} (h : ∀ i x, f.f i x = g.f i x) : f = g := by
  cases f; cases g
  congr
  funext i
  exact LinearMap.ext (h i)

def iso (u : ChainMap A B) (v : ∀ i, B.obj i →ₗ[k] A.obj i)
    (l : ∀ i x, v i (u.f i x) = x) (r : ∀ i y, u.f i (v i y) = y) :
    ChainIso A B where
  toFun := u
  invFun := ⟨v, fun i j h y => by
    have e := u.comm i j h (v i y)
    rw [r] at e
    exact (l j _).symm.trans (congrArg (v j) e.symm)⟩
  left_inv := l
  right_inv := r

def pre (e : ChainIso X Y) : ChainMap X Z ≃ ChainMap Y Z where
  toFun f := compChainMap f e.invFun
  invFun g := compChainMap g e.toFun
  left_inv f := extMap fun i x => congrArg (f.f i) (e.left_inv i x)
  right_inv g := extMap fun i y => congrArg (g.f i) (e.right_inv i y)

def post (e : ChainIso Y Z) : ChainMap X Y ≃ ChainMap X Z where
  toFun f := compChainMap e.toFun f
  invFun g := compChainMap e.invFun g
  left_inv _ := extMap fun i _ => e.left_inv i _
  right_inv _ := extMap fun i _ => e.right_inv i _

lemma castCast (X : CochainComplex k) {i j l : ℤ} (h : i = j) (g : j = l) (x : X.obj i) :
    castObj X g (castObj X h x) = castObj X (h.trans g) x := by subst h; subst g; rfl

lemma castId (X : CochainComplex k) {i : ℤ} (x : X.obj i) : castObj X rfl x = x := rfl

lemma castD {R : Type} [Ring R] (M : CochainComplex R) {i j p q : ℤ}
    (h : i + 1 = j) (g : p + 1 = q) (a : i = p) (b : j = q) (x : M.obj i) :
    M.d p q g (castObj M a x) = castObj M b (M.d i j h x) := by subst a; subst b; rfl

lemma castF (f : ChainMap A B) {i j : ℤ} (h : i = j) (x : A.obj i) :
    f.f j (castObj A h x) = castObj B h (f.f i x) := by subst h; rfl

lemma signNeg (n : ℤ) : koszulSign (-n) = koszulSign n := by
  unfold koszulSign; split_ifs <;> omega

lemma signZero {M : Type} [AddCommGroup M] (n : ℤ) (x : M) :
    koszulSign n • x = 0 ↔ x = 0 := by
  unfold koszulSign; split <;> simp

lemma twice {M : Type} [AddCommGroup M] (n : ℤ) (x : M) :
    koszulSign n • (koszulSign n • x) = x := by
  unfold koszulSign; split <;> simp


lemma undo (X : CochainComplex k) {i j : ℤ} (h : i = j) (x : X.obj i) :
    castObj X h.symm (castObj X h x) = x := by subst h; rfl

lemma fiberD (f : ChainMap A B) (i j p q : ℤ) (h : i+1 = j) (g : p+1 = q)
    (e : i-1 = p) (b : B.obj (i-1)) (a : A.obj i) :
    -(cofib f).d p q g (castObj B e b, castObj A (by omega) a) =
      (castObj B (by omega) (-B.d (i-1) (j-1) (by omega) b -
        castObj B (by omega) (f.f i a)), castObj A (by omega) (A.d i j h a)) := by
  subst g
  change (-(B.d p (p+1) rfl (castObj B e b) + f.f (p+1) (castObj A (by omega) a)),
    - -A.d (p+1) (p+1+1) rfl (castObj A (by omega) a)) = _
  rw [castD B (show i-1+1 = j-1 by omega) rfl e (by omega), castF,
    castD A h rfl (by omega) (by omega), neg_neg, neg_add, map_sub, map_neg, castCast]
  exact Prod.ext (sub_eq_add_neg _ _).symm rfl

def fiberShift (f : ChainMap A B) : ChainIso (fib f) (shiftComplex (cofib f) (-1)) :=
  iso
    { f := fun i => LinearMap.prodMap
        (castObj B (show i - 1 = i + -1 by omega))
        (castObj A (show i = i + -1 + 1 by omega))
      comm := by
        intro i j h p
        rw [show (shiftComplex (cofib f) (-1)).d i j h =
          -(cofib f).d (i + -1) (j + -1) (by omega) from
          neg_one_zsmul ((cofib f).d (i + -1) (j + -1) (by omega))]
        exact fiberD f i j _ _ h (by omega) (by omega) p.1 p.2 }
    (fun i => LinearMap.prodMap (castObj B (show i + -1 = i - 1 by omega))
      (castObj A (show i + -1 + 1 = i by omega)))
    (fun i p => Prod.ext (undo B (show i-1 = i + -1 by omega) p.1)
      (undo A (show i = i + -1 + 1 by omega) p.2))
    (fun i p => Prod.ext (undo B (show i + -1 = i-1 by omega) p.1)
      (undo A (show i + -1 + 1 = i by omega) p.2))

def twist (A : CochainComplex k) {p q : ℤ} (e : q = p) (s : ℤ) :
    (A.obj p →ₗ[k] k) →ₗ[k] (A.obj q →ₗ[k] k) where
  toFun u := s • u.comp (castObj A e)
  map_add' u v := by apply LinearMap.ext; intro x; simp [smul_add]
  map_smul' c u := by
    apply LinearMap.ext; intro x
    exact smul_comm s c (u (castObj A e x))

lemma unTwist (A : CochainComplex k) {p q : ℤ} (e : q = p) (n : ℤ)
    (u : A.obj p →ₗ[k] k) :
    twist A e.symm (koszulSign n) (twist A e (koszulSign n) u) = u := by
  subst e
  apply LinearMap.ext; intro x
  exact twice n (u x)

lemma signAdd (i m : ℤ) : koszulSign (i+m) = koszulSign i * koszulSign m := by
  unfold koszulSign; split_ifs <;> omega

lemma shiftComm (A : CochainComplex k) (m i j : ℤ) (h : i+1 = j)
    (u : A.obj (-i + m) →ₗ[k] k) (a : A.obj (-(j + -m))) :
    koszulSign (-m) • (-koszulSign (i + -m) •
      (koszulSign (i*m) • u (castObj A (show -(i + -m) = -i+m by omega)
        (A.d (-(j + -m)) (-(i + -m)) (by omega) a)))) =
    koszulSign (j*m) • (-koszulSign i • u (koszulSign m •
      A.d (-j+m) (-i+m) (by omega) (castObj A (by omega) a))) := by
  rw [castD A (show -(j + -m)+1 = -(i + -m) by omega)
    (show -j+m+1 = -i+m by omega) (by omega) (by omega), map_zsmul]
  subst h
  rw [add_mul, one_mul, signAdd (i*m), signAdd i, signNeg]
  unfold koszulSign
  split_ifs <;> simp

def dualShift (A : CochainComplex k) (m : ℤ) :
    ChainIso (dualComplex (shiftComplex A m)) (shiftComplex (dualComplex A) (-m)) :=
  iso
    { f := fun i => twist A (show -(i + -m) = -i + m by omega) (koszulSign (i*m))
      comm := fun i j h u => by
        apply LinearMap.ext; intro a
        exact shiftComm A m i j h u a }
    (fun i => twist A (show -i + m = -(i + -m) by omega) (koszulSign (i*m)))
    (fun i => unTwist A (show -(i + -m) = -i + m by omega) (i*m))
    (fun i => unTwist A (show -i + m = -(i + -m) by omega) (i*m))

def splitDual (A B : CochainComplex k) (i : ℤ) :
    (B.obj (-i) × A.obj (-i+1) →ₗ[k] k) →ₗ[k]
      (A.obj (-(i-1)) →ₗ[k] k) × (B.obj (-i) →ₗ[k] k) where
  toFun u := (twist A (by omega) (-koszulSign i) (u.comp (LinearMap.inr k _ _)),
    u.comp (LinearMap.inl k _ _))
  map_add' u v := by
    apply Prod.ext
    · exact map_add (twist A (show -(i-1) = -i+1 by omega) (-koszulSign i))
        (u.comp (LinearMap.inr k _ _)) (v.comp (LinearMap.inr k _ _))
    · rfl
  map_smul' c u := by
    apply Prod.ext
    · exact map_smul (twist A (show -(i-1) = -i+1 by omega) (-koszulSign i)) c
        (u.comp (LinearMap.inr k _ _))
    · rfl

def joinDual (A B : CochainComplex k) (i : ℤ) :
    (A.obj (-(i-1)) →ₗ[k] k) × (B.obj (-i) →ₗ[k] k) →ₗ[k]
      (B.obj (-i) × A.obj (-i+1) →ₗ[k] k) where
  toFun p := p.2.coprod (twist A (by omega) (-koszulSign i) p.1)
  map_add' p q := by
    apply LinearMap.ext
    intro x
    simp [LinearMap.coprod_apply, add_add_add_comm]
  map_smul' c p := by
    apply LinearMap.ext
    intro x
    simp [LinearMap.coprod_apply, mul_add]

lemma castDual (A : CochainComplex k) {i j : ℤ} (h : i = j)
    (u : A.obj (-i) →ₗ[k] k) (x : A.obj (-j)) :
    (show A.obj (-j) →ₗ[k] k from castObj (dualComplex A) h u) x = u (castObj A (by omega) x) := by
  subst h; rfl

lemma coneD (f : ChainMap A B) {p q : ℤ} (h : p+1 = q) (b : B.obj p) (a : A.obj (p+1)) :
    (cofib f).d p q h (b,a) =
      (B.d p q h b + f.f q (castObj A h a), -A.d q (q+1) rfl (castObj A h a)) := by
  subst h; rfl

lemma splitComm (f : ChainMap A B) (i j : ℤ) (h : i+1 = j)
    (u : B.obj (-i) × A.obj (-i+1) →ₗ[k] k) (a : A.obj (-(j-1))) :
    -(-koszulSign (i-1) • (-koszulSign i •
        u (0, castObj A (by omega) (A.d (-(j-1)) (-(i-1)) (by omega) a)))) -
      u (f.f (-i) (castObj A (by omega) a),0) =
    -koszulSign j • (-koszulSign i •
      u ((cofib f).d (-j) (-i) (by omega) (0, castObj A (by omega) a))) := by
  rw [coneD]
  simp only [map_zero, zero_add, castCast]
  rw [castD A (show -(j-1)+1 = -(i-1) by omega) (show -i+1 = -i+1 from rfl)
    (by omega) (by omega)]
  have he (b : B.obj (-i)) (x : A.obj (-i+1)) :
      u (b,-x) = u (b,0) - u (0,x) := by
    rw [← map_sub]
    congr 1
    apply Prod.ext <;> simp
  rw [he, show koszulSign (i-1) = -koszulSign i by unfold koszulSign; split_ifs <;> omega,
    show koszulSign j = -koszulSign i by unfold koszulSign; split_ifs <;> omega]
  simp only [neg_neg, neg_zsmul, smul_neg, twice, neg_sub]

def coneDual (f : ChainMap A B) : ChainIso (dualComplex (cofib f)) (fib (dualMap f)) :=
  iso
    { f := splitDual A B
      comm := by
        intro i j h u
        apply Prod.ext
        · apply LinearMap.ext; intro a
          have e := castDual A (show i = j-1 by omega)
            (((splitDual A B i u).2).comp (f.f (-i))) a
          exact (congrArg (fun z : k => _ - z) e).trans (splitComm f i j h u a)
        · apply LinearMap.ext; intro b
          let v : B.obj (-i) × A.obj (-i+1) →ₗ[k] k := u
          change -koszulSign i • v (B.d (-j) (-i) (by omega) b,0) =
            -koszulSign i • v ((cofib f).d (-j) (-i) (by omega) (b,0))
          rw [coneD]; simp }
    (joinDual A B)
    (by
      intro i u
      apply LinearMap.ext
      rintro ⟨b,a⟩
      let v : B.obj (-i) × A.obj (-i+1) →ₗ[k] k := u
      change v (b,0) + -koszulSign i • (-koszulSign i •
        v (0,castObj A (by omega) (castObj A (show -i+1 = -(i-1) by omega) a))) = v (b,a)
      rw [undo, neg_zsmul, neg_zsmul, smul_neg, neg_neg, twice, ← map_add]
      congr 1
      apply Prod.ext <;> simp)
    (by
      intro i p
      let u : A.obj (-(i-1)) →ₗ[k] k := p.1
      let v : B.obj (-i) →ₗ[k] k := p.2
      apply Prod.ext
      · apply LinearMap.ext; intro a
        change -koszulSign i • (v 0 + -koszulSign i •
          u (castObj A (by omega) (castObj A (show -(i-1) = -i+1 by omega) a))) = u a
        rw [undo, map_zero, zero_add, neg_zsmul, neg_zsmul, smul_neg, neg_neg, twice]
      · apply LinearMap.ext; intro b
        change v b + -koszulSign i • u (castObj A (show -i+1 = -(i-1) by omega) 0) = v b
        simp)

def Cy (X : CochainComplex k) (i j : ℤ) (h : i+1 = j) :=
  {x : X.obj i // X.d i j h x = 0}

lemma off {m i : ℤ} (h : i+m ≠ 0) (g : (sphereComplex k m).obj i) : g = 0 := by
  funext p
  exact (h p.down).elim

def gen (k : Type) [CommRing k] (m i : ℤ) : (sphereComplex k m).obj i := fun _ => 1

def fromGen {m t : ℤ} (e : t+m = 0) (X : CochainComplex k) (x : X.obj t)
    (i : ℤ) : (sphereComplex k m).obj i →ₗ[k] X.obj i :=
  if h : i = t then
    { toFun := fun g => g ⟨by omega⟩ • castObj X h.symm x
      map_add' := by
        intro u v
        exact add_smul (u ⟨by omega⟩) (v ⟨by omega⟩) _
      map_smul' := by
        intro c u
        exact mul_smul c (u ⟨by omega⟩) _ }
  else 0

def out (X : CochainComplex k) (m t l : ℤ) (e : t+m = 0) (h : t+1 = l) :
    ChainMap (sphereComplex k m) X ≃ Cy X t l h where
  toFun f := ⟨f.f t (gen k m t), by
    rw [f.comm, show (sphereComplex k m).d t l h (gen k m t) = 0 from rfl, map_zero]⟩
  invFun x :=
    { f := fromGen e X x.val
      comm := by
        intro i j g u
        rw [show (sphereComplex k m).d i j g u = 0 from rfl, map_zero]
        by_cases hi : i = t
        · subst i
          subst g; subst h
          unfold fromGen
          rw [dif_pos rfl]
          change X.d t (t+1) rfl (u ⟨e⟩ • x.val) = 0
          rw [map_smul, x.property, smul_zero]
        · unfold fromGen
          rw [dif_neg hi, LinearMap.zero_apply, map_zero] }
  left_inv f := extMap fun i u => by
    change fromGen e X (f.f t (gen k m t)) i u = f.f i u
    unfold fromGen
    by_cases hi : i = t
    · subst i
      rw [dif_pos rfl]
      change u ⟨e⟩ • f.f t (gen k m t) = f.f t u
      rw [← map_smul]
      congr 1
      funext p
      exact mul_one (u ⟨e⟩)
    · rw [dif_neg hi, LinearMap.zero_apply, off (by omega) u, map_zero]
  right_inv x := by
    apply Subtype.ext
    change fromGen e X x.val t (gen k m t) = x.val
    unfold fromGen
    rw [dif_pos rfl]
    exact one_smul k x.val

def into (X : CochainComplex k) (n : ℤ) :
    ChainMap X (sphereComplex k (-n)) ≃ Cy (dualComplex X) (-n) (-n+1) rfl where
  toFun f := by
    let u : X.obj (- -n) →ₗ[k] k :=
      { toFun := fun x => f.f (- -n) x ⟨by omega⟩
        map_add' := fun x y => congrFun (map_add (f.f (- -n)) x y) ⟨by omega⟩
        map_smul' := fun c x => congrFun (map_smul (f.f (- -n)) c x) ⟨by omega⟩ }
    refine ⟨u, ?_⟩
    apply LinearMap.ext
    intro x
    have hc := f.comm (-(-n+1)) (- -n) (by omega) x
    change -koszulSign (-n) • (f.f (- -n) (X.d (-(-n+1)) (- -n) (by omega) x) ⟨by omega⟩) = 0
    rw [← hc]
    exact smul_zero _
  invFun z := by
    let u : X.obj (- -n) →ₗ[k] k := z.val
    refine ⟨fun i =>
      { toFun := fun x p => u (castObj X (by have := p.down; omega) x)
        map_add' := by intro x y; funext p; exact (congrArg u (map_add _ x y)).trans (map_add u _ _)
        map_smul' := by intro c x; funext p; exact (congrArg u (map_smul _ c x)).trans (map_smul u _ _) },
      ?_⟩
    intro i j g x
    funext p
    have := p.down
    have hj : j = - -n := by omega
    have hi : i = -(-n+1) := by omega
    subst hj; subst hi
    have hz : (show X.obj (-(-n+1)) →ₗ[k] k from (dualComplex X).d (-n) (-n+1) rfl z.val) = 0 :=
      z.property
    have hx := LinearMap.congr_fun hz x
    change -koszulSign (-n) • u (X.d (-(-n+1)) (- -n) (by omega) x) = 0 at hx
    rw [neg_zsmul, neg_eq_zero, signZero] at hx
    exact hx.symm
  left_inv f := extMap fun i x => by
    funext p
    have := p.down
    have hi : i = - -n := by omega
    subst hi
    rfl
  right_inv z := by
    apply Subtype.ext
    rfl

def adj (X : CochainComplex k) (n : ℤ) :
    ChainMap X (sphereComplex k (-n)) ≃ ChainMap (sphereComplex k n) (dualComplex X) :=
  (into X n).trans (out (dualComplex X) n (-n) (-n+1) (by omega) rfl).symm

def outShift (X : CochainComplex k) (n m l : ℤ) (e : n-m = l) :
    ChainMap (sphereComplex k n) (shiftComplex X m) ≃ ChainMap (sphereComplex k l) X := by
  refine (out _ n (-n) (-n+1) (by omega) rfl).trans (Equiv.trans ?_
    (out X l (-n+m) (-n+1+m) (by omega) (by omega)).symm)
  exact Equiv.subtypeEquivRight fun x => signZero m (X.d (-n+m) (-n+1+m) (by omega) x)

def Pairs (X : CochainComplex k) (f : ChainMap A B) :=
  Σ u : ChainMap X A, ChainHomotopy (compChainMap f u) (zeroChainMap X B)

def unpack (f : ChainMap A B) (v : ChainMap X (fib f)) : Pairs X f :=
  ⟨compChainMap (fibProj f) v,
    { h := fun i j h => -((castObj B (show i-1 = j by omega)).comp
        ((LinearMap.fst k _ _).comp (v.f i)))
      homotopy := by
        intro i j l h g x
        have hv : -B.d (i-1) (l-1) (by omega) (v.f i x).1 -
            castObj B (by omega) (f.f i (v.f i x).2) = (v.f l (X.d i l g x)).1 :=
          congrArg Prod.fst (v.comm i l g x)
        change f.f i (v.f i x).2 - 0 =
          B.d j i h (-castObj B (by omega) (v.f i x).1) +
            -castObj B (by omega) (v.f l (X.d i l g x)).1
        rw [← hv, map_neg, castD B (show i-1+1 = l-1 by omega) h (by omega) (by omega),
          map_sub, map_neg, undo, sub_zero, neg_sub, sub_neg_eq_add, add_comm, add_neg_cancel_right] }⟩

def pack (f : ChainMap A B) (p : Pairs X f) : ChainMap X (fib f) where
  f i := (-p.2.h i (i-1) (by omega)).prod (p.1.f i)
  comm i j h x := by
    apply Prod.ext
    · have hp : f.f i (p.1.f i x) - 0 =
          B.d (i-1) i (by omega) (p.2.h i (i-1) (by omega) x) +
            p.2.h j i h (X.d i j h x) :=
        p.2.homotopy i (i-1) j (by omega) h x
      rw [sub_zero] at hp
      change -B.d (i-1) (j-1) (by omega) (-p.2.h i (i-1) (by omega) x) -
          castObj B (by omega) (f.f i (p.1.f i x)) = -p.2.h j (j-1) (by omega) (X.d i j h x)
      have eq (r : ℤ) (e : i = r) (g : r+1 = j) :
          castObj B e (p.2.h j i h (X.d i j h x)) = p.2.h j r g (X.d i j h x) := by
        subst e; rfl
      have hd := castD B (show i-1+1 = i by omega) (show i-1+1 = j-1 by omega)
        rfl (by omega) (p.2.h i (i-1) (by omega) x)
      rw [castId] at hd
      rw [hp, map_add, eq _ _ (by omega), map_neg, neg_neg, hd, sub_add_eq_sub_sub, sub_self, zero_sub]
    · exact p.1.comm i j h x

def fiberMaps (X : CochainComplex k) (f : ChainMap A B) :
    ChainMap X (fib f) ≃ Pairs X f where
  toFun := unpack f
  invFun := pack f
  left_inv v := extMap fun i x => Prod.ext (neg_neg (v.f i x).1) rfl
  right_inv := by
    rintro ⟨u,H⟩
    refine Sigma.ext (show (unpack f (pack f ⟨u,H⟩)).1 = u from rfl) (heq_of_eq ?_)
    have hh : ∀ i j g x, (unpack f (pack f ⟨u,H⟩)).2.h i j g x = H.h i j g x := by
      intro i j g x
      change -castObj B (by omega) (-H.h i (i-1) (by omega) x) = H.h i j g x
      rw [map_neg, neg_neg]
      have e : j = i-1 := by omega
      subst e; rfl
    generalize (unpack f (pack f ⟨u,H⟩)).2 = G at *
    cases G; cases H
    congr
    funext i j g
    exact LinearMap.ext (hh i j g)

section Internal

variable {R : Type} [Ring R] [Algebra k R] {M N : CochainComplex R}

abbrev Fam (M N : CochainComplex R) (m : ℤ) :=
  ∀ p q : ℤ, PLift (p + -m = q) → M.obj p →ₗ[R] N.obj q

lemma reindex {m : ℤ} (u : Fam M N m) {p r q : ℤ} (e : p = r)
    (a : p + -m = q) (b : r + -m = q) (x : M.obj p) :
    u p q ⟨a⟩ x = u r q ⟨b⟩ (castObj M e x) := by subst e; rfl

lemma closed {m : ℤ} (z : Cy (homComplex k M N) (-m) (-m+1) rfl)
    (p r i j : ℤ) (e : p + -m = i) (g : p+1 = r) (h : i+1 = j) (x : M.obj p) :
    let u : Fam M N m := z.val
    N.d i j h (u p i ⟨e⟩ x) = u r j ⟨by omega⟩ (koszulSign m • M.d p r g x) := by
  subst e; subst g
  let u : Fam M N m := z.val
  have E := congrFun (congrFun (congrFun z.property p) j) ⟨by omega⟩
  have hx := congrArg (fun L : M.obj p →ₗ[R] N.obj j => L x) E
  change N.d (p + -m) j h (u p (p + -m) ⟨rfl⟩ x) -
    koszulSign (-m) • u (p+1) j ⟨by omega⟩ (M.d p (p+1) rfl x) = 0 at hx
  rw [sub_eq_zero, signNeg] at hx
  dsimp only
  rw [map_zsmul]
  exact hx

def internal (k : Type) [CommRing k] [Algebra k R] (M N : CochainComplex R) (m : ℤ) :
    ChainMap (sphereComplex k m) (homComplex k M N) ≃ ChainMap (shiftComplex M m) N :=
  (out _ m (-m) (-m+1) (by omega) rfl).trans
    { toFun := fun z =>
        { f := fun i => (show Fam M N m from z.val) (i+m) i ⟨by omega⟩
          comm := fun i j h x => closed z (i+m) (j+m) i j (by omega) (by omega) h x }
      invFun := fun v =>
        ⟨fun p q e => (v.f q).comp (castObj M (by have := e.down; omega)), by
          funext p q e
          apply LinearMap.ext
          intro x
          have := e.down
          let w : ∀ i, M.obj (i+m) →ₗ[R] N.obj i := v.f
          have hv : N.d (p + -m) q (by omega)
              (w (p + -m) (castObj M (by omega) x)) =
              w q (koszulSign m • M.d (p + -m + m) (q+m) (by omega)
                (castObj M (by omega) x)) :=
            v.comm (p + -m) q (by omega) (castObj M (by omega) x)
          change N.d (p + -m) q (by omega) (w (p + -m) (castObj M (by omega) x)) -
            koszulSign (-m) • w q (castObj M (by omega) (M.d p (p+1) rfl x)) = 0
          rw [hv, map_zsmul, signNeg, castD M (show p+1=p+1 from rfl)
            (show p + -m + m + 1 = q+m by omega) (by omega) (by omega), sub_self]⟩
      left_inv := fun z => by
        apply Subtype.ext
        funext p q e
        apply LinearMap.ext
        intro x
        have := e.down
        exact (reindex (M := M) (N := N) (m := m) z.val
          (show p = q+m by omega) e.down (by omega) x).symm
      right_inv := fun v => extMap fun _ _ => rfl }

end Internal

def zeroCone (f : ChainMap A (zeroComplex k)) : ChainIso (cofib f) (shiftComplex A 1) :=
  iso
    { f := fun i => LinearMap.snd k ((zeroComplex k).obj i) (A.obj (i+1))
      comm := by
        intro i j h x
        subst h
        exact neg_one_zsmul (A.d (i+1) (i+1+1) rfl x.2) }
    (fun i => LinearMap.inr k ((zeroComplex k).obj i) (A.obj (i+1)))
    (fun _ _ => Prod.ext (by funext p; cases p) rfl)
    (fun _ _ => rfl)

def zeroFiber (f : ChainMap A (zeroComplex k)) : ChainIso (fib f) A :=
  iso (fibProj f)
    (fun i => LinearMap.inr k ((zeroComplex k).obj (i-1)) (A.obj i))
    (fun _ _ => Prod.ext (by funext p; cases p) rfl)
    (fun _ _ => rfl)

def coneZero (f : ChainMap (zeroComplex k) B) : ChainIso (cofib f) B :=
  iso
    { f := fun i => LinearMap.fst k (B.obj i) ((zeroComplex k).obj (i+1))
      comm := by
        intro i j h x
        subst h
        have hx : x.2 = 0 := by funext p; cases p
        change B.d i (i+1) rfl x.1 = B.d i (i+1) rfl x.1 + f.f (i+1) x.2
        rw [hx, map_zero, add_zero] }
    (fun i => LinearMap.inl k (B.obj i) ((zeroComplex k).obj (i+1)))
    (fun _ _ => Prod.ext rfl (by funext p; cases p))
    (fun _ _ => rfl)

lemma nonNull [Nontrivial k] {n : ℤ} (v : ChainMap X (sphereComplex k (-n)))
    (x : X.obj n) (hx : X.d n (n+1) rfl x = 0)
    (hv : v.f n x = gen k (-n) n) : IsEmpty (ChainHomotopy v (zeroChainMap _ _)) := by
  refine ⟨fun H => ?_⟩
  have hh := H.homotopy n (n-1) (n+1) (by omega) rfl x
  rw [hx, map_zero, hv, add_zero] at hh
  change gen k (-n) n - 0 = 0 at hh
  rw [sub_zero] at hh
  exact one_ne_zero (show (1 : k) = 0 from congrFun hh ⟨by omega⟩)

lemma isoNonNull [Nontrivial k] {n : ℤ} (e : ChainIso X (sphereComplex k (-n))) :
    IsEmpty (ChainHomotopy e.toFun (zeroChainMap _ _)) := by
  refine nonNull _ (e.invFun.f n (gen k (-n) n)) ?_ (e.right_inv _ _)
  rw [e.invFun.comm, show (sphereComplex k (-n)).d n (n+1) rfl (gen k (-n) n) = 0 from rfl,
    map_zero]

lemma dualOff (n : ℤ)
    (v : ChainMap (sphereComplex k (n-1)) (dualComplex (sphereComplex k (-n)))) :
    v = zeroChainMap _ _ := by
  apply extMap
  intro i x
  change v.f i x = 0
  by_cases h : i+(n-1) = 0
  · let u : (sphereComplex k (-n)).obj (-i) →ₗ[k] k := v.f i x
    apply LinearMap.ext
    intro y
    change u y = 0
    rw [off (by omega) y, map_zero]
  · rw [off h x, map_zero]

lemma coneOff (n : ℤ)
    (v : ChainMap (cofib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k)))
      (sphereComplex k (-n))) : v = zeroChainMap _ _ := by
  apply extMap
  intro i x
  change v.f i x = 0
  by_cases h : i + -n = 0
  · have hx : x = 0 := Prod.ext (by funext p; cases p)
      (off (m := -n) (i := i+1) (by omega) x.2)
    rw [hx, map_zero]
  · exact off h _

def relative (f : ChainMap A B) (n : ℤ) :
    ChainMap (cofib f) (sphereComplex k (-n)) ≃ Pairs (sphereComplex k n) (dualMap f) :=
  (adj _ n).trans ((post (coneDual f)).trans (fiberMaps _ _))

def inShift (X : CochainComplex k) (n m l : ℤ) (e : n+m = l) :
    ChainMap (shiftComplex X m) (sphereComplex k (-n)) ≃
      ChainMap X (sphereComplex k (-l)) :=
  (adj _ n).trans <| (post (dualShift X m)).trans <|
    (outShift _ n (-m) l (by omega)).trans (adj X l).symm

end Relative

open Relative

theorem OMA.solution : type_of% @OMA.S_mo_511026.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ A B f
    exact ⟨⟨coneDual f, fun _ _ => rfl⟩, ⟨fiberShift f⟩, fun m => ⟨dualShift A m⟩⟩
  · intro k _ n A B f
    exact ⟨⟨adj A n⟩, ⟨relative f n⟩⟩
  · intro k _ n A B f
    constructor
    · exact ⟨(pre (fiberShift f)).trans <|
        (inShift _ n (-1) (n-1) (by omega)).trans (relative f (n-1))⟩
    · rw [show 1-n = -(n-1) by omega]
      exact ⟨relative f (n-1)⟩
  · intro k _ n A f
    exact ⟨⟨zeroCone f⟩, ⟨(pre (zeroCone f)).trans (inShift A n 1 (n+1) rfl)⟩,
      ⟨zeroFiber f⟩, ⟨pre (zeroFiber f)⟩⟩
  · intro k _ n A B f g
    exact ⟨⟨(outShift (cofib f) (n-1) (-1) n (by omega)).symm.trans <|
      (post (fiberShift f)).symm.trans (fiberMaps _ f)⟩, ⟨coneZero g⟩⟩
  · intro k R _ _ _ M N m
    exact ⟨internal k M N m⟩
  · intro k _ _ n
    let f := zeroChainMap (zeroComplex k) (sphereComplex k (-n))
    let g := zeroChainMap (sphereComplex k (-n)) (zeroComplex k)
    refine ⟨⟨(coneZero f).toFun, isoNonNull (coneZero f), ?_⟩,
      dualOff n, coneOff n, ⟨(zeroFiber g).toFun, isoNonNull (zeroFiber g)⟩⟩
    exact nonNull (compChainMap (coneZero f).toFun (cofibInl f)) (gen k (-n) n) rfl rfl
