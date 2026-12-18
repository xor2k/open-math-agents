import OMAStatements.S_mo_223281
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions

open OMA.S_mo_223281

namespace Splitting
noncomputable section
open Module LinearMap

local instance fld (K : FieldData) : Field K.Carrier := by
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : One K.Carrier := ⟨K.one⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI := K.decEq
  letI : Inv K.Carrier := ⟨fun x => if x = K.zero then K.zero else K.inv x⟩
  refine Field.ofMinimalAxioms _ K.add_assoc K.zero_add K.add_left_neg
    K.mul_assoc K.mul_comm K.one_mul ?_ (if_pos rfl) K.left_distrib ⟨_, _, K.zero_ne_one⟩
  intro x hx
  change K.mul x (if x = K.zero then K.zero else K.inv x) = K.one
  change x ≠ K.zero at hx
  rw [if_neg hx]
  exact K.mul_inv_cancel _ hx

abbrev V (K : FieldData) (n : ℕ) := Fin n → K.Carrier

variable {K : FieldData} {m n l : ℕ}

lemma sum_eq (K : FieldData) (f : V K n) : finSum K f = ∑ i, f i := by
  induction n with
  | zero => rw [Finset.sum_of_isEmpty]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih]
    rfl

def L (K : FieldData) (A : Mat K m n) : V K n →ₗ[K.Carrier] V K m :=
  Matrix.toLin' (Matrix.of A)

def M (K : FieldData) (f : V K n →ₗ[K.Carrier] V K m) : Mat K m n :=
  LinearMap.toMatrix' f

lemma LM (f : V K n →ₗ[K.Carrier] V K m) : L K (M K f) = f :=
  Matrix.toLin'_toMatrix' f

lemma Linj (K : FieldData) : Function.Injective (@L m n K) := by
  intro A B h
  exact Matrix.of.injective (Matrix.toLin'.injective h)

lemma mv (A : Mat K m n) (x : Vec K n) : matVec K A x = L K A x := by
  funext i
  exact sum_eq K (fun j => K.mul (A i j) (x j))

lemma Lmul (A : Mat K m n) (B : Mat K n l) :
    L K (matMul K A B) = (L K A).comp (L K B) := by
  have h : Matrix.of (matMul K A B) = Matrix.of A * Matrix.of B := by
    ext i j
    exact sum_eq K (fun t => K.mul (A i t) (B t j))
  unfold L
  rw [h, Matrix.toLin'_mul]

lemma Lid (K : FieldData) (n : ℕ) : L K (matId K n) = LinearMap.id :=
  Matrix.toLin'_one

lemma Lzero (K : FieldData) (m n : ℕ) : L K (matZero K m n) = 0 :=
  map_zero (Matrix.toLin' (R := K.Carrier) (m := Fin m) (n := Fin n))

lemma dimV (K : FieldData) (n : ℕ) : finrank K.Carrier (V K n) = n := by
  unfold V
  rw [ finrank_pi, Fintype.card_fin]

variable (E : BChainCx K)

def D (n : ℕ) := L K (E.d n)

def Z : ∀ n : ℕ, Submodule K.Carrier (V K (E.dim n))
  | 0 => ⊤
  | n + 1 => ker (D E n)

lemma cycle (n : ℕ) (x : V K (E.dim n)) : IsCycle E n x ↔ x ∈ Z E n := by
  cases n with
  | zero => simp [Z, IsCycle]
  | succ n =>
    change matVec K (E.d n) x = vecZero K _ ↔ _
    rw [mv (E.d n) x]; rfl

lemma dz (n : ℕ) (x : V K (E.dim (n+1))) : D E n x ∈ Z E n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    change ((L K (E.d n)).comp (L K (E.d (n+1)))) x = 0
    rw [← Lmul, E.dd_zero, Lzero, zero_apply]

def r : ℕ → ℕ
  | 0 => 0
  | n+1 => finrank K.Carrier (range (D E n))

lemma dimZ (n : ℕ) : r E n + finrank K.Carrier (Z E n) = E.dim n := by
  cases n with
  | zero => rw [r, Z, finrank_top, dimV, zero_add]
  | succ n => rw [r, Z, finrank_range_add_finrank_ker, dimV]

def bd (n : ℕ) (x : V K (E.dim n)) := ∃ w, x = D E n w

structure Rep (n b : ℕ) where
  i : V K b →ₗ[K.Carrier] V K (E.dim n)
  p : V K (E.dim n) →ₗ[K.Carrier] V K b
  zi : ∀ x, i x ∈ Z E n
  pi : ∀ x, p (i x) = x
  kerP : ∀ x, x ∈ Z E n → (p x = 0 ↔ bd E n x)

lemma splitAt (n : ℕ) : ∃ b, Nonempty (Rep E n b) ∧
    r E n + b + r E (n+1) = E.dim n := by
  let d := (D E n).codRestrict (Z E n) (dz E n)
  obtain ⟨W, hw⟩ := (range d).exists_isCompl
  let b := finrank K.Carrier W
  let _ : Module.Free K.Carrier ↥W := Module.Free.of_divisionRing K.Carrier W
  let e : V K b ≃ₗ[K.Carrier] W := LinearEquiv.ofFinrankEq (R := K.Carrier) (V K b) W (dimV K b)
  let q := W.projectionOnto (range d) hw.symm
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (K := K.Carrier) (p := Z E n) (V' := ↥W) q
  have gq (x : Z E n) : g x = q x := DFunLike.congr_fun hg x
  refine ⟨b, ⟨⟨(Z E n).subtype.comp (W.subtype.comp e.toLinearMap),
    e.symm.toLinearMap.comp g, fun x => (e x).val.property, ?_, ?_⟩⟩, ?_⟩
  · intro x
    change e.symm (g (e x).val.val) = x
    rw [gq, show q (e x).val = e x from Submodule.projectionOnto_apply_left hw.symm (e x),
      e.symm_apply_apply]
  · intro x hx
    let y : Z E n := ⟨x, hx⟩
    change e.symm (g y.val) = 0 ↔ _
    rw [gq, show e.symm (q y) = 0 ↔ q y = 0 by rw [← e.symm.injective.eq_iff (a := q y) (b := 0), map_zero]]
    change W.projectionOnto _ hw.symm y = 0 ↔ _
    rw [Submodule.projectionOnto_apply_eq_zero_iff]
    exact ⟨fun ⟨w,h⟩ => ⟨w, congrArg Subtype.val h.symm⟩,
      fun ⟨w,h⟩ => ⟨w, Subtype.ext h.symm⟩⟩
  · have hk : ker d = ker (D E n) := by
      ext x
      exact ⟨fun h => congrArg Subtype.val (show d x = 0 from h), fun h => Subtype.ext h⟩
    have h1 := finrank_range_add_finrank_ker d
    rw [hk] at h1
    have h2 := finrank_range_add_finrank_ker (D E n)
    have h3 := Submodule.finrank_add_eq_of_isCompl hw
    have h4 := dimZ E n
    unfold b
    rw [r]
    omega

variable {E} {F : BChainCx K} {b c : ℕ}

lemma Rep.rel (s : Rep E n b) {x y : V K (E.dim n)}
    (hx : x ∈ Z E n) (hy : y ∈ Z E n) :
    bd E n (x - y) ↔ s.p x = s.p y := by
  rw [← s.kerP _ ((Z E n).sub_mem hx hy), map_sub, sub_eq_zero]

lemma Rep.kill (s : Rep E n b) (x : V K (E.dim (n+1))) : s.p (D E n x) = 0 :=
  (s.kerP _ (dz E n x)).mpr ⟨x, rfl⟩

def A (f : ChainMap E F) (n : ℕ) := L K (f.f n)

lemma commute (f : ChainMap E F) (n : ℕ) (x : V K (E.dim (n+1))) :
    D F n (A f (n+1) x) = A f n (D E n x) := by
  have h := congrArg (L K) (f.comm n)
  rw [Lmul, Lmul] at h
  exact DFunLike.congr_fun h x

lemma az (f : ChainMap E F) {x : V K (E.dim n)} (hx : x ∈ Z E n) :
    A f n x ∈ Z F n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    change D E n x = 0 at hx
    change D F n _ = 0
    rw [commute, hx, map_zero]

def induced (f : ChainMap E F) (s : Rep E n b) (t : Rep F n c) :=
  t.p.comp ((A f n).comp s.i)

lemma descend (f : ChainMap E F) (s : Rep E n b) (t : Rep F n c)
    {x : V K (E.dim n)} (hx : x ∈ Z E n) :
    induced f s t (s.p x) = t.p (A f n x) := by
  obtain ⟨w, hw⟩ := (s.rel (s.zi (s.p x)) hx).mpr (s.pi _)
  apply (t.rel (az f (s.zi (s.p x))) (az f hx)).mp
  exact ⟨w |> A f (n+1), by rw [← map_sub, hw, commute]⟩

lemma quasi {b c : ℕ → ℕ} (f : ChainMap E F)
    (s : ∀ n, Rep E n (b n)) (t : ∀ n, Rep F n (c n)) :
    IsQuasiIso f ↔ ∀ n, Function.Bijective (induced f (s n) (t n)) := by
  have h (n) (x : Cycles E n) := (cycle E n x.val).mp x.property
  have k (n) (x : Cycles F n) := (cycle F n x.val).mp x.property
  simp only [IsQuasiIso, BoundaryRel, mv]
  constructor
  · rintro ⟨hin, hsur⟩ n
    constructor
    · intro x y he
      have hh := hin n ⟨_, (cycle E n _).mpr ((s n).zi x)⟩
        ⟨_, (cycle E n _).mpr ((s n).zi y)⟩
        (((t n).rel (az f ((s n).zi x)) (az f ((s n).zi y))).mpr he)
      simpa only [Rep.pi] using (((s n).rel ((s n).zi x) ((s n).zi y)).mp hh)
    · intro y
      obtain ⟨x, hx⟩ := hsur n ⟨_, (cycle F n _).mpr ((t n).zi y)⟩
      refine ⟨(s n).p x.val, ?_⟩
      rw [descend f _ _ (h n x), ((t n).rel (az f (h n x)) ((t n).zi y)).mp hx, Rep.pi]
  · intro hf
    constructor
    · intro n x y he
      apply ((s n).rel (h n x) (h n y)).mpr
      apply (hf n).1
      rw [descend f _ _ (h n x), descend f _ _ (h n y)]
      exact ((t n).rel (az f (h n x)) (az f (h n y))).mp he
    · intro n y
      obtain ⟨x, hx⟩ := (hf n).2 ((t n).p y.val)
      exact ⟨⟨_, (cycle E n _).mpr ((s n).zi x)⟩,
        ((t n).rel (az f ((s n).zi x)) (k n y)).mpr hx⟩

def trivialRep (E : BChainCx K) (h : ∀ n, E.d n = matZero K _ _)
    (n : ℕ) : Rep E n (E.dim n) where
  i := LinearMap.id
  p := LinearMap.id
  pi _ := rfl
  zi x := by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      change L K (E.d n) x = 0
      rw [h, Lzero, zero_apply]
  kerP x _ := by
    unfold bd D
    rw [h, Lzero]
    exact ⟨fun hx => ⟨0,hx⟩, fun ⟨_,hx⟩ => hx⟩

lemma chainExt {f g : ChainMap E F} (h : ∀ n, f.f n = g.f n) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

lemma twoMaps (E F : BChainCx K) (h : ∀ n, F.d n = matZero K _ _)
    (s : ∀ n, Rep E n (F.dim n)) :
    ∃ (i : ChainMap F E) (p : ChainMap E F),
      IsQuasiIso i ∧ IsQuasiIso p ∧ chainComp p i = chainId F := by
  let i : ChainMap F E := ⟨fun n => M K (s n).i, by
    intro n
    apply Linj K
    rw [Lmul, Lmul, LM, LM, h, Lzero, comp_zero]
    apply LinearMap.ext
    intro x
    exact (s (n+1)).zi x⟩
  let p : ChainMap E F := ⟨fun n => M K (s n).p, by
    intro n
    apply Linj K
    rw [Lmul, Lmul, LM, LM, h, Lzero, zero_comp]
    apply LinearMap.ext
    intro x
    exact ((s n).kill x).symm⟩
  have hi (n) : A i n = (s n).i := LM _
  have hp (n) : A p n = (s n).p := LM _
  refine ⟨i,p,(quasi i (trivialRep F h) s).mpr ?_, (quasi p s (trivialRep F h)).mpr ?_, ?_⟩
  · intro n
    change Function.Bijective (fun x => (s n).p (A i n x))
    rw [hi, funext (s n).pi]
    exact Function.bijective_id
  · intro n
    change Function.Bijective (fun x => A p n ((s n).i x))
    rw [hp, funext (s n).pi]
    exact Function.bijective_id
  · apply chainExt
    intro n
    apply Linj K
    change L K (matMul K (p.f n) (i.f n)) = L K (matId K _)
    unfold A at hp hi
    rw [Lmul, hp, hi, Lid]
    exact LinearMap.ext (s n).pi

lemma allReps (E : BChainCx K) : ∃ b : ℕ → ℕ, (∀ n, E.top < n → b n = 0) ∧
    (∀ n, r E n + b n + r E (n+1) = E.dim n) ∧ Nonempty (∀ n, Rep E n (b n)) := by
  choose b s h using splitAt E
  refine ⟨b, ?_, h, ⟨fun n => Classical.choice (s n)⟩⟩
  intro n hn
  have := h n
  rw [E.dim_support n hn] at this
  omega

lemma vanish (s : Rep E n b)
    (h : ∀ z : Cycles E n, ∃ w, z.val = matVec K (E.d n) w) : b = 0 := by
  rw [← dimV K b, finrank_zero_iff_forall_zero]
  intro x
  have hx := h ⟨_, (cycle E n _).mpr (s.zi x)⟩
  simp only [mv] at hx
  exact (s.pi x).symm.trans ((s.kerP _ (s.zi x)).mpr hx)

lemma degreeZero (E : BChainCx K) (h : HasDeg0Homology E) :
    ∃ (n : ℕ) (i : ChainMap (concCx K n) E) (p : ChainMap E (concCx K n)),
      IsQuasiIso i ∧ IsQuasiIso p ∧ chainComp p i = chainId (concCx K n) := by
  obtain ⟨b, _, _, ⟨s⟩⟩ := allReps E
  refine ⟨b 0, twoMaps E _ (fun _ => rfl) ?_⟩
  intro n
  change Rep E n (if n = 0 then b 0 else 0)
  rw [show (if n = 0 then b 0 else 0) = b n by
    split
    · subst n; rfl
    · next hn => exact (vanish (s n) (h n hn)).symm]
  exact s n

lemma telescope {b : ℕ → ℕ} (h : ∀ n, r E n + b n + r E (n+1) = E.dim n)
    (n : ℕ) : altNatSum n E.dim = altNatSum n b +
      (if n % 2 = 0 then -(r E n : ℤ) else (r E n : ℤ)) := by
  induction n with
  | zero => simp [altNatSum, r]
  | succ n ih =>
    rw [altNatSum, altNatSum, ih]
    have ofNat (x : ℕ) : Int.ofNat x = (x : ℤ) := rfl
    simp only [ofNat]
    have hn := h n
    by_cases he : n % 2 = 0
    · have ho : (n+1) % 2 ≠ 0 := by omega
      simp only [if_pos he, if_neg ho, one_mul]
      omega
    · have ho : (n+1) % 2 = 0 := by omega
      simp only [if_neg he, if_pos ho, neg_mul, one_mul]
      omega

lemma euler {b : ℕ → ℕ} (h : ∀ n, r E n + b n + r E (n+1) = E.dim n) :
    eulerChar E = altNatSum (E.top+1) b := by
  have hh := h (E.top+1)
  rw [E.dim_support _ (Nat.lt_succ_self _)] at hh
  have hz : r E (E.top+1) = 0 := by omega
  unfold eulerChar
  rw [telescope h, hz]
  simp

lemma pad {b : ℕ → ℕ} {a l : ℕ} (hb : ∀ n, a < n → b n = 0) (h : a ≤ l) :
    altNatSum (a+1) b = altNatSum (l+1) b := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    conv => rhs; rw [altNatSum, hb (n+1) (by omega)]
    rw [ih]
    simp

lemma invariant (f : ChainMap E F) (hf : IsQuasiIso f) : eulerChar E = eulerChar F := by
  obtain ⟨b,hb,db,⟨s⟩⟩ := allReps E
  obtain ⟨c,hc,dc,⟨t⟩⟩ := allReps F
  have he : b = c := by
    funext n
    let e := LinearEquiv.ofBijective _ ((quasi f s t).mp hf n)
    exact (dimV K (b n)).symm.trans (e.finrank_eq.trans (dimV K (c n)))
  rw [euler db, euler dc, pad hb (le_max_left E.top F.top),
    pad hc (le_max_right E.top F.top), he]

lemma splitting (E : BChainCx K) :
    ∃ (b : ℕ → ℕ) (h : ∀ n, E.top < n → b n = 0)
      (i : ChainMap (zeroDiffCx K E.top b h) E)
      (p : ChainMap E (zeroDiffCx K E.top b h)),
      IsQuasiIso i ∧ IsQuasiIso p ∧ chainComp p i = chainId (zeroDiffCx K E.top b h) ∧
      eulerChar E = altNatSum (E.top+1) b := by
  obtain ⟨b,h,db,⟨s⟩⟩ := allReps E
  obtain ⟨i,p,hi,hp,hip⟩ := twoMaps E (zeroDiffCx K E.top b h) (fun _ => rfl) s
  exact ⟨b,h,i,p,hi,hp,hip,euler db⟩

lemma inverse_apply {B C : Mat K n n} (h : matMul K B C = matId K n) (x : V K n) :
    L K B (L K C x) = x := by
  have hh := congrArg (L K) h
  rw [Lmul, Lid] at hh
  exact DFunLike.congr_fun hh x

lemma glExt {g h : GLMat K n} (he : g.mat = h.mat) : g = h := by
  have hi : g.inv = h.inv := by
    apply Linj K
    apply LinearMap.ext
    intro x
    exact calc
      L K g.inv x = L K g.inv (L K h.mat (L K h.inv x)) := by rw [inverse_apply h.right_inv]
      _ = L K h.inv x := by rw [← he, inverse_apply g.left_inv]
  cases g
  cases h
  congr

def mkGL (B : Mat K n n) (h : Function.Bijective (L K B)) : GLMat K n :=
  let e := LinearEquiv.ofBijective _ h
  ⟨B, M K e.symm.toLinearMap, by
    apply Linj K
    rw [Lmul, LM, Lid]
    exact LinearMap.ext e.symm_apply_apply, by
    apply Linj K
    rw [Lmul, LM, Lid]
    exact LinearMap.ext e.apply_symm_apply⟩

lemma concQ (f : ChainMap (concCx K n) (concCx K n)) :
    IsQuasiIso f ↔ Function.Bijective (L K (f.f 0)) := by
  let s := trivialRep (concCx K n) (fun _ => rfl)
  rw [quasi f s s]
  constructor
  · intro h
    exact h 0
  · intro h j
    cases j with
    | zero => exact h
    | succ j =>
      have he (x y : V K ((concCx K n).dim (j+1))) : x = y :=
        funext fun i => Fin.elim0 i
      exact ⟨fun _ _ _ => he _ _, fun y => ⟨y, he _ _⟩⟩

def concMap (g : GLMat K n) : ChainMap (concCx K n) (concCx K n) where
  f
    | 0 => g.mat
    | _+1 => matZero K 0 0
  comm _ := funext fun _ => funext fun i => Fin.elim0 i

lemma gl (K : FieldData) (n : ℕ) :
    ∃ Φ : {f : ChainMap (concCx K n) (concCx K n) // IsQuasiIso f} → GLMat K n,
      (∀ f, (Φ f).mat = f.val.f 0) ∧ IsBijective Φ := by
  refine ⟨fun f => mkGL (K := K) (n := n) (f.val.f 0) ((concQ f.val).mp f.property),
    fun _ => rfl, ?_, ?_⟩
  · intro f g h
    apply Subtype.ext
    apply chainExt
    intro j
    cases j with
    | zero => exact congrArg GLMat.mat h
    | succ j => exact funext fun i => Fin.elim0 i
  · intro g
    have hg : IsQuasiIso (concMap g) := by
      apply (concQ _).mpr
      exact ⟨Function.LeftInverse.injective (inverse_apply g.left_inv),
        Function.RightInverse.surjective (inverse_apply g.right_inv)⟩
    exact ⟨⟨concMap g, hg⟩, glExt rfl⟩

lemma prism {C D : SmallCat} {F G : CatFunctor C D} (η : NatTrans F G) :
    Nonempty (CatNerveHtpy (nerveOfFunctor F) (nerveOfFunctor G)) :=
  ⟨⟨η.app, fun f => D.comp (G.map f) (η.app _), η.naturality, fun _ => rfl⟩⟩

lemma contract {C : SmallCat} (z : ZeroObj C) :
    Nonempty (CatNerveHtpy (nerveOfFunctor (constFunctor C C z.zero)) (catNerveId C)) ∧
    Nonempty (CatNerveHtpy (catNerveId C) (nerveOfFunctor (constFunctor C C z.zero))) :=
  ⟨prism (F := constFunctor C C z.zero) (G := functorId C)
    ⟨z.toObj, fun _ => (z.to_uniq _ _).trans (z.to_uniq _ _).symm⟩,
   prism (F := functorId C) (G := constFunctor C C z.zero)
    ⟨z.fromObj, fun _ => (z.from_uniq _ _).trans (z.from_uniq _ _).symm⟩⟩

lemma acyclicQ (f : ChainMap E F) (he : IsAcyclic E) (hf : IsAcyclic F) : IsQuasiIso f := by
  obtain ⟨b,_,_,⟨s⟩⟩ := allReps E
  obtain ⟨c,_,_,⟨t⟩⟩ := allReps F
  apply (quasi f s t).mpr
  intro n
  have hb : Subsingleton (V K (b n)) := by rw [vanish (s n) (he n)]; infer_instance
  have hc : Subsingleton (V K (c n)) := by rw [vanish (t n) (hf n)]; infer_instance
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

def nullMap (E F : BChainCx K) : ChainMap E F where
  f _ := matZero K _ _
  comm _ := by
    apply Linj K
    rw [Lmul, Lmul, Lzero, Lzero, comp_zero, zero_comp]

def acZero (K : FieldData) : ZeroObj (acycCat K) := by
  have h : IsAcyclic (zeroCx K) := fun _ _ => ⟨vecZero K 0, funext fun i => Fin.elim0 i⟩
  refine ⟨⟨zeroCx K, h⟩,
    fun X => ⟨nullMap _ _, acyclicQ _ h X.property⟩,
    fun X => ⟨nullMap _ _, acyclicQ _ X.property h⟩, ?_, ?_⟩
  · intro X f
    apply Subtype.ext
    apply chainExt
    exact fun _ => funext fun _ => funext fun i => Fin.elim0 i
  · intro X f
    apply Subtype.ext
    apply chainExt
    exact fun _ => funext fun i => Fin.elim0 i

lemma positive (h : E.d n ≠ matZero K _ _) : 0 < r E (n+1) := by
  apply Nat.pos_of_ne_zero
  rw [r]
  intro hz
  have hd : D E n = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  apply h
  apply Linj K
  rw [Lzero]
  exact hd

def dims : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 1
  | _ => 0

def sample : BChainCx f2Field where
  top := 2
  dim := dims
  dim_support n h := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
    rfl
  d
    | 0 => fun _ j => decide (j.val = 0)
    | 1 => fun i _ => decide (i.val = 2)
    | n+2 => matZero f2Field (dims (n+2)) 0
  dd_zero n := by
    cases n with
    | zero => rfl
    | succ n => exact funext fun _ => funext fun i => Fin.elim0 i

lemma nz0 : sample.d 0 ≠ matZero f2Field _ _ := by
  intro h
  have hh : true = false := congrFun (congrFun h (0 : Fin 1)) (0 : Fin 3)
  contradiction

lemma nz1 : sample.d 1 ≠ matZero f2Field _ _ := by
  intro h
  have hh : true = false := congrFun (congrFun h (2 : Fin 3)) (0 : Fin 1)
  contradiction

lemma sampleRep : Nonempty (∀ n, Rep sample n (if n = 1 then 1 else 0)) := by
  obtain ⟨b,hb,h,s⟩ := allReps sample
  have h0 := positive nz0
  have h1 := positive nz1
  change 0 < r sample 1 at h0
  change 0 < r sample 2 at h1
  have h2 := h 0
  have h3 := h 1
  have h4 := h 2
  change r sample 0 + b 0 + r sample 1 = 1 at h2
  change r sample 1 + b 1 + r sample 2 = 3 at h3
  change r sample 2 + b 2 + r sample 3 = 1 at h4
  have he : b = fun n => if n = 1 then 1 else 0 := by
    funext n
    by_cases hn : 2 < n
    · exact (hb n hn).trans (if_neg (by omega)).symm
    · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp <;> omega
  rw [he] at s
  exact s

lemma concrete :
    ∃ E : BChainCx f2Field,
      E.top = 2 ∧ E.dim 0 = 1 ∧ E.dim 1 = 3 ∧ E.dim 2 = 1 ∧
      E.d 0 ≠ matZero f2Field (E.dim 0) (E.dim 1) ∧
      E.d 1 ≠ matZero f2Field (E.dim 1) (E.dim 2) ∧ eulerChar E = -1 ∧
      ∃ (h : ∀ n, 2 < n → (if n = 1 then 1 else 0) = 0)
        (i : ChainMap (zeroDiffCx f2Field 2 (fun n => if n = 1 then 1 else 0) h) E)
        (p : ChainMap E (zeroDiffCx f2Field 2 (fun n => if n = 1 then 1 else 0) h)),
        IsQuasiIso i ∧ IsQuasiIso p := by
  have h : ∀ n : ℕ, 2 < n → (if n = 1 then 1 else 0) = 0 :=
    fun n hn => if_neg (by omega)
  obtain ⟨s⟩ := sampleRep
  obtain ⟨i,p,hi,hp,_⟩ := twoMaps sample
    (zeroDiffCx f2Field 2 (fun n => if n = 1 then 1 else 0) h) (fun _ => rfl) s
  exact ⟨sample, rfl, rfl, rfl, rfl, nz0, nz1, rfl, h, i, p, hi, hp⟩

end
end Splitting

open Splitting

theorem OMA.solution : type_of% @OMA.S_mo_223281.main := by
  refine ⟨⟨fun _ _ _ _ η => prism η, fun _ z => contract z, ?_⟩,
    fun K => ⟨acZero K, rfl, (contract (acZero K)).1⟩,
    ⟨fun _ E => splitting E, fun _ _ _ f => invariant f, fun _ E => degreeZero E, gl⟩,
    concrete⟩
  intro V C I H η ε
  exact ⟨prism η, prism ε⟩
