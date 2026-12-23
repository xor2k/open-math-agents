import OMAStatements.S_mo_208976
import Mathlib

open OMA.S_mo_208976
namespace OMA_Helpers
noncomputable section

def c (z : Cpx) : ℂ := ⟨z.re,z.im⟩
def d (z : ℂ) : Cpx := ⟨z.re,z.im⟩

lemma bound {z : Cpx} {a : ℝ} (h : 0 ≤ a) :
    z.absSq ≤ a*a ↔ ‖c z‖ ≤ a := by
  rw [mul_self_le_mul_self_iff (norm_nonneg (c z)) h, ← sq ‖c z‖, ← Complex.normSq_eq_norm_sq]
  rfl

variable {A : CStarAlgebra} {B D : A.Carrier → Prop}
  {f p m : A.Carrier → Cpx} {n r s : ℝ}

lemma uniq (u : HasSubNorm A B f r) (v : HasSubNorm A B f s) : r = s :=
  le_antisymm (u.2.2 _ v.1 v.2.1) (v.2.2 _ u.1 u.2.1)

lemma exactN (h : HasSubNorm A B f n)
    (e : ∀ x, B x → f x = (p x).add (m x).neg)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : ∀ x, B x → A.norm x ≤ 1 → (p x).absSq ≤ r*r)
    (v : ∀ x, B x → A.norm x ≤ 1 → (m x).absSq ≤ s*s)
    (w : n = r+s) : HasSubNorm A B p r ∧ HasSubNorm A B m s := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (i : ∀ x, B x → A.norm x ≤ 1 → (p x).absSq ≤ a*a)
      (j : ∀ x, B x → A.norm x ≤ 1 → (m x).absSq ≤ b*b) : n ≤ a+b := by
    apply h.2.2 _ (add_nonneg ha hb)
    intro x hx l
    rw [e x hx, bound (add_nonneg ha hb)]
    change ‖c (p x) + -c (m x)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add ((bound ha).mp (i x hx l))
      (by rw [norm_neg]; exact (bound hb).mp (j x hx l)))
  exact ⟨⟨hr,u,fun a ha i => by linarith [aux a s ha hs i v]⟩,
    ⟨hs,v,fun b hb j => by linarith [aux r b hr hb u j]⟩⟩

lemma restrictJ (h : HasSubNorm A B f n) (i : ∀ x, B x → D x)
    (j : IsJordanDecompOn A D f p m n r s) : IsJordanDecompOn A B f p m n r s := by
  obtain ⟨a,b,g,k,e,_,u,v,w⟩ := j
  have E := fun x hx => e x (i x hx)
  obtain ⟨U,V⟩ := exactN h E u.1 v.1 (fun x hx => u.2.1 x (i x hx))
    (fun x hx => v.2.1 x (i x hx)) w
  exact ⟨⟨fun x y hx hy => a.1 x y (i x hx) (i y hy),fun z x hx => a.2 z x (i x hx)⟩,
    ⟨fun x y hx hy => b.1 x y (i x hx) (i y hy),fun z x hx => b.2 z x (i x hx)⟩,
    fun x hx => g x (i x hx),fun x hx => k x (i x hx),E,h,U,V,w⟩

lemma allN : HasSubNorm A (fun _ => True) f n ↔ HasNorm A f n := by
  simp [HasSubNorm,HasNorm]

lemma allJ : IsJordanDecompOn A (fun _ => True) f p m n r s ↔ IsJordanDecomp A f p m n r s := by
  simp [IsJordanDecompOn,IsJordanDecomp,IsLinearOn,IsLinear,IsPositiveOn,IsPositive,allN]

lemma seqN (h : HasNorm A f n) : ∃ a, IsNormAttainingSeq A f n a := by
  have t (k : ℕ) : ∃ x, A.norm x ≤ 1 ∧
      (0 ≤ n - 1 / ((k:ℝ)+1) → (n - 1 / ((k:ℝ)+1))^2 < (f x).absSq) := by
    by_cases q : 0 ≤ n - 1 / ((k:ℝ)+1)
    · by_contra! hh
      have l := h.2.2 _ q (fun x hx => by simpa [sq] using (hh x hx).2)
      linarith [show 0 < 1 / ((k:ℝ)+1) by positivity]
    · exact ⟨A.zero,by simp [A.norm_zero],fun h' => (q h').elim⟩
  choose a ha hb using t
  refine ⟨a,ha,?_⟩
  intro b hb' l
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr l)
  have i : b ≤ n - 1 / ((k:ℝ)+1) := by linarith
  exact ⟨k,lt_of_le_of_lt (mul_self_le_mul_self hb' i) (by rw [← sq]; exact hb k (hb'.trans i))⟩

variable (S : SeparableJordanSystem)

structure Patch where
  set : S.A.Carrier → Prop
  mem : S.InFamily set
  pos : S.A.Carrier → Cpx
  neg : S.A.Carrier → Cpx
  u : ℝ
  v : ℝ
  ok : IsJordanDecompOn S.A set S.φ pos neg S.N u v

lemma patch (E : S.A.Carrier → Prop) (i : S.InFamily E)
    (h : HasSubNorm S.A E S.φ S.N) : ∃ P : Patch S, P.set = E := by
  obtain ⟨p,m,b,r,s,j⟩ := S.sep_exists E i
  have := uniq j.2.2.2.2.2.1 h
  subst b
  exact ⟨⟨E,i,p,m,r,s,j⟩,rfl⟩

lemma cover (x : S.A.Carrier) : ∃ P : Patch S, P.set x := by
  obtain ⟨E,i,h,l⟩ := S.family_cover_norm x
  obtain ⟨P,rfl⟩ := patch S E i l
  exact ⟨P,h⟩

lemma joinP (P Q : Patch S) : ∃ R : Patch S,
    (∀ x, P.set x → R.set x) ∧ (∀ x, Q.set x → R.set x) := by
  obtain ⟨E,i,a,b⟩ := S.family_directed _ _ P.mem Q.mem
  have h : HasSubNorm S.A E S.φ S.N :=
    ⟨S.φ_norm.1,fun x _ => S.φ_norm.2.1 x,fun t ht l =>
      P.ok.2.2.2.2.2.1.2.2 t ht (fun x hx => l x (a x hx))⟩
  obtain ⟨R,rfl⟩ := patch S E i h
  exact ⟨R,a,b⟩

lemma agree (P Q : Patch S) (i : ∀ x, P.set x → Q.set x) :
    (∀ x, P.set x → P.pos x = Q.pos x ∧ P.neg x = Q.neg x) ∧ P.u = Q.u ∧ P.v = Q.v := by
  have j := restrictJ P.ok.2.2.2.2.2.1 i Q.ok
  have e := S.sep_unique _ P.mem _ _ _ _ _ _ _ _ _ P.ok j
  have aux {a b : S.A.Carrier → Cpx} {l t : ℝ}
      (u : HasSubNorm S.A P.set a l) (v : HasSubNorm S.A P.set b t)
      (w : ∀ x, P.set x → a x = b x) : l = t := by
    exact le_antisymm (u.2.2 _ v.1 (fun x hx => by rw [w x hx]; exact v.2.1 x hx))
      (v.2.2 _ u.1 (fun x hx => by rw [← w x hx]; exact u.2.1 x hx))
  exact ⟨e,aux P.ok.2.2.2.2.2.2.1 j.2.2.2.2.2.2.1 (fun x hx => (e x hx).1),
    aux P.ok.2.2.2.2.2.2.2.1 j.2.2.2.2.2.2.2.1 (fun x hx => (e x hx).2)⟩

lemma glue : ∃ p m r s, IsJordanDecomp S.A S.φ p m S.N r s := by
  choose F h using cover S
  let p := fun x => (F x).pos x
  let m := fun x => (F x).neg x
  let Z := F S.A.zero
  have e (P : Patch S) (x) (hx : P.set x) : p x = P.pos x ∧ m x = P.neg x := by
    obtain ⟨R,a,b⟩ := joinP S (F x) P
    obtain ⟨i,j⟩ := (agree S _ _ a).1 x (h x)
    obtain ⟨k,l⟩ := (agree S _ _ b).1 x hx
    exact ⟨i.trans k.symm,j.trans l.symm⟩
  have L (f : S.A.Carrier → Cpx) (g : Patch S → S.A.Carrier → Cpx)
      (w : ∀ P x, P.set x → f x = g P x)
      (a : ∀ P, IsLinearOn S.A P.set (g P)) (b : ∀ P, IsPositiveOn S.A P.set (g P)) :
      IsLinear S.A f ∧ IsPositive S.A f := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x y
      obtain ⟨R,i,j⟩ := joinP S (F x) (F y)
      have u := i x (h x)
      have v := j y (h y)
      rw [w R _ ((S.family_subalg _ R.mem).2.1 _ _ u v),w R x u,w R y v]
      exact (a R).1 x y u v
    · intro z x
      rw [w (F x) _ ((S.family_subalg _ (F x).mem).2.2.1 z x (h x)),w (F x) x (h x)]
      exact (a _).2 z x (h x)
    · intro x
      have t := (S.family_subalg _ (F x).mem).2.2.2
      rw [w (F x) _ (t.1 _ _ (t.2 x (h x)) (h x))]
      exact b _ x (h x)
  obtain ⟨a,b⟩ := L p (Patch.pos) (fun P x hx => (e P x hx).1)
    (fun P => P.ok.1) (fun P => P.ok.2.2.1)
  obtain ⟨i,j⟩ := L m (Patch.neg) (fun P x hx => (e P x hx).2)
    (fun P => P.ok.2.1) (fun P => P.ok.2.2.2.1)
  have E := fun x => (F x).ok.2.2.2.2.1 x (h x)
  obtain ⟨u,v,w⟩ := Z.ok.2.2.2.2.2.2
  refine ⟨p,m,Z.u,Z.v,a,i,b,j,E,S.φ_norm,?_⟩
  have T (x) : (F x).u = Z.u ∧ (F x).v = Z.v := by
    obtain ⟨R,l,k⟩ := joinP S (F x) Z
    obtain ⟨o,q⟩ := (agree S _ _ l).2
    obtain ⟨y,z⟩ := (agree S _ _ k).2
    exact ⟨o.trans y.symm,q.trans z.symm⟩
  rw [← allN,← allN]
  suffices H : HasSubNorm S.A (fun _ => True) p Z.u ∧ HasSubNorm S.A (fun _ => True) m Z.v from
    ⟨H.1,H.2,w⟩
  apply exactN (allN.mpr S.φ_norm) (fun x _ => E x) u.1 v.1 _ _ w
  · intro x _
    rw [← (T x).1]
    exact (F x).ok.2.2.2.2.2.2.1.2.1 x (h x)
  · intro x _
    rw [← (T x).2]
    exact (F x).ok.2.2.2.2.2.2.2.1.2.1 x (h x)

open scoped Matrix.Norms.L2Operator
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev X := ℂ × ℂ × M
lemma cinj {z w : Cpx} (h : c z = c w) : z = w := congrArg d h

lemma csq (z : Cpx) : z.absSq = ‖c z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  rfl

def alg : CStarAlgebra where
  Carrier := X
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul a x := c a • x
  mul := (· * ·)
  star := star
  norm x := ‖x‖
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  one_smul := one_smul ℂ
  mul_smul a b x := mul_smul (c a) (c b) x
  smul_add a x y := smul_add (c a) x y
  add_smul a b x := add_smul (c a) (c b) x
  mul_assoc := mul_assoc
  left_distrib := mul_add
  right_distrib := add_mul
  smul_mul a x y := smul_mul_assoc (c a) x y
  mul_smul_right a x y := mul_smul_comm (c a) x y
  star_invol := star_star
  star_add := star_add
  star_smul a x := star_smul (c a) x
  star_mul := star_mul
  norm_nonneg := norm_nonneg
  norm_zero := norm_zero
  norm_eq_zero_iff _ := norm_eq_zero
  norm_add_le := norm_add_le
  norm_smul a x := by
    rw [norm_smul,csq]
    ring
  norm_submult := norm_mul_le
  norm_star := norm_star
  norm_cstar x := CStarRing.norm_star_mul_self (x := x)

def P (x : X) := d x.1
def Q (x : X) := d x.2.1
def F (x : X) := d (x.1 - x.2.1)
def U : X := (1,0,0)
def V : X := (0,1,0)
def W : X := (1,-1,0)

lemma unitX (x : X) : ‖x‖ ≤ 1 ↔ ‖x.1‖ ≤ 1 ∧ ‖x.2.1‖ ≤ 1 ∧ ‖x.2.2‖ ≤ 1 := by
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]

lemma fn : HasNorm alg F 2 := by
  refine ⟨by norm_num,?_,?_⟩
  · intro x hx
    obtain ⟨a,b,_⟩ := (unitX x).mp hx
    rw [bound (by norm_num : (0:ℝ) ≤ 2)]
    exact (norm_sub_le x.1 x.2.1).trans (by linarith)
  · intro t ht l
    have i := (bound ht).mp (l W ((unitX W).mpr (by simp [W])))
    change ‖(1:ℂ) - -1‖ ≤ t at i
    norm_num at i
    exact i

lemma fj : IsJordanDecomp alg F P Q 2 1 1 := by
  have E : ∀ x, F x = (P x).add (Q x).neg := fun x => rfl
  have h := exactN (allN.mpr fn) (p := P) (m := Q) (fun x _ => E x)
    zero_le_one zero_le_one
    (fun x _ hx => (bound (z := P x) zero_le_one).mpr ((unitX x).mp hx).1)
    (fun x _ hx => (bound (z := Q x) zero_le_one).mpr ((unitX x).mp hx).2.1) (by norm_num)
  refine ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_,?_,
    E,fn,allN.mp h.1,allN.mp h.2,by norm_num⟩
  · intro x
    change 0 ≤ (star x.1 * x.1).re ∧ (star x.1 * x.1).im = 0
    simp [Complex.mul_re,Complex.mul_im]
    constructor <;> nlinarith
  · intro x
    change 0 ≤ (star x.2.1 * x.2.1).re ∧ (star x.2.1 * x.2.1).im = 0
    simp [Complex.mul_re,Complex.mul_im]
    constructor <;> nlinarith

variable {E : X → Prop}

lemma firstOnly (sub : IsCStarSubalgebra alg E) (u : E U)
    (g : X → Cpx) (lin : IsLinearOn alg E g)
    (hg : 1 ≤ (g U).re) (l : HasSubNorm alg E g 1) :
    ∀ x, E x → g x = P x := by
  have a := l.2.1 U u ((unitX U).mpr (by simp [U]))
  unfold Cpx.absSq at a
  have er : (g U).re = 1 := by nlinarith [sq_nonneg (g U).im]
  have ei : (g U).im = 0 := by nlinarith
  have kill (y : X) (hy : E y) (z : y.1 = 0) (k : ‖y‖ ≤ 1) : c (g y) = 0 := by
    have H (t : X) (ht : E t) (zt : t.1 = 0) (kt : ‖t‖ ≤ 1) :
        (1 + (g t).re)^2 + (g t).im^2 ≤ 1 := by
      have b : ‖U + t‖ ≤ 1 := by
        obtain ⟨_,i,j⟩ := (unitX t).mp kt
        simpa [unitX,U,zt] using And.intro i j
      have h := l.2.1 _ (sub.2.1 U t u ht) b
      rw [lin.1 U t u ht] at h
      simpa [Cpx.absSq,Cpx.add,er,ei,sq] using h
    have b := H y hy z k
    have m : E ((-1 : ℂ) • y) := sub.2.2.1 (d (-1)) y hy
    have n := H ((-1 : ℂ) • y) m (by simp [z]) (by simpa using k)
    have r : g ((-1 : ℂ) • y) = (d (-1)).mul (g y) := lin.2 (d (-1)) y hy
    rw [r] at n
    simp [Cpx.mul,d] at n
    apply Complex.ext
    · change (g y).re = 0
      nlinarith [sq_nonneg (g y).im]
    · change (g y).im = 0
      nlinarith [sq_nonneg (g y).re]
  intro x hx
  let y := x + (-x.1) • U
  have hy : E y := sub.2.1 _ _ hx (sub.2.2.1 (d (-x.1)) U u)
  have z : y.1 = 0 := by simp [y,U]
  let t : ℂ := ↑(‖y‖ + 1)⁻¹
  have hp : 0 < ‖y‖ + 1 := by positivity
  have ht : t ≠ 0 := by exact Complex.ofReal_ne_zero.mpr (inv_pos.mpr hp).ne'
  have k : ‖t • y‖ ≤ 1 := by
    rw [norm_smul]
    simp only [t,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    rw [inv_mul_le_iff₀ hp]
    linarith
  have i := kill (t • y) (sub.2.2.1 (d t) y hy) (by simp [z]) k
  have j : g (t • y) = (d t).mul (g y) := lin.2 (d t) y hy
  rw [j] at i
  change t * c (g y) = 0 at i
  have o := (mul_eq_zero.mp i).resolve_left ht
  have q : g y = (g x).add ((d (-x.1)).mul (g U)) :=
    (lin.1 x _ hx (sub.2.2.1 (d (-x.1)) U u)).trans
      (congrArg (g x).add (lin.2 (d (-x.1)) U u))
  rw [q] at o
  change c (g x) + -x.1 * c (g U) = 0 at o
  have one : c (g U) = 1 := Complex.ext er ei
  rw [one,mul_one] at o
  exact cinj (sub_eq_zero.mp o)

def family (E : X → Prop) : Prop :=
  IsCStarSubalgebra alg E ∧ E U ∧ E V ∧ HasSubNorm alg E F 2

lemma uniqueF (h : family E) (g k : X → Cpx) (b r s : ℝ)
    (j : IsJordanDecompOn alg E F g k b r s) :
    ∀ x, E x → g x = P x ∧ k x = Q x := by
  obtain ⟨sub,u,v,n⟩ := h
  obtain ⟨a,_,i,l,e,t,o,q,w⟩ := j
  have two := uniq t n
  have pu : 0 ≤ (k U).re := by
    have H : alg.mul (alg.star U) U = U := by
      change star U * U = U
      apply Prod.ext
      · simp [U]
      · apply Prod.ext <;> simp [U]
    simpa only [H] using (l U u).1
  have pv : 0 ≤ (g V).re := by
    have H : alg.mul (alg.star V) V = V := by
      change star V * V = V
      apply Prod.ext
      · simp [V]
      · apply Prod.ext <;> simp [V]
    simpa only [H] using (i V v).1
  have eu := congrArg Cpx.re (e U u)
  have ev := congrArg Cpx.re (e V v)
  simp [F,U,V,d,Cpx.add,Cpx.neg] at eu ev
  have gu : 1 ≤ (g U).re := by unfold U at *; linarith
  have kv : 1 ≤ (k V).re := by unfold V at *; linarith
  have ar := (Complex.re_le_norm (c (g U))).trans
    ((bound o.1).mp (o.2.1 U u ((unitX U).mpr (by simp [U]))))
  have as' := (Complex.re_le_norm (c (k V))).trans
    ((bound q.1).mp (q.2.1 V v ((unitX V).mpr (by simp [V]))))
  change (g U).re ≤ r at ar
  change (k V).re ≤ s at as'
  have r1 : r = 1 := by linarith
  subst r
  intro x hx
  have G := firstOnly sub u g a gu o x hx
  refine ⟨G,cinj ?_⟩
  have eq := congrArg c (e x hx)
  rw [G] at eq
  change x.1 - x.2.1 = x.1 - c (k x) at eq
  exact (sub_right_inj.mp eq).symm

lemma full : family (fun _ => True) :=
  ⟨by unfold IsCStarSubalgebra; simp,trivial,trivial,allN.mpr fn⟩

def sys : SeparableJordanSystem where
  A := alg
  φ := F
  N := 2
  φ_linear := by
    constructor
    · intro x y
      apply cinj
      change (x.1 + y.1) - (x.2.1 + y.2.1) = (x.1 - x.2.1) + (y.1 - y.2.1)
      ring
    · intro z x
      exact cinj (mul_sub (c z) x.1 x.2.1).symm
  φ_selfAdj := fun x => cinj (star_sub x.1 x.2.1).symm
  φ_norm := fn
  InFamily := family
  family_subalg := fun _ h => h.1
  family_directed := fun _ _ _ _ => ⟨_,full,fun _ _ => trivial,fun _ _ => trivial⟩
  family_cover_norm := fun _ => ⟨_,full,trivial,allN.mpr fn⟩
  sep_exists := fun _ h => ⟨P,Q,2,1,1,restrictJ h.2.2.2 (fun _ _ => trivial) (allJ.mpr fj)⟩
  sep_unique := by
    intro E h g k g' k' b r s r' s' j j' x hx
    obtain ⟨a,l⟩ := uniqueF h _ _ _ _ _ j x hx
    obtain ⟨a',l'⟩ := uniqueF h _ _ _ _ _ j' x hx
    exact ⟨a.trans a'.symm,l.trans l'.symm⟩

def small (x : X) := x.2.2 = 0

lemma sm : family small := by
  refine ⟨⟨rfl,?_,?_,?_,?_⟩,rfl,rfl,fn.1,fun x _ => fn.2.1 x,?_⟩
  · intro x y h k
    change x.2.2 + y.2.2 = 0
    rw [show x.2.2 = 0 from h,show y.2.2 = 0 from k,add_zero]
  · intro z x h
    change c z • x.2.2 = 0
    rw [show x.2.2 = 0 from h,smul_zero]
  · intro x y h _
    change x.2.2 * y.2.2 = 0
    rw [show x.2.2 = 0 from h,zero_mul]
  · intro x h
    change star x.2.2 = 0
    rw [show x.2.2 = 0 from h,star_zero]
  · intro t ht l
    have i := (bound ht).mp (l W rfl ((unitX W).mpr (by simp [W])))
    change ‖(1:ℂ) - -1‖ ≤ t at i
    norm_num at i
    exact i

lemma nc : ∃ x y : alg.Carrier, alg.mul x y ≠ alg.mul y x := by
  let a : M := !![1,0;0,0]
  let b : M := !![0,1;0,0]
  refine ⟨(0,0,a),(0,0,b),fun h => ?_⟩
  have i := congrArg (fun x : X => x.2.2 0 1) h
  change (a*b) 0 1 = (b*a) 0 1 at i
  simp [a,b,Matrix.mul_apply,Fin.sum_univ_two] at i

end
end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_208976.main := by
  refine ⟨?_,?_,?_⟩
  · intro S
    obtain ⟨p,m,r,s,j⟩ := glue S
    have localEq (B) (i : S.InFamily B) (h : HasSubNorm S.A B S.φ S.N)
        (a b : S.A.Carrier → Cpx) (t u v : ℝ)
        (l : IsJordanDecompOn S.A B S.φ a b t u v) :
        ∀ x, B x → a x = p x ∧ b x = m x := by
      have := uniq l.2.2.2.2.2.1 h
      subst t
      exact S.sep_unique _ i _ _ _ _ _ _ _ _ _ l
        (restrictJ h (fun _ _ => trivial) (allJ.mpr j))
    refine ⟨p,m,r,s,j,?_,localEq⟩
    intro a b u v l
    have e (x) : a x = p x ∧ b x = m x := by
      obtain ⟨B,i,h,k⟩ := S.family_cover_norm x
      exact localEq B i k _ _ _ _ _ (restrictJ k (fun _ _ => trivial) (allJ.mpr l)) x h
    have ea : a = p := funext fun x => (e x).1
    have eb : b = m := funext fun x => (e x).2
    subst a b
    exact ⟨e,uniq (allN.mpr l.2.2.2.2.2.2.1) (allN.mpr j.2.2.2.2.2.2.1),
      uniq (allN.mpr l.2.2.2.2.2.2.2.1) (allN.mpr j.2.2.2.2.2.2.2.1)⟩
  · intro A f n h
    refine ⟨seqN h,fun a B t i => ⟨h.1,fun x _ => h.2.1 x,?_⟩⟩
    intro b hb l
    by_contra! q
    obtain ⟨k,hk⟩ := t.2 b hb q
    exact hk.not_ge (l _ (i k) (t.1 k))
  · refine ⟨sys,nc,by change (0:ℝ) < 2; norm_num,
      ⟨P,Q,1,1,fj,⟨U,?_⟩,⟨V,?_⟩⟩,small,sm,sm.2.2.2,(0,0,(1:M)),?_⟩
    · exact fun h => one_ne_zero (show (1:ℝ) = 0 from congrArg Cpx.re h)
    · exact fun h => one_ne_zero (show (1:ℝ) = 0 from congrArg Cpx.re h)
    · exact one_ne_zero (α := M)
