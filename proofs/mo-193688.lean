import OMAStatements.S_mo_193688
import Mathlib

open OMA.S_mo_193688

namespace OMA_Helpers

universe u

variable {k : Type u} [Field k] [CharP k 2]

lemma dbl {V : Type u} [AddCommGroup V] [Module k V] (x : V) : x + x = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun a : k => a • x) (CharTwo.add_self_eq_zero (1 : k))

variable (X : Diagram k 2)

-- In characteristic two, d is the Tate differential and D is the cone
-- of the second generator minus the identity on the Tate complex.
noncomputable def d (n : ℕ) := act X n 1 + LinearMap.id
noncomputable def e (n : ℕ) := X.map (1 : Matrix (Fin n) (Fin n) k) 0 1 + LinearMap.id
noncomputable def D (n : ℕ) : Module.End k (X.obj n × X.obj n) :=
  ((d X n).comp (LinearMap.fst k _ _)).prod
    (((e X n).comp (LinearMap.fst k _ _)) - ((d X n).comp (LinearMap.snd k _ _)))

variable {X}

omit [CharP k 2] in
lemma de (h : IsDiagram X) (n) (x : X.obj n) : d X n (e X n x) = e X n (d X n x) := by
  have r := h.2 (1 : Matrix (Fin n) (Fin n) k) (1 : Matrix (Fin n) (Fin n) k) 0 1 1 0
  have s := h.2 (1 : Matrix (Fin n) (Fin n) k) (1 : Matrix (Fin n) (Fin n) k) 1 0 0 1
  simp only [zero_add, add_zero] at r s
  have t : act X n 1 (X.map (1 : Matrix (Fin n) (Fin n) k) 0 1 x) =
      X.map (1 : Matrix (Fin n) (Fin n) k) 0 1 (act X n 1 x) :=
    DFunLike.congr_fun (r.symm.trans s) x
  simp only [d, e, LinearMap.add_apply, LinearMap.id_apply, map_add, t]
  abel

lemma stable (h : IsDiagram X) (n) (f : Module.End k (X.obj n)) (hf : StableId X n f)
    (x : X.obj n) (hx : d X n x = 0) : ∃ t, f x = x + d X n t := by
  obtain ⟨g,hg⟩ := hf
  have t : act X n 1 x = x :=
    add_right_cancel (show act X n 1 x + x = x + x from hx.trans (dbl (k := k) x).symm)
  refine ⟨g x, ?_⟩
  have z : act X n 0 = LinearMap.id := h.1 _
  rw [hg, show (∑ a : ZMod 2, act X n a (g (act X n (-a) x))) =
    act X n 0 (g (act X n (-0) x)) + act X n 1 (g (act X n (-1) x)) from
    Fin.sum_univ_two (fun a : ZMod 2 => act X n a (g (act X n (-a) x)))]
  simp only [neg_zero, show (-1 : ZMod 2) = 1 by decide, z, LinearMap.id_apply, t, d,
    LinearMap.add_apply]
  rw [add_comm (g x)]

section
variable {U V : Type u} [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]

noncomputable def P (f : U →ₗ[k] V) := f.prodMap f

-- Lift a primitive along f up to a boundary.
def Liftable (a : Module.End k U) (b : Module.End k V) (f : U →ₗ[k] V) : Prop :=
  ∀ x y, a x = 0 → f x = b y → ∃ z t, a z = x ∧ f z = y + b t
end

variable {Y : Diagram k 2}

lemma liftD (hx : IsDiagram X) (hy : IsDiagram Y) (n)
    (f : X.obj n →ₗ[k] Y.obj n) (g : Y.obj n →ₗ[k] X.obj n)
    (F : ∀ x, f (d X n x) = d Y n (f x))
    (G : ∀ a, g.comp (act Y n a) = (act X n a).comp g)
    (H : StableId X n (g.comp f)) (J : StableId Y n (f.comp g)) :
    Liftable (d X n) (d Y n) f := by
  intro x y a b
  have C (z) : g (d Y n z) = d X n (g z) := by
    simp only [d, LinearMap.add_apply, LinearMap.id_apply, map_add,
      show g (act Y n 1 z) = act X n 1 (g z) from DFunLike.congr_fun (G 1) z]
  obtain ⟨s,hs⟩ := stable hx n _ H x a
  rw [LinearMap.comp_apply, b, C] at hs
  let w := g y - s
  have hw : d X n w = x := by unfold w; rw [map_sub, hs, add_sub_cancel_right]
  have cy : d Y n (y - f w) = 0 := by rw [map_sub, ← F, hw, b, sub_self]
  obtain ⟨t,ht⟩ := stable hy n _ J _ cy
  rw [LinearMap.comp_apply] at ht
  refine ⟨w + g (y - f w),t,?_,?_⟩
  · rw [map_add, hw, ← C, cy, map_zero, add_zero]
  · rw [map_add, ht]
    abel

omit [CharP k 2] in
lemma liftPair (hx : IsDiagram X) (hy : IsDiagram Y) (n)
    (f : X.obj n →ₗ[k] Y.obj n)
    (E : ∀ x, f (e X n x) = e Y n (f x))
    (L : Liftable (d X n) (d Y n) f) :
    Liftable (D X n) (D Y n) (P f) := by
  rintro ⟨a,b⟩ ⟨u,v⟩ h q
  have h₁ : d X n a = 0 := congrArg Prod.fst h
  have h₂ : e X n a - d X n b = 0 := congrArg Prod.snd h
  have q₁ : f a = d Y n u := congrArg Prod.fst q
  have q₂ : f b = e Y n u - d Y n v := congrArg Prod.snd q
  obtain ⟨c,t,hc,ht⟩ := L a u h₁ q₁
  obtain ⟨l,r,hl,hr⟩ := L (e X n c - b) (v + e Y n t)
    (by rw [map_sub, de hx, hc, h₂])
    (by rw [map_sub, E, ht, q₂, map_add, map_add, de hy]; abel)
  refine ⟨(c,l),(t,-r),Prod.ext hc ?_,Prod.ext ht ?_⟩
  · change e X n c - d X n l = b
    rw [hl, sub_sub_cancel]
  · change f l = v + (e Y n t - d Y n (-r))
    rw [hr, map_neg, sub_neg_eq_add, add_assoc]

def row (a b : k) : Matrix (Fin 1) (Fin 2) k := fun _ j => if j = 0 then a else b
def col (a b : k) : Matrix (Fin 2) (Fin 1) k := fun i _ => if i = 0 then a else b

variable (X)
-- Take the mixed differences of the diagonal and fold maps.
noncomputable def A := X.map (col 1 1) 0 0 - X.map (col 1 0) 0 0 -
  X.map (col 0 1) 0 0 + X.map (col 0 0) 0 0
noncomputable def B := X.map (row 1 1) 0 0 - X.map (row 1 0) 0 0 -
  X.map (row 0 1) 0 0 + X.map (row 0 0) 0 0

lemma ba (h : IsDiagram X) (x : X.obj 1) : B X (A X x) = 0 := by
  have l (a b c d : k) : X.map (row a b) 0 0 (X.map (col c d) 0 0 x) =
      X.map (fun (_ _ : Fin 1) => a*c+b*d) 0 0 x := by
    have r := h.2 (col c d) (row a b) 0 0 0 0
    rw [zero_add] at r
    have m : row a b * col c d = fun (_ _ : Fin 1) => a*c+b*d := by
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two, row, col]
    rw [m] at r
    exact DFunLike.congr_fun r.symm x
  simp only [A, B, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, l,
    zero_mul, one_mul, add_zero, zero_add, CharTwo.add_self_eq_zero]
  have z := dbl (k := k) (X.map (fun (_ _ : Fin 1) => 0) 0 0 x)
  have o := dbl (k := k) (X.map (fun (_ _ : Fin 1) => 1) 0 0 x)
  generalize X.map (fun (_ _ : Fin 1) => 0) 0 0 x = u at *
  generalize X.map (fun (_ _ : Fin 1) => 1) 0 0 x = v at *
  calc
    _ = (u+u)-(v+v) := by abel
    _ = 0 := by rw [z,o,sub_zero]

variable {X}
omit [CharP k 2] in
lemma cm {m n} (M : Matrix (Fin n) (Fin m) k) (h : IsDiagram X) (a b : ZMod 2)
    (x : X.obj m) :
    X.map (1 : Matrix (Fin n) (Fin n) k) a b (X.map M 0 0 x) =
      X.map M 0 0 (X.map (1 : Matrix (Fin m) (Fin m) k) a b x) := by
  have r := h.2 M (1 : Matrix (Fin n) (Fin n) k) 0 0 a b
  have s := h.2 (1 : Matrix (Fin m) (Fin m) k) M a b 0 0
  simp only [Matrix.one_mul,Matrix.mul_one,zero_add,add_zero] at r s
  exact DFunLike.congr_fun (r.symm.trans s) x

omit [CharP k 2] in
lemma ca (h : IsDiagram X) (x) : D X 2 (P (A X) x) = P (A X) (D X 1 x) := by
  apply Prod.ext <;> simp [P, D, A, d, e, act, cm _ h] <;> abel

omit [CharP k 2] in
lemma cb (h : IsDiagram X) (x) : D X 1 (P (B X) x) = P (B X) (D X 2 x) := by
  apply Prod.ext <;> simp [P, D, B, d, e, act, cm _ h] <;> abel

-- A cycle x with nonzero first component in Tate homology maps to a
-- boundary under A. We ask for a primitive y with B y homologous to x.
def Good (X : Diagram k 2) : Prop :=
  ∃ x y z, D X 1 x = 0 ∧ D X 2 y = P (A X) x ∧ D X 1 z = P (B X) y - x ∧
    ∀ t, d X 1 t ≠ x.1

lemma transfer (h : WeakEquiv X Y) : Good X ↔ Good Y := by
  obtain ⟨hx,hy,f,nat,inv⟩ := h
  have N {m n} (M : Matrix (Fin n) (Fin m) k) a b x :
      f n (X.map M a b x) = Y.map M a b (f m x) :=
    DFunLike.congr_fun (nat M a b) x
  have F n x : f n (d X n x) = d Y n (f n x) := by
    simp only [d, act, LinearMap.add_apply, map_add, N, LinearMap.id_apply]
  have E n x : f n (e X n x) = e Y n (f n x) := by
    simp only [e, LinearMap.add_apply, map_add, N, LinearMap.id_apply]
  have L n : Liftable (d X n) (d Y n) (f n) := by
    obtain ⟨g,G,h,j⟩ := inv n
    exact liftD hx hy n _ g (F n) G h j
  have T n := liftPair hx hy n _ (E n) (L n)
  have C n x : P (f n) (D X n x) = D Y n (P (f n) x) :=
    Prod.ext (F n x.1) (show f n (e X n x.1 - d X n x.2) = _ by
      rw [map_sub, E, F]; rfl)
  have U x : P (f 2) (P (A X) x) = P (A Y) (P (f 1) x) := by
    apply Prod.ext <;> simp [P, A, N]
  have V x : P (f 1) (P (B X) x) = P (B Y) (P (f 2) x) := by
    apply Prod.ext <;> simp [P, B, N]
  constructor
  · rintro ⟨x,y,z,a,b,c,r⟩
    refine ⟨P (f 1) x,P (f 2) y,P (f 1) z, by rw [← C,a,map_zero],
      by rw [← C,b,U], by rw [← C,c,map_sub,V], ?_⟩
    intro t ht
    obtain ⟨s,_,hs,_⟩ := L 1 x.1 t (congrArg Prod.fst a) ht.symm
    exact r s hs
  · rintro ⟨x,y,z,a,b,c,r⟩
    obtain ⟨i,t,hi,ht⟩ := T 1 0 x (map_zero _) (by rw [a,map_zero])
    obtain ⟨j,s,hj,hs⟩ := T 2 (P (A X) i) (y + P (A Y) t)
      (by rw [ca hx,hi,map_zero])
      (by rw [U,ht,map_add,map_add,b,ca hy])
    obtain ⟨l,_,hl,_⟩ := T 1 (P (B X) j - i) (z + P (B Y) s - t)
      (by
        rw [map_sub,cb hx,hj,hi,sub_zero]
        exact Prod.ext (ba X hx i.1) (ba X hx i.2))
      (by
        rw [map_sub,V,hs,ht,map_add,map_sub,map_add,map_add,c,cb hy,
          show P (B Y) (P (A Y) t) = 0 from Prod.ext (ba Y hy t.1) (ba Y hy t.2)]
        abel)
    refine ⟨i,j,l,hi,hj,hl,?_⟩
    intro w hw
    have q : f 1 i.1 = x.1 + d Y 1 t.1 := congrArg Prod.fst ht
    apply r (f 1 w - t.1)
    rw [map_sub, ← F, hw, q, add_sub_cancel_right]

lemma zig (h : Relation.EqvGen WeakEquiv X Y) : Good X ↔ Good Y := by
  induction h with
  | rel _ _ f => exact transfer f
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

abbrev W (n : ℕ) := ZMod 2 → Fin n
def w {n : ℕ} (a b : Fin n) : W n := fun i => if i = 0 then a else b

omit [CharP k 2] in
lemma words {n : ℕ} (f : W n → k) :
    ∑ i, f i = ∑ a, ∑ b, f (w a b) := by
  let E : W n ≃ Fin n × Fin n :=
    ⟨fun i => (i 0,i 1), fun p => w p.1 p.2,
      by intro i; funext r; fin_cases r <;> simp [w] <;> rfl,
      by rintro ⟨a,b⟩; simp [w]⟩
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp E.symm f).symm

def val {t : ZMod 2} {n : ℕ} (x : (power k 2 t).obj n) (i : W n) : k := x i

omit [CharP k 2] in
lemma va {t : ZMod 2} {n : ℕ} (x y : (power k 2 t).obj n) (i : W n) :
    val (x+y) i = val x i + val y i := rfl
omit [CharP k 2] in
lemma vs {t : ZMod 2} {n : ℕ} (x y : (power k 2 t).obj n) (i : W n) :
    val (x-y) i = val x i - val y i := rfl
omit [CharP k 2] in
lemma vm {t : ZMod 2} {n m : ℕ} (M : Matrix (Fin n) (Fin m) k) a b
    (x : (power k 2 t).obj m) (i : W n) :
    val ((power k 2 t).map M a b x) i =
      ∑ u, ∑ v, M (i 0) (w u v (0+a+t*b)) * M (i 1) (w u v (1+a+t*b)) * val x (w u v) := by
  change (∑ j : W m, (∏ r : ZMod 2, M (i r) (j (r+a+t*b))) * val x j) = _
  rw [words]
  have prod2 (f : ZMod 2 → k) : ∏ r, f r = f 0 * f 1 := Fin.prod_univ_two f
  simp only [prod2]

lemma small (t : ZMod 2) (x : (power k 2 t).obj 1) :
    d (power k 2 t) 1 x = 0 ∧ e (power k 2 t) 1 x = 0 := by
  have H (a b : ZMod 2) (i : W 1) :
      val ((power k 2 t).map (1 : Matrix (Fin 1) (Fin 1) k) a b x) i + val x i = 0 := by
    rw [vm, Subsingleton.elim i (w 0 0)]
    simp [Matrix.one_apply, CharTwo.add_self_eq_zero, w]
  constructor <;> funext i
  · exact H 1 0 i
  · exact H 0 1 i

omit [CharP k 2] in
lemma evalA (t : ZMod 2) (x : (power k 2 t).obj 1) :
    val (A (power k 2 t) x) (w 0 1) = val x (w 0 0) := by
  simp only [A,LinearMap.add_apply,LinearMap.sub_apply,va,vs,vm]
  simp [col,w]

omit [CharP k 2] in
lemma evalB (t : ZMod 2) (x : (power k 2 t).obj 2) :
    val (B (power k 2 t) x) (w 0 0) = val (d (power k 2 t) 2 x) (w 0 1) := by
  simp only [B,d,act,LinearMap.add_apply,LinearMap.id_apply,LinearMap.sub_apply,va,vs,vm]
  simp [row, Fin.sum_univ_two, Matrix.one_apply, w, show (1+1 : ZMod 2) = 0 by decide]
  abel

-- When e = d, the second components force the first component of x to vanish.
lemma bad : ¬ Good (power k 2 1) := by
  rintro ⟨⟨x,u⟩,⟨y,v⟩,⟨z,l⟩,_,b,c,r⟩
  let X := power k 2 1
  have b1 : d X 2 y = A X x := congrArg Prod.fst b
  have b2 : e X 2 y - d X 2 v = A X u := congrArg Prod.snd b
  have c2 : e X 1 z - d X 1 l = B X v - u := congrArg Prod.snd c
  have ee : e X 2 y = d X 2 y := by
    funext i
    change val (e (power k 2 1) 2 y) i = val (d (power k 2 1) 2 y) i
    simp only [e,d,act,LinearMap.add_apply,LinearMap.id_apply,va,vm]
    rfl
  rw [ee,b1] at b2
  rw [(small 1 z).2,(small 1 l).1,sub_zero] at c2
  have vu := sub_eq_zero.mp c2.symm
  have q := congrArg (fun f : X.obj 2 => val (t := 1) (k := k) (n := 2) f (w 0 1)) b2
  rw [vs] at q
  unfold X at q vu
  rw [evalA,evalA,← evalB,vu] at q
  have h := (sub_eq_iff_eq_add.mp q).trans (CharTwo.add_self_eq_zero _)
  apply r 0
  rw [map_zero]
  funext i
  change (0 : k) = x i
  rw [Subsingleton.elim i (w 0 0)]
  exact h.symm

-- When e = 0, the word (0,1) supplies the required primitive.
lemma good : Good (power k 2 0) := by
  let X := power k 2 0
  let x : X.obj 1 := (fun _ : W 1 => (1 : k))
  let y : X.obj 2 := (fun i : W 2 => if i 0 = 0 ∧ i 1 = 1 then (1 : k) else 0)
  have cases2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hy : d X 2 y = A X x := by
    funext i
    change val (d (power k 2 0) 2 y) i = val (A (power k 2 0) x) i
    simp only [A,d,act,LinearMap.add_apply,LinearMap.id_apply,LinearMap.sub_apply,va,vs,vm]
    rcases cases2 (i 0) with h|h <;> rcases cases2 (i 1) with j|j <;>
      simp [val,x,y,col,w,Matrix.one_apply,Fin.sum_univ_two,h,j,
        show (1+1 : ZMod 2) = 0 by decide]
  have ey : e X 2 y = 0 := by
    funext i
    change val (e (power k 2 0) 2 y) i = 0
    simp only [e,LinearMap.add_apply,LinearMap.id_apply,va,vm]
    rcases cases2 (i 0) with h|h <;> rcases cases2 (i 1) with j|j <;>
      simp [val,y,w,Matrix.one_apply,Fin.sum_univ_two,h,j,CharTwo.add_self_eq_zero]
  have byx : B X y = x := by
    funext i
    rw [Subsingleton.elim i (w 0 0)]
    change val (B (power k 2 0) y) (w 0 0) = val x (w 0 0)
    rw [evalB,hy,evalA]
  refine ⟨(x,0),(y,0),0,?_,?_,?_,?_⟩
  · exact Prod.ext (small 0 x).1 (show e X 1 x - d X 1 0 = 0 by rw [(small 0 x).2,map_zero,sub_zero])
  · exact Prod.ext hy (show e X 2 y - d X 2 0 = A X 0 by rw [ey,map_zero,map_zero,sub_zero])
  · rw [map_zero, eq_comm, sub_eq_zero]
    exact Prod.ext byx (map_zero (B X))
  · intro t h
    have q : d X 1 t = x := h
    rw [(small 0 t).1] at q
    exact zero_ne_one (α := k) (congrArg (fun f : X.obj 1 => f (w 0 0)) q)

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193688.main) := by
  intro h
  have hh := h 2 (ULift (ZMod 2))
  exact bad ((zig hh).mpr good)
