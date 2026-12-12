import OMAStatements.S_mo_327444
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_327444
namespace Forms
variable {D : S1DGA}

instance alg (D : S1DGA) : Ring D.A :=
  letI : Add D.A := ⟨D.add⟩
  letI : Neg D.A := ⟨D.neg⟩
  letI : Mul D.A := ⟨D.mul⟩
  letI : Zero D.A := ⟨D.zero⟩
  letI : One D.A := ⟨D.one⟩
  Ring.ofMinimalAxioms D.add_assoc D.zero_add D.add_left_neg D.mul_assoc
    D.one_mul D.mul_one D.left_distrib D.right_distrib

lemma z (D : S1DGA) : D.zero = 0 := rfl
lemma o (D : S1DGA) : D.one = 1 := rfl
lemma a (D : S1DGA) : D.add = (· + ·) := rfl
lemma n (D : S1DGA) : D.neg = (- ·) := rfl
lemma m (D : S1DGA) : D.mul = (· * ·) := rfl

variable (D) (x y : D.A)
lemma da : D.d (x+y) = D.d x + D.d y := D.d_add x y
lemma ia : D.iota (x+y) = D.iota x + D.iota y := D.iota_add x y
lemma dz : D.d 0 = 0 := by simpa using (da D 0 0)
lemma iz : D.iota 0 = 0 := D.iota_deg0 (D.deg_zero 0)
lemma dn : D.d (-x) = - D.d x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← da, neg_add_cancel, dz]
lemma inn : D.iota (-x) = - D.iota x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ia, neg_add_cancel, iz]
lemma du : D.d 1 = 0 := by
  simpa [o,a,m] using (D.d_mul (y := D.one) D.deg_one)
variable {D x y}
lemma inv {x : D.A} (h : IsInv D x) : D.iota (D.d x) = - D.d (D.iota x) :=
  eq_neg_of_add_eq_zero_right h
lemma ider (h : IsInv D x) : IsInv D (D.d x) := by
  simp [IsInv, lie, inv h, dn, D.d_sq, z, iz, a]
lemma ii (h : IsInv D x) : IsInv D (D.iota x) := by
  have t := congrArg D.iota (inv h)
  simp [D.iota_sq, z, inn] at t
  simpa [IsInv, lie, D.iota_sq, z, dz, a] using t

lemma iadd (h : IsInv D x) (k : IsInv D y) : IsInv D (x+y) := by
  simp [IsInv, lie, a, ia, da, inv h, inv k, z]
  abel
lemma ineg (h : IsInv D x) : IsInv D (-x) := by
  simp [IsInv, lie, a, inn, dn, inv h, z]
lemma bd (h : IsBasic D x) : IsBasic D (D.d x) :=
  ⟨ider h.1, by simp [IsHor, inv h.1, show D.iota x = 0 from h.2, dz, z]⟩
lemma ba (h : IsBasic D x) (k : IsBasic D y) : IsBasic D (x+y) :=
  ⟨iadd h.1 k.1, by simp [IsHor, ia, show D.iota x = 0 from h.2,
    show D.iota y = 0 from k.2, z]⟩
lemma bn (h : IsBasic D x) : IsBasic D (-x) :=
  ⟨ineg h.1, by simp [IsHor, inn, show D.iota x = 0 from h.2, z]⟩
lemma bm {p : ℕ} (e : D.Deg p x) (h : IsBasic D x) (k : IsBasic D y) :
    IsBasic D (D.mul x y) := by
  have t := D.iota_mul (y := y) e
  have u := D.iota_mul (y := y) (D.deg_d e)
  have v := D.iota_mul (y := D.d y) e
  simp [show D.iota x = 0 from h.2, show D.iota y = 0 from k.2,
    show D.iota (D.d x) = 0 from (bd h).2, show D.iota (D.d y) = 0 from (bd k).2,
    m,a,n] at t u v
  have w := D.d_mul (y := y) e
  simp only [m,a,n] at w
  simp [IsBasic, IsInv, lie, IsHor, m,a,z,t,w,ia,u,dz]
  split <;> simp [inn,v]

variable (C : S1Connection D)
lemma curv : IsBasic D (D.d C.theta) :=
  ⟨ider C.inv_theta, by simp [IsHor, inv C.inv_theta, C.iota_theta, o, du, z]⟩
lemma dt (x : D.A) : D.d (C.theta * x) = D.d C.theta * x + -(C.theta * D.d x) := by
  simpa [m,a,n] using D.d_mul (y := x) C.deg_theta
lemma it (x : D.A) : D.iota (C.theta * x) = x + -(C.theta * D.iota x) := by
  simpa [C.iota_theta,o,m,a,n] using D.iota_mul (y := x) C.deg_theta
lemma imt (h : IsInv D x) : IsInv D (C.theta * x) := by
  have t := D.iota_mul (y := x) (D.deg_d C.deg_theta)
  simp [show D.iota (D.d C.theta) = 0 from (curv C).2, a,m] at t
  simp [IsInv,lie,a,z,it,dt,da,dn,ia,inn,t,inv h]
  abel
lemma bh (h : IsInv D x) : IsBasic D (hor D C x) :=
  ⟨iadd h (ineg (imt C (ii h))), by
    simp [IsHor,hor,sub,a,n,m,ia,inn,it,D.iota_sq,z]⟩
lemma gh {p : ℕ} (e : D.Deg (p+1) x) : D.Deg (p+1) (hor D C x) := by
  have t := D.deg_mul C.deg_theta (D.deg_iota e)
  rw [Nat.add_comm] at t
  exact D.deg_add e (D.deg_neg t)
lemma fc {p : ℕ} (e : D.Deg p x) : D.d C.theta * x = x * D.d C.theta := by
  simpa [m] using D.graded_comm (D.deg_d C.deg_theta) e
lemma dh {p : ℕ} (e : D.Deg (p+1) x) (h : IsInv D x) :
    D.d (hor D C x) = hor D C (D.d x) + -(D.iota x * D.d C.theta) := by
  simp [hor, sub,a,n,m,da,dn,dt,inv h,fc C (D.deg_iota e)]
  abel
lemma df {p : ℕ} (e : D.Deg p x) :
    D.d (x * D.d C.theta) = D.d x * D.d C.theta := by
  simpa [a,n,m,D.d_sq,z] using D.d_mul (y := D.d C.theta) e

lemma closed2 (x y : D.A) : dEq2 D x y = (D.zero,D.zero) ↔
    D.d x = D.zero ∧ D.d y = D.iota x := by
  simp [dEq2,sub,a,n,z,← sub_eq_add_neg,sub_eq_zero]
lemma closed3 (x : D.A) (h : IsInv D y) : dEq3 D x y = (D.zero,D.zero,D.zero) ↔
    D.d x = D.zero ∧ D.d y = D.iota x ∧ IsBasic D y := by
  simp [dEq3,sub,a,n,z,← sub_eq_add_neg,sub_eq_zero,IsBasic,h,IsHor]

lemma hs (x y : D.A) : hor D C (sub D x (D.iota y)) =
    hor D C x + -D.iota y := by
  simp [hor,sub,a,n,m,ia,inn,D.iota_sq,z]
  abel

namespace Model
abbrev V := ℤ × ℤ × ℤ × ℤ
def prod (x y : V) : V :=
  (x.1*y.1, x.1*y.2.1 + x.2.1*y.1, x.1*y.2.2.1 + x.2.2.1*y.1,
   x.1*y.2.2.2 + x.2.1*y.2.2.1 + x.2.2.1*y.2.1 + x.2.2.2*y.1)
def diff (x : V) : V := (0,0,x.2.1,0)
def con (x : V) : V := (x.2.1,0,x.2.2.2,0)
inductive G : ℕ → V → Prop
  | nil (p) : G p 0
  | g0 (r : ℤ) : G 0 (r,0,0,0)
  | g1 (r : ℤ) : G 1 (0,r,0,0)
  | g2 (r : ℤ) : G 2 (0,0,r,0)
  | g3 (r : ℤ) : G 3 (0,0,0,r)

set_option maxHeartbeats 2000000 in
def H : S1DGA where
  A := V
  zero := 0
  one := (1,0,0,0)
  add := (· + ·)
  neg := (- ·)
  mul := prod
  add_assoc := by intros; ext <;> simp [add_assoc]
  add_comm := by intros; ext <;> simp [add_comm]
  zero_add := by intros; ext <;> simp [zero_add]
  add_left_neg := by intro x; ext <;> simp
  mul_assoc := by intros; ext <;> simp [prod] <;> ring
  one_mul := by intros; ext <;> simp [prod]
  mul_one := by intros; ext <;> simp [prod]
  left_distrib := by intros; ext <;> simp [prod] <;> ring
  right_distrib := by intros; ext <;> simp [prod] <;> ring
  Deg := G
  deg_zero := G.nil
  deg_one := G.g0 1
  deg_add := by
    intro p x y h k
    cases h <;> cases k <;> simp [Prod.mk_add_mk, Prod.zero_eq_mk] <;> first | apply G.nil | apply G.g0 | apply G.g1 | apply G.g2 | apply G.g3
  deg_neg := by
    intro p x h
    cases h <;> simp [Prod.neg_mk, Prod.zero_eq_mk] <;> first | apply G.nil | apply G.g0 | apply G.g1 | apply G.g2 | apply G.g3
  deg_mul := by
    intro p q x y h k
    cases h <;> cases k <;> simp [prod] <;> constructor
  graded_comm := by
    intro p q x y h k
    cases h <;> cases k <;> simp [prod,Prod.neg_mk,mul_comm]
  odd_sq_zero := by
    intro x h
    cases h <;> simp [prod]
  d := diff
  d_add := by intros; ext <;> simp [diff]
  d_sq := by intro x; rfl
  deg_d := by
    intro p x h
    cases h <;> simp [diff] <;> constructor
  d_mul := by
    intro p x y h
    cases h <;> simp [diff, prod, Prod.neg_mk, Prod.mk_add_mk]
  iota := con
  iota_add := by intros; ext <;> simp [con]
  iota_sq := by intro x; rfl
  iota_deg0 := by intro x h; cases h <;> rfl
  deg_iota := by
    intro p x h
    cases h <;> simp [con] <;> constructor
  iota_mul := by
    intro p x y h
    cases h <;> simp [con, prod, Prod.neg_mk, Prod.mk_add_mk]

def conn : S1Connection H where
  theta := (0,1,0,0)
  deg_theta := G.g1 1
  inv_theta := rfl
  iota_theta := rfl

lemma vanish (x : H.A) (h : H.iota x = H.zero) : H.d x = H.zero := by
  change con x = 0 at h
  change diff x = 0
  unfold diff
  rw [show (x : V).2.1 = 0 from congrArg Prod.fst h]
  rfl

lemma inject13 (x : H.A) (e : H.Deg 1 x ∨ H.Deg 3 x) (h : H.iota x = H.zero) :
    x = H.zero := by
  change G 1 x ∨ G 3 x at e
  change con x = 0 at h
  change (x : V) = 0
  rcases e with e | e <;> cases e <;> simp [con,Prod.zero_eq_mk] at h <;> try rw [h]
  all_goals rfl

end Model
end Forms
open Forms Forms.Model

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_327444.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D
    refine ⟨⟨?_, ?_, fun _ _ => ba, fun _ => bn, fun e _ => bm e, fun _ => bd, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩, closed2, fun x _ h => closed3 x h⟩
    · simp [IsBasic,IsHor,IsInv,lie,z,a,dz,iz]
    · have h : D.iota 1 = 0 := D.iota_deg0 D.deg_one
      simp [IsBasic,IsHor,IsInv,lie,z,o,a,du,h,dz,iz]
    · intro x y w e f g h i j
      exact ⟨D.deg_mul e (D.deg_mul (D.deg_d f) (D.deg_d g)),
        bm e h (bm (D.deg_d f) (bd i) (bd j))⟩
    · intro x y w v e f g l h i j k
      exact ⟨D.deg_mul e (D.deg_mul (D.deg_d f) (D.deg_mul (D.deg_d g) (D.deg_d l))),
        bm e h (bm (D.deg_d f) (bd i) (bm (D.deg_d g) (bd j) (bd k)))⟩
    · intro x e h
      refine ⟨D.deg_d e, ider h, ?_⟩
      simp [dEq1,dEq0,D.d_sq,inv h,D.iota_deg0 e,z,n,dz]
    · intro x e h
      refine ⟨D.deg_d e, ider h, D.deg_neg (D.deg_iota e), ineg (ii h), ?_⟩
      simp [dEq1,dEq2,sub,D.d_sq,inv h,a,n,z,dn]
    · intro x y e h f k
      refine ⟨D.deg_d e, ider h, D.deg_add (D.deg_d f) (D.deg_neg (D.deg_iota e)),
        iadd (ider k) (ineg (ii h)), ?_⟩
      simp [dEq2,dEq3,sub,D.d_sq,inv h,inv k,D.iota_deg0 f,D.iota_sq,a,n,z,da,ia,dn,inn,dz]
  · intro D C
    have E := D.deg_d C.deg_theta
    have B := curv C
    refine ⟨⟨E,B,D.d_sq _⟩, ⟨?_,?_,?_⟩, ?_, ?_, ?_⟩
    · intro x e h
      refine ⟨gh C e,bh C h,?_⟩
      simp [cw1,cw2,dEq1,dh C e h,a,n,m]
    · intro x y e h f k
      have b : IsBasic D y := ⟨k,D.iota_deg0 f⟩
      refine ⟨D.deg_add (gh C e) (D.deg_mul f E),ba (bh C h) (bm f b B),?_⟩
      have t : hor D C (D.d y) = D.d y := by
        simp [hor,sub,a,n,m,show D.iota (D.d y) = 0 from (bd b).2]
      simp only [cw2,cw3,dEq2,hs,t,a,m,da,dh C e h,df C f,add_mul,neg_mul]
      abel
    · intro x y e h f k
      refine ⟨D.deg_add (gh C e) (D.deg_mul (gh C f) E),
        ba (bh C h) (bm (gh C f) (bh C k) B),?_⟩
      simp only [cw3,cw4,dEq3,hs,a,m,n,da,dh C e h,df C (gh C f),dh C f k,
        add_mul,neg_mul,mul_assoc]
      abel
    · intro x h
      simp [cw2,cw3,hor,sub,a,m,n,z,iz,show D.iota x = 0 from h.2]
    · intro x y f k l
      have t := ((closed2 x y).mp l).2
      refine ⟨-(C.theta * y),D.deg_neg (D.deg_mul C.deg_theta f),ineg (imt C k),?_⟩
      simp [cw2,hor,sub,dEq1,a,m,n,z,dn,dt,it,inn,D.iota_deg0 f,t,fc C f]
      <;> abel
    · intro x y f k l
      obtain ⟨_,t,b⟩ := (closed3 x k).mp l
      refine ⟨-(C.theta * y),D.zero,D.deg_neg (D.deg_mul C.deg_theta f),ineg (imt C k),
        D.deg_zero 0,by simp [IsInv,lie,z,a,dz,iz],?_⟩
      simp [cw3,hor,sub,dEq2,a,m,n,z,dz,dn,dt,it,inn,show D.iota y = 0 from b.2,t,fc C f]
      <;> abel
  · have ne : H.d conn.theta ≠ H.zero := by
      change ((0,0,1,0) : V) ≠ 0
      decide
    have iv : IsInv H H.zero := by simp [IsInv,lie,a,z,dz,iz]
    refine ⟨H,conn,ne,H.deg_d conn.deg_theta,curv conn,H.d_sq _,?_,?_,?_,?_,
      ⟨conn.theta,conn.deg_theta,conn.inv_theta,?_,?_⟩,?_,?_⟩
    · rintro ⟨x,_,h,t⟩
      exact ne (t.symm.trans (vanish x h.2))
    · rintro ⟨x,y,w,_,_,_,_,h,_,t⟩
      apply ne
      rw [← t,vanish y h.2]
      simp [m,z]
    · exact (closed2 _ _).mpr ⟨H.d_sq _,(dz H).trans (curv conn).2.symm⟩
    · exact (closed2 _ _).mpr ⟨dz H,(du H).trans (iz H).symm⟩
    · simp [sub,dEq1,a,n,z]
    · simp [sub,dEq1,a,n,z,conn.iota_theta]
    · rintro ⟨x,_,_,t⟩
      simp [dEq1,n,z] at t
      exact ne (t.1.symm.trans (vanish x t.2))
    · intro x y e f h
      simp [dEq3,sub,a,n,z,← sub_eq_add_neg,sub_eq_zero] at h
      have t := inject13 y (.inl f) h.2.2
      have u := inject13 x (.inr e) (h.2.1.symm.trans (vanish y h.2.2))
      refine ⟨H.zero,H.zero,H.deg_zero 2,iv,H.deg_zero 0,iv,?_⟩
      simp [u,t,dEq2,sub,a,n,z,dz,iz]
