import OMAStatements.S_mo_435255
import Mathlib.Tactic

open OMA.S_mo_435255
namespace Tet
noncomputable section

abbrev V := Fin 3 → ℝ
def q (x : V) := dot3 x x
def det (x y z : V) := dot3 x (cross3 y z)

lemma nn (x : V) : 0 ≤ q x := by
  unfold q dot3
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

lemma ns (x : V) : norm3 x ^ 2 = q x := Real.sq_sqrt (nn x)

lemma np (x : V) : 0 ≤ norm3 x := Real.sqrt_nonneg _

lemma gram (x y : V) : q (cross3 x y) = q x * q y - dot3 x y ^ 2 := by
  simp [q, dot3, cross3]
  ring

lemma pair (x y : V) :
    q (x+y) ≤ (norm3 x + norm3 y)^2 ∧
    4*q (cross3 x y) ≤ q (x+y)*((norm3 x + norm3 y)^2 - q (x+y)) := by
  have e : q (x+y) = norm3 x ^ 2 + norm3 y ^ 2 + 2*dot3 x y := by
    rw [ns, ns]
    simp [q, dot3]
    ring
  have f := nn (cross3 x y)
  rw [gram, ← ns x, ← ns y] at f
  have g : dot3 x y ≤ norm3 x * norm3 y := by
    apply le_of_abs_le
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (np _) (np _))).mp
    rw [sq_abs, mul_pow]
    linarith
  have h : q (x+y) ≤ (norm3 x + norm3 y)^2 := by linarith
  refine ⟨h, ?_⟩
  rw [gram, ← ns x, ← ns y]
  have k := mul_nonneg (sq_nonneg (norm3 x - norm3 y)) (sub_nonneg.mpr h)
  rw [e] at k ⊢
  linarith

set_option maxHeartbeats 4000000 in
lemma scalar (a b T X Y D : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < T) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ea : T ≤ a^2) (eb : T ≤ b^2)
    (ex : 4*X ≤ T*(a^2-T)) (ey : 4*Y ≤ T*(b^2-T))
    (ed : T*D^2 ≤ X*Y) :
    108*D^2 ≤ ((a+b)/2)^6 ∧
    (108*D^2 = ((a+b)/2)^6 → X = ((a+b)/2)^4/18 ∧ Y = ((a+b)/2)^4/18) := by
  let H := (a+b)/2
  have hab : T ≤ a*b := by
    rcases le_total a b with h|h
    · nlinarith
    · nlinarith
  have hh : T ≤ H^2 := by unfold H; nlinarith [sq_nonneg (a-b)]
  have l : (a^2-T)*(b^2-T) ≤ (H^2-T)^2 := by
    have m := mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ H^2+a*b+2*T by positivity)
    unfold H at *
    linarith
  have r : 16*(X*Y) ≤ T^2*((a^2-T)*(b^2-T)) := by
    linarith [mul_le_mul ex ey (by positivity) (by linarith)]
  have u : 4*H^6 - 27*T*(H^2-T)^2 = (H^2-3*T)^2*(4*H^2-3*T) := by ring
  have v : 0 < 4*H^2-3*T := by linarith
  have w := mul_nonneg (sq_nonneg (H^2-3*T)) v.le
  have s := mul_le_mul_of_nonneg_left l (sq_nonneg T)
  have j := mul_le_mul_of_nonneg_left (show 27*T*(H^2-T)^2 ≤ 4*H^6 by linarith) ht.le
  change 108*D^2 ≤ H^6 ∧ (108*D^2 = H^6 → X = H^4/18 ∧ Y = H^4/18)
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith
  intro eq
  have i := congrArg (T * ·) eq
  have z : (H^2-3*T)^2*(4*H^2-3*T) = 0 := by
    apply mul_left_cancel₀ ht.ne'
    rw [← u]
    linarith
  have t : H^2 = 3*T := by
    have := (mul_eq_zero.mp z).resolve_right v.ne'
    nlinarith
  have m : (a-b)^2*(H^2+a*b+2*T) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
    unfold H at *
    linarith
  have ab : a = b := by
    have := (mul_eq_zero.mp m).resolve_right (by positivity)
    nlinarith
  have ah : a = H := by unfold H; linarith
  rw [ah] at ex
  rw [← ab, ah] at ey
  have xx : X ≤ H^4/18 := by rw [show H^4 = (H^2)^2 by ring, t]; rw [t] at ex; linarith
  have yy : Y ≤ H^4/18 := by rw [show H^4 = (H^2)^2 by ring, t]; rw [t] at ey; linarith
  have xy : (H^4/18)^2 ≤ X*Y := by
    have := congrArg (· * H^6) t
    linarith
  have hp : 0 < H^4/18 := by rw [show H^4 = (H^2)^2 by ring, t]; positivity
  constructor
  · exact xx.antisymm (le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left yy hx]) hp)
  · exact yy.antisymm (le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right xx hy]) hp)

lemma scale (r : ℝ) (x : V) : q (r • x) = r^2*q x := by
  simp [q, dot3]
  ring

lemma neg (x : V) : q (-x) = q x := by simp [q, dot3]

lemma cyc (x y z : V) : det y z x = det x y z := by
  simp [det, dot3, cross3]
  ring

lemma dual (x y z : V) :
    cross3 (cross3 y z) (cross3 z x) = det x y z • z := by
  funext i
  fin_cases i <;> simp [det, dot3, cross3] <;> ring

lemma face (x y z : V) :
    cross3 (y-x) (z-x) = cross3 y z + cross3 z x + cross3 x y := by
  funext i
  fin_cases i <;> simp [cross3] <;> ring

set_option maxHeartbeats 2000000 in
lemma bound (x y z w : V) (hw : w = -(x+y+z)) (hd : det x y z ≠ 0) :
    let H := (norm3 x + norm3 y + norm3 z + norm3 w)/2
    108*(det x y z)^2 ≤ H^6 ∧
    (108*(det x y z)^2 = H^6 → q (cross3 x y) = H^4/18 ∧ q (cross3 z w) = H^4/18) := by
  have ht : 0 < q (x+y) := by
    by_contra! h
    have e : y = -x := by
      simp [q, dot3] at h
      funext i
      fin_cases i <;> simp <;>
        nlinarith [sq_nonneg (x 0+y 0), sq_nonneg (x 1+y 1), sq_nonneg (x 2+y 2)]
    apply hd
    rw [e]
    simp [det, dot3, cross3]
    ring
  have e : cross3 (cross3 x y) (cross3 z w) = det x y z • (x+y) := by
    rw [hw]
    funext i
    fin_cases i <;> simp [cross3, det, dot3] <;> ring
  have g := gram (cross3 x y) (cross3 z w)
  rw [e, scale] at g
  have h := pair z w
  rw [show z+w = -(x+y) by rw [hw]; abel, neg] at h
  dsimp only
  rw [add_assoc (norm3 x + norm3 y)]
  exact scalar _ _ _ _ _ _ (add_nonneg (np x) (np y)) (add_nonneg (np z) (np w))
    ht (nn _) (nn _) (pair x y).1 h.1 (pair x y).2 h.2
    (by nlinarith [sq_nonneg (dot3 (cross3 x y) (cross3 z w))])

def area (x y z : V) :=
  (norm3 (cross3 y z) + norm3 (cross3 z x) + norm3 (cross3 x y) +
    norm3 (-(cross3 y z + cross3 z x + cross3 x y)))/2

def reg (x y z : V) (k : ℝ) :=
  q x = k ∧ q y = k ∧ q z = k ∧ q (x-y) = k ∧ q (y-z) = k ∧ q (z-x) = k

lemma dd (x y z : V) :
    det (cross3 y z) (cross3 z x) (cross3 x y) = (det x y z)^2 := by
  unfold det at *
  rw [dual y z x]
  change dot3 _ (det y z x • x) = _
  rw [cyc]
  simp [dot3, det]
  ring

lemma onePair (x y z : V) (hd : det x y z ≠ 0) :
    108*(det x y z ^ 2)^2 ≤ area x y z ^ 6 ∧
    (108*(det x y z ^ 2)^2 = area x y z ^ 6 →
      q z = area x y z ^ 4/18/(det x y z)^2 ∧
      q (x-y) = area x y z ^ 4/18/(det x y z)^2) := by
  have b := bound (cross3 y z) (cross3 z x) (cross3 x y) _ rfl
    (by rw [dd]; exact pow_ne_zero _ hd)
  dsimp only at b
  rw [dd, dual x y z, scale] at b
  have f : cross3 (cross3 x y) (-(cross3 y z + cross3 z x + cross3 x y)) =
      det x y z • (x-y) := by
    funext i
    fin_cases i <;> simp [cross3, det, dot3] <;> ring
  rw [f, scale] at b
  refine ⟨b.1, fun h => ?_⟩
  obtain ⟨l,r⟩ := b.2 h
  rw [eq_div_iff (pow_ne_zero 2 hd), eq_div_iff (pow_ne_zero 2 hd)]
  exact ⟨(mul_comm ..).trans l, (mul_comm ..).trans r⟩

lemma acyc (x y z : V) : area y z x = area x y z := by
  unfold area
  rw [show cross3 z x + cross3 x y + cross3 y z =
    cross3 y z + cross3 z x + cross3 x y by abel]
  ring

lemma posA (x y z : V) : 0 ≤ area x y z := by
  unfold area norm3
  positivity

lemma root (d : ℝ) : (216 * Real.sqrt 3 * (|d|/6)^2)^2 = 108*(d^2)^2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), div_pow, sq_abs]
  ring

lemma core (x y z : V) :
    216*Real.sqrt 3*(|det x y z|/6)^2 ≤ area x y z ^ 3 ∧
    (det x y z ≠ 0 → area x y z ^ 3 = 216*Real.sqrt 3*(|det x y z|/6)^2 →
      ∃ k, reg x y z k) := by
  have p := posA x y z
  constructor
  · by_cases h : det x y z = 0
    · simpa [h] using pow_nonneg p 3
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [root, ← pow_mul (area x y z)]
    exact (onePair x y z h).1
  intro h e
  have a := congrArg (· ^ 2) e.symm
  rw [root, ← pow_mul (area x y z)] at a
  have b := onePair y z x (by rwa [cyc])
  have c := onePair z x y (by rwa [cyc, cyc])
  rw [acyc, cyc] at b
  rw [acyc, acyc, cyc, cyc] at c
  obtain ⟨u,v⟩ := (onePair x y z h).2 a
  obtain ⟨i,j⟩ := b.2 a
  obtain ⟨l,m⟩ := c.2 a
  exact ⟨_,i,l,u,v,j,m⟩

lemma diff (x y : V) : q (y-x) = q (x-y) := by
  rw [← neg (x-y), neg_sub]

lemma half (x y : V) (k : ℝ) (a : q x = k) (b : q y = k) (c : q (x-y) = k) :
    dot3 x y = k/2 := by
  simp [q, dot3] at *
  linarith

lemma tri (x y : V) (k : ℝ) (a : q x = k) (b : q y = k) (c : q (x-y) = k) :
    norm3 (cross3 x y) = Real.sqrt 3*k/2 := by
  have hk : 0 ≤ k := a ▸ nn x
  apply (sq_eq_sq₀ (np _) (by positivity)).mp
  rw [ns, gram, half x y k a b c, a, b, div_pow (Real.sqrt 3*k), mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

set_option maxHeartbeats 2000000 in
lemma detsq (x y z : V) : det x y z ^ 2 =
    q x*q y*q z + 2*dot3 x y*dot3 y z*dot3 z x -
    q x*dot3 y z^2 - q y*dot3 z x^2 - q z*dot3 x y^2 := by
  simp [q, det, dot3, cross3]
  ring

lemma regular (x y z : V) (k : ℝ) (h : reg x y z k) :
    area x y z ^ 3 = 216*Real.sqrt 3*(|det x y z|/6)^2 := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have g : norm3 (-(cross3 y z + cross3 z x + cross3 x y)) = Real.sqrt 3*k/2 := by
    rw [← face]
    have n (v : V) : norm3 (-v) = norm3 v := congrArg Real.sqrt (neg v)
    rw [n]
    exact tri _ _ k ((diff x y).trans d) f (by rwa [show y-x-(z-x) = y-z by abel])
  unfold area
  rw [g, tri y z k b c e, tri z x k c a f, tri x y k a b d, div_pow |det x y z|, sq_abs,
    detsq, half x y k a b d, half y z k b c e, half z x k c a f, a,b,c]
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  linear_combination (Real.sqrt 3*k^3) * r

abbrev P := Fin 4 → V

def symmP (p : P) := ∀ σ : Equiv.Perm (Fin 4), ∀ i j : Fin 4,
  norm3 (vecSub (p (σ i)) (p (σ j))) = norm3 (vecSub (p i) (p j))

lemma symmReg (p : P) (h : symmP p) :
    reg (p 1-p 0) (p 2-p 0) (p 3-p 0) (q (p 1-p 0)) := by
  have aux (i j : Fin 4) (hij : i ≠ j) : q (p i-p j) = q (p 1-p 0) := by
    let s := Equiv.swap (1 : Fin 4) i
    have si : s 1 = i := Equiv.swap_apply_left _ _
    have hi : i ≠ s 0 := by rw [← si]; exact s.injective.ne (by decide)
    have e := h (s.trans (Equiv.swap (s 0) j)) 1 0
    rw [Equiv.trans_apply, Equiv.trans_apply, si, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hi hij] at e
    rw [← ns, ← ns (p 1-p 0)]
    exact congrArg (· ^ 2) e
  unfold reg
  simp only [sub_sub_sub_cancel_right]
  exact ⟨trivial, aux 2 0 (by decide), aux 3 0 (by decide), aux 1 2 (by decide),
    aux 2 3 (by decide), aux 3 1 (by decide)⟩

lemma regSymm (p : P) (k : ℝ) (h : reg (p 1-p 0) (p 2-p 0) (p 3-p 0) k) : symmP p := by
  simp only [reg, sub_sub_sub_cancel_right] at h
  obtain ⟨a,b,c,d,e,f⟩ := h
  have aux (i j : Fin 4) (hij : i ≠ j) : q (p i-p j) = k := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | exact (diff _ _).trans (by assumption)
  intro σ i j
  by_cases ij : i = j
  · subst i
    change norm3 (p (σ j)-p (σ j)) = norm3 (p j-p j)
    rw [sub_self, sub_self]
  apply (sq_eq_sq₀ (np _) (np _)).mp
  rw [ns, ns]
  exact (aux _ _ (σ.injective.ne ij)).trans (aux _ _ ij).symm

lemma areaP (p : P) :
    tetraArea p = area (p 1-p 0) (p 2-p 0) (p 3-p 0) := by
  have e : norm3 (cross3 (p 2-p 1) (p 3-p 1)) =
      norm3 (-(cross3 (p 2-p 0) (p 3-p 0) + cross3 (p 3-p 0) (p 1-p 0) +
        cross3 (p 1-p 0) (p 2-p 0))) := by
    rw [← face, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    exact congrArg Real.sqrt (neg _).symm
  unfold tetraArea triArea area
  change norm3 (cross3 (p 2-p 1) (p 3-p 1))/2 + _ + _ + _ = _
  rw [e]
  simp only [show ∀ x y : V, vecSub x y = x-y from fun _ _ => rfl]
  ring

lemma volP (p : P) :
    tetraVol p = |det (p 1-p 0) (p 2-p 0) (p 3-p 0)|/6 := rfl

end
end Tet

open Tet

theorem OMA.solution : type_of% @OMA.S_mo_435255.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rw [areaP, volP]
    exact (core _ _ _).1
  · intro p hp
    rw [areaP, volP]
    rw [volP] at hp
    constructor
    · intro he
      have hd : det (p 1-p 0) (p 2-p 0) (p 3-p 0) ≠ 0 := by
        intro h
        simp [h] at hp
      obtain ⟨k,h⟩ := (core _ _ _).2 hd he
      exact regSymm p k h
    · intro h
      exact regular _ _ _ _ (symmReg p h)
  · let p : P := fun i j => if i.val = 0 ∨ i.val = j.val + 1 then 0 else 1
    have two : (2 : Fin 3) ≠ 0 := by decide
    refine ⟨p, ?_, ?_⟩
    · rw [volP]
      norm_num [two, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, p, det, dot3, cross3]
    · rw [areaP, volP]
      apply regular _ _ _ 2
      norm_num [two, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, reg, p, q, dot3]
