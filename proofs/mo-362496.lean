import OMAStatements.S_mo_362496
open OMA.S_mo_362496

namespace MO362496

open Matrix

noncomputable def mat {R : Type*} [CommRing R] [Algebra ℂ R] (t s u v z y x : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1, 0, t, t^2 * algebraMap ℂ R (1/2), t^3 * algebraMap ℂ R (1/6), u;
     0, 1, 0, 0, s, v;
     0, 0, 1, t, t^2 * algebraMap ℂ R (1/2), z;
     0, 0, 0, 1, t, y;
     0, 0, 0, 0, 1, x;
     0, 0, 0, 0, 0, 1]

abbrev M := Matrix (Fin 6) (Fin 6) ℂ

lemma mat_zero : mat (R := ℂ) 0 0 0 0 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mat, Matrix.one_apply]

lemma mat_mul (t s u v z y x T S U V Z Y X : ℂ) :
    mat t s u v z y x * mat T S U V Z Y X =
      mat (t+T) (s+S) (u+U+t*Z+t^2/2*Y+t^3/6*X)
        (v+V+s*X) (z+Z+t*Y+t^2/2*X) (y+Y+t*X) (x+X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

noncomputable def unit (t s u v z y x : ℂ) : Mˣ where
  val := mat t s u v z y x
  inv := mat (-t) (-s) (-u+t*z-t^2/2*y+t^3/6*x)
    (-v+s*x) (-z+t*y-t^2/2*x) (-y+t*x) (-x)
  val_inv := by
    rw [mat_mul, ← mat_zero]
    congr 1 <;> ring
  inv_val := by
    rw [mat_mul, ← mat_zero]
    congr 1 <;> ring

lemma unit_mul (t s u v z y x T S U V Z Y X : ℂ) :
    unit t s u v z y x * unit T S U V Z Y X =
      unit (t+T) (s+S) (u+U+t*Z+t^2/2*Y+t^3/6*X)
        (v+V+s*X) (z+Z+t*Y+t^2/2*X) (y+Y+t*X) (x+X) := by
  apply Units.ext
  exact mat_mul .. 

lemma unit_zero : unit 0 0 0 0 0 0 0 = 1 := Units.ext mat_zero

noncomputable def big : Subgroup Mˣ where
  carrier := {g | ∃ t s u v z y x, g = unit t s u v z y x}
  one_mem' := ⟨0, 0, 0, 0, 0, 0, 0, unit_zero.symm⟩
  mul_mem' := by
    rintro a b ⟨t,s,u,v,z,y,x,rfl⟩ ⟨T,S,U,V,Z,Y,X,rfl⟩
    exact ⟨_,_,_,_,_,_,_, unit_mul ..⟩
  inv_mem' := by
    rintro a ⟨t,s,u,v,z,y,x,rfl⟩
    exact ⟨_,_,_,_,_,_,_, Units.ext rfl⟩

noncomputable def elem (t s u v z y x : ℂ) : big :=
  ⟨unit t s u v z y x, ⟨_,_,_,_,_,_,_,rfl⟩⟩

lemma elem_mul (t s u v z y x T S U V Z Y X : ℂ) :
    elem t s u v z y x * elem T S U V Z Y X =
      elem (t+T) (s+S) (u+U+t*Z+t^2/2*Y+t^3/6*X)
        (v+V+s*X) (z+Z+t*Y+t^2/2*X) (y+Y+t*X) (x+X) :=
  Subtype.ext (unit_mul ..)

lemma elem_zero : elem 0 0 0 0 0 0 0 = 1 := Subtype.ext unit_zero

lemma elem_cases (g : big) : ∃ t s u v z y x, g = elem t s u v z y x := by
  obtain ⟨t,s,u,v,z,y,x,h⟩ := g.property
  exact ⟨_,_,_,_,_,_,_, Subtype.ext h⟩

noncomputable def par (c t s : ℂ) : big := elem t s (c*s) (-c*t/12) 0 0 0

lemma par_mul (c t s T S : ℂ) : par c t s * par c T S = par c (t+T) (s+S) := by
  unfold par
  rw [elem_mul]
  congr 1 <;> ring

lemma par_zero (c : ℂ) : par c 0 0 = 1 := by
  simpa [par] using elem_zero

noncomputable def sub (c : ℂ) : Subgroup big where
  carrier := {g | ∃ t s, g = par c t s}
  one_mem' := ⟨0,0,(par_zero c).symm⟩
  mul_mem' := by
    rintro a b ⟨t,s,rfl⟩ ⟨T,S,rfl⟩
    exact ⟨_,_,par_mul ..⟩
  inv_mem' := by
    rintro a ⟨t,s,rfl⟩
    refine ⟨-t,-s,?_⟩
    apply inv_eq_of_mul_eq_one_right
    rw [par_mul, add_neg_cancel, add_neg_cancel, par_zero]

noncomputable def side (c t s : ℂ) : sub c := ⟨par c t s, ⟨_,_,rfl⟩⟩

abbrev I := Fin 6 × Fin 6
abbrev P := MvPolynomial I ℂ

def pnt (g : big) (ij : I) : ℂ := g.val.val ij.1 ij.2

lemma closed_graph {A : Type*} (p : A → I → ℂ) (S : Set A)
    (F : Matrix (Fin 6) (Fin 6) P)
    (h : ∀ a, a ∈ S ↔ ∀ i j, p a (i,j) = MvPolynomial.eval (p a) (F i j)) :
    polynomiallyClosed p S := by
  refine ⟨Set.range (fun ij : I => MvPolynomial.X ij - F ij.1 ij.2), ?_⟩
  intro a
  rw [h]
  constructor
  · rintro ha _ ⟨⟨i,j⟩,rfl⟩
    simp [ha]
  · intro ha i j
    have := ha _ ⟨(i,j),rfl⟩
    simpa [sub_eq_zero] using this

lemma eval_mat (p : I → ℂ) (t s u v z y x : P) (i j : Fin 6) :
    MvPolynomial.eval p (mat t s u v z y x i j) =
      mat (MvPolynomial.eval p t) (MvPolynomial.eval p s) (MvPolynomial.eval p u)
        (MvPolynomial.eval p v) (MvPolynomial.eval p z) (MvPolynomial.eval p y)
        (MvPolynomial.eval p x) i j := by
  fin_cases i <;> fin_cases j <;> simp [mat, MvPolynomial.algebraMap_eq]

lemma big_closed : polynomiallyClosed id (Set.range pnt) := by
  apply closed_graph id _ (mat (MvPolynomial.X (3,4)) (MvPolynomial.X (1,4))
    (MvPolynomial.X (0,5)) (MvPolynomial.X (1,5)) (MvPolynomial.X (2,5))
    (MvPolynomial.X (3,5)) (MvPolynomial.X (4,5)))
  intro a
  simp only [eval_mat, MvPolynomial.eval_X, id_eq]
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨t,s,u,v,z,y,x,rfl⟩ := elem_cases g
    intro i j
    rfl
  · intro h
    refine ⟨elem (a (3,4)) (a (1,4)) (a (0,5)) (a (1,5)) (a (2,5))
      (a (3,5)) (a (4,5)), ?_⟩
    funext ij
    exact (h ij.1 ij.2).symm

lemma sub_closed (c : ℂ) : polynomiallyClosed pnt (sub c : Set big) := by
  apply closed_graph pnt _ (mat (MvPolynomial.X (3,4)) (MvPolynomial.X (1,4))
    (MvPolynomial.C c * MvPolynomial.X (1,4))
    (MvPolynomial.C (-c/12) * MvPolynomial.X (3,4)) 0 0 0)
  intro g
  simp only [eval_mat, MvPolynomial.eval_X, map_mul, MvPolynomial.eval_C, map_zero]
  constructor
  · rintro ⟨t,s,rfl⟩
    intro i j
    change mat t s (c*s) (-c*t/12) 0 0 0 i j =
      mat t s (c*s) ((-c/12)*t) 0 0 0 i j
    congr 1
    ring
  · intro h
    refine ⟨pnt g (3,4),pnt g (1,4), Subtype.ext (Units.ext ?_)⟩
    ext i j
    have hv : -c / 12 * pnt g (3,4) = -c * pnt g (3,4) / 12 := by ring
    rw [hv] at h
    exact h i j

lemma nil_of_upper (A : M) (h : ∀ i j, j ≤ i → A i j = 0) : IsNilpotent A := by
  have hp (k : ℕ) (i j : Fin 6) : j.val < i.val + k → (A ^ k) i j = 0 := by
    induction k generalizing i j with
    | zero =>
      intro hij
      have hne : i ≠ j := by
        intro he
        subst j
        omega
      simp [hne]
    | succ k ih =>
      intro hij
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l.val < i.val + k
      · rw [ih i l hl, zero_mul]
      · have hjl : j ≤ l := by
          change j.val ≤ l.val
          omega
        rw [h l j hjl, mul_zero]
  refine ⟨6, ?_⟩
  ext i j
  exact hp 6 i j (by have := j.isLt; omega)

lemma big_nil (g : big) : IsNilpotent (g.val.val - 1) := by
  obtain ⟨t,s,u,v,z,y,x,rfl⟩ := elem_cases g
  apply nil_of_upper
  intro i j hij
  change (mat t s u v z y x - (1 : M)) i j = 0
  simp only [Matrix.sub_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def] at hij <;> norm_num [mat, Matrix.one_apply]

lemma free (g a : big) (ha : a ∈ sub 1)
    (hb : ∃ b : sub 0, a = g * (b : big) * g⁻¹) : a = 1 := by
  obtain ⟨t,s,rfl⟩ := ha
  obtain ⟨⟨b,hb⟩,he⟩ := hb
  obtain ⟨T,S,rfl⟩ := hb
  have e : par 1 t s * g = g * par 0 T S := by
    rw [he]
    change g * par 0 T S * g⁻¹ * g = g * par 0 T S
    group
  obtain ⟨a,b,u,v,z,y,x,rfl⟩ := elem_cases g
  unfold par at e
  rw [elem_mul, elem_mul] at e
  have ey := congrArg (fun h => pnt h (3,5)) e
  have eu := congrArg (fun h => pnt h (0,5)) e
  have ev := congrArg (fun h => pnt h (1,5)) e
  change 0 + y + t*x = y + 0 + a*0 at ey
  change 1*s+u+t*z+t^2/2*y+t^3/6*x =
    u+0*S+a*0+a^2/2*0+a^3/6*0 at eu
  change -1*t/12+v+s*x = v+(-0)*T/12+b*0 at ev
  have ht : t = 0 := by
    by_cases hx : x = 0
    · rw [hx] at ev
      linear_combination -12 * ev
    · apply (mul_eq_zero.mp ?_).resolve_right hx
      linear_combination ey
  have hs : s = 0 := by
    by_cases hx : x = 0
    · rw [ht, hx] at eu
      linear_combination eu
    · apply (mul_eq_zero.mp ?_).resolve_right hx
      rw [ht] at ev
      linear_combination ev
  rw [ht, hs, par_zero]

noncomputable def line (y x : ℂ) : big := elem 0 0 0 0 0 y x

lemma continuous_line (y : ℂ) : Continuous (fun x : ℂ => pnt (line y x)) := by
  apply continuous_pi
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [pnt, line, elem, unit, mat] <;> fun_prop

lemma join_lines (x : ℂ) (hx : x ≠ 0) :
    ∃ (l : sub 1) (r : sub 0),
      line (1/2) x = (l : big) * line (-1/2) x * (r : big) := by
  refine ⟨side 1 (1/x) (1/(12*x^2)), side 0 (-(1/x)) (-(1/(12*x^2))), ?_⟩
  change line (1/2) x = par 1 (1/x) (1/(12*x^2)) * line (-1/2) x *
    par 0 (-(1/x)) (-(1/(12*x^2)))
  unfold par line
  rw [elem_mul, elem_mul]
  congr 1 <;> (try field_simp) <;> ring

lemma apart_lines :
    ¬ ∃ (l : sub 1) (r : sub 0),
      line (1/2) 0 = (l : big) * line (-1/2) 0 * (r : big) := by
  rintro ⟨⟨l,hl⟩,⟨r,hr⟩,he⟩
  obtain ⟨t,s,rfl⟩ := hl
  obtain ⟨T,S,rfl⟩ := hr
  change line (1/2) 0 = par 1 t s * line (-1/2) 0 * par 0 T S at he
  unfold line par at he
  rw [elem_mul, elem_mul] at he
  have ey := congrArg (fun h => pnt h (3,5)) he
  change (1:ℂ)/2 = (0 + (-1/2) + t*0) + 0 + (t+0)*0 at ey
  norm_num at ey

end MO362496

open MO362496

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362496.main) := by
  intro h
  obtain ⟨m,q,_,hf,_,_⟩ := h 6 big big_closed big_nil (sub 1) (sub 0)
    (sub_closed 1) (sub_closed 0) free
  let f : big → Fin m → ℂ := fun g j => MvPolynomial.eval (pnt g) (q j)
  change ∀ x y : big, f x = f y ↔
    ∃ (l : sub 1) (r : sub 0), y = (l : big) * x * (r : big) at hf
  apply apart_lines
  apply (hf (line (-1/2) 0) (line (1/2) 0)).mp
  funext j
  have hc (y : ℂ) : Continuous (fun x => f (line y x) j) :=
    (MvPolynomial.continuous_eval (q j)).comp (continuous_line y)
  have he : (fun x => f (line (-1/2) x) j) = (fun x => f (line (1/2) x) j) := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (hc _) (hc _)
    intro x hx
    exact congrFun ((hf _ _).mpr (join_lines x hx)) j
  exact congrFun he 0
