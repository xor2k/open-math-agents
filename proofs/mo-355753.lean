import OMAStatements.S_mo_355753

open WeierstrassCurve Affine Affine.CoordinateRing Polynomial OMA.S_mo_355753
noncomputable section
namespace MO355753
variable {K : Type*} [Field K] {W : Affine K}

abbrev ι (E : Affine K) := algebraMap E.CoordinateRing E.FunctionField

def deg (E : Affine K) (a : E.CoordinateRing) := (Algebra.norm K[X] a).degree

lemma jnz {a : W.CoordinateRing} (ha : a ≠ 0) : ι W a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ha

lemma maximal {x y : K} (h : W.Nonsingular x y) :
    (XYIdeal W x (C y)).IsMaximal := by
  have he : (W.polynomial.eval (C y)).eval x = 0 := by
    simpa [Affine.polynomial, add_mul, add_assoc] using sub_eq_zero.mpr ((equation_iff x y).mp h.1)
  let e := (quotientXYIdealEquiv (W' := W) he).toRingEquiv
  exact (Ideal.Quotient.maximal_of_isField _ (e.toMulEquiv.isField (Field.toIsField K)))

lemma pt [IsAlgClosed K] [W.IsElliptic] (M : Ideal W.CoordinateRing) [M.IsMaximal] :
    ∃ x y : K, W.Nonsingular x y ∧ XYIdeal W x (C y) ≤ M := by
  let : Field (W.CoordinateRing ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType K W.CoordinateRing :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have := finite_of_finite_type_of_isJacobsonRing K (W.CoordinateRing ⧸ M)
  let g : (W.CoordinateRing ⧸ M) →ₐ[K] K := IsAlgClosed.lift
  let f := g.comp (Ideal.Quotient.mkₐ K M)
  let m := CoordinateRing.mk W
  let x := f (m (C X))
  let y := f (m X)
  have hc (z : K) : f (m (C (C z))) = z := f.commutes z
  refine ⟨x, y, equation_iff_nonsingular.mp ((equation_iff x y).mpr ?_), ?_⟩
  · have hh : m W.polynomial = 0 := AdjoinRoot.mk_self
    have hh' := congrArg f hh
    simp only [Affine.polynomial, map_zero, map_sub, map_pow, map_add, map_mul, hc,
      add_mul, ← add_assoc] at hh'
    exact sub_eq_zero.mp hh'
  · change Ideal.span {XClass W x, YClass W (C y)} ≤ M
    rw [Ideal.span_le]
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply g.injective
    rw [map_zero]
    change f a = 0
    rcases ha with rfl | ha
    · change f (m (C (X - C x))) = 0
      rw [map_sub, map_sub, map_sub, hc, sub_self]
    · have h : a = YClass W (C y) := ha
      rw [h]
      change f (m (X - C (C y))) = 0
      rw [map_sub, map_sub, hc, sub_self]

-- The ideal of denominators cannot lie in any maximal ideal.
lemma global [IsAlgClosed K] [W.IsElliptic] (f : W.FunctionField)
    (hf : ∀ x y (h : W.Nonsingular x y), regular W (.some x y h) f) :
    ∃ a : W.CoordinateRing, ι W a = f := by
  let I : Ideal W.CoordinateRing :=
    { carrier := {b | ∃ a : W.CoordinateRing, ι W a = f * ι W b}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro b c ⟨a, ha⟩ ⟨u, hu⟩
        exact ⟨a + u, by rw [map_add, ha, hu, map_add, mul_add]⟩
      smul_mem' := by
        rintro r b ⟨a, ha⟩
        exact ⟨r * a, by rw [smul_eq_mul, map_mul, ha, map_mul]; ring⟩ }
  have ht : I = ⊤ := by
    by_contra hn
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hn
    obtain ⟨x, y, h, hxy⟩ := pt M
    obtain ⟨a, b, hb, e, hnot⟩ := hf x y h
    have hm : M = XYIdeal W x (C y) := by
      exact ((maximal h).eq_of_le hM.ne_top hxy).symm
    apply hnot
    rw [← hm]
    exact hIM (show b ∈ I from ⟨a, ((eq_div_iff (jnz hb)).mp e).symm⟩)
  obtain ⟨a, ha⟩ := (show (1 : W.CoordinateRing) ∈ I by rw [ht]; trivial)
  exact ⟨a, by simpa using ha⟩

-- The degree of the norm measures the pole at infinity.
lemma dm (a b : W.CoordinateRing) : deg W (a*b) = deg W a + deg W b := by
  simp only [deg, map_mul, degree_mul]

lemma dp (a : W.CoordinateRing) (n : ℕ) : deg W (a^n) = n • deg W a := by
  simp only [deg, map_pow, degree_pow]

lemma dc {a : W.CoordinateRing} (ha : a ≠ 0) : ∃ n : ℕ, deg W a = ↑n := by
  have := Module.Finite.of_basis (CoordinateRing.basis W)
  have := Module.Free.of_basis (CoordinateRing.basis W)
  exact ⟨_, degree_eq_natDegree (mt Algebra.norm_eq_zero_iff.mp ha)⟩

lemma dz : deg W 0 = ⊥ := by
  have := Module.Finite.of_basis (CoordinateRing.basis W)
  have := Module.Free.of_basis (CoordinateRing.basis W)
  rw [deg, Algebra.norm_eq_zero_iff.mpr rfl, degree_zero]

lemma da (a b : W.CoordinateRing) : deg W (a+b) ≤ max (deg W a) (deg W b) := by
  obtain ⟨p,q,rfl⟩ := exists_smul_basis_eq a
  obtain ⟨r,s,rfl⟩ := exists_smul_basis_eq b
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  simp only [deg, degree_norm_smul_basis]
  apply max_le
  · rcases le_total p.degree r.degree with e|e
    · exact le_max_of_le_right (le_max_of_le_left
        (nsmul_le_nsmul_right (degree_add_le p r |>.trans (max_le e le_rfl)) 2))
    · exact le_max_of_le_left (le_max_of_le_left
        (nsmul_le_nsmul_right (degree_add_le p r |>.trans (max_le le_rfl e)) 2))
  · rcases le_total q.degree s.degree with e|e
    · exact le_max_of_le_right (le_max_of_le_right (add_le_add_left
        (nsmul_le_nsmul_right (degree_add_le q s |>.trans (max_le e le_rfl)) 2) _))
    · exact le_max_of_le_left (le_max_of_le_right (add_le_add_left
        (nsmul_le_nsmul_right (degree_add_le q s |>.trans (max_le le_rfl e)) 2) _))

lemma dx (x : K) : deg W (XClass W x) = ↑(2 : ℕ) := by
  have he : XClass W x =
      (X - C x) • (1 : W.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W X := by
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one]
    rfl
  rw [he, deg, degree_norm_smul_basis]
  simp

def Yc (E : Affine K) := CoordinateRing.mk E X

lemma dy : deg W (Yc W) = ↑(3 : ℕ) := by
  have he : Yc W =
      (0 : K[X]) • (1 : W.CoordinateRing) + (1 : K[X]) • CoordinateRing.mk W X := by
    simp [Yc]
  rw [he, deg, degree_norm_smul_basis]
  simp

lemma ynz : Yc W ≠ 0 := by
  intro h
  have e := dy (W := W)
  rw [h, dz] at e
  simp at e

variable {p : W.Point} {f g : W.FunctionField}

lemma rm (hf : regular W p f) (hg : regular W p g) : regular W p (f*g) := by
  obtain ⟨a,b,hb,rfl,h1⟩ := hf
  obtain ⟨u,v,hv,rfl,h2⟩ := hg
  refine ⟨a*u,b*v,mul_ne_zero hb hv, by rw [map_mul,map_mul,div_mul_div_comm], ?_⟩
  cases p with
  | zero =>
    change deg W (a*u) ≤ deg W (b*v)
    rw [dm, dm]
    exact add_le_add h1 h2
  | some x y h => exact fun e => ((maximal h).isPrime.mem_or_mem e).elim h1 h2

lemma ra (hf : regular W p f) (hg : regular W p g) : regular W p (f+g) := by
  obtain ⟨a,b,hb,rfl,h1⟩ := hf
  obtain ⟨u,v,hv,rfl,h2⟩ := hg
  refine ⟨a*v+u*b,b*v,mul_ne_zero hb hv, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (jnz hb) (jnz hv)]
    ring
  cases p with
  | zero =>
    change deg W (a*v+u*b) ≤ deg W (b*v)
    refine (da _ _).trans ?_
    rw [dm, dm, dm, add_comm (deg W u)]
    exact max_le (add_le_add_left h1 _) (add_le_add_right h2 _)
  | some x y h => exact fun e => ((maximal h).isPrime.mem_or_mem e).elim h1 h2

lemma rj {x y : K} {h : W.Nonsingular x y} (a : W.CoordinateRing) :
    regular W (.some x y h) (ι W a) :=
  ⟨a,1,one_ne_zero,by simp,(maximal h).isPrime.one_notMem⟩

lemma ri {a b : W.CoordinateRing} (hb : b ≠ 0) :
    regular W .zero (ι W a / ι W b) ↔ deg W a ≤ deg W b := by
  refine ⟨?_, fun e => ⟨a,b,hb,rfl,e⟩⟩
  rintro ⟨u,v,hv,e,h⟩
  have ee : a*v = u*b := IsFractionRing.injective W.CoordinateRing W.FunctionField (by
    rw [map_mul, map_mul]; exact (div_eq_div_iff (jnz hb) (jnz hv)).mp e)
  have hh : deg W a + deg W v ≤ deg W b + deg W v := by
    rw [← dm, ee, dm, add_comm (deg W b)]
    exact add_le_add_left h _
  obtain ⟨n,hn⟩ := dc hv
  rw [hn] at hh
  exact (WithBot.add_le_add_iff_right (by simp : (n : WithBot ℕ) ≠ ⊥)).mp hh

lemma r0 : regular W p 0 := by
  refine ⟨0,1,one_ne_zero,by simp,?_⟩
  cases p with
  | zero => change deg W 0 ≤ deg W 1; rw [dz]; exact bot_le
  | some x y h => exact (maximal h).isPrime.one_notMem

lemma r1 : regular W p 1 := by
  refine ⟨1,1,one_ne_zero,by simp,?_⟩
  cases p with
  | zero => exact le_rfl
  | some x y h => exact (maximal h).isPrime.one_notMem

lemma rs (hf : regular W p f) (hg : regular W p g) : regular W p (f-g) := by
  rw [sub_eq_add_neg, ← neg_one_mul]
  refine ra hf (rm ?_ hg)
  refine ⟨-1,1,one_ne_zero,by simp,?_⟩
  cases p with
  | zero =>
    change deg W (-1) ≤ deg W 1
    have e : deg W (-1) + deg W (-1) = deg W 1 := by rw [← dm]; simp
    rw [e.symm]
    obtain ⟨n,hn⟩ := dc (show (-1 : W.CoordinateRing) ≠ 0 by simp)
    rw [hn, ← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  | some x y h => exact (maximal h).isPrime.one_notMem

-- The ratio x/y has a simple zero at infinity.
def Xf (E : Affine K) := ι E (XClass E 0)
def u (E : Affine K) := Xf E / ι E (Yc E)

lemma xnz : Xf W ≠ 0 := jnz (XClass_ne_zero 0)

lemma ur : regular W .zero (u W) :=
  (ri ynz).mpr (by rw [dx,dy]; norm_num)

lemma ui : ¬ regular W .zero (u W)⁻¹ := by
  rw [u, Xf, inv_div, ri (XClass_ne_zero 0), dy, dx]
  norm_num

lemma pole {t : W.FunctionField} (rt : regular W .zero t)
    (ht : t = 0 ∨ ¬ regular W .zero t⁻¹) :
    regular W .zero (t^6 * Xf W ^ 3) := by
  rcases ht with rfl|hn
  · simpa using (r0 (W := W) (p := .zero))
  obtain ⟨a,b,hb,rfl,h⟩ := rt
  by_cases ha : a = 0
  · subst a
    simpa using (r0 (W := W) (p := .zero))
  rw [inv_div, ri ha, not_le] at hn
  rw [Xf, div_pow, div_mul_eq_mul_div, ← map_pow, ← map_pow, ← map_pow, ← map_mul,
      ri (pow_ne_zero _ hb), dm, dp, dp, dp, dx]
  obtain ⟨m,hm⟩ := dc ha
  obtain ⟨n,hk⟩ := dc hb
  rw [hm,hk] at hn ⊢
  norm_cast at hn
  change ((↑(6*m+3*2) : WithBot ℕ) ≤ ↑(6*n))
  norm_cast
  omega

lemma line6 : line W .zero 6 .zero f ↔ regular W .zero (f / Xf W ^ 3) := by
  simp only [line, if_true]
  constructor
  · intro h
    have e : regular W .zero ((ι W (Yc W))^6 / Xf W ^ 9) := by
      rw [Xf, ← map_pow, ← map_pow, ri (pow_ne_zero _ (XClass_ne_zero 0)), dp,dp,dy,dx]
      norm_num
    have he := rm (h _ ur (Or.inr ui)) e
    convert he using 1
    unfold u
    have hx := xnz (W := W)
    have hy := jnz (ynz (W := W))
    field_simp
  · intro h t ht he
    have hh := rm (pole ht he) h
    rwa [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ xnz)] at hh

lemma vanish [IsAlgClosed K] [W.IsElliptic]
    (ha : ∀ x y (h : W.Nonsingular x y), regular W (.some x y h) f)
    (hi : regular W .zero (Xf W * f)) : f = 0 := by
  obtain ⟨a, rfl⟩ := global f ha
  by_cases h : a = 0
  · rw [h,map_zero]
  have hh : regular W .zero (ι W (XClass W 0 * a) / ι W 1) := by
    simpa [Xf] using hi
  rw [ri one_ne_zero, dm, dx] at hh
  obtain ⟨n,hn⟩ := dc h
  rw [hn,deg, map_one, degree_one] at hh
  norm_cast at hh
  omega

lemma finite_nonunit {x y : K} (h : W.Nonsingular x y) :
    ¬ regular W (.some x y h) (ι W (XClass W x))⁻¹ := by
  rintro ⟨a,b,hb,e,hn⟩
  have eb : b = a * XClass W x := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [map_mul]
    rw [← one_div, div_eq_div_iff (jnz (XClass_ne_zero x)) (jnz hb), one_mul] at e
    exact e
  apply hn
  rw [eb]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))

-- A section of O(2A) that remains a section after multiplication by x^3 vanishes.
lemma kill [IsAlgClosed K] [W.IsElliptic] (A : W.Point)
    (hf : ∀ p, line W A 2 p f) (hg : ∀ p, line W A 2 p (Xf W ^ 3 * f)) : f = 0 := by
  cases A with
  | zero =>
    apply vanish
    · intro x y h
      simpa [line] using hf (.some x y h)
    · have h := hg .zero
      rw [line, if_pos rfl] at h
      have e : regular W .zero ((ι W (Yc W))^2 / Xf W ^ 4) := by
        rw [Xf, ← map_pow, ← map_pow, ri (pow_ne_zero _ (XClass_ne_zero 0)), dp,dp,dy,dx]
        norm_num
      convert rm (h _ ur (Or.inr ui)) e using 1
      unfold u
      have hx := xnz (W := W)
      have hy := jnz (ynz (W := W))
      field_simp
  | some x y h =>
    have hh : ι W (XClass W x)^2 * f = 0 := by
      apply vanish
      · intro z w hz
        have h1 := hf (.some z w hz)
        unfold line at h1
        split at h1
        next he =>
          cases he
          exact h1 _ (rj _) (Or.inr (finite_nonunit _))
        next => rw [sq]; exact rm (rm (rj _) (rj _)) h1
      · have h1 : regular W .zero (Xf W ^ 3 * f) := by simpa [line] using hg .zero
        have e : regular W .zero (ι W (XClass W x)^2 / Xf W ^ 2) := by
          rw [Xf, ← map_pow, ← map_pow, ri (pow_ne_zero _ (XClass_ne_zero 0)), dp,dp,dx,dx]
        convert rm h1 e using 1
        have hx := xnz (W := W)
        field_simp
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (jnz (XClass_ne_zero x)))

section
variable {L : Type*} [Field L] (z : L)

-- At z = x^3 the quotient has summands O(6P), O and O.
def Q : Matrix (Fin 3) (Fin 6) L :=
  !![1,0,0,z,0,0; 0,1,0,0,0,0; 0,0,1,0,0,0]

lemma qmv (v : Fin 6 → L) :
    (Q z).mulVec v = ![v 0 + z * v 3, v 1, v 2] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Q]

lemma surj : Function.Surjective (Q z).mulVec := by
  intro v
  refine ⟨![v 0,v 1,v 2,0,0,0], ?_⟩
  rw [qmv]
  funext i
  fin_cases i <;> simp

lemma ker {v : Fin 6 → L} (h : (Q z).mulVec v = 0) :
    v 0 = -(z * v 3) ∧ v 1 = 0 ∧ v 2 = 0 := by
  rw [qmv] at h
  exact ⟨eq_neg_of_add_eq_zero_left (congrFun h 0), congrFun h 1, congrFun h 2⟩
end

lemma lag : lagrangianQuotient W (Q (Xf W ^ 3)) := by
  refine ⟨surj _, ?_⟩
  intro a b ha hb
  obtain ⟨a0,a1,a2⟩ := ker _ ha
  obtain ⟨b0,b1,b2⟩ := ker _ hb
  rw [Fin.sum_univ_three]
  change a 0*b 3-b 0*a 3+(a 1*b 4-b 1*a 4)+(a 2*b 5-b 2*a 5) = 0
  rw [a0,a1,a2,b0,b1,b2]
  ring

lemma liftVec {a b c t : W.FunctionField} (ha : regular W p a) (hb : regular W p b)
    (hc : regular W p c) (ht : regular W p t) :
    sectionAt W (Q (Xf W ^ 3)) p ![a + Xf W ^ 3 * t, b, c] := by
  refine ⟨![a,b,c,t,0,0], ?_, qmv _ _⟩
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact ht
  · exact r0
  · exact r0

lemma std {a b c : W.FunctionField} (ha : regular W p a) (hb : regular W p b)
    (hc : regular W p c) : sectionAt W (Q (Xf W ^ 3)) p ![a,b,c] := by
  simpa using liftVec ha hb hc r0

lemma detreg (M : Matrix (Fin 3) (Fin 3) W.FunctionField) (z : W.FunctionField)
    (h : ∀ i, regular W p (z * M i 0) ∧ regular W p (M i 1) ∧ regular W p (M i 2)) :
    regular W p (z * M.det) := by
  rw [Matrix.det_fin_three]
  convert ra (rs (rm (h 0).1 (rs (rm (h 1).2.1 (h 2).2.2) (rm (h 2).2.1 (h 1).2.2)))
      (rm (h 1).1 (rs (rm (h 0).2.1 (h 2).2.2) (rm (h 2).2.1 (h 0).2.2))))
      (rm (h 2).1 (rs (rm (h 0).2.1 (h 1).2.2) (rm (h 1).2.1 (h 0).2.2))) using 1
  ring

lemma det : determinantCondition W (Q (Xf W ^ 3)) := by
  refine ⟨1,one_ne_zero,?_⟩
  intro p f
  constructor
  · intro h
    refine ⟨!![f,0,0; 0,1,0; 0,0,1], ?_, by simp [Matrix.det_fin_three]⟩
    intro i
    fin_cases i
    · change sectionAt W _ p ![f,0,0]
      cases p with
      | zero =>
        have hh := liftVec r0 r0 r0 (line6.mp h)
        rwa [zero_add, mul_div_cancel₀ _ (pow_ne_zero _ xnz)] at hh
      | some x y he => exact std (by simpa [line] using h) r0 r0
    · exact std r0 r1 r0
    · exact std r0 r0 r1
  · rintro ⟨M,hM,rfl⟩
    rw [one_mul]
    have aux (z : W.FunctionField) (hz : regular W p z) (hz' : regular W p (z * Xf W ^ 3)) :
        regular W p (z * M.det) := by
      apply detreg
      intro i
      obtain ⟨v,hv,he⟩ := hM i
      rw [← he,qmv]
      refine ⟨?_,hv 1,hv 2⟩
      change regular W p (z * (v 0 + Xf W ^ 3 * v 3))
      rw [mul_add, ← mul_assoc]
      exact ra (rm hz (hv 0)) (rm hz' (hv 3))
    cases p with
    | zero =>
      rw [line,if_pos rfl]
      intro t ht he
      exact aux _ (by
        convert rm (rm (rm ht ht) ht) (rm (rm ht ht) ht) using 1
        ring) (pole ht he)
    | some x y h =>
      have e : regular W (.some x y h) (Xf W ^ 3) := by
        rw [Xf, ← map_pow]
        exact rj _
      simpa [line] using aux 1 r1 (by simpa using e)

end MO355753
open MO355753

theorem OMA.solution : type_of% @OMA.S_mo_355753.main := by
  intro K _ _ _ W _ allq
  obtain ⟨A, _, T, h⟩ := allq _ lag det
  let v : Fin 3 → W.FunctionField := ![1,0,0]
  have hv (p : W.Point) : sectionAt W (Q (Xf W ^ 3)) p v := std r1 r0 r0
  have hw (p : W.Point) : sectionAt W (Q (Xf W ^ 3)) p (Xf W ^ 3 • v) := by
    have e : Xf W ^ 3 • v = ![0 + Xf W ^ 3 * 1,0,0] := by
      funext i
      fin_cases i <;> simp [v]
    rw [e]
    exact liftVec r0 r0 r0 r1
  have e : T v = 0 := by
    funext i
    apply kill (A i) (fun p => (h p v).mp (hv p) i)
    intro p
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using (h p _).mp (hw p) i
  have hn := congrFun (T.injective (e.trans (map_zero T).symm)) 0
  exact one_ne_zero (show (1 : W.FunctionField) = 0 from hn)
