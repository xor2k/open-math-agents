import OMAStatements.S_mo_363142
import Mathlib
open Polynomial OMA.S_mo_363142 Filter Topology
namespace Honda
noncomputable section
abbrev cm := Int.castRingHom ℂ
abbrev W := Complex.exp (2 * Real.pi * Complex.I / 3)
lemma closeAt {f g : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : ∀ z, z ≠ 0 → z ≠ a → f z = g z) : f a = g a := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousWithinAt (s := {a}ᶜ)).tendsto (hg.continuousWithinAt (s := {a}ᶜ)).tendsto
  have hn : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
  have hz : ∀ᶠ z in 𝓝[≠] a, z ≠ 0 := by
    by_cases ha : a = 0
    · rwa [← ha]
    exact (eventually_ne_nhds ha).filter_mono nhdsWithin_le_nhds
  filter_upwards [hn, hz] with z h1 h2 using h z h2 h1

lemma parity {p : ℂ[X]} (hp : p ≠ 0) (g : ℕ) {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z : ℂ, z ≠ 0 → z ^ (2*g) * p.eval (a^2/z) = (a^2)^g * p.eval z) :
    Even (p.rootMultiplicity a) := by
  obtain ⟨r, hr, hd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hr0 : r.eval a ≠ 0 := fun e => hd (dvd_iff_isRoot.mpr e)
  let n := p.rootMultiplicity a
  have he := closeAt (a := a)
    (f := fun z => z^(2*g) * ((-a)^n * r.eval (a^2/z)))
    (g := fun z => (a^2)^g * (z^n * r.eval z))
    (by fun_prop (disch := assumption)) (by fun_prop) (by
      intro z hz hza
      have e := h z hz
      rw [hr, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
        eval_mul, eval_pow, eval_sub, eval_X, eval_C] at e
      change z^(2*g) * ((a^2/z-a)^n * _) = _ * ((z-a)^n * _) at e
      rw [show a^2/z-a = -a*(z-a)/z by field_simp; ring, div_pow, mul_pow] at e
      field_simp at e
      linear_combination e)
  rw [show a^2/a = a by field_simp, pow_mul, neg_eq_neg_one_mul a, mul_pow] at he
  apply (neg_one_pow_eq_one_iff_even (show (-1 : ℂ) ≠ 1 by norm_num)).mp
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero g (pow_ne_zero 2 ha))
    (mul_ne_zero (pow_ne_zero n ha) hr0))
  change (-1 : ℂ)^n * _ = _
  linear_combination he

lemma constantTerm (q g : ℕ) (hq : 1 ≤ q) (P : ℤ[X]) (h : IsWeilQPoly q g P) :
    P.eval 0 = (q : ℤ)^g := by
  let p := P.map cm
  have d : p.natDegree = 2*g := (natDegree_map_eq_of_injective (f := cm) Int.cast_injective P).trans h.2.1
  let F := fun z : ℂ => ∑ i ∈ Finset.range (2*g+1), p.coeff i * (q : ℂ)^i * z^(2*g-i)
  have e := closeAt (a := 0) (f := F) (g := fun z => (q : ℂ)^g * p.eval z)
    (by unfold F; fun_prop) (by fun_prop) (by
      intro z hz _
      change F z = (q : ℂ)^g * (P.map cm).eval z
      rw [← h.2.2.2 z hz]
      change F z = z^(2*g) * p.eval _
      rw [eval_eq_sum_range, d, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have il : i ≤ 2*g := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [div_pow, pow_sub₀ _ hz il, div_eq_mul_inv]
      ring)
  have f0 : F 0 = (q : ℂ)^(2*g) := by
    unfold F
    rw [Finset.sum_eq_single_of_mem (2*g) (by simp)]
    · rw [← d, (h.1.map cm).coeff_natDegree, d]
      simp
    intro i hi hn
    have il := Finset.mem_range.mp hi
    rw [zero_pow (by omega : 2*g-i ≠ 0), mul_zero]
  rw [f0, mul_comm 2 g, pow_mul, sq] at e
  have eq := (mul_left_cancel₀ (pow_ne_zero g (show (q : ℂ) ≠ 0 by exact_mod_cast (show q ≠ 0 by omega))) e).symm
  apply Int.cast_injective (α := ℂ)
  simpa [p, cm, eval_zero] using eq

lemma wprim : IsPrimitiveRoot W 3 := by
  simpa [W] using Complex.isPrimitiveRoot_exp 3 (by decide)

lemma weq : W^2 + W + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (wprim.ne_one (by decide)))
  linear_combination wprim.pow_eq_one

lemma wim : W.im ≠ 0 := by
  intro hi
  have hh := congrArg Complex.re weq
  simp [sq, Complex.mul_re, hi] at hh
  nlinarith [sq_nonneg (2*W.re+1)]

lemma form (q : ℕ) (w : ℂ) (u v : ℤ) (hw : w^2 = (u : ℂ) + (v : ℂ)*w) (P : ℤ[X]) :
    ∃ a b c d : ℤ, ∀ t : ℂ, t^2 = q →
      (P.map cm).eval (t*w) = (a + b*t) + (c + d*t)*w := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨a,0,0,0,by simp [cm]⟩
  | add P Q hp hq =>
    obtain ⟨a,b,c,d,h⟩ := hp
    obtain ⟨e,f,g,i,k⟩ := hq
    refine ⟨a+e,b+f,c+g,d+i,?_⟩
    intro t ht
    rw [Polynomial.map_add, eval_add, h t ht, k t ht]
    push_cast
    ring
  | monomial n x ih =>
    obtain ⟨a,b,c,d,h⟩ := ih
    refine ⟨d*q*u,c*u,b*q+d*q*v,a+c*v,?_⟩
    intro t ht
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, eval_mul, h t ht, map_X, eval_X]
    push_cast
    linear_combination (c*t+d*t^2)*hw + (b*w+d*(u+v*w))*ht

lemma conjRoots (q : ℕ) (hn : ∀ m : ℕ, m^2 ≠ q)
    (w : ℂ) (u v : ℤ) (hw : w^2 = (u : ℂ) + (v : ℂ)*w) (hi : w = 1 ∨ w.im ≠ 0)
    (P : ℤ[X]) :
    (P.map cm).IsRoot ((Real.sqrt q : ℂ)*w) ↔ (P.map cm).IsRoot (-((Real.sqrt q : ℂ)*w)) := by
  have irr : Irrational (Real.sqrt q) := irrational_sqrt_natCast_iff.mpr (by
    rintro ⟨m,hm⟩
    exact hn m (by rw [sq, ← hm]))
  have line (a b : ℤ) : (a : ℝ) + b*Real.sqrt q = 0 ↔ (a : ℝ) + b*(-Real.sqrt q) = 0 := by
    by_cases hb : (b : ℝ) = 0
    · simp [hb]
    constructor
    · intro e
      exact (irr.ne_rational (-a) b (by rw [eq_div_iff hb]; push_cast; linarith)).elim
    · intro e
      exact (irr.ne_rational a b (by rw [eq_div_iff hb]; linarith)).elim
  obtain ⟨a,b,c,d,h⟩ := form q w u v hw P
  have hs : (Real.sqrt q : ℂ)^2 = q := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q)
  rw [IsRoot.def, IsRoot.def, ← neg_mul, h _ hs, h _ (by rw [neg_sq,hs])]
  rcases hi with rfl | hi
  · have l := line (a+c) (b+d)
    push_cast at l
    rw [mul_one, mul_one]
    have aux (x : ℂ) : (a + b*x) + (c + d*x) = (a+c : ℂ) + (b+d : ℂ)*x := by ring
    rw [aux, aux]
    exact_mod_cast l
  have aux (x y : ℝ) : (x : ℂ) + y*w = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro e
      have hy := congrArg Complex.im e
      simp [Complex.mul_im, hi] at hy
      simp [hy] at e
      exact ⟨e, hy⟩
    · rintro ⟨rfl,rfl⟩
      simp
  have k (t : ℝ) := aux (a+b*t) (c+d*t)
  push_cast at k
  rw [k, ← Complex.ofReal_neg, k, line a b, line c d]

lemma same (x y : ℂ) (h : ∀ P : ℤ[X], (P.map cm).IsRoot x ↔ (P.map cm).IsRoot y)
    (P : ℤ[X]) : (P.map cm).rootMultiplicity x = (P.map cm).rootMultiplicity y := by
  by_cases hp : P.map cm = 0
  · simp [hp]
  by_cases hx : (P.map cm).IsRoot x
  · have hy := (h P).mp hx
    have px := (rootMultiplicity_pos hp).mpr hx
    have py := (rootMultiplicity_pos hp).mpr hy
    have e := same x y h P.derivative
    rw [← derivative_map, derivative_rootMultiplicity_of_root hx,
      derivative_rootMultiplicity_of_root hy] at e
    omega
  rw [rootMultiplicity_eq_zero hx, rootMultiplicity_eq_zero (mt (h P).mpr hx)]
termination_by (P.map cm).rootMultiplicity x
decreasing_by
  rw [← derivative_map, derivative_rootMultiplicity_of_root hx]
  omega

def Good (q g : ℕ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = 2*g ∧
  (∀ a : ℂ, p.eval a = 0 → ‖a‖^2 = (q : ℝ)) ∧
  (∀ z : ℂ, z ≠ 0 → z^(2*g)*p.eval (q/z) = (q : ℂ)^g*p.eval z)

lemma transfer (q g : ℕ) (p : ℤ[X]) : IsWeilQPoly q g p ↔ Good q g (p.map cm) := by
  unfold IsWeilQPoly Good
  rw [natDegree_map_eq_of_injective (f := cm) Int.cast_injective]
  exact and_congr ⟨fun h => h.map _, monic_of_injective Int.cast_injective⟩ Iff.rfl

lemma prod {q g j : ℕ} {p r : ℂ[X]} (hp : Good q g p) (hr : Good q j r) :
    Good q (g+j) (p*r) := by
  refine ⟨hp.1.mul hr.1, by rw [natDegree_mul hp.1.ne_zero hr.1.ne_zero,
    hp.2.1,hr.2.1,mul_add], ?_, ?_⟩
  · intro a ha
    rw [eval_mul, mul_eq_zero] at ha
    exact ha.elim (hp.2.2.1 a) (hr.2.2.1 a)
  intro z hz
  rw [eval_mul, eval_mul, mul_add, pow_add, pow_add, mul_mul_mul_comm,
    hp.2.2.2 z hz, hr.2.2.2 z hz]
  ring

lemma power {q g : ℕ} {p : ℂ[X]} (hp : Good q g p) (k : ℕ) : Good q (g*k) (p^k) := by
  induction k with
  | zero => simp [Good]
  | succ k ih => rw [pow_succ, mul_add, mul_one]; exact prod ih hp

abbrev pair (a b : ℂ) : ℂ[X] := (X-C a)*(X-C b)
abbrev A (r : ℂ) := pair r r
abbrev B (r : ℂ) := pair (r*W) (r*W^2)

lemma pairGood {q : ℕ} {a b : ℂ} (ha : ‖a‖^2 = (q : ℝ)) (hb : ‖b‖^2 = (q : ℝ))
    (hab : a*b = q) : Good q 1 (pair a b) := by
  refine ⟨(monic_X_sub_C _).mul (monic_X_sub_C _), ?_, ?_, ?_⟩
  · rw [pair, natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero]
    simp
  · intro x hx
    simp [pair, sub_eq_zero] at hx
    rcases hx with rfl | rfl <;> assumption
  intro z hz
  simp only [pair, eval_mul, eval_sub, eval_X, eval_C, ← hab, mul_one, pow_one]
  field_simp
  ring

lemma normSq {q : ℕ} {r : ℂ} (hr : r^2 = q) : ‖r‖^2 = (q : ℝ) := by
  rw [← norm_pow, hr, Complex.norm_natCast]

lemma goodA {q : ℕ} {r : ℂ} (hr : r^2 = q) : Good q 1 (A r) :=
  pairGood (normSq hr) (normSq hr) (by rwa [← sq])

lemma goodB {q : ℕ} {r : ℂ} (hr : r^2 = q) : Good q 1 (B r) := by
  have hw : ‖W‖ = 1 := by simp [W, Complex.norm_exp, Complex.mul_re]
  apply pairGood
  · simpa [norm_mul, hw] using normSq hr
  · simpa [norm_mul, norm_pow, hw] using normSq hr
  · calc
      _ = r^2 * W^3 := by ring
      _ = _ := by rw [wprim.pow_eq_one, mul_one, hr]

lemma mprod {p r : ℂ[X]} (hp : p.Monic) (hr : r.Monic) (x : ℂ) :
    (p*r).rootMultiplicity x = p.rootMultiplicity x + r.rootMultiplicity x :=
  rootMultiplicity_mul (hp.mul hr).ne_zero

lemma mpower {p : ℂ[X]} (hp : p.Monic) (x : ℂ) (k : ℕ) :
    (p^k).rootMultiplicity x = p.rootMultiplicity x * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mprod (hp.pow _) hp, ih, Nat.mul_succ]

lemma mpair (a b x : ℂ) : (pair a b).rootMultiplicity x =
    (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  rw [pair, mprod (monic_X_sub_C _) (monic_X_sub_C _),
    rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]

lemma expandB (r : ℂ) : B r = X^2 + C r * X + C (r^2) := by
  have h : r*W + r*W^2 = -r := by linear_combination r*weq
  have k : r*W * (r*W^2) = r^2 := by linear_combination r^2*wprim.pow_eq_one
  unfold B pair
  rw [← k, map_mul C (r*W) (r*W^2), show C r = -(C (r*W) + C (r*W^2)) by rw [← map_add,h,map_neg,neg_neg]]
  ring

lemma counts {r : ℂ} (hr : r ≠ 0) :
    (A r).rootMultiplicity r = 2 ∧ (A r).rootMultiplicity (-r) = 0 ∧
    (A r).rootMultiplicity (r*W) = 0 ∧ (B r).rootMultiplicity r = 0 ∧
    (B r).rootMultiplicity (-r) = 0 ∧ (B r).rootMultiplicity (r*W) = 1 ∧
    (A (-r)).rootMultiplicity r = 0 ∧ (A (-r)).rootMultiplicity (r*W) = 0 ∧
    (B (-r)).rootMultiplicity r = 0 ∧ (B (-r)).rootMultiplicity (r*W) = 0 := by
  have hn : -r ≠ r := by intro e; apply hr; linear_combination -e/2
  have h1 : r*W ≠ r := by
    intro e
    exact wprim.ne_one (by decide) (mul_left_cancel₀ hr (e.trans (mul_one r).symm))
  have h2 : r*W^2 ≠ r := by
    intro e
    exact wprim.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide)
      (mul_left_cancel₀ hr (e.trans (mul_one r).symm))
  have h3 : r*W ≠ -r := by
    intro e
    apply h2
    rw [sq, ← mul_assoc, e, neg_mul, e, neg_neg]
  have h4 : r*W^2 ≠ -r := by
    intro e
    apply mul_ne_zero hr (wprim.ne_zero (by decide))
    linear_combination r*weq - e
  have h5 : r*W ≠ r*W^2 := by
    intro e
    apply h1
    exact mul_right_cancel₀ (wprim.ne_zero (by decide)) (by rw [mul_assoc, ← sq, ← e])
  have h6 : r*W ≠ -(r*W^2) := by
    intro e
    apply hr
    linear_combination r*weq - e
  have h7 : r*W ≠ -(r*W) := by
    intro e
    apply mul_ne_zero hr (wprim.ne_zero (by decide))
    linear_combination e/2
  simp only [A, B, mpair, neg_mul]
  simp [hn, hn.symm, h1, h1.symm, h2.symm, h3, h3.symm, h4.symm, h5, h6, h7,
    show r ≠ -(r*W) from fun e => h3.symm (neg_eq_iff_eq_neg.mpr e),
    show r ≠ -(r*W^2) from fun e => h4.symm (neg_eq_iff_eq_neg.mpr e)]

lemma build (q g : ℕ) (p s : ℤ[X]) (a b : ℂ[X]) (ha : Good q g a) (hb : Good q g b)
    (ea : p.map cm = a) (eb : s.map cm = b) (k l : ℕ) :
    IsWeilQPoly q (g*k+g*l) (p^k*s^l) ∧
    ∀ x, ((p^k*s^l).map cm).rootMultiplicity x =
      a.rootMultiplicity x*k + b.rootMultiplicity x*l := by
  rw [transfer, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, ea, eb]
  refine ⟨prod (power ha k) (power hb l), fun x => ?_⟩
  rw [mprod (ha.1.pow _) (hb.1.pow _), mpower ha.1, mpower hb.1]

lemma sqMap (m : ℕ) :
    ((X^2 + C (m : ℤ)*X + C ((m : ℤ)^2)).map cm) = B m := by
  rw [expandB]
  simp [cm]

lemma aMap {q : ℕ} {r : ℂ} (h : r^2 = q) :
    ((X^2 - C (q : ℤ))^2).map cm = A r * A (-r) := by
  simp only [A, pair, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, map_neg]
  rw [show cm (q : ℤ) = r^2 by simpa [cm] using h.symm, map_pow]
  ring

lemma bMap {q : ℕ} {r : ℂ} (h : r^2 = q) :
    (X^4 + C (q : ℤ)*X^2 + C ((q : ℤ)^2)).map cm = B r * B (-r) := by
  rw [expandB, expandB]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, map_X, map_C,
    neg_sq, map_neg, map_pow]
  rw [show cm (q : ℤ) = r^2 by simpa [cm] using h.symm, map_pow]
  ring

lemma sqrtData {q : ℕ} (hq : 1 ≤ q) :
    (Real.sqrt q : ℂ)^2 = q ∧ (Real.sqrt q : ℂ) ≠ 0 := by
  have h : (Real.sqrt q : ℂ)^2 = q := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q)
  refine ⟨h, fun e => ?_⟩
  rw [e, zero_pow (by decide : 2 ≠ 0)] at h
  exact (show q ≠ 0 by omega) (by exact_mod_cast h.symm)

end
end Honda
open Honda

theorem OMA.solution : type_of% @OMA.S_mo_363142.main := by
  refine ⟨⟨?_, constantTerm⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro q g j p s hp hs
    rw [transfer, Polynomial.map_mul]
    exact Honda.prod ((transfer _ _ _).mp hp) ((transfer _ _ _).mp hs)
  · intro q g hq p hp
    obtain ⟨hr, hn⟩ := sqrtData hq
    have h := (hp.1.map cm).ne_zero
    exact ⟨parity h g hn (by rw [hr]; exact hp.2.2.2),
      parity h g (neg_ne_zero.mpr hn) (by rw [neg_sq, hr]; exact hp.2.2.2)⟩
  · intro q hn p
    have h := conjRoots q hn 1 1 0 (by norm_num) (Or.inl rfl)
    simp only [mul_one] at h
    exact same _ _ h p
  · intro m k l hm
    have hr : (m : ℂ)^2 = ↑(m^2 : ℕ) := by simp
    have hn : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have ea : ((X - C (m : ℤ))^2).map cm = A m := by simp [A, pair, cm, sq]
    obtain ⟨hp, he⟩ := build _ _ _ _ _ _ (goodA hr) (goodB hr) ea (sqMap m) k l
    obtain ⟨a,b,c,d,e,f,_⟩ := counts hn
    simp only [one_mul] at hp
    refine ⟨_, hp, ?_, ?_, ?_⟩
    · rw [he, a, d, zero_mul, add_zero]
    · rw [he, c, f, zero_mul, one_mul, zero_add]
    · rw [he, b, e, zero_mul, zero_mul, add_zero]
  · intro q k l hq
    obtain ⟨hr, hn⟩ := sqrtData hq
    have ht : (-(Real.sqrt q : ℂ))^2 = ↑q := by rw [neg_sq, hr]
    obtain ⟨hp, he⟩ := build _ _ _ _ _ _ (Honda.prod (goodA hr) (goodA ht))
      (Honda.prod (goodB hr) (goodB ht)) (aMap hr) (bMap hr) k l
    obtain ⟨a,_,c,d,_,f,i,j,m,n⟩ := counts hn
    refine ⟨_, hp, ?_, ?_⟩
    · rw [he, mprod (goodA hr).1 (goodA ht).1, mprod (goodB hr).1 (goodB ht).1,
        a,i,d,m]
      simp
    · rw [he, mprod (goodA hr).1 (goodA ht).1, mprod (goodB hr).1 (goodB ht).1,
        c,j,f,n]
      simp
  · intro q _ hn p
    exact same _ _ (conjRoots q hn W (-1) (-1) (by push_cast; linear_combination weq)
      (Or.inr wim)) p
