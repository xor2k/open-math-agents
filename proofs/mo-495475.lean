import OMAStatements.S_mo_495475
import Mathlib

namespace OMA495475
open OMA.S_mo_495475

private theorem sum_eq {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    finSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

section General

variable {A R : Type*} [CommRing A] [CommRing R]
variable {GA : NatGradedRing A} {GR : NatGradedRing R}

private def asHom (φ : GradedRingHom GA GR) : A →+* R where
  toFun := φ.toFun
  map_zero' := φ.map_zero
  map_one' := φ.map_one
  map_add' := φ.map_add
  map_mul' := φ.map_mul

private theorem mem_sum (q : HomogPrime GR) (n : ℕ) (f : ℕ → R)
    (h : ∀ i, i < n → q.mem (f i)) : q.mem (finSum n f) := by
  induction n with
  | zero => exact q.zero_mem
  | succ n ih => exact q.add_mem (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem mem_pow (q : HomogPrime GR) {x : R} (n : ℕ)
    (h : q.mem (x ^ n)) : q.mem x := by
  induction n with
  | zero => exact (q.one_not_mem (by simpa using h)).elim
  | succ n ih =>
    rw [pow_succ] at h
    exact (q.prime h).elim ih id

private theorem point_ext {p q : ProjPoint GR}
    (h : ∀ x, p.ideal.mem x ↔ q.ideal.mem x) : p = q := by
  rcases p with ⟨⟨pm, _, _, _, _, _, _, _⟩, _⟩
  rcases q with ⟨⟨qm, _, _, _, _, _, _, _⟩, _⟩
  have he : pm = qm := funext fun x => propext (h x)
  subst qm
  rfl

private theorem comp_homog (G : NatGradedRing R) (d : ℕ) (a : R) :
    IsHomog G d (G.comp d a) := by
  simp [IsHomog, G.comp_comp]

private theorem map_homog (φ : GradedRingHom GA GR) {d : ℕ} {a : A}
    (ha : IsHomog GA d a) : IsHomog GR d (φ.toFun a) := by
  change GA.comp d a = a at ha
  change GR.comp d (φ.toFun a) = φ.toFun a
  rw [φ.map_comp, ha]

private theorem escape_one (φ : GradedRingHom GA GR) (hgen : GenInDegOne GA)
    (q : HomogPrime GR)
    (H : ∃ d, 1 ≤ d ∧ ∃ f, IsHomog GA d f ∧ ¬ q.mem (φ.toFun f)) :
    ∃ s, IsHomog GA 1 s ∧ ¬ q.mem (φ.toFun s) := by
  by_contra hn
  push Not at hn
  have allmem (x : A) (d : ℕ) (hd : 1 ≤ d) : q.mem (φ.toFun (GA.comp d x)) := by
    induction hgen x generalizing d with
    | @deg0 x hx =>
      change GA.comp 0 x = x at hx
      rw [← hx, GA.comp_comp, if_neg (by omega), φ.map_zero]
      exact q.zero_mem
    | @deg1 x hx =>
      change GA.comp 1 x = x at hx
      rw [← hx, GA.comp_comp]
      split_ifs with h
      · subst d
        rw [hx]
        exact hn x hx
      · rw [φ.map_zero]
        exact q.zero_mem
    | add _ _ ihx ihy =>
      rw [GA.comp_add, φ.map_add]
      exact q.add_mem (ihx d hd) (ihy d hd)
    | @mul x y _ _ ihx ihy =>
      rw [GA.comp_mul]
      change q.mem (asHom φ (finSum (d + 1) _))
      rw [sum_eq, map_sum, ← sum_eq]
      apply mem_sum
      intro i hi
      rw [map_mul]
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · exact q.mul_mem_left _ (by simpa [asHom] using ihy d hd)
      · rw [mul_comm]
        exact q.mul_mem_left _ (ihx i hi')
  obtain ⟨d, hd, f, hf, hnf⟩ := H
  exact hnf (hf ▸ allmem f d hd)

private theorem radical_mem (hrad : RadGenInDegOne GR) (q : HomogPrime GR)
    (h : ∀ s, IsHomog GR 1 s → q.mem s) {d : ℕ} (hd : 1 ≤ d)
    {g : R} (hg : IsHomog GR d g) : q.mem g := by
  obtain ⟨m, _, k, s, c, hs, hsum⟩ := hrad d hd g hg
  apply mem_pow q m
  rw [← hsum]
  apply mem_sum
  intro i hi
  rw [mul_comm]
  exact q.mul_mem_left _ (h _ (hs i hi))

private theorem radical_dom (φ : GradedRingHom GA GR) (hs : SurjOnDeg φ 1)
    (hrad : RadGenInDegOne GR) (q : ProjPoint GR) : InProjDom φ q := by
  obtain ⟨d, hd, g, hg, hn⟩ := q.not_irrelevant
  by_contra h
  apply hn
  apply radical_mem hrad q.ideal _ hd hg
  intro s hsg
  obtain ⟨a, ha, rfl⟩ := hs s hsg
  by_contra hh
  exact h ⟨1, le_rfl, a, ha, hh⟩

private theorem annihilate (φ : GradedRingHom GA GR)
    (hinj : ∀ d, 1 ≤ d → ∀ a : A, IsHomog GA d a → φ.toFun a = 0 → a = 0)
    {z : A} (hz : φ.toFun z = 0) {d : ℕ} (hd : 1 ≤ d) {f : A}
    (hf : IsHomog GA d f) : f * z = 0 := by
  obtain ⟨N, -, hN⟩ := GA.exists_degBound (f * z)
  rw [← hN, sum_eq]
  apply Finset.sum_eq_zero
  intro e _
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have h0 : GA.comp 0 f = 0 := by
      change GA.comp d f = f at hf
      rw [← hf, GA.comp_comp, if_neg (by omega)]
    rw [GA.comp_mul]
    simp [finSum, h0]
  · apply hinj e he _ (comp_homog GA e _)
    rw [← φ.map_comp, φ.map_mul, hz, mul_zero, GR.comp_zero]

private def imagePrime (φ : GradedRingHom GA GR) (hs : Function.Surjective φ.toFun)
    (p : HomogPrime GA)
    (T : ∀ {a b : A}, φ.toFun a = φ.toFun b → p.mem a → p.mem b) : HomogPrime GR where
  mem y := ∃ a, φ.toFun a = y ∧ p.mem a
  zero_mem := ⟨0, φ.map_zero, p.zero_mem⟩
  add_mem := by
    rintro x y ⟨a, ha, ma⟩ ⟨b, hb, mb⟩
    exact ⟨a + b, by rw [φ.map_add, ha, hb], p.add_mem ma mb⟩
  neg_mem := by
    rintro x ⟨a, ha, ma⟩
    exact ⟨-a, (map_neg (asHom φ) a).trans (congrArg Neg.neg ha), p.neg_mem ma⟩
  mul_mem_left := by
    rintro r x ⟨a, ha, ma⟩
    obtain ⟨b, rfl⟩ := hs r
    exact ⟨b * a, by rw [φ.map_mul, ha], p.mul_mem_left b ma⟩
  one_not_mem := by
    rintro ⟨a, ha, ma⟩
    exact p.one_not_mem (T (ha.trans φ.map_one.symm) ma)
  prime := by
    rintro x y ⟨a, ha, ma⟩
    obtain ⟨b, rfl⟩ := hs x
    obtain ⟨c, rfl⟩ := hs y
    rcases p.prime (T (ha.trans (φ.map_mul b c).symm) ma) with h | h
    · exact Or.inl ⟨b, rfl, h⟩
    · exact Or.inr ⟨c, rfl, h⟩
  homog := by
    rintro x ⟨a, ha, ma⟩ d
    exact ⟨GA.comp d a, by rw [← φ.map_comp, ha], p.homog ma d⟩

private theorem lift_point (φ : GradedRingHom GA GR) (hs : Function.Surjective φ.toFun)
    (p : ProjPoint GA) (hk : ∀ a : A, φ.toFun a = 0 → p.ideal.mem a) :
    ∃ (q : ProjPoint GR) (hq : InProjDom φ q), projMap φ q hq = p := by
  have T {a b : A} (h : φ.toFun a = φ.toFun b) (m : p.ideal.mem a) : p.ideal.mem b := by
    have h0 : φ.toFun (b - a) = 0 := by
      change asHom φ (b - a) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr h.symm
    simpa using p.ideal.add_mem (hk _ h0) m
  obtain ⟨d, hd, f, hf, hnf⟩ := p.not_irrelevant
  have hn : ¬ (imagePrime φ hs p.ideal T).mem (φ.toFun f) := by
    rintro ⟨a, h, m⟩
    exact hnf (T h m)
  refine ⟨⟨imagePrime φ hs p.ideal T, d, hd, φ.toFun f, map_homog φ hf, hn⟩,
    ⟨d, hd, f, hf, hn⟩, point_ext fun x => ?_⟩
  exact ⟨fun ⟨a, h, m⟩ => T h m, fun m => ⟨x, rfl, m⟩⟩

end General

section Examples

open Polynomial

private abbrev Poly := Polynomial ℤ

private noncomputable def polyGrade : NatGradedRing Poly where
  comp d p := monomial d (p.coeff d)
  exists_degBound p := by
    refine ⟨p.natDegree + 1, fun d hd => ?_, ?_⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · rw [sum_eq]
      exact (p.as_sum_range' _ (by omega)).symm
  comp_zero _ := by simp
  comp_one d := by
    by_cases h : d = 0
    · subst d
      simp [monomial_zero_left]
    · simp [coeff_one, h]
  comp_add _ _ _ := by simp
  comp_neg _ _ := by simp
  comp_mul d p q := by
    rw [sum_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => p.coeff i * q.coeff j), map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [monomial_mul_monomial, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  comp_comp d e p := by
    by_cases h : d = e
    · subst e
      simp
    · simp [coeff_monomial, h, Ne.symm h]

private theorem linear_coeff_mul (p q : Poly) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j)]
  simp [Finset.sum_range_succ]

private def weight (b : Bool) : ℤ := if b then 1 else 0

private def glue (b : Bool) : Subring (Fin 3 → Poly) where
  carrier := {p |
    (p 1).coeff 0 = (p 0).coeff 0 ∧ (p 2).coeff 0 = (p 0).coeff 0 ∧
    (p 1).coeff 1 = (p 0).coeff 1 ∧ (p 2).coeff 1 = weight b * (p 0).coeff 1}
  zero_mem' := by simp
  one_mem' := by simp [coeff_one]
  add_mem' := by
    rintro p q ⟨p₁, p₂, p₃, p₄⟩ ⟨q₁, q₂, q₃, q₄⟩
    simp [p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, mul_add]
  neg_mem' := by
    rintro p ⟨p₁, p₂, p₃, p₄⟩
    simp [p₁, p₂, p₃, p₄]
  mul_mem' := by
    rintro p q ⟨p₁, p₂, p₃, p₄⟩ ⟨q₁, q₂, q₃, q₄⟩
    simp [linear_coeff_mul, p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄]
    ring

private abbrev Branch (b : Bool) := ↥(glue b)

private def coord {b : Bool} (i : Fin 3) : Branch b →+* Poly where
  toFun p := p.val i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem branch_ext {b : Bool} {p q : Branch b}
    (h : ∀ i, coord i p = coord i q) : p = q :=
  Subtype.ext (funext h)

private noncomputable def branchComp {b : Bool} (d : ℕ) (p : Branch b) : Branch b :=
  ⟨fun i => polyGrade.comp d (coord i p), by
    obtain ⟨p₁, p₂, p₃, p₄⟩ := p.property
    change (monomial d ((p.val 1).coeff d)).coeff 0 = _ ∧ _
    simp only [polyGrade, coord, RingHom.coe_mk, coeff_monomial]
    by_cases h0 : d = 0
    · subst d
      simp [p₁, p₂]
    · by_cases h1 : d = 1
      · subst d
        simp [p₃, p₄]
      · simp [h0, h1]⟩

private noncomputable def branchGrade (b : Bool) : NatGradedRing (Branch b) where
  comp := branchComp
  exists_degBound p := by
    let N := Finset.univ.sup (fun i : Fin 3 => (coord i p).natDegree) + 1
    have hN (i : Fin 3) : (coord i p).natDegree < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin 3 => (coord j p).natDegree) (Finset.mem_univ i))
    refine ⟨N, ?_, ?_⟩
    · intro d hd
      apply branch_ext
      intro i
      change monomial d ((coord i p).coeff d) = 0
      rw [coeff_eq_zero_of_natDegree_lt ((hN i).trans_le hd), map_zero]
    · apply branch_ext
      intro i
      rw [sum_eq, map_sum]
      exact ((coord i p).as_sum_range' _ (hN i)).symm
  comp_zero d := branch_ext fun i => polyGrade.comp_zero d
  comp_one d := by
    apply branch_ext
    intro i
    change polyGrade.comp d (1 : Poly) = coord i (if d = 0 then 1 else 0)
    rw [polyGrade.comp_one]
    split <;> rfl
  comp_add d p q := branch_ext fun i => polyGrade.comp_add d (coord i p) (coord i q)
  comp_neg d p := branch_ext fun i => polyGrade.comp_neg d (coord i p)
  comp_mul d p q := by
    apply branch_ext
    intro i
    rw [sum_eq, map_sum]
    simp only [map_mul]
    rw [← sum_eq]
    exact polyGrade.comp_mul d (coord i p) (coord i q)
  comp_comp d e p := by
    apply branch_ext
    intro i
    change polyGrade.comp d (polyGrade.comp e (coord i p)) =
      coord i (if d = e then branchComp e p else 0)
    rw [polyGrade.comp_comp]
    split <;> rfl

private noncomputable def side (b : Bool) : Poly →+* Poly :=
  if b then RingHom.id _ else C.comp constantCoeff

private theorem side_false (p : Poly) : side false p = C (p.coeff 0) := rfl
private theorem side_true (p : Poly) : side true p = p := rfl

private noncomputable def incl (b : Bool) (p : Poly) : Branch b :=
  ⟨![p, p, side b p], by
    change p.coeff 0 = p.coeff 0 ∧ (side b p).coeff 0 = p.coeff 0 ∧
      p.coeff 1 = p.coeff 1 ∧ (side b p).coeff 1 = weight b * p.coeff 1
    cases b <;> simp only [side_false, side_true, weight, coeff_C] <;> norm_num⟩

@[simp] private theorem coord_incl_zero (b : Bool) (p : Poly) : coord 0 (incl b p) = p := rfl
@[simp] private theorem coord_incl_one (b : Bool) (p : Poly) : coord 1 (incl b p) = p := rfl
@[simp] private theorem coord_incl_two (b : Bool) (p : Poly) :
    coord 2 (incl b p) = side b p := rfl

@[simp] private theorem coord_comp {b : Bool} (i : Fin 3) (d : ℕ) (p : Branch b) :
    coord i ((branchGrade b).comp d p) = polyGrade.comp d (coord i p) := rfl

private theorem side_comp (b : Bool) (d : ℕ) (p : Poly) :
    polyGrade.comp d (side b p) = side b (polyGrade.comp d p) := by
  cases b
  · by_cases h : d = 0
    · subst d
      simp [polyGrade, side_false, monomial_zero_left]
    · simp only [polyGrade, side_false, coeff_C, coeff_monomial, h, if_false, map_zero]
  · rfl

private noncomputable def inclusion (b : Bool) : GradedRingHom polyGrade (branchGrade b) where
  toFun := incl b
  map_zero := by
    apply branch_ext
    intro i
    fin_cases i <;> simp
  map_one := by
    apply branch_ext
    intro i
    fin_cases i <;> simp
  map_add p q := by
    apply branch_ext
    intro i
    fin_cases i <;> simp
  map_mul p q := by
    apply branch_ext
    intro i
    fin_cases i <;> simp
  map_comp d p := by
    apply branch_ext
    intro i
    fin_cases i <;> simp [side_comp]

private theorem homog_monomial (d : ℕ) (z : ℤ) :
    IsHomog polyGrade d (monomial d z) := by
  simp [IsHomog, polyGrade]

private theorem homog_X : IsHomog polyGrade 1 (X : Poly) := by
  rw [← monomial_one_one_eq_X]
  exact homog_monomial 1 1

private theorem poly_generated : GenInDegOne polyGrade := by
  intro p
  have hp (n : ℕ) : InDegOneSubalg polyGrade ((X : Poly) ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact .deg0 (by simp [IsHomog, polyGrade, monomial_zero_left])
    | succ n ih =>
      rw [pow_succ]
      exact .mul ih (.deg1 homog_X)
  have hm (n : ℕ) : InDegOneSubalg polyGrade (monomial n (p.coeff n)) := by
    rw [← C_mul_X_pow_eq_monomial]
    exact .mul (.deg0 (by simpa only [monomial_zero_left] using homog_monomial 0 (p.coeff n))) (hp n)
  have hs (n : ℕ) : InDegOneSubalg polyGrade (finSum n fun i => monomial i (p.coeff i)) := by
    induction n with
    | zero => exact .deg0 (polyGrade.comp_zero 0)
    | succ n ih => exact .add ih (hm n)
  have h := hs (p.natDegree + 1)
  rwa [sum_eq, ← p.as_sum_range' _ (by omega)] at h

private theorem low_bij (b : Bool) {d : ℕ} (hd : d ≤ 1) :
    BijOnDeg (inclusion b) d := by
  constructor
  · intro p hp
    change (branchGrade b).comp d p = p at hp
    have hc (i : Fin 3) : monomial d ((coord i p).coeff d) = coord i p :=
      congrArg (coord i) hp
    refine ⟨coord 0 p, hc 0, branch_ext fun i => ?_⟩
    change coord i (incl b (coord 0 p)) = coord i p
    have ⟨p₁, p₂, p₃, p₄⟩ := p.property
    have h01 : (coord 1 p).coeff d = (coord 0 p).coeff d := by
      interval_cases d
      · exact p₁
      · exact p₃
    fin_cases i
    · rfl
    · change coord 1 (incl b (coord 0 p)) = coord 1 p
      rw [coord_incl_one, ← hc 0, ← hc 1, h01]
    · change coord 2 (incl b (coord 0 p)) = coord 2 p
      rw [coord_incl_two, ← hc 0, ← hc 2,
        show monomial d ((coord 0 p).coeff d) = polyGrade.comp d (coord 0 p) from rfl, ← side_comp]
      change monomial d ((side b (coord 0 p)).coeff d) = monomial d ((coord 2 p).coeff d)
      congr 1
      interval_cases d
      · cases b
        · rw [side_false, coeff_C, if_pos rfl]
          exact p₂.symm
        · exact p₂.symm
      · cases b
        · rw [side_false, coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0)]
          exact (p₄.trans (zero_mul _)).symm
        · exact ((show (coord 2 p).coeff 1 = 1 * (coord 0 p).coeff 1 from p₄).trans (one_mul _)).symm
  · intro p q _ _ h
    exact congrArg (coord 0) h

private noncomputable def spike (b : Bool) : Branch b :=
  ⟨![0, monomial 2 1, 0], by
    change (monomial 2 (1 : ℤ)).coeff 0 = 0 ∧ (0 : Poly).coeff 0 = 0 ∧
      (monomial 2 (1 : ℤ)).coeff 1 = 0 ∧ (0 : Poly).coeff 1 = weight b * 0
    simp [coeff_monomial]⟩

private noncomputable def lastSpike : Branch false :=
  ⟨![0, 0, monomial 2 1], by
    change (0 : Poly).coeff 0 = 0 ∧ (monomial 2 (1 : ℤ)).coeff 0 = 0 ∧
      (0 : Poly).coeff 1 = 0 ∧ (monomial 2 (1 : ℤ)).coeff 1 = weight false * 0
    simp [coeff_monomial]⟩

private theorem spike_homog (b : Bool) : IsHomog (branchGrade b) 2 (spike b) := by
  apply branch_ext
  intro i
  fin_cases i
  · exact polyGrade.comp_zero 2
  · exact homog_monomial 2 1
  · exact polyGrade.comp_zero 2

private theorem lastSpike_homog : IsHomog (branchGrade false) 2 lastSpike := by
  apply branch_ext
  intro i
  fin_cases i
  · exact polyGrade.comp_zero 2
  · exact polyGrade.comp_zero 2
  · exact homog_monomial 2 1

private theorem mono_ne_zero : (monomial 2 (1 : ℤ) : Poly) ≠ 0 := by
  intro h
  have hh := congrArg (fun p : Poly => p.coeff 2) h
  simp at hh

private def coordPrime (b : Bool) (i : Fin 3) : HomogPrime (branchGrade b) where
  mem p := coord i p = 0
  zero_mem := map_zero _
  add_mem := fun hp hq => by rw [map_add, hp, hq, add_zero]
  neg_mem := fun hp => by rw [map_neg, hp, neg_zero]
  mul_mem_left := fun q _ hp => by rw [map_mul, hp, mul_zero]
  one_not_mem := by rw [map_one]; exact one_ne_zero
  prime := fun h => by rw [map_mul, mul_eq_zero] at h; exact h
  homog := fun h d => by rw [coord_comp, h, polyGrade.comp_zero]

private theorem missed_point :
    ∃ q : ProjPoint (branchGrade false), ¬ InProjDom (inclusion false) q := by
  let q : ProjPoint (branchGrade false) :=
    ⟨coordPrime false 2, 2, by decide, lastSpike, lastSpike_homog, mono_ne_zero⟩
  refine ⟨q, ?_⟩
  rintro ⟨d, hd, p, hp, hn⟩
  apply hn
  change side false p = 0
  change monomial d (p.coeff d) = p at hp
  have hc : p.coeff 0 = 0 := by
    rw [← hp, coeff_monomial, if_neg (by omega)]
  rw [side_false, hc, map_zero]

private theorem chart_failure (b : Bool) : ¬ IsLocSurj (inclusion b) 1 (X : Poly) := by
  intro h
  obtain ⟨j, m, a, _, he⟩ := h 2 (spike b) (spike_homog b)
  have he₀ := congrArg (coord 0) he
  have he₁ := congrArg (coord 1) he
  rw [map_mul, map_pow, map_sub, map_mul, map_pow, map_mul, map_pow, map_zero] at he₀ he₁
  change X ^ m * (X ^ (2 : ℕ) * a - X ^ j * 0) = 0 at he₀
  change X ^ m * (X ^ (2 : ℕ) * a - X ^ j * monomial 2 1) = 0 at he₁
  have ha : a = 0 := by
    simpa [mul_eq_zero, pow_ne_zero _ (X_ne_zero (R := ℤ))] using he₀
  simp [ha] at he₁

private theorem branch_radical : RadGenInDegOne (branchGrade true) := by
  intro d hd p hp
  rcases Nat.eq_or_lt_of_le hd with rfl | hd'
  · refine ⟨1, le_rfl, 1, fun _ => p, fun _ => 1, fun _ _ => hp, ?_⟩
    simp [finSum]
  · have hc (i : Fin 3) : monomial d ((coord i p).coeff d) = coord i p :=
      congrArg (coord i) hp
    let c : Branch true := ⟨fun i => monomial (2 * d - 1) (((coord i p).coeff d) ^ 2), by
      change ((monomial _ _ : Poly).coeff 0 = (monomial _ _ : Poly).coeff 0) ∧ _
      have h0 : 2 * d - 1 ≠ 0 := by omega
      have h1 : 2 * d - 1 ≠ 1 := by omega
      simp [coeff_monomial, h0, h1]⟩
    refine ⟨2, by decide, 1, fun _ => incl true X, fun _ => c,
      fun _ _ => map_homog (inclusion true) homog_X, ?_⟩
    simp only [finSum, zero_add]
    apply branch_ext
    intro i
    rw [map_mul, map_pow]
    have hi : coord i (incl true X) = X := by
      fin_cases i <;> simp [side_true]
    rw [hi]
    change X * monomial (2 * d - 1) (((coord i p).coeff d) ^ 2) = coord i p ^ 2
    conv_rhs => rw [← hc i, pow_two, monomial_mul_monomial]
    rw [← monomial_one_one_eq_X, monomial_mul_monomial, one_mul, pow_two,
      show 1 + (2 * d - 1) = d + d by omega]

private theorem repeated_point :
    ∃ (q₀ q₁ : ProjPoint (branchGrade true))
      (h₀ : InProjDom (inclusion true) q₀) (h₁ : InProjDom (inclusion true) q₁),
      q₀ ≠ q₁ ∧ projMap (inclusion true) q₀ h₀ = projMap (inclusion true) q₁ h₁ := by
  let q₀ : ProjPoint (branchGrade true) :=
    ⟨coordPrime true 0, 1, le_rfl, incl true X, map_homog (inclusion true) homog_X,
      X_ne_zero⟩
  let q₁ : ProjPoint (branchGrade true) :=
    ⟨coordPrime true 1, 1, le_rfl, incl true X, map_homog (inclusion true) homog_X,
      X_ne_zero⟩
  refine ⟨q₀, q₁, ⟨1, le_rfl, X, homog_X, X_ne_zero⟩,
    ⟨1, le_rfl, X, homog_X, X_ne_zero⟩, ?_, ?_⟩
  · intro h
    have hm : q₀.ideal.mem (spike true) := rfl
    have hm' : q₁.ideal.mem (spike true) := h ▸ hm
    exact mono_ne_zero hm'
  · exact point_ext fun p => Iff.rfl

end Examples

end OMA495475

open OMA495475 OMA.S_mo_495475 in
theorem OMA.solution : type_of% @OMA.S_mo_495475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X A R _ _ GA GR φ E hgen hs
    refine ⟨fun q => ⟨escape_one φ hgen q.ideal, fun ⟨s, h, hn⟩ => ⟨1, le_rfl, s, h, hn⟩⟩,
      fun x h s h' => h 1 le_rfl s h', ?_, ?_⟩
    · rintro x ⟨s, h, hn⟩
      obtain ⟨a, ha, rfl⟩ := hs s h
      exact ⟨⟨1, le_rfl, φ.toFun a, h, hn⟩, ⟨1, le_rfl, a, ha, hn⟩,
        ⟨1, le_rfl, a, ha, hn⟩, rfl⟩
    · intro x
      constructor
      · rintro ⟨s, h, hn⟩
        obtain ⟨a, ha, rfl⟩ := hs s h
        exact ⟨⟨1, le_rfl, φ.toFun a, h, hn⟩, ⟨1, le_rfl, a, ha, hn⟩⟩
      · rintro ⟨_, hdom⟩
        obtain ⟨s, h, hn⟩ := escape_one φ hgen (E.vanish x) hdom
        exact ⟨φ.toFun s, map_homog φ h, hn⟩
  · intro X A R _ _ GA GR φ E hs hrad
    exact ⟨radical_dom φ hs hrad, fun x =>
      ⟨fun h s hs' => h 1 le_rfl s hs', fun h _ hd _ hg => radical_mem hrad (E.vanish x) h hd hg⟩⟩
  · intro A R _ _ GA GR φ hs
    have lift {d : ℕ} {b : R} (hb : IsHomog GR d b) :
        ∃ a, IsHomog GA d a ∧ φ.toFun a = b := by
      obtain ⟨a, rfl⟩ := hs b
      exact ⟨GA.comp d a, comp_homog GA d a, (φ.map_comp d a).symm.trans hb⟩
    have loc (d : ℕ) (f : A) : IsLocSurj φ d f := by
      intro k b hb
      obtain ⟨a, ha, h⟩ := lift hb
      exact ⟨k, 0, a, ha, by rw [h, sub_self, mul_zero]⟩
    refine ⟨?_, ?_, ?_, fun d _ f _ => loc d f, ?_⟩
    · intro q
      obtain ⟨d, hd, f, hf, hn⟩ := q.not_irrelevant
      obtain ⟨a, ha, rfl⟩ := lift hf
      exact ⟨d, hd, a, ha, hn⟩
    · intro q₁ q₂ h₁ h₂ h
      apply point_ext
      intro y
      obtain ⟨a, rfl⟩ := hs y
      exact iff_of_eq (congrArg (fun p : ProjPoint GA => p.ideal.mem a) h)
    · intro p
      refine ⟨?_, lift_point φ hs p⟩
      rintro ⟨q, hq, rfl⟩ a ha
      change q.ideal.mem (φ.toFun a)
      rw [ha]
      exact q.ideal.zero_mem
    · intro hinj
      refine ⟨fun p => lift_point φ hs p ?_, fun d hd f hf => ⟨loc d f, ?_⟩⟩
      · intro a ha
        obtain ⟨d, hd, f, hf, hn⟩ := p.not_irrelevant
        have h : p.ideal.mem (f * a) := by
          rw [annihilate φ hinj ha hd hf]
          exact p.ideal.zero_mem
        exact (p.ideal.prime h).resolve_left hn
      · rintro j₁ j₂ a₁ a₂ - - ⟨m, hm⟩
        refine ⟨m + 1, ?_⟩
        have hz : asHom φ (f ^ m * (f ^ j₂ * a₁ - f ^ j₁ * a₂)) = 0 := by
          simp only [map_mul, map_sub, map_pow]
          exact hm
        rw [pow_succ', mul_assoc]
        exact annihilate φ hinj hz hd hf
  · exact ⟨Poly, Branch false, inferInstance, inferInstance, polyGrade, branchGrade false,
      inclusion false, poly_generated, low_bij false (by decide), low_bij false (by decide),
      missed_point, Polynomial.X, homog_X, chart_failure false⟩
  · exact ⟨Poly, Branch true, inferInstance, inferInstance, polyGrade, branchGrade true,
      inclusion true, poly_generated, branch_radical, low_bij true (by decide),
      low_bij true (by decide), radical_dom (inclusion true) (low_bij true (by decide)).1
        branch_radical, repeated_point, Polynomial.X, homog_X, chart_failure true⟩
