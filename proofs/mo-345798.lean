import OMAStatements.S_mo_345798

open OMA.S_mo_345798
open scoped TensorProduct

namespace OMAPicard345798

abbrev Scale := ↥(Set.Ioi (0 : ℝ))

noncomputable def boundedRing : Subring (Scale → ℝ → ℝ) where
  carrier := {f | (∀ s, Continuous (f s)) ∧
    (∀ s, f s 0 = f s Real.pi) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, |f s t| ≤ C}
  zero_mem' := by
    refine ⟨fun _ => continuous_const, fun _ => rfl, 0, le_rfl, ?_⟩
    intro s t
    change |(0 : ℝ)| ≤ 0
    simp
  one_mem' := by
    refine ⟨fun _ => continuous_const, fun _ => rfl, 1, zero_le_one, ?_⟩
    intro s t
    change |(1 : ℝ)| ≤ 1
    simp
  add_mem' := by
    intro f g hf hg
    obtain ⟨hf, ef, C, hC, bf⟩ := hf
    obtain ⟨hg, eg, D, hD, bg⟩ := hg
    refine ⟨fun s => (hf s).add (hg s), ?_, C + D, add_nonneg hC hD, ?_⟩
    · intro s
      change f s 0 + g s 0 = f s Real.pi + g s Real.pi
      rw [ef s, eg s]
    · intro s t
      change |f s t + g s t| ≤ C + D
      exact (abs_add_le _ _).trans (add_le_add (bf s t) (bg s t))
  mul_mem' := by
    intro f g hf hg
    obtain ⟨hf, ef, C, hC, bf⟩ := hf
    obtain ⟨hg, eg, D, hD, bg⟩ := hg
    refine ⟨fun s => (hf s).mul (hg s), ?_, C * D, mul_nonneg hC hD, ?_⟩
    · intro s
      change f s 0 * g s 0 = f s Real.pi * g s Real.pi
      rw [ef s, eg s]
    · intro s t
      change |f s t * g s t| ≤ C * D
      rw [abs_mul]
      exact mul_le_mul (bf s t) (bg s t) (abs_nonneg _) hC
  neg_mem' := by
    intro f hf
    obtain ⟨hf, ef, C, hC, bf⟩ := hf
    refine ⟨fun s => (hf s).neg, ?_, C, hC, ?_⟩
    · intro s
      change -f s 0 = -f s Real.pi
      rw [ef s]
    · intro s t
      change |(-f s t)| ≤ C
      simpa only [abs_neg] using bf s t

abbrev B := ↥boundedRing

lemma continuous_slice (f : B) (s : Scale) : Continuous (f.val s) :=
  f.property.1 s

lemma equal_endpoints (f : B) (s : Scale) : f.val s 0 = f.val s Real.pi :=
  f.property.2.1 s

def UniformZero (f : B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
    ∀ s : Scale, s.val ≤ d → ∀ t : ℝ, |f.val s t| ≤ ε

noncomputable def nullIdeal : Ideal B where
  carrier := {f | UniformZero f}
  zero_mem' := by
    change UniformZero (0 : B)
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro s hs t
    change |(0 : ℝ)| ≤ ε
    simpa only [abs_zero] using hε.le
  add_mem' := by
    intro f g hf hg
    change UniformZero f at hf
    change UniformZero g at hg
    change UniformZero (f + g)
    intro ε hε
    obtain ⟨d, hd, hh⟩ := hf (ε / 2) (by linarith)
    obtain ⟨e, he, hk⟩ := hg (ε / 2) (by linarith)
    refine ⟨min d e, lt_min hd he, ?_⟩
    intro s hs t
    change |f.val s t + g.val s t| ≤ ε
    have H := hh s (hs.trans (min_le_left d e)) t
    have K := hk s (hs.trans (min_le_right d e)) t
    exact (abs_add_le _ _).trans ((add_le_add H K).trans (by linarith))
  smul_mem' := by
    intro f g hg
    change UniformZero g at hg
    change UniformZero (f * g)
    obtain ⟨C, hC, bf⟩ := f.property.2.2
    intro ε hε
    have hpos : 0 < C + 1 := by linarith
    have hε' : 0 < ε / (C + 1) := div_pos hε hpos
    obtain ⟨d, hd, hh⟩ := hg (ε / (C + 1)) hε'
    refine ⟨d, hd, ?_⟩
    intro s hs t
    change |f.val s t * g.val s t| ≤ ε
    rw [abs_mul]
    calc
      |f.val s t| * |g.val s t| ≤ C * (ε / (C + 1)) :=
        mul_le_mul (bf s t) (hh s hs t) (abs_nonneg _) hC
      _ ≤ (C + 1) * (ε / (C + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) hε'.le
      _ = ε := by field_simp [ne_of_gt hpos] <;> ring

abbrev Q := B ⧸ nullIdeal

noncomputable abbrev q : B →+* Q := Ideal.Quotient.mk nullIdeal

noncomputable def pointAbs (f : B) : B :=
  ⟨fun s t => |f.val s t|, by
    obtain ⟨C, hC, hf⟩ := f.property.2.2
    refine ⟨fun s => (continuous_slice f s).abs, ?_, C, hC, ?_⟩
    · intro s
      change |f.val s 0| = |f.val s Real.pi|
      rw [equal_endpoints f s]
    · intro s t
      change abs (abs (f.val s t)) ≤ C
      simpa only [abs_abs] using hf s t⟩

lemma clipped_bound {x y d : ℝ} (hd : 0 < d) (h : |x| ≤ y) :
    |x / max y d| ≤ 1 := by
  have hp : 0 < max y d := hd.trans_le (le_max_right y d)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  exact h.trans (le_max_left y d)

noncomputable def clipped (f g : B) (h : ∀ s t, |f.val s t| ≤ g.val s t) : B :=
  ⟨fun s t => f.val s t / max (g.val s t) s.val, by
    refine ⟨?_, ?_, 1, zero_le_one, ?_⟩
    · intro s
      have hs : 0 < s.val := s.property
      exact (continuous_slice f s).div
        ((continuous_slice g s).max continuous_const)
        (fun t => ne_of_gt (hs.trans_le (le_max_right (g.val s t) s.val)))
    · intro s
      change f.val s 0 / max (g.val s 0) s.val =
        f.val s Real.pi / max (g.val s Real.pi) s.val
      rw [equal_endpoints f s, equal_endpoints g s]
    · intro s t
      exact clipped_bound s.property (h s t)⟩

lemma clipped_error {x y d : ℝ} (hd : 0 < d) (h : |x| ≤ y) :
    |y * (x / max y d) - x| ≤ d := by
  have hp : 0 < max y d := hd.trans_le (le_max_right y d)
  have hy : 0 ≤ y := (abs_nonneg x).trans h
  have hdist : |y - max y d| ≤ d := by
    rw [abs_of_nonpos (sub_nonpos.mpr (le_max_left y d))]
    rcases le_total d y with hdy | hyd
    · rw [max_eq_left hdy]
      linarith
    · rw [max_eq_right hyd]
      linarith
  calc
    |y * (x / max y d) - x| = |(x / max y d) * (y - max y d)| := by
      apply congrArg (abs : ℝ → ℝ)
      field_simp [ne_of_gt hp] <;> ring
    _ ≤ 1 * d := by
      rw [abs_mul]
      exact mul_le_mul (clipped_bound hd h) hdist (abs_nonneg _) zero_le_one
    _ = d := one_mul d

lemma q_clipped (f g : B) (h : ∀ s t, |f.val s t| ≤ g.val s t) :
    q (g * clipped f g h) = q f := by
  apply Ideal.Quotient.eq.mpr
  change UniformZero (g * clipped f g h - f)
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro s hs t
  change |g.val s t * (f.val s t / max (g.val s t) s.val) - f.val s t| ≤ ε
  exact (clipped_error s.property (h s t)).trans hs

lemma q_pointAbs (f : B) : ∃ k : Q, k * q f = q (pointAbs f) := by
  let g := pointAbs f
  have hfg : ∀ s t, |f.val s t| ≤ g.val s t := fun _ _ => le_rfl
  have hgg : ∀ s t, |g.val s t| ≤ g.val s t := by
    intro s t
    change abs (abs (f.val s t)) ≤ |f.val s t|
    simpa only [abs_abs] using (le_refl |f.val s t|)
  have hmul : clipped f g hfg * f = g * clipped g g hgg := by
    apply Subtype.ext
    funext s t
    let x := f.val s t
    change x / max |x| s.val * x = |x| * (|x| / max |x| s.val)
    have hx : x * x = |x| * |x| := by
      rcases abs_choice x with h | h <;> rw [h] <;> ring
    calc
      x / max |x| s.val * x = (x * x) / max |x| s.val := by
        simp only [div_eq_mul_inv]
        ring
      _ = (|x| * |x|) / max |x| s.val := by rw [hx]
      _ = |x| * (|x| / max |x| s.val) := by
        simp only [div_eq_mul_inv]
        ring
  refine ⟨q (clipped f g hfg), ?_⟩
  calc
    q (clipped f g hfg) * q f = q (clipped f g hfg * f) := (map_mul q _ _).symm
    _ = q (g * clipped g g hgg) := congrArg (fun z : B => q z) hmul
    _ = q g := q_clipped g g hgg

lemma q_surjective : Function.Surjective q :=
  Ideal.Quotient.mk_surjective

lemma pair_principal (u v : Q) : (Ideal.span ({u, v} : Set Q)).IsPrincipal := by
  obtain ⟨f, rfl⟩ := q_surjective u
  obtain ⟨g, rfl⟩ := q_surjective v
  let h := pointAbs f + pointAbs g
  have hf : ∀ s t, |f.val s t| ≤ h.val s t := by
    intro s t
    change |f.val s t| ≤ |f.val s t| + |g.val s t|
    linarith [abs_nonneg (g.val s t)]
  have hg : ∀ s t, |g.val s t| ≤ h.val s t := by
    intro s t
    change |g.val s t| ≤ |f.val s t| + |g.val s t|
    linarith [abs_nonneg (f.val s t)]
  refine ⟨⟨q h, le_antisymm ?_ ?_⟩⟩
  · rw [Ideal.span_insert, sup_le_iff]
    refine ⟨Ideal.span_singleton_le_span_singleton.mpr ?_,
      Ideal.span_singleton_le_span_singleton.mpr ?_⟩
    · exact ⟨q (clipped f h hf), (q_clipped f h hf).symm.trans (map_mul q _ _)⟩
    · exact ⟨q (clipped g h hg), (q_clipped g h hg).symm.trans (map_mul q _ _)⟩
  · apply Ideal.span_le.mpr
    intro z hz
    have hz' : z = q h := Set.mem_singleton_iff.mp hz
    subst z
    obtain ⟨r, hr⟩ := q_pointAbs f
    obtain ⟨s, hs⟩ := q_pointAbs g
    apply Ideal.mem_span_pair.mpr
    refine ⟨r, s, ?_⟩
    rw [hr, hs]
    exact (map_add q (pointAbs f) (pointAbs g)).symm

lemma quotient_bezout : IsBezout Q :=
  IsBezout.iff_span_pair_isPrincipal.mpr pair_principal

section Projection

variable {A : Type} [CommRing A]

def fixedLine (a b c : A) : Submodule A (A × A) where
  carrier := {x | a * x.1 + b * x.2 = x.1 ∧ b * x.1 + c * x.2 = x.2}
  zero_mem' := by
    change a * 0 + b * 0 = 0 ∧ b * 0 + c * 0 = 0
    simp
  add_mem' := by
    intro x y hx hy
    change a * x.1 + b * x.2 = x.1 ∧ b * x.1 + c * x.2 = x.2 at hx
    change a * y.1 + b * y.2 = y.1 ∧ b * y.1 + c * y.2 = y.2 at hy
    change (a * (x.1 + y.1) + b * (x.2 + y.2) = x.1 + y.1) ∧
      (b * (x.1 + y.1) + c * (x.2 + y.2) = x.2 + y.2)
    constructor
    · linear_combination hx.1 + hy.1
    · linear_combination hx.2 + hy.2
  smul_mem' := by
    intro r x hx
    change a * x.1 + b * x.2 = x.1 ∧ b * x.1 + c * x.2 = x.2 at hx
    change (a * (r * x.1) + b * (r * x.2) = r * x.1) ∧
      (b * (r * x.1) + c * (r * x.2) = r * x.2)
    constructor
    · linear_combination r * hx.1
    · linear_combination r * hx.2

abbrev Line (a b c : A) := ↥(fixedLine a b c)

variable {a b c : A}

lemma fixed_eq (x : Line a b c) :
    a * x.val.1 + b * x.val.2 = x.val.1 ∧
      b * x.val.1 + c * x.val.2 = x.val.2 :=
  x.property

def firstColumn (ht : a + c = 1) (hd : a * c = b * b) : Line a b c :=
  ⟨(a, b), by
    change (a * a + b * b = a) ∧ (b * a + c * b = b)
    constructor
    · rw [← hd, ← mul_add, ht, mul_one]
    · rw [mul_comm c b, ← mul_add, ht, mul_one]⟩

def secondColumn (ht : a + c = 1) (hd : a * c = b * b) : Line a b c :=
  ⟨(b, c), by
    change (a * b + b * c = b) ∧ (b * b + c * c = c)
    constructor
    · rw [mul_comm a b, ← mul_add, ht, mul_one]
    · rw [← hd, ← add_mul, ht, one_mul]⟩

def dot (x y : Line a b c) : A :=
  x.val.1 * y.val.1 + x.val.2 * y.val.2

def dotBilinear : Line a b c →ₗ[A] Line a b c →ₗ[A] A where
  toFun x :=
    { toFun := dot x
      map_add' := by
        intro y z
        change x.val.1 * (y.val.1 + z.val.1) + x.val.2 * (y.val.2 + z.val.2) =
          (x.val.1 * y.val.1 + x.val.2 * y.val.2) +
            (x.val.1 * z.val.1 + x.val.2 * z.val.2)
        ring
      map_smul' := by
        intro r y
        change x.val.1 * (r * y.val.1) + x.val.2 * (r * y.val.2) =
          r * (x.val.1 * y.val.1 + x.val.2 * y.val.2)
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change (x.val.1 + y.val.1) * z.val.1 + (x.val.2 + y.val.2) * z.val.2 =
      (x.val.1 * z.val.1 + x.val.2 * z.val.2) +
        (y.val.1 * z.val.1 + y.val.2 * z.val.2)
    ring
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro y
    change (r * x.val.1) * y.val.1 + (r * x.val.2) * y.val.2 =
      r * (x.val.1 * y.val.1 + x.val.2 * y.val.2)
    ring

lemma line_determinant (hd : a * c = b * b) (x y : Line a b c) :
    x.val.1 * y.val.2 = x.val.2 * y.val.1 := by
  apply sub_eq_zero.mp
  obtain ⟨hx₁, hx₂⟩ := fixed_eq x
  obtain ⟨hy₁, hy₂⟩ := fixed_eq y
  calc
    x.val.1 * y.val.2 - x.val.2 * y.val.1 =
      (a * x.val.1 + b * x.val.2) * (b * y.val.1 + c * y.val.2) -
        (b * x.val.1 + c * x.val.2) * (a * y.val.1 + b * y.val.2) := by
          simp only [hx₁, hx₂, hy₁, hy₂]
    _ = (a * c - b * b) * (x.val.1 * y.val.2 - x.val.2 * y.val.1) := by ring
    _ = 0 := by rw [hd, sub_self, zero_mul]

lemma dot_transfer (hd : a * c = b * b) (x y z : Line a b c) :
    dot x y • z = dot x z • y := by
  have h := line_determinant hd y z
  apply Subtype.ext
  apply Prod.ext
  · change (x.val.1 * y.val.1 + x.val.2 * y.val.2) * z.val.1 =
      (x.val.1 * z.val.1 + x.val.2 * z.val.2) * y.val.1
    linear_combination (-x.val.2) * h
  · change (x.val.1 * y.val.1 + x.val.2 * y.val.2) * z.val.2 =
      (x.val.1 * z.val.1 + x.val.2 * z.val.2) * y.val.2
    linear_combination x.val.1 * h

lemma dot_first (ht : a + c = 1) (hd : a * c = b * b) (x : Line a b c) :
    dot x (firstColumn ht hd) = x.val.1 := by
  change x.val.1 * a + x.val.2 * b = x.val.1
  simpa only [mul_comm x.val.1 a, mul_comm x.val.2 b] using (fixed_eq x).1

lemma dot_second (ht : a + c = 1) (hd : a * c = b * b) (x : Line a b c) :
    dot x (secondColumn ht hd) = x.val.2 := by
  change x.val.1 * b + x.val.2 * c = x.val.2
  simpa only [mul_comm x.val.1 b, mul_comm x.val.2 c] using (fixed_eq x).2

lemma column_expansion (ht : a + c = 1) (hd : a * c = b * b) (x : Line a b c) :
    x.val.1 • firstColumn ht hd + x.val.2 • secondColumn ht hd = x := by
  apply Subtype.ext
  apply Prod.ext
  · change x.val.1 * a + x.val.2 * b = x.val.1
    exact dot_first ht hd x
  · change x.val.1 * b + x.val.2 * c = x.val.2
    exact dot_second ht hd x

lemma column_norm (ht : a + c = 1) (hd : a * c = b * b) :
    dot (firstColumn ht hd) (firstColumn ht hd) +
      dot (secondColumn ht hd) (secondColumn ht hd) = 1 := by
  rw [dot_first ht hd, dot_second ht hd]
  exact ht

set_option maxHeartbeats 2000000 in
noncomputable def lineTensorEquiv (ht : a + c = 1) (hd : a * c = b * b) :
    TensorProduct A (Line a b c) (Line a b c) ≃ₗ[A] A := by
  let e := firstColumn ht hd
  let f := secondColumn ht hd
  let F : TensorProduct A (Line a b c) (Line a b c) →ₗ[A] A :=
    TensorProduct.lift dotBilinear
  let w : TensorProduct A (Line a b c) (Line a b c) := e ⊗ₜ[A] e + f ⊗ₜ[A] f
  let G : A →ₗ[A] TensorProduct A (Line a b c) (Line a b c) :=
    { toFun := fun r => r • w
      map_add' := fun r s => add_smul r s w
      map_smul' := by
        intro r s
        change (r * s) • w = r • (s • w)
        exact mul_smul r s w }
  have hw : F w = 1 := by
    change F (e ⊗ₜ[A] e + f ⊗ₜ[A] f) = 1
    rw [map_add]
    exact column_norm ht hd
  have hGF : G.comp F = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    change dot x y • (e ⊗ₜ[A] e + f ⊗ₜ[A] f) = x ⊗ₜ[A] y
    calc
      _ = e ⊗ₜ[A] (dot x y • e) + f ⊗ₜ[A] (dot x y • f) := by
        simp only [smul_add, TensorProduct.tmul_smul]
      _ = e ⊗ₜ[A] (x.val.1 • y) + f ⊗ₜ[A] (x.val.2 • y) := by
        rw [dot_transfer hd x y e, dot_transfer hd x y f]
        change e ⊗ₜ[A] (dot x (firstColumn ht hd) • y) +
          f ⊗ₜ[A] (dot x (secondColumn ht hd) • y) = _
        rw [dot_first ht hd, dot_second ht hd]
      _ = (x.val.1 • e + x.val.2 • f) ⊗ₜ[A] y := by
        simp only [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      _ = _ := congrArg (fun z => z ⊗ₜ[A] y) (column_expansion ht hd x)
  exact
    { F with
      invFun := G
      left_inv := fun z => LinearMap.congr_fun hGF z
      right_inv := by
        intro r
        change F (r • w) = r
        rw [map_smul, hw]
        exact mul_one r }

lemma norm_inverse_of_free (ht : a + c = 1) (hd : a * c = b * b)
    (E : Line a b c ≃ₗ[A] A) : ∃ x : Line a b c, ∃ r : A, r * dot x x = 1 := by
  let e := firstColumn ht hd
  let f := secondColumn ht hd
  let x := E.symm 1
  let r := E e
  let s := E f
  have hx : E x = 1 := E.apply_symm_apply 1
  have he : r • x = e := by
    apply E.injective
    rw [map_smul, hx]
    change r * 1 = r
    exact mul_one r
  have hf : s • x = f := by
    apply E.injective
    rw [map_smul, hx]
    change s * 1 = s
    exact mul_one s
  refine ⟨x, r * r + s * s, ?_⟩
  calc
    (r * r + s * s) * dot x x = dot (r • x) (r • x) + dot (s • x) (s • x) := by
      change (r * r + s * s) * (x.val.1 * x.val.1 + x.val.2 * x.val.2) =
        ((r * x.val.1) * (r * x.val.1) + (r * x.val.2) * (r * x.val.2)) +
          ((s * x.val.1) * (s * x.val.1) + (s * x.val.2) * (s * x.val.2))
      ring
    _ = 1 := by
      rw [he, hf]
      exact column_norm ht hd

end Projection

noncomputable def coordProduct (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (ef : f 0 = -f Real.pi) (eg : g 0 = -g Real.pi)
    (bf : ∀ t, |f t| ≤ 1) (bg : ∀ t, |g t| ≤ 1) : B :=
  ⟨fun _ t => f t * g t, by
    refine ⟨fun _ => hf.mul hg, ?_, 1, zero_le_one, ?_⟩
    · intro s
      change f 0 * g 0 = f Real.pi * g Real.pi
      rw [ef, eg, neg_mul_neg]
    · intro s t
      change |f t * g t| ≤ 1
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (bf t) (bg t) (abs_nonneg _) zero_le_one⟩

noncomputable def trigA : B :=
  coordProduct Real.cos Real.cos Real.continuous_cos Real.continuous_cos
    (by simp) (by simp) Real.abs_cos_le_one Real.abs_cos_le_one

noncomputable def trigB : B :=
  coordProduct Real.cos Real.sin Real.continuous_cos Real.continuous_sin
    (by simp) (by simp) Real.abs_cos_le_one Real.abs_sin_le_one

noncomputable def trigC : B :=
  coordProduct Real.sin Real.sin Real.continuous_sin Real.continuous_sin
    (by simp) (by simp) Real.abs_sin_le_one Real.abs_sin_le_one

lemma trig_trace : trigA + trigC = 1 := by
  apply Subtype.ext
  funext s t
  change Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1
  simpa only [pow_two, add_comm] using Real.sin_sq_add_cos_sq t

lemma trig_determinant : trigA * trigC = trigB * trigB := by
  apply Subtype.ext
  funext s t
  change (Real.cos t * Real.cos t) * (Real.sin t * Real.sin t) =
    (Real.cos t * Real.sin t) * (Real.cos t * Real.sin t)
  ring

lemma quotient_trace : q trigA + q trigC = 1 := by
  rw [← map_add q, trig_trace, map_one]

lemma quotient_determinant : q trigA * q trigC = q trigB * q trigB := by
  simpa only [map_mul] using congrArg (fun z : B => q z) trig_determinant

lemma projected_zero (p v : B) (s : Scale) :
    ∃ t : ℝ, (trigA * p + trigB * v).val s t = 0 ∧
      (trigB * p + trigC * v).val s t = 0 := by
  let u : ℝ → ℝ := fun t => Real.cos t * p.val s t + Real.sin t * v.val s t
  have hc : Continuous u :=
    (Real.continuous_cos.mul (continuous_slice p s)).add
      (Real.continuous_sin.mul (continuous_slice v s))
  have hend : u Real.pi = -u 0 := by
    simp [u, ← equal_endpoints p s]
  obtain ⟨t, ht⟩ : ∃ t, u t = 0 := by
    rcases le_total (u 0) 0 with hn | hp
    · have hmem : (0 : ℝ) ∈ Set.Icc (u 0) (u Real.pi) :=
        ⟨hn, by rw [hend]; exact neg_nonneg.mpr hn⟩
      obtain ⟨t, htI, ht⟩ := intermediate_value_Icc Real.pi_pos.le hc.continuousOn hmem
      exact ⟨t, ht⟩
    · have hmem : (0 : ℝ) ∈ Set.Icc (u Real.pi) (u 0) :=
        ⟨by rw [hend]; exact neg_nonpos.mpr hp, hp⟩
      obtain ⟨t, htI, ht⟩ := intermediate_value_Icc' Real.pi_pos.le hc.continuousOn hmem
      exact ⟨t, ht⟩
  refine ⟨t, ?_, ?_⟩
  · change (Real.cos t * Real.cos t) * p.val s t +
      (Real.cos t * Real.sin t) * v.val s t = 0
    calc
      _ = Real.cos t * u t := by dsimp [u]; ring
      _ = 0 := by rw [ht, mul_zero]
  · change (Real.cos t * Real.sin t) * p.val s t +
      (Real.sin t * Real.sin t) * v.val s t = 0
    calc
      _ = Real.sin t * u t := by dsimp [u]; ring
      _ = 0 := by rw [ht, mul_zero]

set_option maxHeartbeats 2000000 in
lemma line_not_free : ¬ Nonempty (Line (q trigA) (q trigB) (q trigC) ≃ₗ[Q] Q) := by
  rintro ⟨E⟩
  obtain ⟨x, r, hr⟩ := norm_inverse_of_free quotient_trace quotient_determinant E
  obtain ⟨p, hp⟩ := q_surjective x.val.1
  obtain ⟨v, hv⟩ := q_surjective x.val.2
  obtain ⟨W, hW⟩ := q_surjective r
  let X := trigA * p + trigB * v
  let Y := trigB * p + trigC * v
  have hX : q X = x.val.1 := by
    simpa only [X, map_add, map_mul, hp, hv] using (fixed_eq x).1
  have hY : q Y = x.val.2 := by
    simpa only [Y, map_add, map_mul, hp, hv] using (fixed_eq x).2
  have hnorm : q (X * X + Y * Y) = dot x x := by
    change q (X * X + Y * Y) = x.val.1 * x.val.1 + x.val.2 * x.val.2
    rw [map_add q, map_mul q X X, map_mul q Y Y, hX, hY]
  have hnull : UniformZero (W * (X * X + Y * Y) - 1) := by
    change W * (X * X + Y * Y) - 1 ∈ nullIdeal
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (W * (X * X + Y * Y) - 1) = 0
    rw [map_sub q, map_mul q W, hW, hnorm, map_one q, hr, sub_self]
  obtain ⟨d, hd, h⟩ := hnull (1 / 2) (by norm_num)
  let s : Scale := ⟨d, hd⟩
  obtain ⟨t, htX, htY⟩ := projected_zero p v s
  have hh := h s (show s.val ≤ d from le_rfl) t
  change |W.val s t * (X.val s t * X.val s t + Y.val s t * Y.val s t) - 1| ≤
    (1 / 2 : ℝ) at hh
  change X.val s t = 0 at htX
  change Y.val s t = 0 at htY
  norm_num [htX, htY] at hh

end OMAPicard345798

open OMAPicard345798

theorem OMA.solution : type_of% @OMA.S_mo_345798.main := by
  refine ⟨Q, inferInstance, quotient_bezout,
    Line (q trigA) (q trigB) (q trigC), inferInstance, inferInstance,
    Line (q trigA) (q trigB) (q trigC), inferInstance, inferInstance, ?_, line_not_free⟩
  exact ⟨lineTensorEquiv quotient_trace quotient_determinant⟩
