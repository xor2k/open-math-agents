import OMAStatements.S_mo_448404

/-!
The triangular algebra with diagonal fields \(\mathbb C,\mathbb R\) and off-diagonal bimodule
\(\mathbb C\) has finite representation type. Its first column is a projective
indecomposable with two disjoint copies of the simple at the real vertex.

For an arbitrary module, the diagonal idempotents give a complex source space and a real sink
space, with the off-diagonal action determined by a real-linear map between them. If the source
space is nonzero, a projection onto a complex line preserving the kernel of that map splits
off a cyclic module. The kernel of the resulting cyclic presentation determines one of three
models. A module supported at the sink is a direct sum of real-vertex simples.
-/

namespace OMA.Mo448404

open S_mo_448404
open LinearMap Submodule

noncomputable section

private def triangular : Subalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {m | m 0 1 = 0 ∧ (m 1 1).im = 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by simp [ha, hb], by simp [Complex.add_im, ha', hb']⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb],
      by simp [Matrix.mul_apply, Fin.sum_univ_two, hb, Complex.mul_im, ha', hb']⟩
  algebraMap_mem' := by
    intro r
    simp [Algebra.algebraMap_eq_smul_one]

private abbrev A := triangular

private def mat (a b : ℂ) (c : ℝ) : A :=
  ⟨!![a, 0; b, (c : ℂ)], by
    change (!![a, 0; b, (c : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧
      ((!![a, 0; b, (c : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) 1 1).im = 0
    simp⟩

private def a₀ (a : A) : ℂ := a.val 0 0
private def a₁ (a : A) : ℂ := a.val 1 0
private def a₂ (a : A) : ℝ := (a.val 1 1).re

@[simp] private lemma a₀_mat (a b : ℂ) (c : ℝ) : a₀ (mat a b c) = a := rfl
@[simp] private lemma a₁_mat (a b : ℂ) (c : ℝ) : a₁ (mat a b c) = b := rfl
@[simp] private lemma a₂_mat (a b : ℂ) (c : ℝ) : a₂ (mat a b c) = c := rfl

@[simp] private lemma mat_eta (a : A) : mat (a₀ a) (a₁ a) (a₂ a) = a := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact a.property.1.symm
  · rfl
  · exact Complex.ext rfl a.property.2.symm

@[simp] private lemma mat_zero : mat 0 0 0 = 0 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

@[simp] private lemma mat_one : mat 1 0 1 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

@[simp] private lemma mat_add (a b d e : ℂ) (c f : ℝ) :
    mat a b c + mat d e f = mat (a + d) (b + e) (c + f) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

@[simp] private lemma mat_mul (a b d e : ℂ) (c f : ℝ) :
    mat a b c * mat d e f = mat (a * d) (b * d + (c : ℂ) * e) (c * f) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

private lemma mat_algebraMap (r : ℝ) : algebraMap ℝ A r = mat r 0 r := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, Algebra.algebraMap_eq_smul_one]

private abbrev d (a : ℂ) := mat a 0 0
private abbrev b (a : ℂ) := mat 0 a 0
private abbrev s (r : ℝ) := mat 0 0 r
private abbrev e := d 1
private abbrev q := s 1

private lemma e_add_q : e + q = 1 := by simp

private lemma mat_decomp (a : A) : d (a₀ a) + b (a₁ a) + s (a₂ a) = a := by simp

private lemma d_real (r : ℝ) : d (r : ℂ) = algebraMap ℝ A r * e := by
  simp [mat_algebraMap]

private lemma s_real (r : ℝ) : s r = algebraMap ℝ A r * q := by
  simp [mat_algebraMap]

variable {N : Type} [AddCommGroup N] [Module A N]

/-- For an idempotent `p`, this is the left ideal `A p`. -/
private def fixed (p : A) : Submodule A A where
  carrier := {a | a * p = a}
  zero_mem' := zero_mul _
  add_mem' := by
    intro a b ha hb
    change (a + b) * p = a + b
    rw [add_mul, ha, hb]
  smul_mem' := by
    intro r a ha
    change (r * a) * p = r * a
    rw [mul_assoc, ha]

private instance fixed_addCommGroup (p : A) : AddCommGroup (fixed p) :=
  Submodule.addCommGroup (fixed p)

private instance fixed_module (p : A) : Module A (fixed p) :=
  Submodule.module (fixed p)

private abbrev P := fixed e
private abbrev Q := fixed q

private lemma fixed_eq {p : A} (a : fixed p) : a.val * p = a.val := a.property

private def orb {p : A} (x : N) : fixed p →ₗ[A] N where
  toFun := fun a => a.val • x
  map_add' := by intro a b; exact add_smul a.val b.val x
  map_smul' := by intro a b; exact mul_smul a b.val x

@[simp] private lemma orb_apply {p : A} (x : N) (a : fixed p) : orb x a = a.val • x := rfl

private def pe : P := ⟨e, by change e * e = e; simp⟩
private def qq : Q := ⟨q, by change q * q = q; simp⟩

private lemma univ_pe (a : P) : a.val • pe = a := Subtype.ext (fixed_eq a)
private lemma univ_qq (a : Q) : a.val • qq = a := Subtype.ext (fixed_eq a)

private lemma pe_ne : pe ≠ 0 := by
  intro h
  have hh := congrArg (fun x : P => a₀ x.val) h
  change (1 : ℂ) = a₀ 0 at hh
  rw [← mat_zero, a₀_mat] at hh
  exact one_ne_zero hh

private lemma qq_ne : qq ≠ 0 := by
  intro h
  have hh := congrArg (fun x : Q => a₂ x.val) h
  change (1 : ℝ) = a₂ 0 at hh
  rw [← mat_zero, a₂_mat] at hh
  exact one_ne_zero hh

private def col (a b : ℂ) : P := ⟨mat a b 0, by
  change mat a b 0 * e = mat a b 0
  simp⟩

private lemma col_eta (x : P) : col (a₀ x.val) (a₁ x.val) = x := by
  apply Subtype.ext
  change mat (a₀ x.val) (a₁ x.val) 0 = x.val
  have h := fixed_eq x
  conv at h => lhs; lhs; rw [← mat_eta x.val]
  simpa only [mat_mul, mul_one, Complex.ofReal_zero, zero_mul, add_zero, mul_zero] using h

private lemma sink_eta (x : Q) : s (a₂ x.val) = x.val := by
  have h := fixed_eq x
  conv at h => lhs; lhs; rw [← mat_eta x.val]
  simpa only [mat_mul, mul_zero, zero_mul, Complex.ofReal_zero, add_zero, mul_one] using h

private lemma pe_smul (x : P) : (e • x : P).val = d (a₀ x.val) := by
  rw [← col_eta x]
  change e * mat (a₀ x.val) (a₁ x.val) 0 = d (a₀ x.val)
  simp

private def sinkMap (z : ℂ) : Q →ₗ[A] P := orb (col 0 z)

private lemma sinkMap_val (z : ℂ) (x : Q) :
    (sinkMap z x).val = b ((a₂ x.val : ℂ) * z) := by
  change x.val * b z = _
  rw [← sink_eta x]
  simp

private lemma sinkMap_injective {z : ℂ} (hz : z ≠ 0) : Function.Injective (sinkMap z) := by
  intro x y h
  have hh := congrArg (fun u : P => a₁ u.val) h
  simp only [sinkMap_val, a₁_mat] at hh
  apply Subtype.ext
  rw [← sink_eta x, ← sink_eta y]
  rw [mul_left_inj' hz, Complex.ofReal_inj] at hh
  rw [hh]

private def line (z : ℂ) : Submodule A P := LinearMap.range (sinkMap z)

private lemma mem_line (z : ℂ) (x : P) :
    x ∈ line z ↔ ∃ r : ℝ, x = col 0 ((r : ℂ) * z) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨a₂ y.val, Subtype.ext (sinkMap_val z y)⟩
  · rintro ⟨r, rfl⟩
    let y : Q := ⟨s r, by change s r * q = s r; simp⟩
    exact ⟨y, Subtype.ext (sinkMap_val z y)⟩

private lemma lines_disjoint : line 1 ⊓ line Complex.I = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨r, hr⟩ := (mem_line 1 x).mp hx.1
  obtain ⟨t, ht⟩ := (mem_line Complex.I x).mp hx.2
  have h := congrArg (fun u : P => a₁ u.val) (hr.symm.trans ht)
  change (r : ℂ) * 1 = (t : ℂ) * Complex.I at h
  have hr0 : r = 0 := by simpa [Complex.mul_re] using congrArg Complex.re h
  rw [hr, hr0]
  exact Subtype.ext (by change mat 0 (↑(0 : ℝ) * 1) 0 = 0; simp)

private lemma indecomp_of_idempotents (hN : Nontrivial N)
    (h : ∀ f : Module.End A N, IsIdempotentElem f → f = 0 ∨ f = 1) :
    IsIndecomposable A N := by
  refine ⟨hN, fun U V huv => ?_⟩
  let f := U.projection V huv
  rcases h f (Submodule.isIdempotentElem_projection huv) with he | he
  · left
    rw [← Submodule.range_projection huv, show U.projection V huv = 0 from he, range_zero]
  · right
    rw [← Submodule.ker_projection huv, show U.projection V huv = LinearMap.id from he, ker_id]

private lemma proj_eq_top (hN : IsIndecomposable A N) (U : Submodule A N)
    (hU : U ≠ ⊥) {f : Module.End A N} (hf : IsProj U f) : U = ⊤ := by
  rcases hN.2 U (ker f) hf.isCompl with h | h
  · exact (hU h).elim
  · have hh := hf.isCompl.sup_eq_top
    simpa [h] using hh

private lemma indecomp_equiv {T : Type} [AddCommGroup T] [Module A T]
    (f : N ≃ₗ[A] T) (hN : IsIndecomposable A N) : IsIndecomposable A T := by
  have := hN.1
  refine ⟨f.injective.nontrivial, fun U V huv => ?_⟩
  let E := Submodule.orderIsoMapComap f
  have h := hN.2 (E.symm U) (E.symm V) ((OrderIso.isCompl_iff E.symm).mp huv)
  rcases h with h | h
  · left
    simpa only [OrderIso.apply_symm_apply, OrderIso.map_bot] using congrArg E h
  · right
    simpa only [OrderIso.apply_symm_apply, OrderIso.map_bot] using congrArg E h

private lemma end_formula (f : Module.End A P) (x : P) :
    (f x).val = x.val * d (a₀ (f pe).val) := by
  have hpe : e • pe = pe := univ_pe pe
  have hfix : (e • f pe : P) = f pe := by rw [← map_smul, hpe]
  have hv : (f pe).val = d (a₀ (f pe).val) :=
    (congrArg Subtype.val hfix).symm.trans (pe_smul _)
  have h : f x = x.val • f pe := by rw [← map_smul, univ_pe]
  exact (congrArg Subtype.val h).trans (congrArg (fun a : A => x.val * a) hv)

private lemma end_zero_or_injective (f : Module.End A P) : f = 0 ∨ Function.Injective f := by
  let z := a₀ (f pe).val
  by_cases hz : z = 0
  · left
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [end_formula, show a₀ (f pe).val = 0 from hz]
    change x.val * mat 0 0 0 = 0
    simp
  · right
    intro x y he
    have hh := congrArg Subtype.val he
    have hh := (end_formula f x).symm.trans (hh.trans (end_formula f y))
    change x.val * d z = y.val * d z at hh
    have hi := congrArg (fun a : A => a * d z⁻¹) hh
    have hmul : d z * d z⁻¹ = e := by simp [hz]
    apply Subtype.ext
    simpa only [mul_assoc, hmul, fixed_eq] using hi

private lemma indecomp_P : IsIndecomposable A P := by
  apply indecomp_of_idempotents ⟨⟨pe, 0, pe_ne⟩⟩
  intro f hf
  rcases end_zero_or_injective f with h | h
  · exact Or.inl h
  · right
    apply LinearMap.ext
    intro x
    exact h (DFunLike.congr_fun hf.eq x)

private lemma indecomp_Q : IsIndecomposable A Q := by
  refine ⟨⟨⟨qq, 0, qq_ne⟩⟩, ?_⟩
  suffices hh : ∀ U : Submodule A Q, U ≠ ⊥ → U = ⊤ by
    intro U V huv
    by_cases h : U = ⊥
    · exact Or.inl h
    · exact Or.inr (by simpa [hh U h] using huv.inf_eq_bot)
  intro U hU
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hU
  have hr : a₂ x.val ≠ 0 := by
    intro h
    apply hx0
    apply Subtype.ext
    rw [← sink_eta x, h]
    change mat 0 0 0 = 0
    exact mat_zero
  have hq : qq ∈ U := by
    convert U.smul_mem (s (a₂ x.val)⁻¹) hx using 1
    apply Subtype.ext
    change q = s (a₂ x.val)⁻¹ * x.val
    rw [← sink_eta x]
    simp [hr]
  exact eq_top_iff.mpr (fun x _ => by simpa only [univ_qq] using U.smul_mem x.val hq)

private lemma indecomp_line {z : ℂ} (hz : z ≠ 0) : IsIndecomposable A (line z) :=
  indecomp_equiv (LinearEquiv.ofInjective (sinkMap z) (sinkMap_injective hz)) indecomp_Q

private lemma ext_P (C : Submodule A P) : Ext1Vanishes A P C := by
  intro E _ _ i p _ hp _
  obtain ⟨y, hy⟩ := hp pe
  refine ⟨orb (e • y), ?_⟩
  apply LinearMap.ext
  intro x
  change p (x.val • e • y) = x
  rw [map_smul, map_smul, hy]
  change x.val • (pe.val • pe) = x
  rw [univ_pe pe, univ_pe]

private lemma end_conditions (f : Module.End A P) :
    (line 1).map f ⊓ (line Complex.I).map f = ⊥ ∧
    (IsNilpotent f → (line 1).map f = ⊥ ∧ (line Complex.I).map f = ⊥) := by
  rcases end_zero_or_injective f with rfl | hf
  · simp only [Submodule.map_zero, inf_idem, and_self, implies_true]
  constructor
  · rw [← Submodule.map_inf f hf, lines_disjoint, Submodule.map_bot]
  · rintro ⟨n, hn⟩
    exfalso
    have hinj (m : ℕ) : Function.Injective (fun x : P => (f ^ m) x) := by
      induction m with
      | zero => exact fun _ _ h => h
      | succ n ih =>
        rw [pow_succ']
        exact hf.comp ih
    have hi := hinj n
    rw [hn] at hi
    exact pe_ne (hi (by simp))

@[simp] private lemma d_mul (z w : ℂ) : d z * d w = d (z * w) := by simp
@[simp] private lemma b_mul_d (z w : ℂ) : b z * d w = b (z * w) := by simp
@[simp] private lemma d_mul_b (z w : ℂ) : d z * b w = 0 := by simp
@[simp] private lemma d_mul_s (z : ℂ) (r : ℝ) : d z * s r = 0 := by simp
@[simp] private lemma s_mul_d (r : ℝ) (z : ℂ) : s r * d z = 0 := by simp
@[simp] private lemma b_mul_b (z w : ℂ) : b z * b w = 0 := by simp
@[simp] private lemma s_mul_b (r : ℝ) (z : ℂ) : s r * b z = b (r * z) := by simp
@[simp] private lemma q_mul_s (r : ℝ) : q * s r = s r := by simp

private lemma q_smul_eq_sub (x : N) : q • x = x - e • x := by
  apply eq_sub_of_add_eq
  rw [← add_smul, add_comm q e, e_add_q, one_smul]

private lemma d_add (z w : ℂ) : d (z + w) = d z + d w := by simp

private lemma col_smul (z w : ℂ) (x : N) : (col z w).val • x = d z • x + b w • x := by
  rw [← add_smul]
  change mat z w 0 • x = (d z + b w) • x
  simp

private lemma d_expand (z : ℂ) :
    d z = algebraMap ℝ A z.re * e + algebraMap ℝ A z.im * d Complex.I := by
  simpa only [mat_algebraMap, mat_mul, zero_mul, mul_zero, add_zero, zero_add, mul_one, mat_add]
    using congrArg d (Complex.re_add_im z).symm

section RealModule

variable [Module ℝ N] [IsScalarTower ℝ A N]

private abbrev act (a : A) : N →ₗ[ℝ] N := Algebra.lsmul ℝ ℝ N a

private lemma source_expand (z : ℂ) (x : N) :
    d z • x = z.re • (e • x) + z.im • (d Complex.I • x) := by
  rw [d_expand, add_smul, mul_smul, mul_smul, algebraMap_smul A, algebraMap_smul A]

private lemma scalar_sink (r : ℝ) (x : N) : s r • x = r • (q • x) := by
  rw [s_real, mul_smul, algebraMap_smul A]

private def sourceOrbit (x : N) : ℂ →ₗ[ℝ] N where
  toFun := fun z => d z • x
  map_add' := by intro z w; rw [d_add, add_smul]
  map_smul' := by
    intro r z
    change d ((r : ℂ) * z) • x = r • (d z • x)
    have h : d ((r : ℂ) * z) = algebraMap ℝ A r * d z := by simp [mat_algebraMap]
    rw [h, mul_smul, algebraMap_smul A]

@[simp] private lemma sourceOrbit_apply (x : N) (z : ℂ) :
    sourceOrbit x z = d z • x := rfl

private lemma sourceOrbit_injective {x : N} (hx : x ≠ 0) (he : e • x = x) :
    Function.Injective (sourceOrbit x) := by
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro z hz
  change d z • x = 0 at hz
  rw [Submodule.mem_bot]
  by_contra hn
  have h := congrArg (fun y : N => d z⁻¹ • y) hz
  change d z⁻¹ • (d z • x) = d z⁻¹ • (0 : N) at h
  rw [← mul_smul, d_mul, inv_mul_cancel₀ hn, he, smul_zero] at h
  exact hx h

/-- Recover a complex-linear functional on the source from its real part. -/
private def coord (r : N →ₗ[ℝ] ℝ) : N →ₗ[ℝ] ℂ :=
  Complex.ofRealCLM.toLinearMap.comp (r.comp (act e)) -
    (LinearMap.mulRight ℝ Complex.I).comp
      (Complex.ofRealCLM.toLinearMap.comp (r.comp (act (d Complex.I))))

private lemma coord_apply (r : N →ₗ[ℝ] ℝ) (x : N) :
    coord r x = (r (e • x) : ℂ) - (r (d Complex.I • x) : ℂ) * Complex.I := rfl

private lemma coord_d (r : N →ₗ[ℝ] ℝ) (z : ℂ) (x : N) :
    coord r (d z • x) = z * coord r x := by
  simp only [coord_apply, ← mul_smul, d_mul, one_mul]
  rw [source_expand z x, source_expand (Complex.I * z) x]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.I_mul, sub_eq_add_neg]

private lemma coord_b (r : N →ₗ[ℝ] ℝ) (z : ℂ) (x : N) :
    coord r (b z • x) = 0 := by
  simp [coord_apply, ← mul_smul]

private lemma coord_s (r : N →ₗ[ℝ] ℝ) (t : ℝ) (x : N) :
    coord r (s t • x) = 0 := by
  simp [coord_apply, ← mul_smul]

private def W : Submodule ℝ N := LinearMap.range (act e) ⊓ LinearMap.ker (act (b 1))

private lemma mem_W (x : N) : x ∈ (W : Submodule ℝ N) ↔ e • x = x ∧ b 1 • x = 0 := by
  change (x ∈ LinearMap.range (act e) ∧ x ∈ LinearMap.ker (act (b 1))) ↔ _
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    change e • (e • y) = e • y ∧ _
    exact ⟨by rw [← mul_smul, d_mul, one_mul], hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨x, hx⟩, hy⟩

omit [Module A N] [IsScalarTower ℝ A N] in
private lemma exists_real_functional {U : Submodule ℝ N} {x : N} (hx : x ∉ U) :
    ∃ r : N →ₗ[ℝ] ℝ, r x = 1 ∧ ∀ u ∈ U, r u = 0 := by
  obtain ⟨r, hr, h⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[ℝ] ℝ) hx 1
  exact ⟨r, h, fun u hu => DFunLike.congr_fun hr ⟨u, hu⟩⟩

private lemma source_functional {x : N} (hx : x ≠ 0) (he : e • x = x) :
    ∃ r : N →ₗ[ℝ] ℝ, coord r x = 1 := by
  have hn : x ∉ ℝ ∙ (d Complex.I • x) := by
    intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
    have hc : sourceOrbit x ((r : ℂ) * Complex.I) = sourceOrbit x 1 := by
      change d ((r : ℂ) * Complex.I) • x = e • x
      rw [← d_mul, d_real, mul_assoc, d_mul, one_mul, mul_smul, algebraMap_smul A, he, hr]
    have hh := sourceOrbit_injective hx he hc
    have := congrArg Complex.re hh
    simp [Complex.mul_re] at this
  obtain ⟨r, hr, h⟩ := exists_real_functional hn
  refine ⟨r, ?_⟩
  rw [coord_apply, he, hr, h _ (Submodule.mem_span_singleton_self _)]
  simp

/-- The kernel of the arrow admits a complex line projection preserving it. -/
private lemma compatible_projection (hx : ∃ x : N, x ≠ 0 ∧ e • x = x) :
    ∃ (x : N), x ≠ 0 ∧ e • x = x ∧ ∃ (r : N →ₗ[ℝ] ℝ), coord r x = 1 ∧
      ∀ w ∈ (W : Submodule ℝ N), sourceOrbit x (coord r w) ∈ (W : Submodule ℝ N) := by
  let WN : Submodule ℝ N := W
  by_cases hline : ∃ x : N, x ≠ 0 ∧ x ∈ WN ∧ d Complex.I • x ∈ WN
  · obtain ⟨x, hx0, hxW, hIxW⟩ := hline
    have he := ((mem_W x).mp hxW).1
    obtain ⟨r, hr⟩ := source_functional hx0 he
    refine ⟨x, hx0, he, r, hr, fun w _ => ?_⟩
    rw [sourceOrbit_apply, source_expand, he]
    exact WN.add_mem (WN.smul_mem _ hxW) (WN.smul_mem _ hIxW)
  by_cases hW : WN = ⊥
  · obtain ⟨x, hx0, he⟩ := hx
    obtain ⟨r, hr⟩ := source_functional hx0 he
    refine ⟨x, hx0, he, r, hr, fun w hw => ?_⟩
    change w ∈ WN at hw
    have hw0 : w = 0 := by simpa [hW] using hw
    simp [hw0]
  · obtain ⟨x, hxW, hx0⟩ := WN.ne_bot_iff.mp hW
    have he := ((mem_W x).mp hxW).1
    have hn : x ∉ WN.map (act (d Complex.I)) := by
      rintro ⟨y, hy, hxy⟩
      change d Complex.I • y = x at hxy
      have hyfix := ((mem_W y).mp hy).1
      have hIx : d Complex.I • x = -y := by
        rw [← hxy, ← mul_smul, d_mul, Complex.I_mul_I]
        have hminus : d (-1) = algebraMap ℝ A (-1) * e := by simp [mat_algebraMap]
        rw [hminus, mul_smul, algebraMap_smul A, hyfix, neg_one_smul]
      exact hline ⟨x, hx0, hxW, hIx ▸ WN.neg_mem hy⟩
    obtain ⟨r, hr, hzero⟩ := exists_real_functional hn
    have hz (w : N) (hw : w ∈ WN) : r (d Complex.I • w) = 0 :=
      hzero _ ⟨w, hw, rfl⟩
    have hh (w : N) (hw : w ∈ WN) : coord r w = (r w : ℂ) := by
      rw [coord_apply, ((mem_W w).mp hw).1, hz w hw]
      simp
    refine ⟨x, hx0, he, r, by simp [hh x hxW, hr], fun w hw => ?_⟩
    rw [hh w hw, sourceOrbit_apply, d_real, mul_smul, algebraMap_smul A, he]
    exact WN.smul_mem _ hxW

@[simp] private lemma b_one_d (z : ℂ) : b 1 * d z = b z := by simp
@[simp] private lemma q_mul_b (z : ℂ) : q * b z = b z := by simp

omit [Module A N] [IsScalarTower ℝ A N] in
private lemma extend_through_range (f h : N →ₗ[ℝ] N) (hh : ker f ≤ ker h) :
    ∃ g : N →ₗ[ℝ] N, (∀ n, g (f n) = h n) ∧ range g ≤ range h := by
  let g₀ := (f.ker.liftQ h hh).comp f.quotKerEquivRange.symm.toLinearMap
  have hg₀ (n : N) : g₀ (f.rangeRestrict n) = h n := by
    change f.ker.liftQ h hh (f.quotKerEquivRange.symm ⟨f n, mem_range_self f n⟩) = h n
    rw [f.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (range f)
  let π := (range f).projectionOnto V hV
  refine ⟨g₀.comp π, fun n => ?_, ?_⟩
  · change g₀ (π (f n)) = h n
    rw [show π (f n) = f.rangeRestrict n from projectionOnto_apply_left hV (f.rangeRestrict n)]
    exact hg₀ n
  · rintro _ ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := (π n).property
    exact ⟨m, (hg₀ m).symm.trans (congrArg g₀ (Subtype.ext hm))⟩

private lemma source_cyclic (hN : IsIndecomposable A N)
    (hsource : ∃ x : N, x ≠ 0 ∧ e • x = x) :
    ∃ x : N, x ≠ 0 ∧ e • x = x ∧ Function.Surjective (orb (p := e) x) := by
  obtain ⟨x, hx, he, r, hr, hW⟩ := compatible_projection hsource
  let L : N →ₗ[ℝ] N := (sourceOrbit x).comp (coord r)
  have L_apply (n : N) : L n = d (coord r n) • x := rfl
  have L_d (z : ℂ) (n : N) : L (d z • n) = d z • L n := by
    rw [L_apply, L_apply, coord_d, ← mul_smul, d_mul]
  have eL (n : N) : e • L n = L n := by
    rw [L_apply, ← mul_smul, d_mul, one_mul]
  let f : N →ₗ[ℝ] N := act (b 1)
  have hker : ker f ≤ ker (f.comp L) := by
    intro w hw
    change b 1 • w = 0 at hw
    change b 1 • L w = 0
    have hmem : e • w ∈ (W : Submodule ℝ N) :=
      (mem_W _).mpr ⟨by simp [← mul_smul], by simpa [← mul_smul] using hw⟩
    have h := ((mem_W _).mp (hW (e • w) hmem)).2
    change b 1 • L (e • w) = 0 at h
    rwa [L_d, eL] at h
  obtain ⟨g, hg, hg_range⟩ := extend_through_range f (f.comp L) hker
  have hg_f (n : N) : g (b 1 • n) = b 1 • L n := hg n
  have g_form (n : N) : ∃ z : ℂ, g n = b z • x := by
    obtain ⟨m, hm⟩ := hg_range (mem_range_self g n)
    refine ⟨coord r m, ?_⟩
    change b 1 • L m = g n at hm
    rw [← hm, L_apply, ← mul_smul, b_one_d]
  let H : N →ₗ[ℝ] N := L + g.comp (act q)
  have H_apply (n : N) : H n = L n + g (q • n) := rfl
  have H_d (z : ℂ) (n : N) : H (d z • n) = d z • H n := by
    obtain ⟨w, hw⟩ := g_form (q • n)
    simp only [H_apply, L_d, smul_add, hw, ← mul_smul, s_mul_d, d_mul_b, zero_smul, map_zero,
      add_zero]
  have H_b (z : ℂ) (n : N) : H (b z • n) = b z • H n := by
    obtain ⟨w, hw⟩ := g_form (q • n)
    have hL : L (b z • n) = 0 := by
      change sourceOrbit x (coord r (b z • n)) = 0
      rw [coord_b, map_zero]
    have hb : b z • n = b 1 • (d z • n) := by rw [← mul_smul, b_one_d]
    simp only [H_apply, hL, smul_add, hw, ← mul_smul, q_mul_b, b_mul_b, zero_smul,
      zero_add, add_zero]
    rw [hb, hg_f, L_d, ← mul_smul, b_one_d]
  have H_s (t : ℝ) (n : N) : H (s t • n) = s t • H n := by
    obtain ⟨w, hw⟩ := g_form (q • n)
    have hL : L (s t • n) = 0 := by
      change sourceOrbit x (coord r (s t • n)) = 0
      rw [coord_s, map_zero]
    have hOnL : s t • L n = 0 := by rw [L_apply, ← mul_smul, s_mul_d, zero_smul]
    simp only [H_apply, hL, smul_add, hOnL, zero_add, ← mul_smul, q_mul_s]
    rw [scalar_sink t n, map_smul, scalar_sink t (g (q • n))]
    have hq : q • g (q • n) = g (q • n) := by rw [hw, ← mul_smul, q_mul_b]
    rw [hq]
  let F : N →ₗ[A] N :=
    { toFun := H
      map_add' := H.map_add
      map_smul' := by
        intro a n
        change H (a • n) = a • H n
        rw [← mat_decomp a]
        simp only [add_smul, map_add, H_d, H_b, H_s] }
  let U := range (orb (p := e) x)
  have hxU : x ∈ U := ⟨pe, he⟩
  have hU : U ≠ ⊥ := fun h => hx (by simpa only [Submodule.mem_bot] using (h ▸ hxU : x ∈ (⊥ : Submodule A N)))
  have hFx : F x = x := by
    change H x = x
    rw [H_apply, L_apply, hr, he, q_smul_eq_sub, he, sub_self, map_zero, add_zero]
  have hF : IsProj U F := by
    constructor
    · intro n
      change H n ∈ U
      obtain ⟨w, hw⟩ := g_form (q • n)
      rw [H_apply, hw, L_apply]
      exact ⟨col (coord r n) w, col_smul _ _ x⟩
    · rintro _ ⟨a, rfl⟩
      rw [orb_apply, map_smul, hFx]
  exact ⟨x, hx, he, LinearMap.range_eq_top.mp (proj_eq_top hN U hU hF)⟩

private lemma sink_only (hN : IsIndecomposable A N) (hsource : ¬ ∃ x : N, x ≠ 0 ∧ e • x = x) :
    Nonempty (N ≃ₗ[A] Q) := by
  have he (n : N) : e • n = 0 := by
    by_contra hn
    exact hsource ⟨e • n, hn, by simp [← mul_smul]⟩
  have hq (n : N) : q • n = n := by rw [q_smul_eq_sub, he, sub_zero]
  have hacts (a : A) (n : N) : a • n = a₂ a • n := by
    have hd : d (a₀ a) • n = 0 := by
      rw [← mul_one (a₀ a), ← d_mul, mul_smul, he, smul_zero]
    have hb : b (a₁ a) • n = 0 := by
      rw [← mul_one (a₁ a), ← b_mul_d, mul_smul, he, smul_zero]
    calc
      a • n = d (a₀ a) • n + b (a₁ a) • n + s (a₂ a) • n := by rw [← add_smul, ← add_smul, mat_decomp]
      _ = a₂ a • n := by rw [hd, hb, scalar_sink, hq, zero_add, zero_add]
  have := hN.1
  obtain ⟨x, hx⟩ := exists_ne (0 : N)
  obtain ⟨r, hr, _⟩ := exists_real_functional (U := (⊥ : Submodule ℝ N)) (by simpa using hx)
  let F : N →ₗ[A] N :=
    { toFun := fun n => r n • x
      map_add' := by intro n m; rw [map_add, add_smul]
      map_smul' := by
        intro a n
        change r (a • n) • x = a • (r n • x)
        rw [hacts a n, map_smul, hacts, smul_assoc] }
  let U := range (orb (p := q) x)
  have hxU : x ∈ U := ⟨qq, hq x⟩
  have hU : U ≠ ⊥ := fun h => hx (by simpa only [Submodule.mem_bot] using (h ▸ hxU : x ∈ (⊥ : Submodule A N)))
  have hFx : F x = x := by change r x • x = x; rw [hr, one_smul]
  have hF : IsProj U F := by
    constructor
    · intro n
      change r n • x ∈ U
      rw [← algebraMap_smul A]
      exact U.smul_mem _ hxU
    · rintro _ ⟨a, rfl⟩
      rw [orb_apply, map_smul, hFx]
  have hsurj := LinearMap.range_eq_top.mp (proj_eq_top hN U hU hF)
  have hinj : Function.Injective (orb (p := q) x) := by
    intro a b hab
    rw [orb_apply, orb_apply, hacts, hacts] at hab
    apply Subtype.ext
    rw [← sink_eta a, ← sink_eta b]
    have hab' : a₂ a.val = a₂ b.val := (smul_left_injective ℝ hx) hab
    rw [hab']
  exact ⟨(LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).symm⟩

private def sinkOrbit (x : N) : ℂ →ₗ[ℝ] N := (act (b 1)).comp (sourceOrbit x)

@[simp] private lemma sinkOrbit_apply (x : N) (z : ℂ) : sinkOrbit x z = b z • x := by
  change b 1 • (d z • x) = b z • x
  rw [← mul_smul, b_one_d]

omit [Module ℝ N] [IsScalarTower ℝ A N] in
private lemma orb_formula (x : N) (v : P) :
    orb x v = d (a₀ v.val) • x + b (a₁ v.val) • x := by
  rw [← col_smul, col_eta, orb_apply]

private lemma orb_ker (x : N) (hx : x ≠ 0) (he : e • x = x) (v : P) :
    v ∈ ker (orb x) ↔ a₀ v.val = 0 ∧ sinkOrbit x (a₁ v.val) = 0 := by
  change orb x v = 0 ↔ _
  rw [orb_formula, sinkOrbit_apply]
  constructor
  · intro h
    have hh := congrArg (fun y : N => e • y) h
    have ha : d (a₀ v.val) • x = 0 := by
      simpa only [smul_add, ← mul_smul, d_mul, d_mul_b, one_mul, smul_zero, zero_smul,
        add_zero] using hh
    have hz : a₀ v.val = 0 := sourceOrbit_injective hx he (by
      rw [sourceOrbit_apply, ha, map_zero])
    exact ⟨hz, by simpa [hz, show d 0 = 0 from mat_zero] using h⟩
  · rintro ⟨h₀, h₁⟩
    simp [h₀, h₁, show d 0 = 0 from mat_zero]

omit [Module A N] [IsScalarTower ℝ A N] in
private lemma complex_map_decomp (f : ℂ →ₗ[ℝ] N) (z : ℂ) :
    f z = z.re • f 1 + z.im • f Complex.I := by
  calc
    f z = f (z.re • (1 : ℂ) + z.im • Complex.I) :=
      congrArg f (by simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm)
    _ = _ := by simp only [map_add, map_smul]

omit [Module A N] [IsScalarTower ℝ A N] in
private lemma real_kernel (f : ℂ →ₗ[ℝ] N) (h₁ : f 1 = 0) (hf : f ≠ 0) (z : ℂ) :
    f z = 0 ↔ z.im = 0 := by
  have hI : f Complex.I ≠ 0 := by
    intro hI
    apply hf
    apply LinearMap.ext
    intro w
    simp [complex_map_decomp f w, h₁, hI]
  rw [complex_map_decomp, h₁, smul_zero, zero_add, smul_eq_zero]
  simp [hI]

end RealModule

private def radical : Submodule A P where
  carrier := {x | a₀ x.val = 0}
  zero_mem' := by change a₀ (0 : A) = 0; rw [← mat_zero, a₀_mat]
  add_mem' := by
    intro x y hx hy
    change a₀ x.val = 0 at hx
    change a₀ y.val = 0 at hy
    change a₀ (x.val + y.val) = 0
    change a₀ x.val + a₀ y.val = 0
    simp [hx, hy]
  smul_mem' := by
    intro a x hx
    change a₀ x.val = 0 at hx
    change a₀ (a * x.val) = 0
    have h := congrArg a₀ (mat_mul (a₀ a) (a₁ a) (a₀ x.val) (a₁ x.val) (a₂ a) (a₂ x.val))
    simp only [mat_eta, a₀_mat] at h
    rw [h, hx, mul_zero]

private lemma mem_line_one (v : P) :
    v ∈ line 1 ↔ a₀ v.val = 0 ∧ (a₁ v.val).im = 0 := by
  rw [mem_line]
  constructor
  · rintro ⟨r, rfl⟩
    change a₀ (mat 0 ((r : ℂ) * 1) 0) = 0 ∧ (a₁ (mat 0 ((r : ℂ) * 1) 0)).im = 0
    simp
  · rintro ⟨h₀, h₁⟩
    refine ⟨(a₁ v.val).re, ?_⟩
    have hz : (↑(a₁ v.val).re : ℂ) = a₁ v.val := Complex.ext rfl (by simpa using h₁.symm)
    rw [mul_one, hz, ← h₀, col_eta]

section RealModule

variable [Module ℝ N] [IsScalarTower ℝ A N]

private lemma source_models (x : N) (hx : x ≠ 0) (he : e • x = x)
    (hs : Function.Surjective (orb (p := e) x)) :
    Nonempty (N ≃ₗ[A] P) ∨ Nonempty (N ≃ₗ[A] (P ⧸ line 1)) ∨
      Nonempty (N ≃ₗ[A] (P ⧸ radical)) := by
  let f := sinkOrbit x
  by_cases hf : f = 0
  · right
    right
    have hk : ker (orb (p := e) x) = radical := by
      apply Submodule.ext
      intro v
      rw [orb_ker x hx he]
      change _ ∧ f (a₁ v.val) = 0 ↔ a₀ v.val = 0
      simp [hf]
    rw [← hk]
    exact ⟨(LinearMap.quotKerEquivOfSurjective _ hs).symm⟩
  by_cases hinj : Function.Injective f
  · left
    have hk : ker (orb (p := e) x) = ⊥ := by
      apply Submodule.ext
      intro v
      rw [orb_ker x hx he, Submodule.mem_bot]
      constructor
      · rintro ⟨h₀, h₁⟩
        have h₁' : a₁ v.val = 0 := hinj (by simpa only [map_zero] using h₁)
        rw [← col_eta v, h₀, h₁']
        exact Subtype.ext mat_zero
      · rintro rfl
        change a₀ (0 : A) = 0 ∧ sinkOrbit x (a₁ (0 : A)) = 0
        rw [← mat_zero, a₀_mat, a₁_mat, map_zero]
        exact ⟨rfl, rfl⟩
    exact ⟨(LinearEquiv.ofBijective (orb (p := e) x) ⟨LinearMap.ker_eq_bot.mp hk, hs⟩).symm⟩
  right
  left
  have hker : ker f ≠ ⊥ := fun h => hinj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨z, hz, hz0⟩ := (ker f).ne_bot_iff.mp hker
  let y := d z • x
  have hey : e • y = y := by change e • (d z • x) = d z • x; rw [← mul_smul, d_mul, one_mul]
  have hy : y ≠ 0 := by
    intro h
    exact hz0 (sourceOrbit_injective hx he (by change y = sourceOrbit x 0; rw [h, map_zero]))
  have hcomp (w : ℂ) : sinkOrbit y w = f (w * z) := by
    simp only [sinkOrbit_apply, f, y, ← mul_smul, b_mul_d]
  have h₁ : sinkOrbit y 1 = 0 := by
    rw [hcomp, one_mul]
    exact hz
  have hfy : sinkOrbit y ≠ 0 := by
    intro h
    apply hf
    apply LinearMap.ext
    intro w
    have hw := DFunLike.congr_fun h (w * z⁻¹)
    rwa [hcomp, mul_assoc, inv_mul_cancel₀ hz0, mul_one] at hw
  have hsy : Function.Surjective (orb (p := e) y) := by
    intro n
    obtain ⟨v, rfl⟩ := hs n
    let u : P := col (a₀ v.val * z⁻¹) (a₁ v.val * z⁻¹)
    refine ⟨u, ?_⟩
    rw [orb_apply, orb_apply, ← mul_smul]
    have hmul : u.val * d z = v.val := by
      change mat (a₀ v.val * z⁻¹) (a₁ v.val * z⁻¹) 0 * d z = v.val
      have hc : mat (a₀ v.val) (a₁ v.val) 0 = v.val := congrArg Subtype.val (col_eta v)
      simpa [mul_assoc, hz0] using hc
    rw [hmul]
  have hk : ker (orb (p := e) y) = line 1 := by
    apply Submodule.ext
    intro v
    rw [orb_ker y hy hey, mem_line_one, real_kernel _ h₁ hfy]
  rw [← hk]
  exact ⟨(LinearMap.quotKerEquivOfSurjective _ hsy).symm⟩

end RealModule

private instance fixed_finite (p : A) : FiniteDimensional ℝ (fixed p) :=
  FiniteDimensional.of_injective ((fixed p).subtype.restrictScalars ℝ) Subtype.val_injective

private instance quotient_finite (U : Submodule A P) : FiniteDimensional ℝ (P ⧸ U) :=
  FiniteDimensional.of_surjective (U.mkQ.restrictScalars ℝ) U.mkQ_surjective

private structure Representation where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [moduleReal : Module ℝ carrier]
  [moduleAlgebra : Module A carrier]
  [tower : IsScalarTower ℝ A carrier]
  [finite : FiniteDimensional ℝ carrier]

private def representation (T : Type) [AddCommGroup T] [Module ℝ T] [Module A T]
    [IsScalarTower ℝ A T] [FiniteDimensional ℝ T] : Representation where
  carrier := T

private def models : Fin 4 → Representation :=
  ![representation Q, representation P, representation (P ⧸ line 1), representation (P ⧸ radical)]

private lemma finite_type : HasFiniteRepType ℝ A := by
  refine ⟨4, (fun i => (models i).carrier), (fun i => (models i).addCommGroup),
    (fun i => (models i).moduleReal), (fun i => (models i).moduleAlgebra),
    (fun i => (models i).tower), (fun i => (models i).finite), ?_⟩
  intro T _ _ _ _ _ hT
  by_cases h : ∃ x : T, x ≠ 0 ∧ e • x = x
  · obtain ⟨x, hx, he, hs⟩ := source_cyclic hT h
    rcases source_models x hx he hs with hP | hline | hrad
    · exact ⟨1, hP⟩
    · exact ⟨2, hline⟩
    · exact ⟨3, hrad⟩
  · exact ⟨0, sink_only hT h⟩

end
end OMA.Mo448404

open OMA.Mo448404 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448404.main) := by
  intro h
  have hlines : Nonempty (line 1 ≃ₗ[A] line Complex.I) :=
    ⟨(LinearEquiv.ofInjective (sinkMap 1) (sinkMap_injective one_ne_zero)).symm.trans
      (LinearEquiv.ofInjective (sinkMap Complex.I) (sinkMap_injective Complex.I_ne_zero))⟩
  exact h ℝ A P (line 1) (line Complex.I) indecomp_P (indecomp_line one_ne_zero)
    (indecomp_line Complex.I_ne_zero) hlines lines_disjoint (ext_P _) end_conditions finite_type
