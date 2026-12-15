import OMAStatements.S_mo_207744
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.RingTheory.Flat.TorsionFree

open OMA.S_mo_207744 Polynomial

namespace NodalSmoothing

noncomputable section

variable (k : Type) [Field k]

theorem noncyclic :
    ¬ ∃ m : nodeMaximalIdeal k, ∀ u : nodeMaximalIdeal k, ∃ r : nodalSubring k, r • m = u := by
  rintro ⟨m, hm⟩
  let u : nodeMaximalIdeal k := ⟨⟨(X, 0), by simp [nodalSubring]⟩, by
    change (X : k[X]).eval 0 = 0
    simp⟩
  let v : nodeMaximalIdeal k := ⟨⟨(0, X), by simp [nodalSubring]⟩, by
    change (0 : k[X]).eval 0 = 0
    simp⟩
  obtain ⟨s, hs⟩ := hm u
  obtain ⟨r, hr⟩ := hm v
  have h₁ : s.1.1 * m.1.1.1 = X := congrArg (fun z : nodeMaximalIdeal k => z.1.1.1) hs
  have h₂ : r.1.1 * m.1.1.1 = 0 := congrArg (fun z : nodeMaximalIdeal k => z.1.1.1) hr
  have h₃ : r.1.2 * m.1.1.2 = X := congrArg (fun z : nodeMaximalIdeal k => z.1.1.2) hr
  have hr₁ : r.1.1 = 0 := (mul_eq_zero.mp h₂).resolve_right (by
    intro h
    rw [h, mul_zero] at h₁
    exact X_ne_zero h₁.symm)
  obtain ⟨q, hq⟩ : X ∣ r.1.2 := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, ← r.2, hr₁, eval_zero]
  rw [hq, mul_assoc] at h₃
  have h : q * m.1.1.2 = 1 := mul_left_cancel₀ X_ne_zero (h₃.trans (mul_one X).symm)
  have hz : m.1.1.2.eval 0 = 0 := Eq.trans (Eq.symm m.1.2) m.2
  have := congrArg (eval (0 : k)) h
  simp [hz] at this

def family : Submodule k[X] (k[X][X] × k[X][X]) where
  carrier := {p | p.1.eval 0 = X * p.2.eval 0}
  add_mem' := by
    intro p q hp hq
    change p.1.eval 0 = X * p.2.eval 0 at hp
    change q.1.eval 0 = X * q.2.eval 0 at hq
    change (p.1 + q.1).eval 0 = X * (p.2 + q.2).eval 0
    rw [eval_add, eval_add, hp, hq, mul_add]
  zero_mem' := by simp
  smul_mem' := by
    intro a p hp
    change p.1.eval 0 = X * p.2.eval 0 at hp
    change (a • p.1).eval 0 = X * (a • p.2).eval 0
    simp only [smul_eq_C_mul, eval_mul, eval_C, hp, mul_left_comm a X]

theorem flat_of_torsionFree {R M : Type} [CommRing R] [IsDomain R] [IsBezout R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] : Module.Flat R M := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

theorem flat : Module.Flat k[X] (family k) :=
  flat_of_torsionFree (R := k[X]) (M := ↥(family k))

def act (r : nodalSubring k) (p : family k) : family k :=
  ⟨(r.1.1.map C * p.1.1, r.1.2.map C * p.1.2), by
    change (r.1.1.map C * p.1.1).eval 0 = X * (r.1.2.map C * p.1.2).eval 0
    have hr : r.1.1.eval 0 = r.1.2.eval 0 := r.2
    have hp : p.1.1.eval 0 = X * p.1.2.eval 0 := p.2
    rw [eval_mul, eval_mul, eval_zero_map, eval_zero_map, hr, hp, mul_left_comm]⟩

instance : Module (nodalSubring k) (family k) where
  smul := act k
  one_smul p := by
    change act k 1 p = p
    apply Subtype.ext
    simp [act]
  mul_smul r s p := by
    change act k (r * s) p = act k r (act k s p)
    apply Subtype.ext
    simp [act, Polynomial.map_mul, mul_assoc]
  smul_zero r := by
    change act k r 0 = 0
    apply Subtype.ext
    simp [act]
  smul_add r p q := by
    change act k r (p + q) = act k r p + act k r q
    apply Subtype.ext
    simp [act, mul_add]
  add_smul r s p := by
    change act k (r + s) p = act k r p + act k s p
    apply Subtype.ext
    simp [act, Polynomial.map_add, add_mul]
  zero_smul p := by
    change act k 0 p = 0
    apply Subtype.ext
    simp [act]

instance : SMulCommClass k[X] (nodalSubring k) (family k) where
  smul_comm a r p := by
    apply Subtype.ext
    apply Prod.ext
    · change a • (r.1.1.map C * p.1.1) = r.1.1.map C * (a • p.1.1)
      rw [smul_eq_C_mul, smul_eq_C_mul, mul_left_comm]
    · change a • (r.1.2.map C * p.1.2) = r.1.2.map C * (a • p.1.2)
      rw [smul_eq_C_mul, smul_eq_C_mul, mul_left_comm]

def fiber (c : k) : Submodule (nodalSubring k) (k[X] × k[X]) where
  carrier := {p | p.1.eval 0 = c * p.2.eval 0}
  add_mem' := by
    intro p q hp hq
    change p.1.eval 0 = c * p.2.eval 0 at hp
    change q.1.eval 0 = c * q.2.eval 0 at hq
    change (p.1 + q.1).eval 0 = c * (p.2 + q.2).eval 0
    rw [eval_add, eval_add, hp, hq, mul_add]
  zero_mem' := by simp
  smul_mem' := by
    intro r p hp
    change p.1.eval 0 = c * p.2.eval 0 at hp
    change (r.1.1 * p.1).eval 0 = c * (r.1.2 * p.2).eval 0
    have hr : r.1.1.eval 0 = r.1.2.eval 0 := r.2
    rw [eval_mul, eval_mul, hr, hp, mul_left_comm]

theorem specialize_lift (c : k) (p : k[X]) :
    (p.map C).map (evalRingHom c) = p := by
  apply Polynomial.ext
  intro i
  simp [coeff_map]

def spec (c : k) : family k →ₗ[nodalSubring k] fiber k c where
  toFun p := ⟨(p.1.1.map (evalRingHom c), p.1.2.map (evalRingHom c)), by
    change (p.1.1.map (evalRingHom c)).eval 0 = c * (p.1.2.map (evalRingHom c)).eval 0
    have hp : p.1.1.eval 0 = X * p.1.2.eval 0 := p.2
    rw [eval_zero_map, eval_zero_map, hp, map_mul, coe_evalRingHom, eval_X]⟩
  map_add' p q := by
    apply Subtype.ext
    apply Prod.ext <;> exact Polynomial.map_add _
  map_smul' r p := by
    apply Subtype.ext
    apply Prod.ext
    · change (r.1.1.map C * p.1.1).map (evalRingHom c) = r.1.1 * p.1.1.map (evalRingHom c)
      rw [Polynomial.map_mul, specialize_lift]
    · change (r.1.2.map C * p.1.2).map (evalRingHom c) = r.1.2 * p.1.2.map (evalRingHom c)
      rw [Polynomial.map_mul, specialize_lift]

theorem onto (c : k) : Function.Surjective (spec k c) := by
  rintro ⟨⟨u, v⟩, h⟩
  change u.eval 0 = c * v.eval 0 at h
  let f : k[X][X] := C (X * C (v.eval 0)) + X * u.divX.map C
  have hf : f.eval 0 = X * (v.map C).eval 0 := by simp [f, eval_zero_map]
  refine ⟨⟨(f, v.map C), hf⟩, ?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ (specialize_lift k c v)
  change f.map (evalRingHom c) = u
  unfold f
  rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
    specialize_lift, coe_evalRingHom, eval_mul, eval_X, eval_C, ← h,
    ← coeff_zero_eq_eval_zero, add_comm, X_mul_divX_add]

theorem divisible (c : k) (f : k[X][X]) (hf : f.map (evalRingHom c) = 0) :
    C (X - C c) ∣ f := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [dvd_iff_isRoot, IsRoot]
  have hi := congrArg (fun p : k[X] => p.coeff i) hf
  simpa only [coeff_map, coe_evalRingHom, coeff_zero] using hi

theorem kernel (c : k) (p : family k) :
    spec k c p = 0 ↔ ∃ q : family k, (X - C c) • q = p := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := divisible k c p.1.1 (congrArg (fun z : fiber k c => z.1.1) h)
    obtain ⟨g, hg⟩ := divisible k c p.1.2 (congrArg (fun z : fiber k c => z.1.2) h)
    have hp : p.1.1.eval 0 = X * p.1.2.eval 0 := p.2
    rw [hf, hg, eval_mul, eval_C, eval_mul, eval_C, mul_left_comm X] at hp
    have hfg := mul_left_cancel₀ (monic_X_sub_C c).ne_zero hp
    refine ⟨⟨(f, g), hfg⟩, ?_⟩
    apply Subtype.ext
    change ((X - C c) • f, (X - C c) • g) = p.1
    rw [smul_eq_C_mul, smul_eq_C_mul, ← hf, ← hg]
  · rintro ⟨q, rfl⟩
    apply Subtype.ext
    change (((X - C c) • q.1.1).map (evalRingHom c),
      ((X - C c) • q.1.2).map (evalRingHom c)) = (0, 0)
    simp [smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C]

theorem at_zero (p : fiber k 0) : p.1.1.eval 0 = 0 :=
  Eq.trans p.2 (zero_mul _)

def special : fiber k 0 ≃ₗ[nodalSubring k] nodeMaximalIdeal k where
  toFun p := ⟨⟨(p.1.1, X * p.1.2), by
    change p.1.1.eval 0 = (X * p.1.2).eval 0
    simp [at_zero k p]⟩, at_zero k p⟩
  invFun u := ⟨(u.1.1.1, u.1.1.2.divX), by
    change u.1.1.1.eval 0 = 0 * u.1.1.2.divX.eval 0
    rw [zero_mul]
    exact u.2⟩
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (mul_add X p.1.2 q.1.2)
  map_smul' r p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (mul_left_comm X r.1.2 p.1.2)
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (X * p.1.2).divX = p.1.2
    exact Polynomial.ext fun i => by rw [coeff_divX, coeff_X_mul]
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change X * u.1.1.2.divX = u.1.1.2
    have hz : u.1.1.2.eval 0 = 0 := Eq.trans (Eq.symm u.1.2) u.2
    simpa only [coeff_zero_eq_eval_zero, hz, C_0, add_zero] using X_mul_divX_add u.1.1.2

def general (c : k) (hc : c ≠ 0) : nodalSubring k ≃ₗ[nodalSubring k] fiber k c where
  toFun r := ⟨(C c * r.1.1, r.1.2), by
    change (C c * r.1.1).eval 0 = c * r.1.2.eval 0
    rw [eval_mul, eval_C, r.2]⟩
  invFun p := ⟨(C c⁻¹ * p.1.1, p.1.2), by
    change (C c⁻¹ * p.1.1).eval 0 = p.1.2.eval 0
    have hp : p.1.1.eval 0 = c * p.1.2.eval 0 := p.2
    rw [eval_mul, eval_C, hp, inv_mul_cancel_left₀ hc]⟩
  map_add' r s := by
    apply Subtype.ext
    exact Prod.ext (mul_add (C c) r.1.1 s.1.1) rfl
  map_smul' a r := by
    apply Subtype.ext
    exact Prod.ext (mul_left_comm (C c) a.1.1 r.1.1) rfl
  left_inv r := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change C c⁻¹ * (C c * r.1.1) = r.1.1
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change C c * (C c⁻¹ * p.1.1) = p.1.1
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

variable {k} {r : ℕ}

theorem initial (A : Matrix (Fin r) (Fin r) k) :
    (-A).charmatrix.map (eval 0) = A := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.charmatrix_apply_eq]
  · simp [Matrix.charmatrix_apply_ne, h]

theorem good (A : Matrix (Fin r) (Fin r) k) (t : k) (ht : t ∉ (-A).charpoly.roots) :
    IsUnit ((-A).charmatrix.map (eval t)).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  apply ht
  rw [mem_roots (Matrix.charpoly_monic (-A)).ne_zero, IsRoot, Matrix.charpoly,
    ← coe_evalRingHom, RingHom.map_det]
  exact h

end

end NodalSmoothing

open NodalSmoothing

theorem OMA.solution : type_of% @OMA.S_mo_207744.main := by
  constructor
  · intro k _
    exact ⟨noncyclic k, family k, inferInstance, inferInstance, inferInstance, inferInstance,
      fun c => ↥(fiber k c), fun _ => inferInstance, fun _ => inferInstance, spec k,
      flat k, onto k, kernel k, ⟨special k⟩, fun c hc => ⟨general k c hc⟩⟩
  · intro k _ _ r A B
    classical
    let S := (-A).charpoly.roots.toFinset ∪ (-B).charpoly.roots.toFinset
    have bound (D : Matrix (Fin r) (Fin r) k) : D.charpoly.roots.toFinset.card ≤ r := by
      calc
        _ ≤ D.charpoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ D.charpoly.natDegree := card_roots' _
        _ = r := by simp
    have hS : S.card ≤ 2 * r := by
      rw [two_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (bound (-A)) (bound (-B)))
    have hgood (t : k) (ht : t ∉ S) :
        IsLocallyFreeGlueing ((-A).charmatrix.map (eval t)) ((-B).charmatrix.map (eval t)) := by
      simp only [S, Finset.mem_union, Multiset.mem_toFinset, not_or] at ht
      exact ⟨good A t ht.1, good B t ht.2⟩
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset S
    exact ⟨(-A).charmatrix, (-B).charmatrix, S, initial A, initial B, hS, hgood, t, hgood t ht⟩
