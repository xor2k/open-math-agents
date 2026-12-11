import OMAStatements.S_mo_423714

namespace OMA.Helper_mo_423714

open OMA.S_mo_423714 TensorProduct
open scoped TensorProduct OMA.S_mo_423714

noncomputable section

variable {A M W L : Type*} [CommRing A] [Algebra ℂ A]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]

private lemma fiber_tmul' (e : A →ₐ[ℂ] ℂ) (a : A) (w : W) :
    fiber e (a ⊗ₜ[ℂ] w) = e a • w := by
  simp [fiber]

private lemma fiber_smul (e : A →ₐ[ℂ] ℂ) (a : A) (v : Bundle A W) :
    fiber e (a • v) = e a • fiber e v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul b w => simp [TensorProduct.smul_tmul', fiber_tmul', smul_eq_mul, smul_smul]
  | add u v hu hv => simp [smul_add, hu, hv]

private lemma presentsBundle (e : A →ₐ[ℂ] ℂ) :
    PresentsFiber e (fiber (W := W) e) := by
  refine ⟨fun w => ⟨1 ⊗ₜ[ℂ] w, by simp [fiber_tmul']⟩, fiber_smul e, fun v => ⟨?_, ?_⟩⟩
  · intro hv
    have H (u : Bundle A W) : u - 1 ⊗ₜ[ℂ] fiber e u ∈
        RingHom.ker e.toRingHom • (⊤ : Submodule A (Bundle A W)) := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a w =>
        rw [fiber_tmul', ← TensorProduct.smul_tmul, ← sub_tmul]
        have h : a - e a • (1 : A) ∈ RingHom.ker e.toRingHom := by
          change e (a - e a • 1) = 0
          simp
        have h' := Submodule.smul_mem_smul h
          (Submodule.mem_top : (1 ⊗ₜ[ℂ] w : Bundle A W) ∈ ⊤)
        simpa [TensorProduct.smul_tmul', smul_eq_mul] using h'
      | add u v hu hv =>
        rw [map_add, tmul_add]
        convert Submodule.add_mem _ hu hv using 1
        abel
    simpa [hv] using H v
  · intro hv
    refine Submodule.smul_induction_on hv ?_ ?_
    · intro a ha u _
      rw [fiber_smul, show e a = 0 from ha, zero_smul]
    · intro u v hu hv
      simp [hu, hv]

private lemma presentsScalar (e : A →ₐ[ℂ] ℂ) : PresentsFiber e e.toLinearMap := by
  refine ⟨fun c => ⟨algebraMap ℂ A c, by simp⟩, fun a m => ?_, fun m => ⟨?_, ?_⟩⟩
  · change e (a * m) = e a * e m
    exact map_mul e a m
  · intro hm
    have h : m ∈ RingHom.ker e.toRingHom := hm
    simpa [smul_eq_mul] using
      Submodule.smul_mem_smul h (Submodule.mem_top : (1 : A) ∈ ⊤)
  · intro hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro a ha u _
      change e (a * u) = 0
      rw [map_mul, show e a = 0 from ha, zero_mul]
    · intro u v hu hv
      rw [map_add, hu, hv, add_zero]

omit [LieRing L] [LieAlgebra ℂ L] in
private lemma column_iff {N V ι : Type*} [AddCommGroup N] [Module ℂ N]
    [AddCommGroup V] [Module ℂ V] (B : Module.Basis ι ℂ N)
    (p : L → Module.End ℂ N) (q : L → Module.End ℂ V) :
    (∃ g : N ≃ₗ[ℂ] V, ∀ x v, g (p x v) = q x (g v)) ↔ ColumnCriterion B p q := by
  have H (g : N ≃ₗ[ℂ] V) (v : N) :
      g v = (B.repr v).sum (fun i a => a • g (B i)) := by
    conv_lhs => rw [← B.linearCombination_repr v]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g ∘ B, B.linearIndependent.map' g.toLinearMap g.ker, ?_, ?_⟩
    · rw [Set.range_comp]
      change Submodule.span ℂ (g.toLinearMap '' Set.range B) = ⊤
      rw [← Submodule.map_span, B.span_eq, Submodule.map_top, g.range]
    · intro x i
      rw [Function.comp_apply, ← hg, H]
      rfl
  · rintro ⟨u, hli, hsp, hu⟩
    let C : Module.Basis ι ℂ V := Module.Basis.mk hli hsp.ge
    let g : N ≃ₗ[ℂ] V := B.equiv C (Equiv.refl ι)
    have hg (i : ι) : g (B i) = u i := by
      simp [g, C, Module.Basis.equiv_apply, Module.Basis.coe_mk]
    refine ⟨g, fun x v => ?_⟩
    have h : g.toLinearMap.comp (p x) = (q x).comp g.toLinearMap := by
      apply B.ext
      intro i
      change g (p x (B i)) = q x (g (B i))
      rw [H, hg, hu]
      simp only [hg]
    exact LinearMap.congr_fun h v

variable (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)

private lemma diag_tmul (x : L) (a : A) (w : W) :
    diagonal d s x (a ⊗ₜ[ℂ] w) = d x a ⊗ₜ[ℂ] w + a ⊗ₜ[ℂ] s x w := by
  simp only [diagonal, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  rfl

private lemma end_lie {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : Module.End ℂ V) (v : V) : ⁅f, g⁆ v = f (g v) - g (f v) := rfl

private lemma diag_lie (x y : L) :
    diagonal d s ⁅x, y⁆ = ⁅diagonal d s x, diagonal d s y⁆ := by
  apply TensorProduct.ext'
  intro a w
  simp only [diag_tmul, LieHom.map_lie, Derivation.commutator_apply, end_lie,
    map_add, sub_tmul, tmul_sub]
  abel

private lemma diag_leibniz (x : L) (a : A) (v : Bundle A W) :
    diagonal d s x (a • v) = d x a • v + a • diagonal d s x v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul b w =>
    simp only [smul_add, TensorProduct.smul_tmul', smul_eq_mul, diag_tmul,
      Derivation.leibniz, add_tmul]
    simp only [mul_comm b (d x a)]
    abel
  | add u v hu hv =>
    simp only [smul_add, map_add, hu, hv]
    abel

private lemma diag_fiber (e : A →ₐ[ℂ] ℂ) (hd : ∀ x a, e (d x a) = 0)
    (x : L) (v : Bundle A W) : fiber e (diagonal d s x v) = s x (fiber e v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a w => simp [diag_tmul, fiber_tmul', hd]
  | add u v hu hv => simp [hu, hv]

private lemma diag_zero (x : L) :
    diagonal (0 : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (0 : L →ₗ⁅ℂ⁆ Module.End ℂ W) x = 0 := by
  apply TensorProduct.ext'
  intro a w
  simp [diag_tmul]

variable (e : A →ₐ[ℂ] ℂ)

private def toAction (hd : ∀ x a, e (d x a) = 0) (b : Cocycles e d s) :
    Action e d s where
  rep :=
    { toFun := twisted d s b.oneForm
      map_add' x y := by
        apply LinearMap.ext
        intro v
        change diagonal d s (x + y) v + b.oneForm (x + y) v =
          (diagonal d s x v + b.oneForm x v) + (diagonal d s y v + b.oneForm y v)
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' c x := by
        apply LinearMap.ext
        intro v
        change diagonal d s (c • x) v + b.oneForm (c • x) v =
          c • (diagonal d s x v + b.oneForm x v)
        simp only [map_smul, LinearMap.smul_apply, smul_add]
      map_lie' {x y} := by
        dsimp only [twisted]
        rw [diag_lie, b.flat]
        apply LinearMap.ext
        intro v
        simp only [LinearMap.add_apply, end_lie, map_add]
        abel }
  leibniz x a v := by
    change diagonal d s x (a • v) + b.oneForm x (a • v) =
      d x a • v + a • (diagonal d s x v + b.oneForm x v)
    simp only [diag_leibniz, map_smul, smul_add]
    abel
  reduction x v := by
    change fiber e (diagonal d s x v + b.oneForm x v) = _
    rw [map_add, b.vanishes, add_zero, diag_fiber d s e hd]

private def difference (p : Action e d s) : L →ₗ[ℂ] Module.End A (Bundle A W) where
  toFun x :=
    { toFun := fun v => p.rep x v - diagonal d s x v
      map_add' u v := by simp only [map_add]; abel
      map_smul' a v := by
        change p.rep x (a • v) - diagonal d s x (a • v) =
          a • (p.rep x v - diagonal d s x v)
        rw [p.leibniz, diag_leibniz, smul_sub]
        abel }
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change p.rep (x + y) v - diagonal d s (x + y) v =
      (p.rep x v - diagonal d s x v) + (p.rep y v - diagonal d s y v)
    simp only [map_add, LinearMap.add_apply]
    abel
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    change p.rep (c • x) v - diagonal d s (c • x) v =
      c • (p.rep x v - diagonal d s x v)
    simp only [map_smul, LinearMap.smul_apply, smul_sub]

private lemma forget_difference (p : Action e d s) (x : L) :
    forget (difference d s e p x) = p.rep x - diagonal d s x := rfl

private def toCocycle (hd : ∀ x a, e (d x a) = 0) (p : Action e d s) :
    Cocycles e d s where
  oneForm := difference d s e p
  vanishes x v := by
    change fiber e (p.rep x v - diagonal d s x v) = 0
    rw [map_sub, diag_fiber d s e hd, p.reduction, sub_self]
  flat x y := by
    simp only [forget_difference, LieHom.map_lie, diag_lie]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, end_lie, map_sub]
    abel

private def actionEquiv (hd : ∀ x a, e (d x a) = 0) : Cocycles e d s ≃ Action e d s where
  toFun := toAction d s e hd
  invFun := toCocycle d s e hd
  left_inv b := by
    change toCocycle d s e hd (toAction d s e hd b) = b
    cases b
    simp only [toCocycle, Cocycles.mk.injEq]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro v
    change (diagonal d s x v + _) - diagonal d s x v = _
    abel
  right_inv p := by
    have aux (u v : Action e d s) (h : u.rep = v.rep) : u = v := by
      cases u
      cases v
      cases h
      rfl
    apply aux
    apply LieHom.ext
    intro x
    apply LinearMap.ext
    intro v
    change diagonal d s x v + (p.rep x v - diagonal d s x v) = p.rep x v
    abel

private lemma rep_equiv (hd : ∀ x a, e (d x a) = 0) (b : Cocycles e d s) (x : L)
    (v : Bundle A W) :
    (actionEquiv d s e hd b).rep x v = twisted d s b.oneForm x v := rfl

private lemma gauge_iff (hd : ∀ x a, e (d x a) = 0) (b c : Cocycles e d s) :
    Isomorphic (actionEquiv d s e hd b) (actionEquiv d s e hd c) ↔ Gauge b c := by
  change (∃ g : Bundle A W ≃ₗ[A] Bundle A W, ∀ x v,
    g (diagonal d s x v + b.oneForm x v) = diagonal d s x (g v) + c.oneForm x (g v)) ↔ _
  unfold Gauge
  constructor <;> rintro ⟨g, hg⟩ <;> refine ⟨g, fun x v => ?_⟩
  · have h := hg x v
    rw [map_add] at h
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm, add_left_comm, add_assoc] using h
  · have h := hg x v
    rw [sub_eq_sub_iff_add_eq_add] at h
    rw [map_add]
    simpa only [add_comm, add_left_comm, add_assoc] using h

variable [AddCommGroup M] [Module ℂ M]

omit [Algebra ℂ A] [Module ℂ M] in
private lemma coeff_mem [Module A M] {ι : Type*} (B : Module.Basis ι A M)
    (I : Ideal A) {m : M} (hm : m ∈ I • (⊤ : Submodule A M)) (i : ι) :
    B.repr m i ∈ I := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro r hr u _
    simpa [smul_eq_mul] using I.mul_mem_right (B.repr u i) hr
  · intro u v hu hv
    simpa using I.add_mem hu hv

private def fiberBasis [Module A M] [IsScalarTower ℂ A M] [Module.Free A M]
    (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q) :
    Module.Basis (Module.Free.ChooseBasisIndex A M) ℂ W := by
  classical
  let B := Module.Free.chooseBasis A M
  refine Module.Basis.mk (v := fun i => q (B i)) ?_ ?_
  · rw [linearIndependent_iff']
    intro S c hc i hi
    let m : M := ∑ j ∈ S, algebraMap ℂ A (c j) • B j
    have hm : q m = 0 := by
      simpa only [m, map_sum, hq.2.1, AlgHom.commutes, Algebra.algebraMap_self_apply] using hc
    have h := coeff_mem B (RingHom.ker e.toRingHom) ((hq.2.2 m).mp hm) i
    have hr : B.repr m i = algebraMap ℂ A (c i) := by
      simp only [m, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · exact fun h => (h hi).elim
    change e (B.repr m i) = 0 at h
    simpa [hr] using h
  · intro w _
    obtain ⟨m, rfl⟩ := hq.1 w
    rw [← B.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [hq.2.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private def frame [Module A M] [IsScalarTower ℂ A M] [Module.Free A M]
    (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q) : M ≃ₗ[A] Bundle A W :=
  (Module.Free.chooseBasis A M).equiv ((fiberBasis e q hq).baseChange A) (Equiv.refl _)

private lemma frame_fiber [Module A M] [IsScalarTower ℂ A M] [Module.Free A M]
    (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q) (m : M) : fiber e (frame e q hq m) = q m := by
  let B := Module.Free.chooseBasis A M
  conv_lhs => rw [← B.linearCombination_repr m]
  conv_rhs => rw [← B.linearCombination_repr m]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, fiber_smul, hq.2.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  change e (B.repr m i) • fiber e (frame e q hq (B i)) = e (B.repr m i) • q (B i)
  congr 1
  simp [frame, fiberBasis, B, Module.Basis.equiv_apply, Module.Basis.baseChange_apply,
    Module.Basis.coe_mk, fiber_tmul']

private def transport [Module A M] [IsScalarTower ℂ A M]
    (q : M →ₗ[ℂ] W) (t : M ≃ₗ[A] Bundle A W) (ht : ∀ m, fiber e (t m) = q m)
    (p : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (hp : ∀ x a m, p x (a • m) = d x a • m + a • p x m)
    (hr : ∀ x m, q (p x m) = s x (q m)) : Action e d s where
  rep :=
    { toFun := fun x => (t.restrictScalars ℂ).conj (p x)
      map_add' x y := by rw [map_add, map_add]
      map_smul' c x := by simp only [map_smul, RingHom.id_apply]
      map_lie' {x y} := by
        apply LinearMap.ext
        intro v
        simp only [end_lie, LinearEquiv.conj_apply_apply, LieHom.map_lie,
          LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_symm_apply,
          LinearEquiv.symm_apply_apply, map_sub] }
  leibniz x a v := by
    change t (p x (t.symm (a • v))) = d x a • v + a • t (p x (t.symm v))
    rw [map_smul, hp, map_add, map_smul, map_smul, t.apply_symm_apply]
  reduction x v := by
    change fiber e (t (p x (t.symm v))) = _
    rw [ht, hr, ← ht, t.apply_symm_apply]

private lemma transport_iff [Module A M] [IsScalarTower ℂ A M]
    (t : M ≃ₗ[A] Bundle A W) (p : L → Module.End ℂ M)
    (r : L → Module.End ℂ (Bundle A W)) (ht : ∀ x m, t (p x m) = r x (t m))
    (B : Module.Basis ι ℂ (Bundle A W)) :
    (∃ g : Bundle A W ≃ₗ[ℂ] M, ∀ x v, g (diagonal d s x v) = p x (g v)) ↔
      ColumnCriterion B (diagonal d s) r := by
  rw [← column_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.trans (t.restrictScalars ℂ), fun x v => ?_⟩
    change t (g (diagonal d s x v)) = r x (t (g v))
    rw [hg, ht]
  · rintro ⟨g, hg⟩
    refine ⟨g.trans (t.symm.restrictScalars ℂ), fun x v => ?_⟩
    apply t.injective
    change t (t.symm (g (diagonal d s x v))) = t (p x (t.symm (g v)))
    rw [ht, t.apply_symm_apply, t.apply_symm_apply, hg]

private lemma perfect_zero [IsDomain A] [IsNoetherianRing A]
    [Module A M] [IsScalarTower ℂ A M] [Module.Free A M]
    (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q) (hL : Perfect L)
    (p : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (hp : ∀ x (a : A) m, p x (a • m) = a • p x m)
    (hr : ∀ x m, q (p x m) = 0) : ∀ x m, p x m = 0 := by
  let I : Ideal A := RingHom.ker e.toRingHom
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ I := h ▸ Submodule.mem_top
    have : e 1 = 0 := h1
    simp at this
  let P (x : L) : Module.End A M :=
    { toFun := p x
      map_add' := map_add (p x)
      map_smul' := hp x }
  have hbase (x : L) (m : M) : p x m ∈ I • (⊤ : Submodule A M) :=
    (hq.2.2 _).mp (hr x m)
  have hpow (n : ℕ) (x : L) (m : M) :
      p x m ∈ I ^ n • (⊤ : Submodule A M) := by
    induction n generalizing x m with
    | zero =>
      rw [pow_zero, one_smul]
      exact Submodule.mem_top
    | succ n ih =>
      have hcomp (a b : L) : p a (p b m) ∈ I ^ (n + 1) • (⊤ : Submodule A M) := by
        have hmem : p a (p b m) ∈ (I • (⊤ : Submodule A M)).map (P a) :=
          Submodule.mem_map_of_mem (hbase b m)
        rw [Submodule.map_smul''] at hmem
        rw [pow_succ', Submodule.mul_smul]
        have hle : (⊤ : Submodule A M).map (P a) ≤ I ^ n • (⊤ : Submodule A M) := by
          rintro _ ⟨u, _, rfl⟩
          exact ih a u
        exact SetLike.le_def.mp (smul_mono_right I hle) hmem
      have hx : x ∈ Submodule.span ℂ (Set.range fun ab : L × L => ⁅ab.1, ab.2⁆) := by
        rw [show Submodule.span ℂ (Set.range fun ab : L × L => ⁅ab.1, ab.2⁆) = ⊤ from hL]
        exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨⟨a, b⟩, rfl⟩ := hz
        rw [LieHom.map_lie, end_lie]
        exact Submodule.sub_mem _ (hcomp a b) (hcomp b a)
      | zero => simp
      | add u v _ _ hu hv =>
        rw [map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ hu hv
      | smul c u _ hu =>
        rw [map_smul, LinearMap.smul_apply, ← algebraMap_smul A c (p u m)]
        exact Submodule.smul_mem _ _ hu
  intro x m
  let B := Module.Free.chooseBasis A M
  apply B.ext_elem_iff.mpr
  intro i
  have hi : B.repr (p x m) i ∈ (⨅ n : ℕ, I ^ n : Ideal A) :=
    Ideal.mem_iInf.mpr fun n => coeff_mem B _ (hpow n x m) i
  have hsep : (⨅ n : ℕ, I ^ n : Ideal A) = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain I hI
  rw [hsep] at hi
  simpa using hi

private lemma character (h : ¬ Perfect L) :
    ∃ φ : L →ₗ[ℂ] ℂ, (∀ x y : L, φ ⁅x, y⁆ = 0) ∧ ∃ x, φ x ≠ 0 := by
  let S : Submodule ℂ L := Submodule.span ℂ (Set.range fun ab : L × L => ⁅ab.1, ab.2⁆)
  have : Nontrivial (L ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr h
  obtain ⟨z, hz⟩ := exists_ne (0 : L ⧸ S)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S z
  let B := Module.Free.chooseBasis ℂ (L ⧸ S)
  have hB : B.repr (Submodule.Quotient.mk x) ≠ 0 := by
    simpa using hz
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hB
  refine ⟨(B.coord i).comp S.mkQ, fun a b => ?_, x, ?_⟩
  · have hm : ⁅a, b⁆ ∈ S := Submodule.subset_span ⟨(a, b), rfl⟩
    have hz' : S.mkQ ⁅a, b⁆ = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hm
    simp [LinearMap.comp_apply, hz']
  · simpa using hi

private def scalarRep (φ : L →ₗ[ℂ] ℂ) (hφ : ∀ x y : L, φ ⁅x, y⁆ = 0) (a : A) :
    L →ₗ⁅ℂ⁆ Module.End ℂ A where
  toFun x :=
    { toFun := fun f => φ x • (a * f)
      map_add' f g := by simp only [mul_add, smul_add]
      map_smul' c f := by
        change φ x • (a * (c • f)) = c • (φ x • (a * f))
        rw [Algebra.mul_smul_comm, smul_comm (φ x) c] }
  map_add' x y := by
    apply LinearMap.ext
    intro f
    change φ (x + y) • (a * f) = φ x • (a * f) + φ y • (a * f)
    rw [map_add, add_smul]
  map_smul' c x := by
    apply LinearMap.ext
    intro f
    change φ (c • x) • (a * f) = c • (φ x • (a * f))
    rw [map_smul, smul_smul]
    rfl
  map_lie' {x y} := by
    apply LinearMap.ext
    intro f
    rw [end_lie]
    change φ ⁅x, y⁆ • (a * f) =
      φ x • (a * (φ y • (a * f))) - φ y • (a * (φ x • (a * f)))
    simp only [hφ, zero_smul, Algebra.mul_smul_comm, smul_smul, mul_comm (φ y) (φ x), sub_self]

private lemma scalarRep_mul (φ : L →ₗ[ℂ] ℂ) (hφ : ∀ x y : L, φ ⁅x, y⁆ = 0) (a b f : A)
    (x : L) : scalarRep φ hφ a x (b * f) = b * scalarRep φ hφ a x f := by
  change φ x • (a * (b * f)) = b * (φ x • (a * f))
  rw [Algebra.mul_smul_comm, mul_left_comm a b f]

private lemma scalarRep_fiber (φ : L →ₗ[ℂ] ℂ) (hφ : ∀ x y : L, φ ⁅x, y⁆ = 0)
    (a : A) (ha : e a = 0) (x : L) (f : A) : e (scalarRep φ hφ a x f) = 0 := by
  change e.toLinearMap (φ x • (a * f)) = 0
  rw [map_smul]
  change φ x • e (a * f) = 0
  simp [ha]

private lemma scalarRep_nontrivial (φ : L →ₗ[ℂ] ℂ) (hφ : ∀ x y : L, φ ⁅x, y⁆ = 0)
    (a : A) (ha : a ≠ 0) (x : L) (hx : φ x ≠ 0) :
    ¬ ∃ g : A ≃ₗ[ℂ] Bundle A ℂ, ∀ y f, g (scalarRep φ hφ a y f) =
      diagonal (0 : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (0 : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ) y (g f) := by
  rintro ⟨g, hg⟩
  have h := hg x 1
  rw [diag_zero, LinearMap.zero_apply, ← g.map_zero] at h
  have h' : φ x • (a * 1) = 0 := g.injective h
  exact ha ((smul_eq_zero.mp h').resolve_left hx |> fun h => by simpa using h)

private lemma rank_one [IsDomain A] [IsNoetherianRing A] (a : A) (ha : e a = 0)
    (hne : a ≠ 0) :
    Perfect L ↔
      ∀ p : L →ₗ⁅ℂ⁆ Module.End ℂ A,
        (∀ x b f, p x (b * f) = b * p x f) → (∀ x f, e (p x f) = 0) →
        ∃ g : A ≃ₗ[ℂ] Bundle A ℂ, ∀ x f, g (p x f) =
          diagonal (0 : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (0 : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ) x (g f) := by
  constructor
  · intro h p hp hr
    have hz := perfect_zero e e.toLinearMap (presentsScalar e) h p hp hr
    refine ⟨(TensorProduct.rid ℂ A).symm, fun x f => ?_⟩
    rw [hz, diag_zero]
    simp
  · intro h
    by_contra hn
    obtain ⟨φ, hφ, x, hx⟩ := character hn
    exact scalarRep_nontrivial φ hφ a hne x hx
      (h (scalarRep φ hφ a) (fun x b f => scalarRep_mul φ hφ a b f x)
        (scalarRep_fiber e φ hφ a ha))

private lemma complex_abelian (x y : ℂ) : ⁅x, y⁆ = 0 := by
  change x * y - y * x = 0
  rw [mul_comm x y, sub_self]

end

end OMA.Helper_mo_423714

open OMA.S_mo_423714 OMA.Helper_mo_423714
open scoped TensorProduct OMA.S_mo_423714

theorem OMA.solution : type_of% @OMA.S_mo_423714.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A W L _ _ _ _ _ _ e d s hd
    refine ⟨presentsBundle e, actionEquiv d s e hd, rep_equiv d s e hd, gauge_iff d s e hd, ?_⟩
    intro ι B b c
    exact column_iff B (twisted d s b.oneForm) (twisted d s c.oneForm)
  · intro A M W L _ _ _ _ _ _ _ _ _ _ _ e d s q hd hq p hp hr
    let t := frame e q hq
    have ht := frame_fiber e q hq
    let P := transport d s e q t ht p hp hr
    let F := actionEquiv d s e hd
    let b := F.symm P
    have hb (x : L) (m : M) : t (p x m) = twisted d s b.oneForm x (t m) := by
      rw [← rep_equiv d s e hd, show F b = P from F.apply_symm_apply P]
      change t (p x m) = t (p x (t.symm (t m)))
      rw [t.symm_apply_apply]
    exact ⟨t, b, ht, hb, fun B => transport_iff d s t p _ hb B⟩
  · intro A M W L _ _ _ _ _ _ _ _ _ _ _ _ _ e q hq hL p hp hr
    exact perfect_zero e q hq hL p hp hr
  · intro A L _ _ _ _ _ _ e a ha hn
    exact rank_one e a ha hn
  · have hφ (x y : ℂ) : (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ⁅x, y⁆ = 0 := complex_abelian x y
    have hX : lineOrigin Polynomial.X = 0 := by simp [lineOrigin]
    refine ⟨complex_abelian, presentsScalar lineOrigin, scalarRep LinearMap.id hφ Polynomial.X,
      fun x f => rfl, fun x a f => scalarRep_mul LinearMap.id hφ _ a f x,
      scalarRep_fiber lineOrigin LinearMap.id hφ _ hX,
      scalarRep_nontrivial LinearMap.id hφ _ Polynomial.X_ne_zero 1 one_ne_zero⟩
