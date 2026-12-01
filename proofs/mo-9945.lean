import OMAStatements.S_mo_9945

open Set
open scoped ContinuousMap

private theorem ringHom_eq_evaluation {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (χ : C(X, ℝ) →+* ℝ) : ∃ x : X, ∀ f : C(X, ℝ), χ f = f x := by
  let K := {f : C(X, ℝ) // χ f = 0}
  let Z (f : K) : Set X := {x | f.val x = 0}
  let : Nonempty K := ⟨⟨0, map_zero χ⟩⟩
  have closed_Z (f : K) : IsClosed (Z f) :=
    isClosed_eq f.val.continuous continuous_const
  -- A kernel element has a zero, and the sum of two squares has both zero sets as its intersection.
  have nonempty_Z (f : K) : (Z f).Nonempty := by
    by_contra h
    have hf : IsUnit f.val :=
      (ContinuousMap.isUnit_iff_forall_ne_zero f.val).mpr fun x hx => h ⟨x, hx⟩
    have hu := hf.map χ
    rw [f.property] at hu
    exact not_isUnit_zero hu
  have directed_Z : Directed (· ⊇ ·) Z := by
    intro f g
    let k : K := ⟨f.val ^ 2 + g.val ^ 2, by simp [f.property, g.property]⟩
    have common_zero {x : X} (hx : x ∈ Z k) : f.val x = 0 ∧ g.val x = 0 := by
      change (f.val ^ 2 + g.val ^ 2) x = 0 at hx
      simp only [ContinuousMap.add_apply, ContinuousMap.pow_apply] at hx
      constructor <;> nlinarith [sq_nonneg (f.val x), sq_nonneg (g.val x)]
    exact ⟨k, fun _ hx => (common_zero hx).1, fun _ hx => (common_zero hx).2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Z directed_Z nonempty_Z (fun f => (closed_Z f).isCompact) closed_Z
  refine ⟨x, fun f => ?_⟩
  let constants : ℝ →+* C(X, ℝ) := ContinuousMap.C
  have fixes_constant (r : ℝ) : χ (constants r) = r :=
    Real.ringHom_apply (χ.comp constants) r
  let g : K := ⟨f - constants (χ f), by rw [map_sub, fixes_constant, sub_self]⟩
  have hg : x ∈ Z g := Set.mem_iInter.mp hx g
  change (f - constants (χ f)) x = 0 at hg
  exact (sub_eq_zero.mp (show f x - χ f = 0 from hg)).symm

-- adapted from `hg` in proofs/mo-322054.lean
private theorem separate_point_closed {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [T1Space X] {s : Set X} (hs : IsClosed s) {x : X} (hx : x ∉ s) :
    ∃ f : C(X, ℝ), EqOn f (fun _ => 0) s ∧ f x = 1 := by
  obtain ⟨f, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed
    hs isClosed_singleton (Set.disjoint_singleton_right.mpr hx)
  exact ⟨f, h0, h1 rfl⟩

private theorem eq_of_real_evaluations {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [T1Space X] {x y : X} (h : ∀ f : C(X, ℝ), f x = f y) : x = y := by
  by_contra hxy
  obtain ⟨f, hf, hfx⟩ := separate_point_closed (s := {y}) isClosed_singleton
    (fun hm => hxy (Set.mem_singleton_iff.mp hm))
  exact one_ne_zero (hfx.symm.trans ((h f).trans (hf rfl)))

private theorem continuous_of_real_compositions {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [NormalSpace X] [T1Space X]
    {h : Y → X} (hc : ∀ f : C(X, ℝ), Continuous (f ∘ h)) : Continuous h := by
  apply continuous_def.mpr
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨f, hf, hfy⟩ := separate_point_closed hU.isClosed_compl
    (show h y ∉ Uᶜ from fun hn => hn hy)
  refine ⟨{z | f (h z) ≠ 0}, ?_, isOpen_ne.preimage (hc f), ?_⟩
  · intro z hz
    by_contra hn
    exact hz (hf (show h z ∈ Uᶜ from hn))
  · exact fun hz => one_ne_zero (hfy.symm.trans hz)

private theorem ringEquiv_eq_pullback {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] (Φ : C(X, ℝ) ≃+* C(Y, ℝ)) :
    ∃ h : Y → X, ∀ (f : C(X, ℝ)) (y : Y), (Φ f) y = f (h y) := by
  have eval (y : Y) := ringHom_eq_evaluation
    ((ContinuousMap.evalAlgHom ℝ ℝ y).toRingHom.comp Φ.toRingHom)
  choose h hh using eval
  exact ⟨h, fun f y => hh y f⟩

theorem OMA.solution : type_of% @OMA.S_mo_9945.main := by
  intro X Y _ _ _ _ _ _ _ _ Φ
  obtain ⟨h, hh⟩ := ringEquiv_eq_pullback Φ
  obtain ⟨k, hk⟩ := ringEquiv_eq_pullback Φ.symm
  have leftInverse : Function.LeftInverse k h := by
    intro y
    apply eq_of_real_evaluations
    intro g
    rw [← hk g (h y), ← hh (Φ.symm g) y, Φ.apply_symm_apply]
  have rightInverse : Function.RightInverse k h := by
    intro x
    apply eq_of_real_evaluations
    intro f
    rw [← hh f (k x), ← hk (Φ f) x, Φ.symm_apply_apply]
  let e : Y ≃ₜ X :=
    { toFun := h
      invFun := k
      left_inv := leftInverse
      right_inv := rightInverse
      continuous_toFun := continuous_of_real_compositions fun f => by
        simpa only [Function.comp_def, ← hh f] using (Φ f).continuous
      continuous_invFun := continuous_of_real_compositions fun g => by
        simpa only [Function.comp_def, ← hk g] using (Φ.symm g).continuous }
  refine ⟨e, hh, fun e' he' => ?_⟩
  apply Homeomorph.ext
  intro y
  apply eq_of_real_evaluations
  intro f
  exact (he' f y).symm.trans (hh f y)
