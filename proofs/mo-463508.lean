import OMAStatements.S_mo_463508
import Mathlib

namespace H463508

variable {R : Type} [CommRing R] [Finite R] [IsPrincipalIdealRing R]

-- Step A: no maximal ideal has zero annihilator: m = (x); if x were a nonzerodivisor,
-- multiplication by x is injective on the finite ring R, hence bijective, so x is a unit.
lemma ann_max (m : Ideal R) (hm : m.IsMaximal) : ∃ s : R, s ≠ 0 ∧ ∀ x ∈ m, x * s = 0 := by
  obtain ⟨x, hx⟩ := (IsPrincipalIdealRing.principal m).principal
  by_contra hne
  push Not at hne
  have hinj : Function.Injective (fun s : R => x * s) := by
    intro s t hst
    by_contra hd
    obtain ⟨z, hz, hz2⟩ := hne (s - t) (sub_ne_zero.2 hd)
    rw [hx, Ideal.submodule_span_eq, Ideal.mem_span_singleton'] at hz
    obtain ⟨r, rfl⟩ := hz
    apply hz2
    simp only at hst
    rw [mul_sub, mul_comm r x, mul_assoc, mul_assoc, mul_left_comm x r s, mul_left_comm x r t, hst,
      sub_self]
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj) 1
  apply hm.ne_top
  rw [Ideal.eq_top_iff_one, hx, Ideal.submodule_span_eq, Ideal.mem_span_singleton']
  exact ⟨y, by simpa [mul_comm] using hy⟩

-- Step B: double annihilator of a principal ideal, by a length count:
-- (a) is isomorphic to R / ann a, ann a = (c), (c) is isomorphic to R / ann c, (a) le ann c, equal lengths.
lemma card_ker_range (a : R) :
    Nat.card (AddMonoidHom.mulRight a).ker * Nat.card (AddMonoidHom.mulRight a).range = Nat.card R := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

lemma double_ann (a b : R) (h : ∀ x : R, x * a = 0 → x * b = 0) : ∃ r : R, b = r * a := by
  have : Finite R := inferInstance
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal (LinearMap.ker (LinearMap.mulRight R a))).principal
  have hcm : ∀ x : R, x * a = 0 ↔ ∃ r, x = r * c := by
    intro x
    have := SetLike.ext_iff.1 hc x
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply, Ideal.submodule_span_eq,
      Ideal.mem_span_singleton'] at this
    rw [this]; exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩
  -- ker of mulRight c equals range of mulRight a
  have hsub : (AddMonoidHom.mulRight a).range ≤ (AddMonoidHom.mulRight c).ker := by
    rintro _ ⟨y, rfl⟩
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulRight]
    have : c * a = 0 := (hcm c).2 ⟨1, (one_mul c).symm⟩
    rw [mul_assoc, mul_comm a c, this, mul_zero]
  have hrc : (AddMonoidHom.mulRight c).range = (AddMonoidHom.mulRight a).ker := by
    ext x
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, AddMonoidHom.coe_mulRight, hcm x]
    exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩
  have e1 := card_ker_range a
  have e2 := card_ker_range c
  rw [hrc] at e2
  have hpos : 0 < Nat.card (AddMonoidHom.mulRight a).ker := Nat.card_pos
  have hcard : Nat.card (AddMonoidHom.mulRight a).range = Nat.card (AddMonoidHom.mulRight c).ker := by
    have := e1.trans e2.symm
    rw [mul_comm (Nat.card (AddMonoidHom.mulRight c).ker)] at this
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have heq : (AddMonoidHom.mulRight a).range = (AddMonoidHom.mulRight c).ker :=
    AddSubgroup.eq_of_le_of_card_ge hsub hcard.symm.le
  have hb : b ∈ (AddMonoidHom.mulRight c).ker := by
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulRight]
    rw [mul_comm]; exact h c ((hcm c).2 ⟨1, (one_mul c).symm⟩)
  rw [← heq] at hb
  obtain ⟨r, hr⟩ := hb
  exact ⟨r, hr.symm⟩

-- Step C: R is self-injective (Baer criterion, every ideal principal, uses Step B).
lemma baer : Module.Baer R R := by
  intro I g
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  have haI : a ∈ I := by rw [ha]; exact Submodule.mem_span_singleton_self a
  have hmem : ∀ y ∈ I, ∃ s : R, y = s * a := by
    intro y hy
    rw [ha, Ideal.submodule_span_eq, Ideal.mem_span_singleton'] at hy
    obtain ⟨s, hs⟩ := hy; exact ⟨s, hs.symm⟩
  have hg : ∀ s : R, ∀ hy : s * a ∈ I, g ⟨s * a, hy⟩ = s * g ⟨a, haI⟩ := by
    intro s hy
    have e : (⟨s * a, hy⟩ : I) = s • ⟨a, haI⟩ := Subtype.ext rfl
    rw [e, g.map_smul, smul_eq_mul]
  obtain ⟨r, hr⟩ := double_ann a (g ⟨a, haI⟩) (fun x hx => by
    have := hg x (by rw [hx]; exact I.zero_mem)
    rw [← this]
    have e : (⟨x * a, by rw [hx]; exact I.zero_mem⟩ : I) = 0 := Subtype.ext hx
    rw [e, map_zero])
  refine ⟨LinearMap.mulRight R r, fun y hy => ?_⟩
  obtain ⟨s, rfl⟩ := hmem y hy
  rw [hg s hy, hr, LinearMap.mulRight_apply]
  ring

lemma dual_quot (m : Ideal R) (hm : m.IsMaximal) :
    Module.length R ((R ⧸ m) →ₗ[R] R) = 1 := by
  let Φ : ((R ⧸ m) →ₗ[R] R) →ₗ[R] R := LinearMap.applyₗ (Submodule.Quotient.mk 1 : R ⧸ m)
  have hΦ : ∀ φ : (R ⧸ m) →ₗ[R] R, Φ φ = φ (Submodule.Quotient.mk 1) := fun φ => rfl
  have hval : ∀ (φ : (R ⧸ m) →ₗ[R] R) (r : R),
      φ (Submodule.Quotient.mk r) = r * φ (Submodule.Quotient.mk 1) := by
    intro φ r
    rw [← smul_eq_mul, ← φ.map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ h
    apply LinearMap.ext; intro q
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective m q
    rw [hval, ← hΦ, h, mul_zero]; rfl
  set J := LinearMap.range Φ with hJ
  have memJ : ∀ j ∈ J, ∀ x ∈ m, x * j = 0 := by
    rintro _ ⟨φ, rfl⟩ x hx
    rw [hΦ, ← hval, (Submodule.Quotient.mk_eq_zero m).2 hx, map_zero]
  have hne : J ≠ ⊥ := by
    obtain ⟨s, hs, hs2⟩ := ann_max m hm
    have hle : m ≤ LinearMap.ker (LinearMap.toSpanSingleton R R s) := by
      intro x hx; simp [hs2 x hx]
    intro hb
    have : Φ (m.liftQ _ hle) ∈ J := LinearMap.mem_range_self _ _
    rw [hb, Submodule.mem_bot, hΦ, Submodule.liftQ_apply] at this
    simp at this
    exact hs this
  have atom : IsAtom J := by
    refine ⟨hne, fun K hK => ?_⟩
    by_contra hK0
    obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    obtain ⟨s0, hs0⟩ := (IsPrincipalIdealRing.principal (J : Ideal R)).principal
    have s0J : s0 ∈ J := by rw [hs0]; exact Submodule.mem_span_singleton_self s0
    have hmem : ∀ y ∈ J, ∃ t : R, y = t * s0 := by
      intro y hy
      rw [hs0, Ideal.submodule_span_eq, Ideal.mem_span_singleton'] at hy
      obtain ⟨t, ht⟩ := hy; exact ⟨t, ht.symm⟩
    obtain ⟨t, rfl⟩ := hmem k (hK.le hk)
    have ht : t ∉ m := fun h => hk0 (memJ s0 s0J t h)
    obtain ⟨u, v, hv, huv⟩ := hm.exists_inv ht
    apply hK.ne
    apply le_antisymm hK.le
    intro j hj
    obtain ⟨w, rfl⟩ := hmem j hj
    have e : w * s0 = (w * u) • (t * s0) + w * (v * s0) := by
      rw [smul_eq_mul]
      have : u * t + v = 1 := by linear_combination huv
      linear_combination (-w * s0) * this
    rw [e, memJ s0 s0J v hv, mul_zero, add_zero]
    exact K.smul_mem _ hk
  have hS : IsSimpleModule R J := (isSimpleModule_iff_isAtom).2 atom
  rw [(LinearEquiv.ofInjective Φ inj).length_eq]
  exact Module.length_eq_one R _

lemma dual_simple (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Module.length R (S →ₗ[R] R) = 1 := by
  obtain ⟨m, hm, ⟨e⟩⟩ := (isSimpleModule_iff_quot_maximal).1 (inferInstance : IsSimpleModule R S)
  rw [← (e.dualMap).length_eq]
  exact dual_quot m hm

lemma dual_exact (M : Type) [AddCommGroup M] [Module R M] (N : Submodule R M) :
    Function.Exact (N.mkQ.dualMap) (N.subtype.dualMap) := by
  intro φ
  constructor
  · intro h
    have hker : N ≤ LinearMap.ker φ := by
      intro x hx
      have := LinearMap.congr_fun h ⟨x, hx⟩
      simpa [LinearMap.dualMap_apply] using this
    exact ⟨N.liftQ φ hker, by ext x; simp [LinearMap.dualMap_apply]⟩
  · rintro ⟨ψ, rfl⟩
    ext x
    simp [LinearMap.dualMap_apply]
    rw [(Submodule.Quotient.mk_eq_zero N).2 x.2, map_zero]

lemma dual_surj (M : Type) [AddCommGroup M] [Module R M] (N : Submodule R M) :
    Function.Surjective (N.subtype.dualMap) := by
  intro ψ
  have hI : Module.Injective R R := baer.injective
  obtain ⟨h, hh⟩ := hI.out N.subtype Subtype.val_injective ψ
  exact ⟨h, by ext x; simp [LinearMap.dualMap_apply]; exact hh x⟩

theorem main_aux : ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
    Nat.card M = n → Module.length R (M →ₗ[R] R) = Module.length R M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ hn
  have hfin : Finite M := Module.finite_of_finite R
  rcases subsingleton_or_nontrivial M with hs | hs
  · have : Subsingleton (M →ₗ[R] R) := ⟨fun a b => by ext x; rw [Subsingleton.elim x 0]; simp⟩
    rw [Module.length_eq_zero, Module.length_eq_zero]
  obtain ⟨N, hN⟩ : ∃ N : Submodule R M, IsCoatom N := by
    rcases eq_top_or_exists_le_coatom (⊥ : Submodule R M) with h | ⟨N, hN, -⟩
    · exact absurd h bot_ne_top
    · exact ⟨N, hN⟩
  have hS : IsSimpleModule R (M ⧸ N) := (isSimpleModule_iff_isCoatom).2 hN
  obtain ⟨x, hx⟩ : ∃ x, x ∉ N := by
    by_contra hc; push Not at hc
    exact hN.1 (eq_top_iff.2 fun x _ => hc x)
  have hlt : Nat.card N < n := hn ▸ Finite.card_subtype_lt hx
  have e1 := Module.length_eq_add_of_exact N.subtype N.mkQ Subtype.val_injective
    (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
  have e2 := Module.length_eq_add_of_exact (N.mkQ.dualMap) (N.subtype.dualMap)
    (LinearMap.dualMap_injective_of_surjective (Submodule.mkQ_surjective N)) (dual_surj M N)
    (dual_exact M N)
  have ihN := ih _ hlt N rfl
  have : (Module.Dual R M) = (M →ₗ[R] R) := rfl
  rw [Module.length_eq_one (R := R) (M := M ⧸ N)] at e1
  rw [e1, ← ihN]
  rw [dual_simple (M ⧸ N)] at e2
  exact e2.trans (add_comm _ _)

end H463508

theorem OMA.solution : type_of% @OMA.S_mo_463508.main := by
  intro R _ _ _ M _ _ _
  exact H463508.main_aux _ M rfl
