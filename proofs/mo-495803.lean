import OMAStatements.S_mo_495803

/-!
# Existence of a nonlinear irreducible representation with kernel meeting a non-normal cyclic subgroup trivially

Given a finite non-abelian group `G` and `g ∈ G`, we construct a faithful character `χ` of `⟨g⟩`
and induce it to a subrepresentation `indSub` of the complex left regular representation of `G`.
Because `indSub` is faithful and every nonzero subrepresentation of `indSub` contains a vector
nonzero at `1` on which `x ∈ ⟨g⟩` acts by `χ(x)`, any constituent of `indSub` has kernel
intersecting `⟨g⟩` trivially. Using a `G`-invariant Hermitian inner product on `G → ℂ` to take
orthogonal complements, we decompose `indSub` by strong induction on dimension and pick an
irreducible constituent acting nontrivially on a non-identity commutator `[a, b]`, which
necessarily has dimension at least `2`.
-/

namespace OMA.Proof_mo_495803

open scoped BigOperators

universe u

section Character

variable {G : Type u} [Group G] [Finite G]

noncomputable def chiVal (g : G) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (orderOf g : ℂ))

lemma orderOf_pos_of_finite (g : G) : 0 < orderOf g :=
  (isOfFinOrder_of_finite g).orderOf_pos

lemma chiVal_well_defined (g : G) {k₁ k₂ : ℤ} (h : g ^ k₁ = g ^ k₂) :
    chiVal g k₁ = chiVal g k₂ := by
  have hsub : g ^ (k₁ - k₂) = 1 := by
    rw [zpow_sub, h, mul_inv_cancel]
  have hdvd : (orderOf g : ℤ) ∣ (k₁ - k₂) := orderOf_dvd_iff_zpow_eq_one.mpr hsub
  rcases hdvd with ⟨m, hm⟩
  have hk : k₁ = k₂ + (orderOf g : ℤ) * m := by omega
  have hn : (orderOf g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos_of_finite g).ne'
  dsimp [chiVal]
  rw [hk]
  push_cast
  have hexp :
      2 * Real.pi * Complex.I * ((k₂ : ℂ) + (orderOf g : ℂ) * (m : ℂ)) / (orderOf g : ℂ) =
      2 * Real.pi * Complex.I * (k₂ : ℂ) / (orderOf g : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma chiVal_eq_one_iff (g : G) (k : ℤ) :
    chiVal g k = 1 ↔ g ^ k = 1 := by
  rw [← orderOf_dvd_iff_zpow_eq_one]
  dsimp [chiVal]
  rw [Complex.exp_eq_one_iff]
  have hn : (orderOf g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos_of_finite g).ne'
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨m, hm⟩
    have h1 : (k : ℂ) = (m : ℂ) * (orderOf g : ℂ) := by
      have h2 := congrArg (fun z : ℂ => z * (orderOf g : ℂ)) hm
      have h3 : 2 * Real.pi * Complex.I * (k : ℂ) / (orderOf g : ℂ) * (orderOf g : ℂ) =
          (2 * Real.pi * Complex.I) * (k : ℂ) := by
        field_simp [hn]
      have h4 : (m : ℂ) * (2 * Real.pi * Complex.I) * (orderOf g : ℂ) =
          (2 * Real.pi * Complex.I) * ((m : ℂ) * (orderOf g : ℂ)) := by ring
      rw [h3, h4] at h2
      exact mul_left_cancel₀ hpi h2
    have hcast : ((k : ℤ) : ℂ) = (((orderOf g : ℤ) * m : ℤ) : ℂ) := by
      push_cast
      linear_combination h1
    exact ⟨m, Int.cast_injective hcast⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp [hn]

noncomputable def chi (g : G) (x : G) : ℂ :=
  if hx : x ∈ Subgroup.zpowers g then
    chiVal g (Classical.choose (Subgroup.mem_zpowers_iff.mp hx))
  else 0

lemma chi_zpow (g : G) (k : ℤ) : chi g (g ^ k) = chiVal g k := by
  have hx : g ^ k ∈ Subgroup.zpowers g := Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
  simp only [chi, hx, ↓reduceDIte]
  exact chiVal_well_defined g (Classical.choose_spec (Subgroup.mem_zpowers_iff.mp hx))

lemma chi_one (g : G) : chi g 1 = 1 := by
  have h1 : (1 : G) = g ^ (0 : ℤ) := (zpow_zero g).symm
  rw [h1, chi_zpow]
  simp [chiVal]

lemma chi_mul (g : G) {x y : G} (hx : x ∈ Subgroup.zpowers g) (hy : y ∈ Subgroup.zpowers g) :
    chi g (x * y) = chi g x * chi g y := by
  rcases Subgroup.mem_zpowers_iff.mp hx with ⟨a, rfl⟩
  rcases Subgroup.mem_zpowers_iff.mp hy with ⟨b, rfl⟩
  rw [← zpow_add, chi_zpow, chi_zpow, chi_zpow]
  dsimp [chiVal]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

lemma chi_ne_zero (g : G) {x : G} (hx : x ∈ Subgroup.zpowers g) : chi g x ≠ 0 := by
  rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
  rw [chi_zpow]
  exact Complex.exp_ne_zero _

lemma chi_inv (g : G) {x : G} (hx : x ∈ Subgroup.zpowers g) : chi g x⁻¹ = (chi g x)⁻¹ := by
  have hmul := chi_mul g hx (Subgroup.inv_mem _ hx)
  rw [mul_inv_cancel, chi_one] at hmul
  exact eq_inv_of_mul_eq_one_right hmul.symm

lemma chi_eq_one_iff (g : G) {x : G} (hx : x ∈ Subgroup.zpowers g) :
    chi g x = 1 ↔ x = 1 := by
  rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
  rw [chi_zpow, chiVal_eq_one_iff]

end Character

section LeftRegular

variable (G : Type u) [Group G]

noncomputable def leftReg : Representation ℂ G (G → ℂ) where
  toFun a :=
    { toFun := fun f y => f (a⁻¹ * y)
      map_add' := fun f₁ f₂ => rfl
      map_smul' := fun c f => rfl }
  map_one' := by
    ext f y
    simp
  map_mul' a b := by
    ext f y
    simp [mul_inv_rev, mul_assoc]

@[simp]
lemma leftReg_apply (a : G) (f : G → ℂ) (y : G) :
    leftReg G a f y = f (a⁻¹ * y) := rfl

end LeftRegular

section Induced

variable {G : Type u} [Group G] [Finite G]

noncomputable def indSub (g : G) : Subrepresentation (leftReg G) where
  toSubmodule :=
    { carrier := { f : G → ℂ | ∀ y : G, ∀ h ∈ Subgroup.zpowers g, f (y * h) = (chi g h)⁻¹ * f y }
      zero_mem' := by
        intro y h _
        simp
      add_mem' := by
        intro f₁ f₂ hf₁ hf₂ y h hh
        simp [hf₁ y h hh, hf₂ y h hh, mul_add]
      smul_mem' := by
        intro c f hf y h hh
        simp only [Pi.smul_apply, smul_eq_mul, hf y h hh]
        ring }
  apply_mem_toSubmodule := by
    intro a f hf y h hh
    simp only [leftReg_apply] at hf ⊢
    rw [← mul_assoc]
    exact hf (a⁻¹ * y) h hh

lemma sub_indSub_ker_trivial (g : G) (U : Subrepresentation (leftReg G))
    (hU : U ≤ indSub g) (hne : U ≠ ⊥) :
    ∀ x ∈ Subgroup.zpowers g, U.toRepresentation x = 1 → x = 1 := by
  intro x hx hUx
  have hne_sub : U.toSubmodule ≠ ⊥ := by
    intro hbot
    apply hne
    exact Subrepresentation.ext hbot
  obtain ⟨f, hfU, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_sub
  have hy_ex : ∃ y : G, f y ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hf0
    ext y
    exact hnone y
  obtain ⟨y, hy⟩ := hy_ex
  let f₁ : G → ℂ := leftReg G y⁻¹ f
  have hf₁U : f₁ ∈ U.toSubmodule := U.apply_mem_toSubmodule y⁻¹ hfU
  have hf₁Ind : f₁ ∈ (indSub g).toSubmodule := hU hf₁U
  have hf₁_one : f₁ 1 ≠ 0 := by
    simpa [f₁] using hy
  have hact : leftReg G x f₁ = f₁ := by
    have h1 := congrArg (fun T : U.toSubmodule →ₗ[ℂ] U.toSubmodule => (T ⟨f₁, hf₁U⟩).1) hUx
    simpa [Subrepresentation.toRepresentation] using h1
  have hval : f₁ (x⁻¹ * 1) = f₁ 1 := congrArg (fun φ : G → ℂ => φ 1) hact
  rw [mul_one, ← one_mul x⁻¹] at hval
  have hind := hf₁Ind 1 x⁻¹ (Subgroup.inv_mem _ hx)
  rw [chi_inv g hx, inv_inv] at hind
  rw [hind] at hval
  have hchi : chi g x = 1 := by
    have h2 : (chi g x - 1) * f₁ 1 = 0 := by linear_combination hval
    rcases mul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hf₁_one
  exact (chi_eq_one_iff g hx).mp hchi

end Induced

section InnerProduct

variable {G : Type u} [Fintype G]

noncomputable def inner (f₁ f₂ : G → ℂ) : ℂ :=
  ∑ y : G, starRingEnd ℂ (f₁ y) * f₂ y

lemma inner_add_right (f₁ f₂ f₃ : G → ℂ) :
    inner f₁ (f₂ + f₃) = inner f₁ f₂ + inner f₁ f₃ := by
  simp [inner, mul_add, Finset.sum_add_distrib]

lemma inner_smul_right (f₁ f₂ : G → ℂ) (c : ℂ) :
    inner f₁ (c • f₂) = c * inner f₁ f₂ := by
  simp only [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  ring

lemma inner_add_left (f₁ f₂ f₃ : G → ℂ) :
    inner (f₁ + f₂) f₃ = inner f₁ f₃ + inner f₂ f₃ := by
  simp [inner, add_mul, Finset.sum_add_distrib]

lemma inner_smul_left (f₁ f₂ : G → ℂ) (c : ℂ) :
    inner (c • f₁) f₂ = starRingEnd ℂ c * inner f₁ f₂ := by
  simp only [inner, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  ring

lemma inner_sum_left {ι : Type*} (s : Finset ι) (u : ι → (G → ℂ)) (v : G → ℂ) :
    inner (∑ i ∈ s, u i) v = ∑ i ∈ s, inner (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, inner_add_left, ih, Finset.sum_insert ha]

lemma inner_self_eq_zero_iff (f : G → ℂ) : inner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hre : (inner f f).re = 0 := by rw [h, Complex.zero_re]
    have hsum : ∑ y : G, ((f y).re * (f y).re + (f y).im * (f y).im) = 0 := by
      dsimp [inner] at hre
      rw [Complex.re_sum] at hre
      refine Eq.trans ?_ hre
      refine Finset.sum_congr rfl ?_
      intro y _
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).mp hsum
    ext y
    have hy := hall y (Finset.mem_univ y)
    have hrey : (f y).re = 0 := by nlinarith
    have himy : (f y).im = 0 := by nlinarith
    exact Complex.ext hrey himy
  · rintro rfl
    simp [inner]

variable [Group G]

lemma inner_leftReg (a : G) (f₁ f₂ : G → ℂ) :
    inner (leftReg G a f₁) (leftReg G a f₂) = inner f₁ f₂ := by
  dsimp [inner, leftReg]
  exact Equiv.sum_comp (Equiv.mulLeft a⁻¹) (fun y => starRingEnd ℂ (f₁ y) * f₂ y)

noncomputable def orthSub (U V : Subrepresentation (leftReg G)) : Subrepresentation (leftReg G) where
  toSubmodule :=
    { carrier := { v : G → ℂ | v ∈ V.toSubmodule ∧ ∀ u ∈ U.toSubmodule, inner u v = 0 }
      zero_mem' := by
        refine ⟨V.toSubmodule.zero_mem, ?_⟩
        intro u _
        simp [inner]
      add_mem' := by
        rintro v₁ v₂ ⟨hv₁, ho₁⟩ ⟨hv₂, ho₂⟩
        refine ⟨V.toSubmodule.add_mem hv₁ hv₂, ?_⟩
        intro u hu
        rw [inner_add_right, ho₁ u hu, ho₂ u hu, add_zero]
      smul_mem' := by
        rintro c v ⟨hv, ho⟩
        refine ⟨V.toSubmodule.smul_mem c hv, ?_⟩
        intro u hu
        rw [inner_smul_right, ho u hu, mul_zero] }
  apply_mem_toSubmodule := by
    rintro a v ⟨hv, ho⟩
    refine ⟨V.apply_mem_toSubmodule a hv, ?_⟩
    intro u hu
    have hau : leftReg G a⁻¹ u ∈ U.toSubmodule := U.apply_mem_toSubmodule a⁻¹ hu
    have h1 := ho (leftReg G a⁻¹ u) hau
    have h2 : inner u (leftReg G a v) = inner (leftReg G a (leftReg G a⁻¹ u)) (leftReg G a v) := by
      have haa : leftReg G a (leftReg G a⁻¹ u) = u := by
        have hmul : (leftReg G a) * (leftReg G a⁻¹) = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one]
        exact congrArg (fun T : (G → ℂ) →ₗ[ℂ] (G → ℂ) => T u) hmul
      rw [haa]
    rw [h2, inner_leftReg, h1]

lemma orthSub_le (U V : Subrepresentation (leftReg G)) : orthSub U V ≤ V :=
  fun _ hv => hv.1

lemma orthSub_inf_eq_bot (U V : Subrepresentation (leftReg G)) :
    U ⊓ orthSub U V = ⊥ := by
  apply Subrepresentation.ext
  rw [Subrepresentation.toSubmodule_inf]
  change U.toSubmodule ⊓ (orthSub U V).toSubmodule = ⊥
  rw [eq_bot_iff]
  intro v hv
  rcases Submodule.mem_inf.mp hv with ⟨hvU, _, hvo⟩
  have h0 : inner v v = 0 := hvo v hvU
  exact (inner_self_eq_zero_iff v).mp h0

lemma orthSub_sup_eq (U V : Subrepresentation (leftReg G)) (hUV : U ≤ V) :
    U ⊔ orthSub U V = V := by
  let r := Module.finrank ℂ U.toSubmodule
  let b : Module.Basis (Fin r) ℂ U.toSubmodule := Module.finBasis ℂ U.toSubmodule
  let Φ : V.toSubmodule →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun v i => inner (b i).1 v.1
      map_add' := fun v₁ v₂ => by ext i; exact inner_add_right _ _ _
      map_smul' := fun c v => by ext i; exact inner_smul_right _ _ _ }
  have hker_mem : ∀ v : V.toSubmodule,
      v ∈ LinearMap.ker Φ ↔ v.1 ∈ (orthSub U V).toSubmodule := by
    intro v
    constructor
    · intro hv
      refine ⟨v.2, ?_⟩
      intro u hu
      have hrepr : u = ∑ i : Fin r, (b.repr ⟨u, hu⟩ i) • (b i).1 := by
        calc u = (⟨u, hu⟩ : U.toSubmodule).1 := rfl
          _ = (∑ i : Fin r, (b.repr ⟨u, hu⟩ i) • (b i)).1 := by rw [b.sum_repr ⟨u, hu⟩]
          _ = ∑ i : Fin r, (b.repr ⟨u, hu⟩ i) • (b i).1 := by
            rw [AddSubmonoidClass.coe_finsetSum]
            refine Finset.sum_congr rfl ?_
            intro i _
            rfl
      rw [hrepr, inner_sum_left]
      refine Finset.sum_eq_zero ?_
      intro i _
      rw [inner_smul_left]
      have hvi : inner (b i).1 v.1 = 0 := congrFun (LinearMap.mem_ker.mp hv) i
      rw [hvi, mul_zero]
    · intro hv
      rw [LinearMap.mem_ker]
      ext i
      exact hv.2 (b i).1 (b i).2
  let eKer : LinearMap.ker Φ ≃ₗ[ℂ] (orthSub U V).toSubmodule :=
    { toFun := fun ⟨v, hv⟩ => ⟨v.1, (hker_mem v).mp hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ⟨v, hv⟩ => ⟨⟨v, hv.1⟩, (hker_mem ⟨v, hv.1⟩).mpr hv⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hrank_ker : Module.finrank ℂ (LinearMap.ker Φ) =
      Module.finrank ℂ (orthSub U V).toSubmodule :=
    LinearEquiv.finrank_eq eKer
  have hrank_range : Module.finrank ℂ (LinearMap.range Φ) ≤ r := by
    calc Module.finrank ℂ (LinearMap.range Φ)
        ≤ Module.finrank ℂ (Fin r → ℂ) := Submodule.finrank_le (LinearMap.range Φ)
      _ = r := Module.finrank_fin_fun ℂ
  have hrank_V := LinearMap.finrank_range_add_finrank_ker Φ
  have hsum_ge : Module.finrank ℂ V.toSubmodule ≤
      Module.finrank ℂ U.toSubmodule + Module.finrank ℂ (orthSub U V).toSubmodule := by
    change Module.finrank ℂ V.toSubmodule ≤ r + Module.finrank ℂ (orthSub U V).toSubmodule
    omega
  have hsup_le : U ⊔ orthSub U V ≤ V := sup_le hUV (orthSub_le U V)
  have hsup_le_sub : U.toSubmodule ⊔ (orthSub U V).toSubmodule ≤ V.toSubmodule := hsup_le
  have hinf_bot : U.toSubmodule ⊓ (orthSub U V).toSubmodule = ⊥ := by
    rw [← Subrepresentation.toSubmodule_inf, orthSub_inf_eq_bot U V]
    rfl
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule (orthSub U V).toSubmodule
  rw [hinf_bot, finrank_bot, add_zero] at hdim
  have hsup_le_dim : Module.finrank ℂ ↥(U.toSubmodule ⊔ (orthSub U V).toSubmodule) ≤
      Module.finrank ℂ V.toSubmodule :=
    Submodule.finrank_mono hsup_le_sub
  have hsup_eq_dim : Module.finrank ℂ ↥(U.toSubmodule ⊔ (orthSub U V).toSubmodule) =
      Module.finrank ℂ V.toSubmodule := by
    omega
  exact Subrepresentation.ext (Submodule.eq_of_le_of_finrank_eq hsup_le_sub hsup_eq_dim)

end InnerProduct

section Reduction

variable {G : Type u} [Group G] [Fintype G]

omit [Fintype G] in
lemma sub_bot_of_toSubmodule_bot {V : Subrepresentation (leftReg G)}
    (W : Subrepresentation V.toRepresentation)
    (h : Submodule.map V.toSubmodule.subtype W.toSubmodule = ⊥) : W = ⊥ := by
  apply Subrepresentation.ext
  change W.toSubmodule = ⊥
  rw [eq_bot_iff]
  intro w hw
  have hmem : (V.toSubmodule.subtype w) ∈ Submodule.map V.toSubmodule.subtype W.toSubmodule :=
    Submodule.mem_map_of_mem hw
  rw [h, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

omit [Fintype G] in
lemma sub_top_of_toSubmodule_top {V : Subrepresentation (leftReg G)}
    (W : Subrepresentation V.toRepresentation)
    (h : Submodule.map V.toSubmodule.subtype W.toSubmodule = V.toSubmodule) : W = ⊤ := by
  apply Subrepresentation.ext
  change W.toSubmodule = ⊤
  rw [eq_top_iff]
  intro v _
  have hv : v.1 ∈ Submodule.map V.toSubmodule.subtype W.toSubmodule := by
    rw [h]
    exact v.2
  rcases Submodule.mem_map.mp hv with ⟨w, hw, hwv⟩
  have hvw : v = w := Subtype.ext hwv.symm
  rwa [hvw]

omit [Fintype G] in
lemma isIrreducible_of_minimal (V : Subrepresentation (leftReg G))
    (hnt : V ≠ ⊥)
    (hmin : ∀ W : Subrepresentation (leftReg G), W ≤ V → W = ⊥ ∨ W = V) :
    V.toRepresentation.IsIrreducible := by
  have hnt_sub : Nontrivial (Subrepresentation V.toRepresentation) := by
    have hVnt : V.toSubmodule ≠ ⊥ := fun h => hnt (Subrepresentation.ext h)
    obtain ⟨v, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVnt
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro hbt
    have hvmem : (⟨v, hv0.1⟩ : V.toSubmodule) ∈ (⊤ : Subrepresentation V.toRepresentation).toSubmodule :=
      trivial
    rw [← hbt] at hvmem
    exact hv0.2 (congrArg Subtype.val hvmem)
  refine @IsSimpleOrder.mk (Subrepresentation V.toRepresentation) _ _ hnt_sub ?_
  intro W
  let W' : Subrepresentation (leftReg G) :=
    { toSubmodule := Submodule.map V.toSubmodule.subtype W.toSubmodule
      apply_mem_toSubmodule := by
        intro a x hx
        rcases Submodule.mem_map.mp hx with ⟨w, hw, rfl⟩
        exact Submodule.mem_map.mpr ⟨V.toRepresentation a w, W.apply_mem_toSubmodule a hw, rfl⟩ }
  have hW'le : W' ≤ V := by
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨w, _, rfl⟩
    exact w.2
  rcases hmin W' hW'le with hbot | htop
  · left
    exact sub_bot_of_toSubmodule_bot W (congrArg Subrepresentation.toSubmodule hbot)
  · right
    exact sub_top_of_toSubmodule_top W (congrArg Subrepresentation.toSubmodule htop)

lemma exists_irred_of_not_trivial (c : G) :
    ∀ (d : ℕ) (V : Subrepresentation (leftReg G)),
      Module.finrank ℂ V.toSubmodule = d →
      V.toRepresentation c ≠ 1 →
      ∃ U : Subrepresentation (leftReg G),
        U ≤ V ∧ U.toRepresentation.IsIrreducible ∧ U.toRepresentation c ≠ 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V hd hVc
    have hVnt : V ≠ ⊥ := by
      intro hbot
      apply hVc
      ext v
      have hVbot : V.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
      have hv0 : v = 0 := by
        have hvmem : v.1 ∈ (⊥ : Submodule ℂ (G → ℂ)) := hVbot ▸ v.2
        rw [Submodule.mem_bot] at hvmem
        exact Subtype.ext hvmem
      subst hv0
      simp
    by_cases hirr : ∀ W : Subrepresentation (leftReg G), W ≤ V → W = ⊥ ∨ W = V
    · exact ⟨V, le_rfl, isIrreducible_of_minimal V hVnt hirr, hVc⟩
    · push Not at hirr
      rcases hirr with ⟨V₁, hV₁le, hV₁ne_bot, hV₁ne_V⟩
      let V₂ := orthSub V₁ V
      have hV₂le : V₂ ≤ V := orthSub_le V₁ V
      have hsup : V₁ ⊔ V₂ = V := orthSub_sup_eq V₁ V hV₁le
      have hV₁_lt : V₁.toSubmodule < V.toSubmodule := lt_of_le_of_ne hV₁le (by
        intro h
        exact hV₁ne_V (Subrepresentation.ext h))
      have hd₁_lt : Module.finrank ℂ V₁.toSubmodule < d := by
        rw [← hd]
        exact Submodule.finrank_lt_finrank_of_lt hV₁_lt
      have hV₂ne_V : V₂ ≠ V := by
        intro hV₂eq
        have hinf : V₁ ⊓ V₂ = ⊥ := orthSub_inf_eq_bot V₁ V
        rw [hV₂eq, inf_of_le_left hV₁le] at hinf
        exact hV₁ne_bot hinf
      have hV₂_lt : V₂.toSubmodule < V.toSubmodule := lt_of_le_of_ne hV₂le (by
        intro h
        exact hV₂ne_V (Subrepresentation.ext h))
      have hd₂_lt : Module.finrank ℂ V₂.toSubmodule < d := by
        rw [← hd]
        exact Submodule.finrank_lt_finrank_of_lt hV₂_lt
      by_cases hV₁c : V₁.toRepresentation c ≠ 1
      · obtain ⟨U, hUV₁, hUirr, hUc⟩ := ih _ hd₁_lt V₁ rfl hV₁c
        exact ⟨U, hUV₁.trans hV₁le, hUirr, hUc⟩
      · push Not at hV₁c
        have hV₂c : V₂.toRepresentation c ≠ 1 := by
          intro hV₂c
          apply hVc
          apply LinearMap.ext
          rintro ⟨v, hv⟩
          apply Subtype.ext
          have hvsup : v ∈ V₁.toSubmodule ⊔ V₂.toSubmodule := by
            rw [← Subrepresentation.toSubmodule_sup, hsup]
            exact hv
          rcases Submodule.mem_sup.mp hvsup with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          have hc1 : leftReg G c v₁ = v₁ := by
            have := congrArg (fun T : V₁.toSubmodule →ₗ[ℂ] V₁.toSubmodule =>
              (T ⟨v₁, hv₁⟩).1) hV₁c
            simpa [Subrepresentation.toRepresentation] using this
          have hc2 : leftReg G c v₂ = v₂ := by
            have := congrArg (fun T : V₂.toSubmodule →ₗ[ℂ] V₂.toSubmodule =>
              (T ⟨v₂, hv₂⟩).1) hV₂c
            simpa [Subrepresentation.toRepresentation] using this
          change (leftReg G c) (v₁ + v₂) = v₁ + v₂
          rw [map_add, hc1, hc2]
        obtain ⟨U, hUV₂, hUirr, hUc⟩ := ih _ hd₂_lt V₂ rfl hV₂c
        exact ⟨U, hUV₂.trans hV₂le, hUirr, hUc⟩

omit [Fintype G] in
lemma two_le_finrank_of_commutator_ne_one {W : Type u} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (a b : G)
    (hcomm : ρ (a * b * a⁻¹ * b⁻¹) ≠ 1) :
    2 ≤ Module.finrank ℂ W := by
  by_contra hlt
  push Not at hlt
  have hcases : Module.finrank ℂ W = 0 ∨ Module.finrank ℂ W = 1 := by omega
  rcases hcases with h0 | h1
  · have : Subsingleton W := Module.finrank_zero_iff.mp h0
    apply hcomm
    ext w
    exact Subsingleton.elim _ _
  · let e : Module.Basis (Fin 1) ℂ W := Module.finBasisOfFinrankEq ℂ W h1
    have hscalar : ∀ (T : W →ₗ[ℂ] W), ∃ μ : ℂ, ∀ w : W, T w = μ • w := by
      intro T
      refine ⟨e.repr (T (e 0)) 0, ?_⟩
      intro w
      have hw : w = (e.repr w 0) • (e 0) := by
        have hsum := e.sum_repr w
        simpa [Fin.sum_univ_one] using hsum.symm
      have hTe : T (e 0) = (e.repr (T (e 0)) 0) • (e 0) := by
        have hsum := e.sum_repr (T (e 0))
        simpa [Fin.sum_univ_one] using hsum.symm
      conv_lhs => rw [hw, map_smul, hTe, smul_smul, mul_comm, ← smul_smul]
      rw [← hw]
    obtain ⟨μa, hμa⟩ := hscalar (ρ a)
    obtain ⟨μb, hμb⟩ := hscalar (ρ b)
    have hmul : ρ (a * b) = ρ (b * a) := by
      rw [map_mul, map_mul]
      ext w
      simp [hμa, hμb, smul_smul, mul_comm]
    apply hcomm
    calc ρ (a * b * a⁻¹ * b⁻¹)
        = ρ ((a * b) * (b * a)⁻¹) := by simp [mul_assoc, mul_inv_rev]
      _ = ρ (a * b) * ρ ((b * a)⁻¹) := map_mul ρ _ _
      _ = ρ (b * a) * ρ ((b * a)⁻¹) := by rw [hmul]
      _ = ρ ((b * a) * (b * a)⁻¹) := (map_mul ρ _ _).symm
      _ = ρ 1 := by rw [mul_inv_cancel]
      _ = 1 := map_one ρ

end Reduction

end OMA.Proof_mo_495803

theorem OMA.solution : type_of% @OMA.S_mo_495803.main := by
  classical
  intro G _ _ hnonab g _
  let _instFintype : Fintype G := Fintype.ofFinite G
  have hcomm_ex : ∃ a b : G, a * b ≠ b * a := by
    by_contra h
    push Not at h
    exact hnonab h
  obtain ⟨a, b, hab⟩ := hcomm_ex
  let c : G := a * b * a⁻¹ * b⁻¹
  have hc1 : c ≠ 1 := by
    intro h
    apply hab
    calc a * b = c * (b * a) := by simp [c, mul_assoc]
      _ = 1 * (b * a) := by rw [h]
      _ = b * a := one_mul _
  let V₀ := OMA.Proof_mo_495803.indSub g
  have hV₀c : V₀.toRepresentation c ≠ 1 := by
    intro htriv
    let f₀ : G → ℂ := fun y => if y ∈ Subgroup.zpowers g then (OMA.Proof_mo_495803.chi g y)⁻¹ else 0
    have hf₀_mem : f₀ ∈ V₀.toSubmodule := by
      intro y h hh
      by_cases hy : y ∈ Subgroup.zpowers g
      · have hyh : y * h ∈ Subgroup.zpowers g := Subgroup.mul_mem _ hy hh
        simp only [f₀, hy, hyh, ↓reduceIte]
        rw [OMA.Proof_mo_495803.chi_mul g hy hh, mul_inv, mul_comm]
      · have hyh : y * h ∉ Subgroup.zpowers g := by
          intro hm
          apply hy
          have h1 := Subgroup.mul_mem _ hm (Subgroup.inv_mem _ hh)
          simpa [mul_assoc] using h1
        simp [f₀, hy, hyh]
    have hact := congrArg (fun T : V₀.toSubmodule →ₗ[ℂ] V₀.toSubmodule =>
      (T ⟨f₀, hf₀_mem⟩).1 1) htriv
    have hval : f₀ (c⁻¹ * 1) = f₀ 1 := by
      simpa [Subrepresentation.toRepresentation] using hact
    have h1mem : (1 : G) ∈ Subgroup.zpowers g := Subgroup.one_mem _
    have hf₀1 : f₀ 1 = 1 := by
      simp [f₀, h1mem, OMA.Proof_mo_495803.chi_one]
    rw [mul_one, hf₀1] at hval
    have hc_mem : c⁻¹ ∈ Subgroup.zpowers g := by
      by_contra hnot
      simp [f₀, hnot] at hval
    simp only [f₀, hc_mem, ↓reduceIte] at hval
    have hchi1 : OMA.Proof_mo_495803.chi g c⁻¹ = 1 := inv_eq_one.mp hval
    have hcinv1 : c⁻¹ = 1 := (OMA.Proof_mo_495803.chi_eq_one_iff g hc_mem).mp hchi1
    exact hc1 (inv_eq_one.mp hcinv1)
  obtain ⟨U, hUV₀, hUirr, hUc⟩ := OMA.Proof_mo_495803.exists_irred_of_not_trivial
    c (Module.finrank ℂ V₀.toSubmodule) V₀ rfl hV₀c
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot
    apply hUc
    ext v
    have hUbot : U.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    have hv0 : v = 0 := by
      have hvmem : v.1 ∈ (⊥ : Submodule ℂ (G → ℂ)) := hUbot ▸ v.2
      rw [Submodule.mem_bot] at hvmem
      exact Subtype.ext hvmem
    subst hv0
    simp
  have hdeg : 2 ≤ Module.finrank ℂ U.toSubmodule :=
    OMA.Proof_mo_495803.two_le_finrank_of_commutator_ne_one U.toRepresentation a b hUc
  refine ⟨↥U.toSubmodule, inferInstance, inferInstance, inferInstance, U.toRepresentation,
    hdeg, hUirr, ?_⟩
  intro x hx hUx
  have hx1 := OMA.Proof_mo_495803.sub_indSub_ker_trivial g U hUV₀ hU_ne_bot x hx hUx
  rw [hx1]
  exact Subgroup.one_mem _
