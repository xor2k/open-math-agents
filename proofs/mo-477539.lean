import OMAStatements.S_mo_477539

/-!
The same representation answers both questions. On `ℤ_[2] × ℤ_[2] × ZMod 2` the generator of
`C₂` acts by `(a, b, t) ↦ (-a, b, t + ā + b̄)`, where the bars denote reduction modulo `2`.
The alternating differentials are the norm and the generator minus the identity, and each has
image equal to the kernel of the other.
-/

open CategoryTheory CategoryTheory.Limits
open groupCohomology groupHomology

namespace OMA.Mo477539

private theorem iso_inv_apply_hom {k : Type} [Ring k] {X Y : ModuleCat k} (e : X ≅ Y) (x : X) :
    e.inv (e.hom x) = x := by
  simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using
    ConcreteCategory.congr_hom e.hom_inv_id x

open Rep.FiniteCyclicGroup in
/-- The two exactness conditions for the cyclic norm complex imply vanishing in all Tate degrees. -/
private theorem tate_isZero_of_cyclic_exact {k G : Type} [CommRing k] [CommGroup G]
    [Fintype G] (A : Rep k G) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (h₀ : ∀ x : A, A.ρ g x = x → ∃ y : A, A.ρ.norm y = x)
    (h₁ : ∀ x : A, A.ρ.norm x = 0 → ∃ y : A, A.ρ g y - y = x) (n : ℤ) :
    IsZero (tateCohomology A n) := by
  classical
  have evenExact : (normHomCompSub A g).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    apply h₀ x
    simpa [normHomCompSub, Rep.sub_hom, Rep.applyAsHom, sub_eq_zero] using hx
  have oddExact : (subCompNormHom A g).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    simpa [subCompNormHom, Rep.sub_hom, Rep.applyAsHom] using h₁ x hx
  have evenZero := (ShortComplex.exact_iff_isZero_homology _).mp evenExact
  have oddZero := (ShortComplex.exact_iff_isZero_homology _).mp oddExact
  match n with
  | .ofNat 0 =>
    change IsZero ((tateComplex A).homology 0)
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    change ∀ x : (inhomogeneousCochains A).X 0, (inhomogeneousCochains A).d 0 1 x = 0 →
      ∃ y : (inhomogeneousChains A).X 0, A.tateNorm y = x
    intro x hx
    have hd : d₀₁ A ((cochainsIso₀ A).hom x) = 0 := by
      apply (ModuleCat.mono_iff_injective _).mp (show Mono (cochainsIso₁ A).inv by infer_instance)
      rw [← eq_d₀₁_comp_inv_apply, iso_inv_apply_hom (cochainsIso₀ A) x, map_zero]
      exact hx
    have hfix : A.ρ g ((cochainsIso₀ A).hom x) = (cochainsIso₀ A).hom x :=
      sub_eq_zero.mp (congrFun hd g)
    obtain ⟨y, hy⟩ := h₀ _ hfix
    refine ⟨(chainsIso₀ A).inv y, ?_⟩
    simp only [Rep.tateNorm, CategoryTheory.comp_apply]
    change (cochainsIso₀ A).inv (A.ρ.norm ((chainsIso₀ A).hom ((chainsIso₀ A).inv y))) = x
    have hcy : (chainsIso₀ A).hom ((chainsIso₀ A).inv y) = y :=
      iso_inv_apply_hom (chainsIso₀ A).symm y
    rw [hcy, hy]
    exact iso_inv_apply_hom (cochainsIso₀ A) x
  | .negSucc 0 =>
    change IsZero ((tateComplex A).homology (-1))
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    change ∀ x : (inhomogeneousChains A).X 0, A.tateNorm x = 0 →
      ∃ y : (inhomogeneousChains A).X 1, (inhomogeneousChains A).d 1 0 y = x
    intro x hx
    have hn : A.ρ.norm ((chainsIso₀ A).hom x) = 0 := by
      apply (ModuleCat.mono_iff_injective _).mp (show Mono (cochainsIso₀ A).inv by infer_instance)
      rw [map_zero]
      exact hx
    obtain ⟨y, hy⟩ := h₁ _ hn
    refine ⟨(chainsIso₁ A).inv (Finsupp.single g⁻¹ y), ?_⟩
    rw [eq_d₁₀_comp_inv_apply]
    have hs : d₁₀ A (Finsupp.single g⁻¹ y) = (chainsIso₀ A).hom x := by
      rw [d₁₀_single, inv_inv, hy]
    rw [hs]
    exact iso_inv_apply_hom (chainsIso₀ A) x
  | .ofNat (i + 1) =>
    have e := (TateCohomology.isoGroupCohomology (R := k) (G := G) (i + 1)).app A
    rcases Nat.even_or_odd (i + 1) with hi | hi
    · exact evenZero.of_iso (e ≪≫ groupCohomologyIsoEven A g hg _ hi)
    · exact oddZero.of_iso (e ≪≫ groupCohomologyIsoOdd A g hg _ hi)
  | .negSucc (i + 1) =>
    have e := (TateCohomology.isoGroupHomology (R := k) (G := G)
      (.negSucc (i + 1)) (i + 1) (by omega)).app A
    rcases Nat.even_or_odd (i + 1) with hi | hi
    · exact oddZero.of_iso (e ≪≫ groupHomologyIsoEven A g hg _ hi)
    · exact evenZero.of_iso (e ≪≫ groupHomologyIsoOdd A g hg _ hi)

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev R := ℤ_[2]
private abbrev K := ZMod 2
private abbrev G := Multiplicative K
private abbrev s : G := Multiplicative.ofAdd 1

private noncomputable abbrev red : R →+* K := PadicInt.toZMod
local instance : Algebra R K := red.toAlgebra

private abbrev V := R × R × K

private theorem group_cases (g : G) : g = 1 ∨ g = s := by
  revert g
  decide

private theorem s_ne_one : s ≠ (1 : G) := by decide

private theorem s_sq : s * s = (1 : G) := by decide

private theorem red_eq_zero {x : R} : red x = 0 ↔ (2 : R) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton

private theorem red_surjective : Function.Surjective red := by
  intro t
  exact ⟨(t.val : R), by simp⟩

/-- On the two free coordinates the involution has signs `-1` and `1`, and both contribute to
    the torsion coordinate after reduction modulo `2`. -/
private noncomputable def involution : V →ₗ[R] V where
  toFun x := (-x.1, x.2.1, x.2.2 + red x.1 + red x.2.1)
  map_add' x y := by
    rcases x with ⟨a, b, t⟩
    rcases y with ⟨c, d, u⟩
    simp [add_assoc, add_left_comm, add_comm]
  map_smul' r x := by
    rcases x with ⟨a, b, t⟩
    simp [Algebra.smul_def, mul_add]
    rfl

private theorem involution_apply (a b : R) (t : K) :
    involution (a, b, t) = (-a, b, t + red a + red b) := rfl

private theorem involution_sq (x : V) : involution (involution x) = x := by
  rcases x with ⟨a, b, t⟩
  simp [involution_apply, map_neg, CharTwo.add_self_eq_zero, add_left_comm, add_comm]

private noncomputable def action : Representation R G V where
  toFun g := if g = 1 then 1 else involution
  map_one' := if_pos rfl
  map_mul' g h := by
    rcases group_cases g with rfl | rfl <;> rcases group_cases h with rfl | rfl
    · simp
    · simp
    · simp
    · simp only [s_sq, if_pos, s_ne_one, if_false]
      exact LinearMap.ext involution_sq |>.symm

private theorem action_s : action s = involution := by
  change (if s = 1 then 1 else involution) = involution
  exact if_neg s_ne_one

private theorem zero_of_neg_eq {r : R} (h : -r = r) : r = 0 := by
  have hr : (2 : R) * r = 0 := by linear_combination -h
  exact (mul_eq_zero.mp hr).resolve_left two_ne_zero

private theorem involution_fixed_is_norm (x : V) (hx : involution x = x) :
    ∃ y : V, y + involution y = x := by
  rcases x with ⟨a, b, t⟩
  have ha : a = 0 := zero_of_neg_eq (congrArg Prod.fst hx)
  subst a
  have hb : red b = 0 := by
    have h : t + red (0 : R) + red b = t := congrArg (fun z : V => z.2.2) hx
    simpa using h
  obtain ⟨b', rfl⟩ := red_eq_zero.mp hb
  obtain ⟨r, hr⟩ := red_surjective (t - red b')
  refine ⟨(r, b', 0), ?_⟩
  change (r + -r, b' + b', (0 : K) + (0 + red r + red b')) = (0, 2 * b', t)
  simp [two_mul, hr]

private theorem involution_norm_zero_is_sub (x : V) (hx : x + involution x = 0) :
    ∃ y : V, involution y - y = x := by
  rcases x with ⟨a, b, t⟩
  have hb : b = 0 := by
    have h : b + b = 0 := congrArg (fun z : V => z.2.1) hx
    rw [← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  subst b
  have ha : red a = 0 := by
    have h : t + (t + red a + red (0 : R)) = 0 := congrArg (fun z : V => z.2.2) hx
    simpa [← add_assoc, CharTwo.add_self_eq_zero] using h
  obtain ⟨a', rfl⟩ := red_eq_zero.mp ha
  obtain ⟨r, hr⟩ := red_surjective (t - red (-a'))
  refine ⟨(-a', r, 0), ?_⟩
  change (-(-a') - -a', r - r, (0 + red (-a') + red r) - 0) = (2 * a', 0, t)
  simp [two_mul, sub_neg_eq_add, hr]

private theorem cohomologicallyTrivial : OMA.S_mo_477539.IsCohomologicallyTrivial action := by
  intro H n
  let _ := Fintype.ofFinite H
  classical
  let A := Rep.of (action.comp H.subtype)
  change IsZero (tateCohomology A n)
  by_cases hs : s ∈ H
  · let g : H := ⟨s, hs⟩
    have hg₁ : g ≠ 1 := fun h => s_ne_one (congrArg Subtype.val h)
    have hcases (x : H) : x = 1 ∨ x = g := by
      rcases group_cases (x : G) with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    have huniv : (Finset.univ : Finset H) = {1, g} := by
      ext x
      simp [hcases x]
    have hn (x : V) : A.ρ.norm x = x + involution x := by
      rw [Representation.norm, LinearMap.sum_apply, huniv, Finset.sum_pair hg₁.symm]
      change action 1 x + action s x = _
      simp [action_s]
    apply tate_isZero_of_cyclic_exact A g _ _ _ n
    · intro x
      rcases hcases x with rfl | rfl
      · exact (Subgroup.zpowers g).one_mem
      · exact Subgroup.mem_zpowers g
    · intro x hx
      change action s x = x at hx
      rw [action_s] at hx
      obtain ⟨y, hy⟩ := involution_fixed_is_norm x hx
      exact ⟨y, (hn y).trans hy⟩
    · intro x hx
      change A.ρ.norm (x : V) = 0 at hx
      rw [hn] at hx
      simpa [A, action_s, g] using involution_norm_zero_is_sub x hx
  · have hcases (x : H) : x = 1 := by
      rcases group_cases (x : G) with h | h
      · exact Subtype.ext h
      · exact (hs (h ▸ x.property)).elim
    have huniv : (Finset.univ : Finset H) = {1} := by
      ext x
      simp [hcases x]
    have hn (x : V) : A.ρ.norm x = x := by
      rw [Representation.norm, LinearMap.sum_apply, huniv, Finset.sum_singleton]
      simp
    apply tate_isZero_of_cyclic_exact A 1 _ _ _ n
    · intro x
      rw [hcases x]
      exact (Subgroup.zpowers (1 : H)).one_mem
    · intro x _
      exact ⟨x, hn x⟩
    · intro x hx
      change A.ρ.norm (x : V) = 0 at hx
      rw [hn] at hx
      exact ⟨0, by simp [hx]⟩

private theorem finiteModule : Module.Finite R V := by
  have : Module.Finite R K :=
    Module.Finite.of_surjective (Algebra.linearMap R K) red_surjective
  infer_instance

private def eSign : V := (1, 0, 0)
private def eTriv : V := (0, 1, 0)
private def eTor : V := (0, 0, 1)

private theorem involution_eSign : involution eSign = -eSign + eTor := by
  change (-(1 : R), 0, 0 + red 1 + red 0) = (-(1 : R) + 0, -0 + 0, -0 + 1)
  simp

private theorem involution_eTriv : involution eTriv = eTriv + eTor := by
  change (-(0 : R), 1, 0 + red 0 + red 1) = ((0 : R) + 0, 1 + 0, 0 + 1)
  simp

private theorem two_smul_torsion (t : K) : (2 : R) • ((0, 0, t) : V) = 0 := by
  change ((2 : R) * 0, (2 : R) * 0, red 2 * t) = (0, 0, 0)
  rw [red_eq_zero.mpr dvd_rfl, zero_mul, mul_zero]

/-- Commutation with the involution makes the free part diagonal, and its two diagonal entries
    reduce to the same scalar on the torsion coordinate. -/
private theorem equivariant_idempotent (f : V →ₗ[R] V)
    (hcomm : ∀ x : V, f (involution x) = involution (f x))
    (hidem : ∀ x : V, f (f x) = f x) : f = 0 ∨ f = LinearMap.id := by
  let a := (f eSign).1
  let b := (f eTriv).2.1
  let u := (f eSign).2.2
  let v := (f eTriv).2.2
  let w := (f eTor).2.2
  have htor : f eTor = (0, 0, w) := by
    have h : (2 : R) • f eTor = 0 := by
      rw [← map_smul, eTor, two_smul_torsion 1, map_zero]
    have h₁ : (2 : R) * (f eTor).1 = 0 := congrArg Prod.fst h
    have h₂ : (2 : R) * (f eTor).2.1 = 0 := congrArg (fun z : V => z.2.1) h
    exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left two_ne_zero)
      (Prod.ext ((mul_eq_zero.mp h₂).resolve_left two_ne_zero) rfl)
  have hSign := hcomm eSign
  have hTriv := hcomm eTriv
  rw [involution_eSign, map_add, map_neg, htor] at hSign
  rw [involution_eTriv, map_add, htor] at hTriv
  have heSign : f eSign = (a, 0, u) := by
    have h : -(f eSign).2.1 + 0 = (f eSign).2.1 := congrArg (fun z : V => z.2.1) hSign
    exact Prod.ext rfl (Prod.ext (zero_of_neg_eq (by simpa using h)) rfl)
  have heTriv : f eTriv = (0, b, v) := by
    have h : (f eTriv).1 + 0 = -(f eTriv).1 := congrArg Prod.fst hTriv
    exact Prod.ext (zero_of_neg_eq (by simpa using h.symm)) (Prod.ext rfl rfl)
  rw [heSign] at hSign
  rw [heTriv] at hTriv
  have hwSign : w = red a := by
    have h : -u + w = u + red a + red 0 := congrArg (fun z : V => z.2.2) hSign
    rw [CharTwo.neg_eq, map_zero, add_zero] at h
    exact add_left_cancel h
  have hwTriv : w = red b := by
    have h : v + w = v + red 0 + red b := congrArg (fun z : V => z.2.2) hTriv
    rw [map_zero, add_zero] at h
    exact add_left_cancel h
  have hf (x y : R) (t : K) :
      f (x, y, t) = (x * a, y * b, red x * u + red y * v + t * w) := by
    obtain ⟨r, hr⟩ := red_surjective t
    have hrepr : (x, y, t) = x • eSign + y • eTriv + r • eTor := by
      change (x, y, t) = (x * 1 + y * 0 + r * 0, x * 0 + y * 1 + r * 0,
        red x * 0 + red y * 0 + red r * 1)
      simp [hr]
    rw [hrepr, map_add, map_add, map_smul, map_smul, map_smul, heSign, heTriv, htor]
    change (x * a + y * 0 + r * 0, x * 0 + y * b + r * 0,
      red x * u + red y * v + red r * w) = _
    simp [hr]
  have ha : a = 0 ∨ a = 1 := by
    apply IsIdempotentElem.iff_eq_zero_or_one.mp
    have h := hidem eSign
    rw [heSign, hf] at h
    exact congrArg Prod.fst h
  have hb : b = 0 ∨ b = 1 := by
    apply IsIdempotentElem.iff_eq_zero_or_one.mp
    have h := hidem eTriv
    rw [heTriv, hf] at h
    exact congrArg (fun z : V => z.2.1) h
  have hba : b = a := by
    have hr := hwTriv.symm.trans hwSign
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hb.trans ha.symm
    · simp [ha, hb] at hr
    · simp [ha, hb] at hr
    · exact hb.trans ha.symm
  rcases ha with ha | ha
  · have hb := hba.trans ha
    have hw : w = 0 := by simpa [ha] using hwSign
    left
    apply LinearMap.ext
    rintro ⟨x, y, t⟩
    rw [← hidem (x, y, t)]
    simp [hf, ha, hb, hw]
  · have hb := hba.trans ha
    have hw : w = 1 := by simpa [ha] using hwSign
    right
    apply LinearMap.ext
    rintro ⟨x, y, t⟩
    rw [← hidem (x, y, t)]
    simp [hf, ha, hb, hw, add_left_comm, add_comm, CharTwo.add_self_eq_zero]

private theorem indecomposable : OMA.S_mo_477539.IsIndecomposable action := by
  refine ⟨inferInstance, ?_⟩
  intro B C hBC
  let f := B.toSubmodule.projection C.toSubmodule hBC
  have hcomm (x : V) : f (involution x) = involution (f x) := by
    rw [← action_s]
    have hx : action s (x - f x) ∈ C.toSubmodule :=
      C.apply_mem_toSubmodule s (Submodule.sub_projection_mem hBC x)
    have hz : f (action s (x - f x)) = 0 :=
      (Submodule.projection_apply_eq_zero_iff hBC).2 hx
    rw [map_sub, map_sub, sub_eq_zero] at hz
    rw [hz]
    exact Submodule.projection_apply_of_mem_left hBC
      (B.apply_mem_toSubmodule s (Submodule.projection_apply_mem hBC x))
  have hidem (x : V) : f (f x) = f x :=
    Submodule.projection_apply_of_mem_left hBC (Submodule.projection_apply_mem hBC x)
  rcases equivariant_idempotent f hcomm hidem with hf | hf
  · left
    rw [← Submodule.range_projection hBC]
    change LinearMap.range f = ⊥
    rw [hf, LinearMap.range_zero]
  · right
    rw [← Submodule.ker_projection hBC]
    change LinearMap.ker f = ⊥
    rw [hf, LinearMap.ker_id]

private theorem mem_torsion (x : V) :
    x ∈ OMA.S_mo_477539.torsionSub 2 V ↔ x.1 = 0 ∧ x.2.1 = 0 := by
  rcases x with ⟨a, b, t⟩
  change (a, b, t) ∈ Submodule.torsion' R V (Submonoid.powers (2 : R)) ↔ a = 0 ∧ b = 0
  rw [Submodule.mem_torsion'_iff]
  constructor
  · rintro ⟨⟨r, hr⟩, h⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hr
    have h₁ : (2 : R) ^ n * a = 0 := congrArg Prod.fst h
    have h₂ : (2 : R) ^ n * b = 0 := congrArg (fun z : V => z.2.1) h
    have hn : (2 : R) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    exact ⟨(mul_eq_zero.mp h₁).resolve_left hn, (mul_eq_zero.mp h₂).resolve_left hn⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨2, Submonoid.mem_powers _⟩, two_smul_torsion t⟩

private theorem torsion_has_no_complement :
    ¬ ∃ F : Subrepresentation action,
      IsCompl (OMA.S_mo_477539.torsionSub 2 V) F.toSubmodule := by
  rintro ⟨F, hF⟩
  let T : Subrepresentation action :=
    { toSubmodule := OMA.S_mo_477539.torsionSub 2 V
      apply_mem_toSubmodule := by
        intro g x hx
        change x ∈ OMA.S_mo_477539.torsionSub 2 V at hx
        rw [mem_torsion] at hx ⊢
        rcases group_cases g with rfl | rfl
        · simpa using hx
        · rw [action_s]
          exact ⟨by change -x.1 = 0; simp [hx.1], hx.2⟩ }
  rcases indecomposable.2 T F hF with hT | hF₀
  · have ht : eTor ∈ T.toSubmodule := (mem_torsion eTor).2 ⟨rfl, rfl⟩
    rw [hT, Submodule.mem_bot] at ht
    exact one_ne_zero (congrArg (fun z : V => z.2.2) ht)
  · have hT := hF.sup_eq_top
    rw [hF₀, sup_bot_eq] at hT
    have he : eSign ∈ OMA.S_mo_477539.torsionSub 2 V := hT ▸ Submodule.mem_top
    exact one_ne_zero ((mem_torsion eSign).1 he).1

private def residueCoordinates : V →ₗ[R] K × K where
  toFun x := (red x.1, red x.2.1)
  map_add' x y := by
    change (red (x.1 + y.1), red (x.2.1 + y.2.1)) =
      (red x.1 + red y.1, red x.2.1 + red y.2.1)
    simp
  map_smul' r x := by
    change (red (r * x.1), red (r * x.2.1)) = (red r * red x.1, red r * red x.2.1)
    simp

/-- The two free coordinates modulo `2` form a two-dimensional trivial quotient. -/
private theorem not_cyclic (v : V) : Submodule.span R (Set.range fun g => action g v) ≠ ⊤ := by
  intro h
  have hres (g : G) : residueCoordinates (action g v) = residueCoordinates v := by
    rcases group_cases g with rfl | rfl
    · simp
    · rw [action_s]
      change (red (-v.1), red v.2.1) = (red v.1, red v.2.1)
      rw [map_neg, CharTwo.neg_eq]
  have hle : Submodule.span R (Set.range fun g => action g v) ≤
      (Submodule.span R {residueCoordinates v}).comap residueCoordinates := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change residueCoordinates (action g v) ∈ Submodule.span R {residueCoordinates v}
    rw [hres]
    exact Submodule.mem_span_singleton_self _
  have hmem (x : V) : residueCoordinates x ∈ Submodule.span R {residueCoordinates v} :=
    hle (h ▸ Submodule.mem_top)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hmem eSign)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hmem eTriv)
  have ha₁ : red a * red v.1 = 1 := by
    have he : red a * red v.1 = red 1 := congrArg Prod.fst ha
    simpa using he
  have ha₂ : red a * red v.2.1 = 0 := by
    have he : red a * red v.2.1 = red 0 := congrArg Prod.snd ha
    simpa using he
  have hb₂ : red b * red v.2.1 = 1 := by
    have he : red b * red v.2.1 = red 1 := congrArg Prod.snd hb
    simpa using he
  have hne : red a ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at ha₁
    exact zero_ne_one ha₁
  rw [(mul_eq_zero.mp ha₂).resolve_left hne, mul_zero] at hb₂
  exact zero_ne_one hb₂

private theorem pgroup : IsPGroup 2 G := by
  apply IsPGroup.of_card (n := 1)
  rw [pow_one, Nat.card_eq_fintype_card]
  decide

end

end OMA.Mo477539

open OMA.Mo477539 in
theorem OMA.solution : type_of% @OMA.S_mo_477539.main := by
  let _ : Algebra R K := red.toAlgebra
  refine ⟨⟨2, ⟨Nat.prime_two⟩, G, inferInstance, inferInstance, pgroup,
    V, inferInstance, inferInstance, action, finiteModule, cohomologicallyTrivial,
    torsion_has_no_complement⟩, ?_⟩
  intro h
  obtain ⟨v, hv⟩ := h 2 ⟨Nat.prime_two⟩ G inferInstance inferInstance pgroup
    V inferInstance inferInstance action finiteModule cohomologicallyTrivial indecomposable
  exact not_cyclic v hv
