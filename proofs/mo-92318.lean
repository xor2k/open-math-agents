import OMAStatements.S_mo_92318

open OMA.S_mo_92318

namespace OMA.P92318

open Filter Topology MeasureTheory

abbrev T : Type := UnitAddCircle

theorem coe_zero_iff (x : ℝ) : ((x : ℝ) : T) = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  rw [AddCircle.coe_eq_zero_iff]
  simp

/-- a continuous function with integer values on a connected space is constant -/
theorem uniq {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {u : X → ℝ} (hu : Continuous u)
    (h : ∀ x, ((u x : ℝ) : T) = 0) {x0 : X} (h0 : u x0 = 0) (x : X) : u x = 0 := by
  obtain ⟨n, hn⟩ := (coe_zero_iff _).1 (h x)
  rcases lt_trichotomy n 0 with h1 | h1 | h1
  · exfalso
    have h2 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h1
    obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge (c := (-(1 / 2) : ℝ)) hu ⟨x, by linarith⟩ ⟨x0, by linarith⟩
    obtain ⟨m, hm⟩ := (coe_zero_iff _).1 (h c)
    have h3 : (2 * m : ℝ) = -1 := by rw [hm, hc]; norm_num
    have h4 : 2 * m = -1 := by exact_mod_cast h3
    omega
  · rw [← hn, h1, Int.cast_zero]
  · exfalso
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge (c := ((1 / 2) : ℝ)) hu ⟨x0, by linarith⟩ ⟨x, by linarith⟩
    obtain ⟨m, hm⟩ := (coe_zero_iff _).1 (h c)
    have h3 : (2 * m : ℝ) = 1 := by rw [hm, hc]; norm_num
    have h4 : 2 * m = 1 := by exact_mod_cast h3
    omega

/-- the representative in `(-1/2, 1/2]` -/
noncomputable def lam (t : T) : ℝ := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) t : ℝ)

theorem lam_coe (t : T) : ((lam t : ℝ) : T) = t :=
  (AddCircle.equivIoc (1 : ℝ) (-(1 / 2))).left_inv t

theorem lam_norm (t : T) : |lam t| = ‖t‖ := by
  have h := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) t).2
  have h1 : |lam t| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]
    unfold lam
    constructor <;> linarith [h.1, h.2]
  have h2 := (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := lam t) one_ne_zero).2 h1
  rw [← h2, lam_coe]

theorem lam_cont {t : T} (ht : ‖t‖ < 1 / 2) : ContinuousAt lam t := by
  have h : t ≠ ((-(1 / 2) : ℝ) : T) := by
    rintro rfl
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := -(1 / 2)) one_ne_zero).2 (by norm_num)] at ht
    norm_num at ht
  exact continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIoc (1 : ℝ) (-(1 / 2)) h)

theorem lam_zero : lam 0 = 0 := by
  have := lam_norm 0
  rwa [norm_zero, abs_eq_zero] at this

section grp
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]

/-- the invariant mean -/
theorem mean (𝕜 : Type) [RCLike 𝕜] : ∃ I : C(G, 𝕜) →ₗ[𝕜] 𝕜, I 1 = 1 ∧ (∀ f, ‖I f‖ ≤ ‖f‖) ∧
    ∀ (y : G) (f f' : C(G, 𝕜)), (∀ x, f' x = f (y + x)) → I f' = I f := by
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  haveI : IsProbabilityMeasure μ := ⟨by
    have := Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at this⟩
  have hi : ∀ f : C(G, 𝕜), Integrable f μ := fun f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  refine ⟨{ toFun := fun f => ∫ x, f x ∂μ
            map_add' := fun f g => integral_add (hi f) (hi g)
            map_smul' := fun c f => integral_const_mul c _ }, ?_, fun f => ?_, fun y f f' h => ?_⟩
  · change ∫ _x : G, (1 : 𝕜) ∂μ = 1
    simp
  · change ‖∫ x, f x ∂μ‖ ≤ ‖f‖
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := ‖f‖)
      (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)
    simpa using this
  · change ∫ x, f' x ∂μ = ∫ x, f x ∂μ
    simp only [h]
    exact integral_add_left_eq_self (fun x => f x) y

/-- the defect of additivity -/
def F (f : C(G, T)) (y : G) : C(G, T) := ⟨fun x => f (x + y) - f x - f y, by fun_prop⟩

theorem F_apply (f : C(G, T)) (y x : G) : F f y x = f (x + y) - f x - f y := rfl

theorem near {f : C(G, T)} (f0 : f 0 = 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 (0 : G), ∀ x, ‖F f y x‖ < ε := by
  have hc : Continuous fun y : G => F f y := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : G × G => f (p.2 + p.1) - f p.2 - f p.1
    fun_prop
  have h1 := hc.tendsto 0 (Metric.ball_mem_nhds _ hε)
  filter_upwards [h1] with y hy x
  have h2 : dist (F f y x) (F f 0 x) < ε := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hy
  have h3 : F f 0 x = 0 := by rw [F_apply, add_zero, sub_self, f0, sub_zero]
  rwa [h3, dist_zero_right] at h2

/-- the elements whose defect lifts to `ℝ` -/
def S {f : C(G, T)} (f0 : f 0 = 0) : AddSubgroup G where
  carrier := {y | ∃ h : C(G, ℝ), h 0 = 0 ∧ ∀ x, F f y x = (h x : T)}
  zero_mem' := ⟨0, rfl, fun x => by
    rw [F_apply, add_zero, sub_self, f0, sub_zero]; rfl⟩
  add_mem' := by
    rintro y z ⟨h, h0, h1⟩ ⟨k, k0, k1⟩
    refine ⟨⟨fun x => k (x + y) + h x - k y, by fun_prop⟩, ?_, fun x => ?_⟩
    · change k (0 + y) + h 0 - k y = 0
      rw [h0, zero_add]; ring
    · change _ = ((k (x + y) + h x - k y : ℝ) : T)
      rw [AddCircle.coe_sub, AddCircle.coe_add, ← k1, ← h1, ← k1, F_apply, F_apply, F_apply, F_apply, add_assoc]
      abel
  neg_mem' := by
    rintro y ⟨h, h0, h1⟩
    refine ⟨⟨fun x => -h (x - y) + h (-y), by fun_prop⟩, ?_, fun x => ?_⟩
    · change -h (0 - y) + h (-y) = 0
      rw [zero_sub]; ring
    · change _ = ((-h (x - y) + h (-y) : ℝ) : T)
      rw [AddCircle.coe_add, AddCircle.coe_neg, ← h1, ← h1, F_apply, F_apply, F_apply, sub_add_cancel, neg_add_cancel, f0,
        sub_eq_add_neg x y]
      abel

theorem all_lift [PreconnectedSpace G] {f : C(G, T)} (f0 : f 0 = 0) (y : G) :
    ∃ h : C(G, ℝ), h 0 = 0 ∧ ∀ x, F f y x = (h x : T) := by
  have h1 : (S f0 : Set G) ∈ 𝓝 (0 : G) := by
    filter_upwards [near f0 (ε := 1 / 2) (by norm_num)] with y hy
    refine ⟨⟨fun x => lam (F f y x), continuous_iff_continuousAt.2 fun x =>
      (lam_cont (hy x)).comp (F f y).continuous.continuousAt⟩, ?_, fun x => (lam_coe _).symm⟩
    change lam (F f y 0) = 0
    rw [F_apply, zero_add, f0, sub_zero, sub_self, lam_zero]
  have h2 : IsOpen (S f0 : Set G) := (S f0).isOpen_of_mem_nhds h1
  have h3 : IsClosed (S f0 : Set G) := (S f0).isClosed_of_isOpen h2
  have h4 : (S f0 : Set G) = Set.univ := IsClopen.eq_univ ⟨h3, h2⟩ ⟨0, (S f0).zero_mem⟩
  have : y ∈ (S f0 : Set G) := by rw [h4]; trivial
  exact this

/-- every map to the circle is a character up to a map that lifts -/
theorem bru [PreconnectedSpace G] (f : C(G, T)) (f0 : f 0 = 0) :
    ∃ (χ : G → T) (g : C(G, ℝ)), Continuous χ ∧ (∀ x y, χ (x + y) = χ x + χ y) ∧ ∀ x, f x = χ x + (g x : T) := by
  choose h h0 h1 using all_lift f0
  obtain ⟨I, I1, I2, I3⟩ := mean (G := G) ℝ
  have small : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ z in 𝓝 (0 : G), ∀ x, |h z x| < ε := by
    intro ε hε
    filter_upwards [near f0 (ε := min ε (1 / 2)) (lt_min hε (by norm_num))] with z hz x
    have hz2 : ∀ x, ‖F f z x‖ < 1 / 2 := fun x => lt_of_lt_of_le (hz x) (min_le_right _ _)
    have hc : Continuous fun x => h z x - lam (F f z x) := by
      refine (h z).continuous.sub (continuous_iff_continuousAt.2 fun x => ?_)
      exact (lam_cont (hz2 x)).comp (F f z).continuous.continuousAt
    have h2 := uniq hc (fun x => by rw [AddCircle.coe_sub, lam_coe, ← h1, sub_self]) (x0 := 0)
      (by rw [h0, F_apply, zero_add, f0, sub_zero, sub_self, lam_zero, sub_zero]) x
    rw [sub_eq_zero.1 h2, lam_norm]
    exact lt_of_lt_of_le (hz x) (min_le_left _ _)
  have coc : ∀ y z x, h (y + z) x = h z (x + y) + h y x - h z y := by
    intro y z x
    have hc : Continuous fun x => h (y + z) x - (h z (x + y) + h y x - h z y) := by fun_prop
    refine sub_eq_zero.1 (uniq hc (fun x => ?_) (x0 := 0) ?_ x)
    · rw [AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_add, ← h1, ← h1, ← h1, ← h1, F_apply, F_apply, F_apply,
        F_apply, ← add_assoc x y z]
      abel
    · rw [h0, h0, zero_add]; ring
  let J : G → ℝ := fun y => I (h y)
  have hJ : ∀ y z, J (y + z) = J z + J y - h z y := by
    intro y z
    let tr : C(G, ℝ) := ⟨fun x => h z (x + y), by fun_prop⟩
    have e : h (y + z) = tr + h y - (h z y) • (1 : C(G, ℝ)) := by
      ext x
      change h (y + z) x = h z (x + y) + h y x - h z y * 1
      rw [coc, mul_one]
    have e2 : I tr = I (h z) := I3 y _ _ fun x => by
      change h z (x + y) = h z (y + x)
      rw [add_comm]
    change I (h (y + z)) = I (h z) + I (h y) - h z y
    rw [e, map_sub, map_add, map_smul, I1, e2, smul_eq_mul, mul_one]
  have cJ : Continuous J := by
    rw [continuous_iff_continuousAt]
    intro y
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have t : Tendsto (fun w : G => w - y) (𝓝 y) (𝓝 0) := by
      have : Tendsto (fun w : G => w - y) (𝓝 y) (𝓝 (y - y)) := (continuous_sub_right y).tendsto y
      rwa [sub_self] at this
    filter_upwards [t.eventually (small (ε := ε / 3) (by linarith))] with w hw
    have h2 := hJ y (w - y)
    rw [add_sub_cancel] at h2
    have h3 : |J (w - y)| ≤ ε / 3 := by
      refine (I2 (h (w - y))).trans ?_
      rw [ContinuousMap.norm_le _ (by linarith)]
      exact fun x => (hw x).le
    have h4 := (hw y).le
    rw [Real.dist_eq, h2]
    rw [abs_le] at h3 h4
    rw [abs_lt]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  refine ⟨fun x => f x + ((J x : ℝ) : T), ⟨fun x => -J x, cJ.neg⟩,
    f.continuous.add ((AddCircle.continuous_mk' (1 : ℝ)).comp cJ), fun y z => ?_, fun x => ?_⟩
  · have e : f (y + z) = F f z y + f y + f z := by rw [F_apply]; abel
    change f (y + z) + ((J (y + z) : ℝ) : T) = (f y + ((J y : ℝ) : T)) + (f z + ((J z : ℝ) : T))
    rw [hJ, AddCircle.coe_sub, AddCircle.coe_add, ← h1, e]
    abel
  · change f x = f x + ((J x : ℝ) : T) + ((-J x : ℝ) : T)
    rw [AddCircle.coe_neg, add_neg_cancel_right]

end grp

section dual
variable {A : Type} [AddCommGroup A]

theorem dual_closed : IsClosed ((Dual A : AddSubgroup (A → T)) : Set (A → T)) := by
  have : ((Dual A : AddSubgroup (A → T)) : Set (A → T)) = ⋂ a, ⋂ b, {φ | φ (a + b) = φ a + φ b} := by
    ext φ
    simp only [Set.mem_iInter]
    rfl
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop)

instance : CompactSpace (Dual A) := isCompact_iff_compactSpace.1 dual_closed.isCompact

/-- the homomorphism of a point of the dual -/
def hom (φ : Dual A) : A →+ T := AddMonoidHom.mk' φ.1 φ.2

theorem hom_apply (φ : Dual A) (a : A) : hom φ a = φ.1 a := rfl

/-- the point of the dual of a homomorphism -/
def pt (h : A →+ T) : Dual A := ⟨h, h.map_add⟩

/-- evaluation -/
def ev : A →+ C(Dual A, T) where
  toFun a := ⟨fun φ => φ.1 a, (continuous_apply a).comp continuous_subtype_val⟩
  map_zero' := ContinuousMap.ext fun φ => (hom φ).map_zero
  map_add' a b := ContinuousMap.ext fun φ => φ.2 a b

theorem ev_apply (a : A) (φ : Dual A) : ev a φ = φ.1 a := rfl

theorem ext_hom {B : Type} [AddCommGroup B] {M : Type} [AddCommGroup M] [DivisibleBy M ℤ] (i : B →+ A)
    (hi : Function.Injective i) (g : B →+ M) : ∃ h : A →+ M, ∀ b, h (i b) = g b := by
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible M) i hi g
  exact ⟨h, fun b => DFunLike.congr_fun hh b⟩

theorem sep [Module.IsTorsionFree ℤ A] {a : A} (ha : a ≠ 0) : ∃ φ : Dual A, φ.1 a ≠ 0 := by
  obtain ⟨h, hh⟩ := ext_hom (A := A) (M := T) (zmultiplesHom A a) (fun m n e => by
    have e' : (m - n) • a = 0 := by
      rw [sub_smul, sub_eq_zero]; exact e
    exact sub_eq_zero.1 ((smul_eq_zero.1 e').resolve_right ha)) (zmultiplesHom T ((1 / 2 : ℝ) : T))
  refine ⟨pt h, fun h0 => ?_⟩
  have h1 := hh 1
  simp only [zmultiplesHom_apply, one_smul] at h1
  have h2 : h a = 0 := h0
  rw [h2] at h1
  obtain ⟨n, hn⟩ := (coe_zero_iff _).1 h1.symm
  have h3 : (2 * n : ℝ) = 1 := by rw [hn]; norm_num
  have h4 : 2 * n = 1 := by exact_mod_cast h3
  omega

/-- `toCircle` of a continuous map, as a complex function -/
noncomputable def ex {X : Type} [TopologicalSpace X] (f : C(X, T)) : C(X, ℂ) :=
  ⟨fun x => (AddCircle.toCircle (f x) : ℂ), by
    exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp f.continuous)⟩

theorem ex_apply {X : Type} [TopologicalSpace X] (f : C(X, T)) (x : X) : ex f x = (AddCircle.toCircle (f x) : ℂ) := rfl

theorem ex_add {X : Type} [TopologicalSpace X] (f g : C(X, T)) : ex (f + g) = ex f * ex g := by
  ext x
  rw [ContinuousMap.mul_apply, ex_apply, ex_apply, ex_apply, ContinuousMap.add_apply, AddCircle.toCircle_add, Circle.coe_mul]

theorem ex_zero {X : Type} [TopologicalSpace X] : ex (0 : C(X, T)) = 1 := by
  ext x
  rw [ex_apply, ContinuousMap.zero_apply, AddCircle.toCircle_zero, Circle.coe_one]
  rfl

/-- trigonometric polynomials -/
noncomputable def trig (A : Type) [AddCommGroup A] : StarSubalgebra ℂ C(Dual A, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range fun a : A => ex (ev a))
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range fun a : A => ex (ev a)) ≤
      star (Algebra.adjoin ℂ (Set.range fun a : A => ex (ev a)))
    refine Algebra.adjoin_le ?_
    rintro - ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨-a, ContinuousMap.ext fun φ => ?_⟩
    change (AddCircle.toCircle (ev (-a) φ) : ℂ) = star (AddCircle.toCircle (ev a φ) : ℂ)
    rw [map_neg, ContinuousMap.neg_apply, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
    rfl

theorem trig_span : Subalgebra.toSubmodule (trig A).toSubalgebra
    = Submodule.span ℂ (Set.range fun a : A => ex (ev a)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_ hx
  · change ex (ev 0) = 1
    rw [map_zero, ex_zero]
  · rintro - - - - ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, by
      change ex (ev (m + n)) = ex (ev m) * ex (ev n)
      rw [map_add, ex_add]⟩

theorem trig_top : (trig A).topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro φ ψ hne
  obtain ⟨a, ha⟩ : ∃ a, φ.1 a ≠ ψ.1 a := by
    by_contra hc
    push Not at hc
    exact hne (Subtype.ext (funext hc))
  refine ⟨_, ⟨ex (ev a), Algebra.subset_adjoin ⟨a, rfl⟩, rfl⟩, fun h => ha ?_⟩
  exact AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective h)

/-- every continuous character of the dual is an evaluation -/
theorem rep (χ : Dual A → T) (hc : Continuous χ) (hχ : ∀ x y, χ (x + y) = χ x + χ y) : ∃ a, ∀ φ : Dual A, χ φ = φ.1 a := by
  by_contra hno
  push Not at hno
  obtain ⟨I, I1, I2, I3⟩ := mean (G := Dual A) ℂ
  let X : C(Dual A, T) := ⟨χ, hc⟩
  let L : C(Dual A, ℂ) →ₗ[ℂ] ℂ := I ∘ₗ LinearMap.mulRight ℂ (ex (-X))
  have hL : ∀ f, L f = I (f * ex (-X)) := fun _ => rfl
  have cL : Continuous L := (I.mkContinuous 1 fun f => by rw [one_mul]; exact I2 f).continuous.comp
    (continuous_id.mul continuous_const)
  have hE : ∀ a, L (ex (ev a)) = 0 := by
    intro a
    obtain ⟨φ0, h0⟩ := hno a
    rw [hL, ← ex_add]
    set W : C(Dual A, T) := ev a + -X with hW
    have hWadd : ∀ φ ψ, W (φ + ψ) = W φ + W ψ := by
      intro φ ψ
      change (φ.1 a + ψ.1 a) + -χ (φ + ψ) = (φ.1 a + -χ φ) + (ψ.1 a + -χ ψ)
      rw [hχ]; abel
    have hW0 : W φ0 ≠ 0 := by
      change φ0.1 a + -χ φ0 ≠ 0
      rw [← sub_eq_add_neg]
      exact sub_ne_zero.2 h0.symm
    have e := I3 φ0 (ex W) ((AddCircle.toCircle (W φ0) : ℂ) • ex W) fun x => by
      rw [ContinuousMap.smul_apply, ex_apply, ex_apply, hWadd, AddCircle.toCircle_add, Circle.coe_mul, smul_eq_mul]
    rw [map_smul, smul_eq_mul] at e
    have h2 : ((AddCircle.toCircle (W φ0) : ℂ) - 1) * I (ex W) = 0 := by rw [sub_mul, e, one_mul, sub_self]
    refine (mul_eq_zero.1 h2).resolve_left fun h3 => hW0 ?_
    refine AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective ?_)
    rw [AddCircle.toCircle_zero, Circle.coe_one]
    exact sub_eq_zero.1 h3
  have h1 : ((trig A : StarSubalgebra ℂ C(Dual A, ℂ)) : Set C(Dual A, ℂ)) ⊆ {f | L f = 0} := by
    intro f hf
    have hf' : f ∈ Submodule.span ℂ (Set.range fun a : A => ex (ev a)) := by
      rw [← trig_span]; exact hf
    have h2 : Submodule.span ℂ (Set.range fun a : A => ex (ev a)) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro - ⟨a, rfl⟩
      exact hE a
    exact h2 hf'
  have h2 : closure ((trig A : StarSubalgebra ℂ C(Dual A, ℂ)) : Set C(Dual A, ℂ)) ⊆ {f | L f = 0} :=
    closure_minimal h1 (isClosed_eq cL continuous_const)
  have h3 : ex X ∈ closure ((trig A : StarSubalgebra ℂ C(Dual A, ℂ)) : Set C(Dual A, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, trig_top]
    trivial
  have h4 : L (ex X) = 0 := h2 h3
  rw [hL, ← ex_add, add_neg_cancel, ex_zero, I1] at h4
  exact one_ne_zero h4

/-- the one-parameter subgroup of a real homomorphism -/
def path (ψ : A →+ ℝ) (t : ℝ) : Dual A := ⟨fun a => ((t * ψ a : ℝ) : T), fun a b => by
  change ((t * ψ (a + b) : ℝ) : T) = ((t * ψ a : ℝ) : T) + ((t * ψ b : ℝ) : T)
  rw [map_add, mul_add, AddCircle.coe_add]⟩

theorem path_cont (ψ : A →+ ℝ) : Continuous (path ψ) := by
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)

theorem path_zero (ψ : A →+ ℝ) : path ψ 0 = 0 := Subtype.ext (funext fun a => by
  change ((0 * ψ a : ℝ) : T) = 0
  rw [zero_mul]; rfl)

theorem fin_lift [Module.IsTorsionFree ℤ A] (φ : Dual A) (s : Finset A) :
    ∃ ψ : A →+ ℝ, ∀ a ∈ s, ((ψ a : ℝ) : T) = φ.1 a := by
  let N : Submodule ℤ A := Submodule.span ℤ (s : Set A)
  haveI : Module.Finite ℤ N := Module.Finite.span_finset ℤ s
  haveI : Module.IsTorsionFree ℤ N := Function.Injective.moduleIsTorsionFree (N := A) Subtype.val
    Subtype.val_injective fun _ _ => rfl
  haveI : Module.Free ℤ N := Module.free_of_finite_type_torsion_free'
  let q : ℝ →ₗ[ℤ] T := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).toIntLinearMap
  have hq : Function.Surjective q := QuotientAddGroup.mk_surjective
  obtain ⟨g, hg⟩ := Module.projective_lifting_property q ((hom φ).toIntLinearMap ∘ₗ N.subtype) hq
  obtain ⟨ψ, hψ⟩ := ext_hom (A := A) (M := ℝ) N.subtype.toAddMonoidHom Subtype.val_injective g.toAddMonoidHom
  refine ⟨ψ, fun a ha => ?_⟩
  have h1 : ψ a = g ⟨a, Submodule.subset_span ha⟩ := hψ ⟨a, Submodule.subset_span ha⟩
  rw [h1]
  exact LinearMap.congr_fun hg ⟨a, Submodule.subset_span ha⟩

theorem conn [Module.IsTorsionFree ℤ A] : ConnectedSpace (Dual A) := by
  let L : Set (Dual A) := Set.range fun ψ : A →+ ℝ => path ψ 1
  have hL : IsPreconnected L := by
    refine isPreconnected_of_forall 0 ?_
    rintro _ ⟨ψ, rfl⟩
    refine ⟨Set.range (path ψ), ?_, ⟨0, path_zero ψ⟩, ⟨1, rfl⟩, isPreconnected_range (path_cont ψ)⟩
    rintro _ ⟨t, rfl⟩
    refine ⟨(AddMonoidHom.mulLeft t).comp ψ, Subtype.ext (funext fun a => ?_)⟩
    change ((1 * (t * ψ a) : ℝ) : T) = ((t * ψ a : ℝ) : T)
    rw [one_mul]
  have hd : closure L = Set.univ := by
    refine Set.eq_univ_of_forall fun φ => ?_
    choose ψ hψ using fin_lift φ
    refine mem_closure_of_tendsto (f := fun s : Finset A => path (ψ s) 1) (b := atTop) ?_
      (Eventually.of_forall fun s => ⟨ψ s, rfl⟩)
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun a => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({a} : Finset A)] with s hs
    change φ.1 a = ((1 * ψ s a : ℝ) : T)
    rw [one_mul, hψ s a (hs (Finset.mem_singleton_self a))]
  haveI : PreconnectedSpace (Dual A) := ⟨by rw [← hd]; exact hL.closure⟩
  exact ⟨⟨0⟩⟩

theorem ev_inj [Module.IsTorsionFree ℤ A] {a : A} (h : ev a ∈ Liftable (Dual A)) : a = 0 := by
  haveI := conn (A := A)
  obtain ⟨g, hg⟩ := h
  let u : C(Dual A, ℝ) := ⟨fun φ => g φ - g 0, by fun_prop⟩
  have u0 : u 0 = 0 := sub_self _
  have hu : ∀ φ, ((u φ : ℝ) : T) = φ.1 a := by
    intro φ
    change ((g φ - g 0 : ℝ) : T) = _
    rw [AddCircle.coe_sub, ← hg, ← hg, ev_apply, ev_apply]
    exact sub_zero _
  have hadd : ∀ x y, u (x + y) = u x + u y := by
    intro x y
    have hc : Continuous fun x => u (x + y) - (u x + u y) := by fun_prop
    refine sub_eq_zero.1 (uniq hc (fun x => ?_) (x0 := 0) (by rw [zero_add, u0]; ring) x)
    rw [AddCircle.coe_sub, AddCircle.coe_add, hu, hu, hu]
    change x.1 a + y.1 a - (x.1 a + y.1 a) = 0
    exact sub_self _
  let U : Dual A →+ ℝ := AddMonoidHom.mk' u hadd
  have hz : ∀ φ, u φ = 0 := by
    intro φ
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt (‖u‖ / |u φ|)
    rw [div_lt_iff₀ (abs_pos.2 hne)] at hn
    have h1 : u (n • φ) = n * u φ := by
      have h5 : U (n • φ) = n • U φ := map_nsmul U n φ
      rw [nsmul_eq_mul] at h5
      exact h5
    have h2 := u.norm_coe_le_norm (n • φ)
    rw [h1, Real.norm_eq_abs, abs_mul, Nat.abs_cast] at h2
    linarith
  by_contra ha
  obtain ⟨φ, hφ⟩ := sep ha
  exact hφ (by rw [← hu, hz]; rfl)

theorem h1 [Module.IsTorsionFree ℤ A] : Nonempty (H1 (Dual A) ≃+ A) := by
  haveI := conn (A := A)
  let e : A →+ H1 (Dual A) := (QuotientAddGroup.mk' (Liftable (Dual A))).comp ev
  refine ⟨(AddEquiv.ofBijective e ⟨?_, ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    exact ev_inj ((QuotientAddGroup.eq_zero_iff _).1 ha)
  · intro q
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    let f1 : C(Dual A, T) := ⟨fun x => f x - f 0, by fun_prop⟩
    obtain ⟨χ, g, h1, h2, h3⟩ := bru f1 (sub_self _)
    obtain ⟨a, ha⟩ := rep χ h1 h2
    refine ⟨a, QuotientAddGroup.eq.2 ⟨⟨fun x => g x + lam (f 0), by fun_prop⟩, fun x => ?_⟩⟩
    change -(x.1 a) + f x = ((g x + lam (f 0) : ℝ) : T)
    have h4 : f x - f 0 = χ x + (g x : T) := h3 x
    rw [AddCircle.coe_add, lam_coe, ← ha, sub_eq_iff_eq_add.1 h4]
    abel

/-- every point of the dual lifts to a real homomorphism -/
def Lifts (A : Type) [AddCommGroup A] : Prop := ∀ φ : Dual A, ∃ ψ : A →+ ℝ, ∀ a, φ.1 a = ((ψ a : ℝ) : T)

theorem lifts_of_path (h : PathConnectedSpace (Dual A)) : Lifts A := by
  intro φ
  obtain ⟨γ⟩ := h.joined 0 φ
  have cov : IsCoveringMap ((↑) : ℝ → T) := AddCircle.isCoveringMap_coe (1 : ℝ)
  have ex : ∀ a : A, ∃ Γ : C(unitInterval, ℝ), (∀ t, ((Γ t : ℝ) : T) = (γ t).1 a) ∧ Γ 0 = 0 := by
    intro a
    let δ : C(unitInterval, T) := (ev a).comp γ.toContinuousMap
    have h0 : δ 0 = ((0 : ℝ) : T) := by
      change (γ 0).1 a = _
      rw [γ.source]; rfl
    obtain ⟨Γ, h1, h2⟩ := cov.exists_path_lifts δ 0 h0
    exact ⟨Γ, fun t => congrFun h1 t, h2⟩
  choose Γ h1 h2 using ex
  refine ⟨AddMonoidHom.mk' (fun a => Γ a 1) fun a b => ?_, fun a => ?_⟩
  · have hc : Continuous fun t => Γ (a + b) t - (Γ a t + Γ b t) := by fun_prop
    refine sub_eq_zero.1 (uniq hc (fun t => ?_) (x0 := 0) (by rw [h2, h2, h2]; ring) 1)
    rw [AddCircle.coe_sub, AddCircle.coe_add, h1, h1, h1, (γ t).2 a b, sub_self]
  · change _ = ((Γ a 1 : ℝ) : T)
    rw [h1, γ.target]

theorem path_of_lifts (h : Lifts A) : PathConnectedSpace (Dual A) := by
  have hj : ∀ φ : Dual A, Joined 0 φ := by
    intro φ
    obtain ⟨ψ, hψ⟩ := h φ
    refine ⟨{ toFun := fun t => path ψ t
              continuous_toFun := (path_cont ψ).comp continuous_subtype_val
              source' := path_zero ψ
              target' := Subtype.ext (funext fun a => ?_) }⟩
    change (((1 : ℝ) * ψ a : ℝ) : T) = φ.1 a
    rw [one_mul, hψ]
  exact ⟨⟨0⟩, fun x y => (hj x).symm.trans (hj y)⟩

theorem white_of_lifts (h : Lifts A) : IsWhitehead A := by
  intro E _ i p hi hp hk
  obtain ⟨ρ, hρ⟩ := ext_hom (A := E) (M := ℝ) i hi (Int.castAddHom ℝ)
  have hρ' : ∀ k : ℤ, ρ (i k) = k := hρ
  have wd : ∀ e e', p e = p e' → ((ρ e : ℝ) : T) = ((ρ e' : ℝ) : T) := by
    intro e e' he
    obtain ⟨k, hk'⟩ := (hk (e - e')).1 (by rw [map_sub, he, sub_self])
    rw [← sub_eq_zero, ← AddCircle.coe_sub, ← map_sub, ← hk', hρ', coe_zero_iff]
    exact ⟨k, rfl⟩
  let σ := Function.surjInv hp
  have hσ : ∀ a, p (σ a) = a := Function.surjInv_eq hp
  let φ : Dual A := ⟨fun a => ((ρ (σ a) : ℝ) : T), fun a b => by
    rw [← AddCircle.coe_add, ← map_add]
    exact wd _ _ (by rw [map_add, hσ, hσ, hσ])⟩
  obtain ⟨ψ, hψ⟩ := h φ
  have un : ∀ x y, p x = p y → ρ x = ρ y → x = y := by
    intro x y h1 h2
    obtain ⟨k, hk'⟩ := (hk (x - y)).1 (by rw [map_sub, h1, sub_self])
    have h3 : (k : ℝ) = 0 := by rw [← hρ', hk', map_sub, h2, sub_self]
    have h4 : k = 0 := by exact_mod_cast h3
    rw [h4, map_zero] at hk'
    exact sub_eq_zero.1 hk'.symm
  have ex : ∀ a, ∃ x, p x = a ∧ ρ x = ψ a := by
    intro a
    have h1 : ((ρ (σ a) - ψ a : ℝ) : T) = 0 := by
      rw [AddCircle.coe_sub, ← hψ]; exact sub_self _
    obtain ⟨n, hn⟩ := (coe_zero_iff _).1 h1
    refine ⟨σ a - i n, ?_, ?_⟩
    · rw [map_sub, hσ, (hk (i n)).2 ⟨n, rfl⟩, sub_zero]
    · rw [map_sub, hρ', hn]; ring
  choose s h1 h2 using ex
  exact ⟨AddMonoidHom.mk' s fun a b => un _ _ (by rw [map_add, h1, h1, h1]) (by rw [map_add, h2, h2, h2, map_add]), h1⟩

theorem lifts_of_white (h : IsWhitehead A) : Lifts A := by
  intro φ
  let E : AddSubgroup (A × ℝ) :=
    { carrier := {q | φ.1 q.1 = ((q.2 : ℝ) : T)}
      zero_mem' := (hom φ).map_zero
      add_mem' := fun {x y} hx hy => by
        change φ.1 (x.1 + y.1) = ((x.2 + y.2 : ℝ) : T)
        rw [φ.2, AddCircle.coe_add, show φ.1 x.1 = _ from hx, show φ.1 y.1 = _ from hy]
      neg_mem' := fun {x} hx => by
        change hom φ (-x.1) = ((-x.2 : ℝ) : T)
        rw [map_neg, AddCircle.coe_neg, hom_apply, show φ.1 x.1 = _ from hx] }
  have hφ0 : φ.1 0 = 0 := (hom φ).map_zero
  let i : ℤ →+ E := AddMonoidHom.mk' (fun k => ⟨(0, (k : ℝ)), by
      change φ.1 0 = (((k : ℝ)) : T)
      rw [hφ0]; exact ((coe_zero_iff _).2 ⟨k, rfl⟩).symm⟩) fun k l => Subtype.ext (Prod.ext (add_zero 0).symm (by
        change ((k + l : ℤ) : ℝ) = (k : ℝ) + l
        push_cast; rfl))
  let p : E →+ A := (AddMonoidHom.fst A ℝ).comp E.subtype
  obtain ⟨s, hs⟩ := h E i p (fun k l hkl => by
      have : (k : ℝ) = l := congrArg (fun x : E => x.1.2) hkl
      exact_mod_cast this)
    (fun a => by
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (φ.1 a)
      exact ⟨⟨(a, r), hr.symm⟩, rfl⟩)
    (fun e => by
      constructor
      · intro he
        have he' : e.1.1 = 0 := he
        have h1 : φ.1 e.1.1 = ((e.1.2 : ℝ) : T) := e.2
        rw [he', hφ0] at h1
        obtain ⟨n, hn⟩ := (coe_zero_iff _).1 h1.symm
        exact ⟨n, Subtype.ext (Prod.ext he'.symm hn)⟩
      · rintro ⟨k, rfl⟩
        rfl)
  refine ⟨((AddMonoidHom.snd A ℝ).comp E.subtype).comp s, fun a => ?_⟩
  have h1 : φ.1 (s a).1.1 = (((s a).1.2 : ℝ) : T) := (s a).2
  have h2 : (s a).1.1 = a := hs a
  rw [h2] at h1
  exact h1

theorem tf_of_lifts (h : Lifts A) : Module.IsTorsionFree ℤ A := by
  have key : ∀ (n : ℤ) (a : A), n ≠ 0 → n • a = 0 → a = 0 := by
    intro n a hn hna
    by_contra ha
    have hN : addOrderOf a ≠ 0 := by
      intro h0
      have h1 := (addOrderOf_dvd_iff_zsmul_eq_zero (x := a) (i := n)).2 hna
      rw [h0] at h1
      exact hn (by simpa using h1)
    haveI : NeZero (addOrderOf a) := ⟨hN⟩
    let j : ZMod (addOrderOf a) →+ A := ZMod.lift (addOrderOf a) ⟨zmultiplesHom A a, by
      rw [zmultiplesHom_apply, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
    have hj : Function.Injective j := by
      refine (ZMod.lift_injective _).2 fun m hm => ?_
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hm
    obtain ⟨g, hg⟩ := ext_hom (A := A) (M := T) j hj ZMod.toAddCircle
    have hj1 : j ((1 : ℤ) : ZMod (addOrderOf a)) = a := by
      rw [ZMod.lift_coe]
      change (1 : ℤ) • a = a
      rw [one_smul]
    obtain ⟨ψ, hψ⟩ := h (pt g)
    have h1 : ψ a = 0 := by
      have : n • ψ a = 0 := by rw [← map_zsmul, hna, map_zero]
      exact (smul_eq_zero.1 this).resolve_left hn
    have h2 : g a = 0 := by
      have := hψ a
      rw [h1] at this
      exact this
    rw [← hj1, hg] at h2
    have h3 := ZMod.toAddCircle_injective _ (h2.trans (map_zero ZMod.toAddCircle).symm)
    rw [← map_zero j, ← h3, hj1] at ha
    exact ha rfl
  exact ⟨fun n hn x y hxy => sub_eq_zero.1 (key n _ hn.ne_zero (by
    rw [smul_sub, sub_eq_zero]; exact hxy))⟩

/-- the dual of a free group is a product of circles -/
noncomputable def torus {ι : Type} (b : Module.Basis ι ℤ A) : Dual A ≃ₜ (ι → T) where
  toFun φ i := φ.1 (b i)
  invFun t := ⟨fun a => Finsupp.linearCombination ℤ t (b.repr a), fun a a' => by
    change Finsupp.linearCombination ℤ t (b.repr (a + a')) = Finsupp.linearCombination ℤ t (b.repr a) +
      Finsupp.linearCombination ℤ t (b.repr a')
    rw [map_add, map_add]⟩
  left_inv φ := by
    refine Subtype.ext (funext fun a => ?_)
    have : (Finsupp.linearCombination ℤ fun i => φ.1 (b i)) ∘ₗ b.repr.toLinearMap = (hom φ).toIntLinearMap := by
      refine b.ext fun i => ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, b.repr_self, Finsupp.linearCombination_single, one_smul]
      rfl
    exact LinearMap.congr_fun this a
  right_inv t := by
    funext i
    change Finsupp.linearCombination ℤ t (b.repr (b i)) = t i
    rw [b.repr_self, Finsupp.linearCombination_single, one_smul]
  continuous_toFun := continuous_pi fun i => (continuous_apply (b i)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).zsmul _

/-- `H1` is a homeomorphism invariant -/
def h1congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : H1 X ≃+ H1 Y :=
  QuotientAddGroup.congr (Liftable X) (Liftable Y)
    { toFun := fun f => f.comp (e.symm : C(Y, X))
      invFun := fun f => f.comp (e : C(X, Y))
      left_inv := fun f => ContinuousMap.ext fun x => congrArg f (e.symm_apply_apply x)
      right_inv := fun f => ContinuousMap.ext fun x => congrArg f (e.apply_symm_apply x)
      map_add' := fun _ _ => rfl } (by
    ext f
    constructor
    · rintro ⟨f', ⟨g, hg⟩, rfl⟩
      exact ⟨g.comp (e.symm : C(Y, X)), fun x => hg _⟩
    · rintro ⟨g, hg⟩
      exact ⟨f.comp (e : C(X, Y)), ⟨g.comp (e : C(X, Y)), fun x => hg _⟩,
        ContinuousMap.ext fun x => congrArg f (e.apply_symm_apply x)⟩)

theorem torus_iff [Module.IsTorsionFree ℤ A] : IsTorus (Dual A) ↔ Module.Free ℤ A := by
  constructor
  · rintro ⟨ι, ⟨e⟩⟩
    let b : Module.Basis ι ℤ (ι →₀ ℤ) := Finsupp.basisSingleOne
    obtain ⟨u⟩ := h1 (A := A)
    obtain ⟨v⟩ := h1 (A := ι →₀ ℤ)
    let w : (ι →₀ ℤ) ≃+ A := (v.symm.trans (h1congr (e.trans (torus b).symm)).symm).trans u
    exact Module.Free.of_equiv w.toIntLinearEquiv
  · intro _
    exact ⟨_, ⟨torus (Module.Free.chooseBasis ℤ A)⟩⟩

theorem path_iff : PathConnectedSpace (Dual A) ↔ IsWhitehead A :=
  ⟨fun h => white_of_lifts (lifts_of_path h), fun h => path_of_lifts (lifts_of_white h)⟩

end dual

end OMA.P92318

open OMA.P92318 in
theorem OMA.solution : type_of% @OMA.S_mo_92318.main := by
  refine ⟨fun A _ _ => ⟨inferInstance, inferInstance, conn, h1, path_iff, torus_iff⟩, fun h A _ hA => ?_, fun h A _ _ hp => ?_⟩
  · haveI := tf_of_lifts (lifts_of_white hA)
    exact torus_iff.1 (h A (path_iff.2 hA))
  · exact torus_iff.2 (h A (path_iff.1 hp))
