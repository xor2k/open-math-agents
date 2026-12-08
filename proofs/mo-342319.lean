import OMAStatements.S_mo_342319

open OMA.S_mo_342319
open Filter Set
open scoped Topology

namespace OMA_Helpers

variable {n : ℕ}

private theorem form_comm (s x y : V n) : form s x y = form s y x := by
  unfold form
  congr 1
  ext i
  ring

@[local simp] private theorem form_add (s x y z : V n) :
    form s (x + y) z = form s x z + form s y z := by
  simp only [form, Pi.add_apply, ← Finset.sum_add_distrib]
  congr 1
  ext i
  ring

@[local simp] private theorem form_smul (s x y : V n) (a : ℝ) :
    form s (a • x) y = a * form s x y := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  ext i
  ring

@[local simp] private theorem form_add_right (s x y z : V n) :
    form s x (y + z) = form s x y + form s x z := by
  rw [form_comm s x, form_add, form_comm s y x, form_comm s z x]

@[local simp] private theorem form_smul_right (s x y : V n) (a : ℝ) :
    form s x (a • y) = a * form s x y := by
  rw [form_comm s x, form_smul, form_comm s y x]

@[local simp] private theorem form_sub (s x y z : V n) :
    form s (x - y) z = form s x z - form s y z := by
  simp only [form, Pi.sub_apply, ← Finset.sum_sub_distrib]
  congr 1
  ext i
  ring

@[local simp] private theorem form_sub_right (s x y z : V n) :
    form s x (y - z) = form s x y - form s x z := by
  rw [form_comm s x, form_sub, form_comm s y x, form_comm s z x]

@[local simp] private theorem form_zero (s x : V n) : form s 0 x = 0 := by
  simp [form]

private theorem form_separates {s x y : V n} (hs : ∀ i, s i ≠ 0)
    (h : ∀ z, form s x z = form s y z) : x = y := by
  funext i
  have hi := h (Pi.single i (1 : ℝ))
  have eval (v : V n) : form s v (Pi.single i (1 : ℝ)) = s i * v i := by
    classical
    unfold form
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rw [eval, eval] at hi
  exact mul_left_cancel₀ (hs i) hi

private noncomputable def pairing (s : V n) : V n →L[ℝ] V n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℝ (form s) (form_add s) (fun a x y => form_smul s x y a)
        (form_add_right s) (fun a x y => form_smul_right s x y a)))

@[local simp] private theorem pairing_apply (s x y : V n) :
    pairing s x y = form s x y := rfl

private theorem form_derivative {s : V n} {f g : V n → V n}
    {x : V n} {F G : V n →L[ℝ] V n}
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G x) :
    HasFDerivAt (fun z => form s (f z) (g z))
      ((pairing s (g x)).comp F + (pairing s (f x)).comp G) x := by
  have h := (((pairing s).hasFDerivAt (x := f x)).comp x hf).clm_apply hg
  have hD : (pairing s (g x)).comp F + (pairing s (f x)).comp G =
      (pairing s (f x)).comp G + ((pairing s).comp F).flip (g x) := by
    ext w
    simp [form_comm s (g x), add_comm]
  rw [hD]
  exact h

private theorem form_derivative_const {s : V n} {f g : V n → V n}
    {x : V n} {F G : V n →L[ℝ] V n} {c : ℝ}
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G x)
    (he : ∀ᶠ z in 𝓝 x, form s (f z) (g z) = c) (w : V n) :
    form s (F w) (g x) + form s (f x) (G w) = 0 := by
  have hd := (form_derivative (s := s) hf hg).congr_of_eventuallyEq (he.mono fun _ hz => hz.symm)
  have hh := hd.fderiv.symm.trans (hasFDerivAt_const c x).fderiv
  have hw := DFunLike.congr_fun hh w
  simpa [form_comm s (g x)] using hw

private noncomputable def isometryEquiv {s : V n} (hs : ∀ i, s i ≠ 0)
    (L : V n →ₗ[ℝ] V n) (hL : ∀ u v, form s (L u) (L v) = form s u v) :
    V n ≃ₗ[ℝ] V n :=
  LinearEquiv.ofBijective L (by
    have hi : Function.Injective L := by
      intro u v huv
      apply form_separates hs
      intro z
      rw [← hL u z, ← hL v z, huv]
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩)

private theorem flat (s : V n) (f : V n → V n) (hs : ∀ i, s i ≠ 0)
    (hf : Function.Bijective f) :
    (∀ x y, form s (f x - f y) (f x - f y) = form s (x - y) (x - y)) ↔
      ∃! A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ ∀ x, f x = A x + f 0 := by
  constructor
  · intro hd
    let g : V n → V n := fun x => f x - f 0
    have hg : ∀ x y, form s (g x) (g y) = form s x y := by
      intro x y
      have hxy : g x - g y = f x - f y := by
        dsimp [g]
        abel
      have hp := hd x y
      rw [← hxy] at hp
      simp only [form_sub, form_sub_right, form_comm s (g y) (g x),
        form_comm s y x] at hp
      have hx : form s (g x) (g x) = form s x x := by simpa [g] using hd x 0
      have hy : form s (g y) (g y) = form s y y := by simpa [g] using hd y 0
      linarith
    have hsurj : Function.Surjective g := by
      intro z
      obtain ⟨x, hx⟩ := hf.2 (z + f 0)
      exact ⟨x, by simp [g, hx]⟩
    let L : V n →ₗ[ℝ] V n :=
      { toFun := g
        map_add' := by
          intro u v
          apply form_separates hs
          intro z
          obtain ⟨w, rfl⟩ := hsurj z
          simp [hg]
        map_smul' := by
          intro a u
          change g (a • u) = a • g u
          apply form_separates hs
          intro z
          obtain ⟨w, rfl⟩ := hsurj z
          simp [hg] }
    let A := isometryEquiv hs L hg
    have hA (x : V n) : f x = A x + f 0 := by
      change f x = (f x - f 0) + f 0
      simp
    refine ⟨A, ⟨hg, hA⟩, ?_⟩
    intro B hB
    apply LinearEquiv.ext
    intro x
    exact add_right_cancel ((hB.2 x).symm.trans (hA x))
  · rintro ⟨A, ⟨hA, hfA⟩, _⟩ x y
    rw [hfA x, hfA y, add_sub_add_right_eq_sub, ← map_sub]
    exact hA _ _

private theorem reflection {s : V n} (hs : ∀ i, s i ≠ 0) (w : V n)
    (hw : form s w w ≠ 0) (e : ℝ) (he : e * e = 1) :
    ∃ A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧
      ∀ z, A z = e • (z - ((2 / form s w w) * form s w z) • w) := by
  let L : V n →ₗ[ℝ] V n :=
    e • (LinearMap.id - ((2 / form s w w) • (pairing s w).toLinearMap).smulRight w)
  have hL (z : V n) : L z = e • (z - ((2 / form s w w) * form s w z) • w) := rfl
  have hh (u v : V n) : form s (L u) (L v) = form s u v := by
    simp only [hL, form_smul, form_smul_right, form_sub, form_sub_right, form_comm s u w]
    field_simp
    linear_combination (form s w w * form s u v) * he
  exact ⟨isometryEquiv hs L hh, hh, hL⟩

private theorem transitive {s : V n} {c : ℝ} (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0)
    {x y : V n} (hx : x ∈ quadric s c) (hy : y ∈ quadric s c) :
    ∃ A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ A x = y := by
  change form s x x = c at hx
  change form s y y = c at hy
  by_cases hn : form s (x - y) (x - y) = 0
  · have hp : form s (x + y) (x + y) ≠ 0 := by
      simp [hx, hy, form_comm s y x] at hn ⊢
      intro h
      apply hc
      linarith
    obtain ⟨A, hA, hAx⟩ := reflection hs (x + y) hp (-1) (by norm_num)
    refine ⟨A, hA, ?_⟩
    have hk : (2 / form s (x + y) (x + y)) * form s (x + y) x = 1 := by
      field_simp
      simp [hx, hy, form_comm s y x]
      ring
    rw [hAx, hk, one_smul]
    simp
  · obtain ⟨A, hA, hAx⟩ := reflection hs (x - y) hn 1 (by norm_num)
    refine ⟨A, hA, ?_⟩
    have hk : (2 / form s (x - y) (x - y)) * form s (x - y) x = 1 := by
      field_simp
      simp [hx, hy, form_comm s y x]
      ring
    rw [hAx, hk, one_smul, one_smul]
    simp

private def cone (s : V n) (c : ℝ) : Set (V n) := {x | 0 < form s x x / c}

private noncomputable def radius (s : V n) (c : ℝ) (x : V n) : ℝ :=
  Real.sqrt (form s x x / c)

private noncomputable def normalize (s : V n) (c : ℝ) (x : V n) : V n :=
  (radius s c x)⁻¹ • x

private noncomputable def radial (s : V n) (c : ℝ) (f : V n → V n) (x : V n) : V n :=
  radius s c x • f (normalize s c x)

private theorem q_smooth (s : V n) : ContDiff ℝ ⊤ (fun x => form s x x) :=
  ((pairing s).contDiff (n := ⊤)).clm_apply contDiff_id

private theorem cone_open (s : V n) (c : ℝ) : IsOpen (cone s c) :=
  isOpen_lt continuous_const ((q_smooth s).div_const c).continuous

private theorem radius_pos {s : V n} {c : ℝ} {x : V n} (hx : x ∈ cone s c) :
    0 < radius s c x :=
  Real.sqrt_pos.2 hx

private theorem radius_smooth {s : V n} {c : ℝ} {x : V n} (hx : x ∈ cone s c) :
    ContDiffAt ℝ ⊤ (radius s c) x :=
  ((q_smooth s).div_const c).contDiffAt.sqrt (ne_of_gt hx)

private theorem normalize_smooth {s : V n} {c : ℝ} {x : V n} (hx : x ∈ cone s c) :
    ContDiffAt ℝ ⊤ (normalize s c) x :=
  ((radius_smooth hx).inv (radius_pos hx).ne').smul contDiffAt_id

private theorem radial_smooth {s : V n} {c : ℝ} {x : V n} {f : V n → V n}
    (hf : ContDiff ℝ ⊤ f) (hx : x ∈ cone s c) :
    ContDiffAt ℝ ⊤ (radial s c f) x :=
  (radius_smooth hx).smul (hf.contDiffAt.comp x (normalize_smooth hx))

private theorem radius_sq {s : V n} {c : ℝ} {x : V n} (hx : x ∈ cone s c) :
    radius s c x ^ 2 = form s x x / c :=
  Real.sq_sqrt (le_of_lt hx)

private theorem quadric_cone {s : V n} {c : ℝ} (hc : c ≠ 0) {x : V n}
    (hx : x ∈ quadric s c) : x ∈ cone s c := by
  change form s x x = c at hx
  change 0 < form s x x / c
  simp [hx, hc]

private theorem radius_quadric {s : V n} {c : ℝ} (hc : c ≠ 0) {x : V n}
    (hx : x ∈ quadric s c) : radius s c x = 1 := by
  change form s x x = c at hx
  simp [radius, hx, hc]

private theorem normalize_quadric {s : V n} {c : ℝ} (hc : c ≠ 0) {x : V n}
    (hx : x ∈ quadric s c) : normalize s c x = x := by
  simp [normalize, radius_quadric hc hx]

private theorem radius_normalize {s : V n} {c : ℝ} {x : V n} (hx : x ∈ cone s c) :
    radius s c x • normalize s c x = x := by
  simp [normalize, smul_smul, (radius_pos hx).ne']

private theorem normalize_mem {s : V n} {c : ℝ} (hc : c ≠ 0) {x : V n}
    (hx : x ∈ cone s c) : normalize s c x ∈ quadric s c := by
  change form s (normalize s c x) (normalize s c x) = c
  have he : form s x x = radius s c x ^ 2 * c := by
    rw [radius_sq hx, div_mul_cancel₀ _ hc]
  simp only [normalize, form_smul, form_smul_right]
  rw [he]
  field_simp [(radius_pos hx).ne']

private theorem cone_connected {s : V n} {c : ℝ} (hc : c ≠ 0)
    (h : IsConnected (quadric s c)) : IsConnected (cone s c) := by
  let m : ℝ × V n → V n := fun p => p.1 • p.2
  have eq : m '' (Ioi (0 : ℝ) ×ˢ quadric s c) = cone s c := by
    ext x
    constructor
    · rintro ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩
      change 0 < a at ha
      change form s y y = c at hy
      change 0 < form s (a • y) (a • y) / c
      rw [form_smul, form_smul_right, hy, ← mul_assoc, mul_div_cancel_right₀ _ hc]
      exact mul_pos ha ha
    · intro hx
      exact ⟨(radius s c x, normalize s c x), ⟨radius_pos hx, normalize_mem hc hx⟩,
        radius_normalize hx⟩
  rw [← eq]
  exact ((isConnected_Ioi (a := (0 : ℝ))).prod h).image m (by
    exact (continuous_fst.smul continuous_snd : Continuous m).continuousOn)

private theorem deriv_smul_apply {a : V n → ℝ} {g : V n → V n} {x : V n}
    {A : V n →L[ℝ] ℝ} {G : V n →L[ℝ] V n}
    (ha : HasFDerivAt a A x) (hg : HasFDerivAt g G x) (w : V n) :
    fderiv ℝ (fun z => a z • g z) x w = A w • g x + a x • G w := by
  change fderiv ℝ (a • g) x w = _
  rw [(ha.smul hg).fderiv]
  simp [add_comm]

private theorem normalize_decomp {s : V n} {c : ℝ} {x : V n}
    (hx : x ∈ cone s c) (w : V n) :
    w = (fderiv ℝ (radius s c) x w) • normalize s c x +
      radius s c x • (fderiv ℝ (normalize s c) x w) := by
  have ha := ((radius_smooth hx).differentiableAt (by simp)).hasFDerivAt
  have hg := ((normalize_smooth hx).differentiableAt (by simp)).hasFDerivAt
  have he : (fun z => radius s c z • normalize s c z) =ᶠ[𝓝 x] id :=
    Filter.Eventually.mono ((cone_open s c).mem_nhds hx)
      fun _ hz => radius_normalize hz
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq he).fderiv
  simpa only [hd, ContinuousLinearMap.id_apply] using deriv_smul_apply ha hg w

private theorem normalize_tangent {s : V n} {c : ℝ} (hc : c ≠ 0) {x : V n}
    (hx : x ∈ cone s c) (w : V n) :
    form s (normalize s c x) (fderiv ℝ (normalize s c) x w) = 0 := by
  have hg := ((normalize_smooth hx).differentiableAt (by simp)).hasFDerivAt
  have h := form_derivative_const (s := s) hg hg
    (Filter.Eventually.mono ((cone_open s c).mem_nhds hx)
      fun _ hz => normalize_mem hc hz) w
  rw [form_comm s _ (normalize s c x)] at h
  linarith

private theorem radial_decomp {s : V n} {c : ℝ} {f : V n → V n}
    (hf : ContDiff ℝ ⊤ f) {x : V n} (hx : x ∈ cone s c) (w : V n) :
    fderiv ℝ (radial s c f) x w =
      (fderiv ℝ (radius s c) x w) • f (normalize s c x) +
        radius s c x • fderiv ℝ f (normalize s c x) (fderiv ℝ (normalize s c) x w) := by
  have ha := ((radius_smooth hx).differentiableAt (by simp)).hasFDerivAt
  have hg := ((normalize_smooth hx).differentiableAt (by simp)).hasFDerivAt
  have hff := (hf.differentiable (by simp) (normalize s c x)).hasFDerivAt
  exact deriv_smul_apply ha (hff.comp x hg) w

private theorem radial_tangent {s : V n} {c : ℝ} (hc : c ≠ 0) {f : V n → V n}
    (hf : ContDiff ℝ ⊤ f) {x : V n} (hx : x ∈ quadric s c)
    {w : V n} (hw : form s x w = 0) :
    fderiv ℝ (radial s c f) x w = fderiv ℝ f x w := by
  have hx' := quadric_cone hc hx
  have h := normalize_decomp hx' w
  have ht := normalize_tangent hc hx' w
  rw [normalize_quadric hc hx] at ht
  rw [radius_quadric hc hx, normalize_quadric hc hx, one_smul] at h
  have h0 := congrArg (form s x) h
  simp only [hw, form_add_right, form_smul_right, ht, add_zero] at h0
  have ha : fderiv ℝ (radius s c) x w = 0 :=
    (mul_eq_zero.mp h0.symm).resolve_right (show form s x x ≠ 0 from (show form s x x = c from hx) ▸ hc)
  rw [ha, zero_smul, zero_add] at h
  rw [radial_decomp hf hx', ha, radius_quadric hc hx, normalize_quadric hc hx,
    zero_smul, zero_add, one_smul, ← h]

private theorem radial_isometry {s : V n} {c : ℝ} (hc : c ≠ 0) {f : V n → V n}
    (hf : ContDiff ℝ ⊤ f) (hm : MapsTo f (quadric s c) (quadric s c))
    (hi : preservesTangentMetric s c f) {x : V n} (hx : x ∈ cone s c) (u v : V n) :
    form s (fderiv ℝ (radial s c f) x u) (fderiv ℝ (radial s c f) x v) =
      form s u v := by
  let y := normalize s c x
  have hy : y ∈ quadric s c := normalize_mem hc hx
  have hfy : f y ∈ quadric s c := hm hy
  let D := fderiv ℝ (normalize s c) x
  have ht (w : V n) : form s y (D w) = 0 := normalize_tangent hc hx w
  have hft (w : V n) : form s (f y) (fderiv ℝ f y (D w)) = 0 := by
    have hg := ((normalize_smooth hx).differentiableAt (by simp)).hasFDerivAt
    have hff := (hf.differentiable (by simp) y).hasFDerivAt
    have hh := hff.comp x hg
    have he : ∀ᶠ z in 𝓝 x, form s ((f ∘ normalize s c) z) ((f ∘ normalize s c) z) = c :=
      Filter.Eventually.mono ((cone_open s c).mem_nhds hx) fun z hz => hm (normalize_mem hc hz)
    have h := form_derivative_const hh hh he w
    change form s (fderiv ℝ f y (D w)) (f y) +
      form s (f y) (fderiv ℝ f y (D w)) = 0 at h
    rw [form_comm s _ (f y)] at h
    linarith
  have hu := normalize_decomp hx u
  have hv := normalize_decomp hx v
  have hdu := radial_decomp hf hx u
  have hdv := radial_decomp hf hx v
  change u = _ • y + _ • D u at hu
  change v = _ • y + _ • D v at hv
  change _ = _ • f y + _ • fderiv ℝ f y (D u) at hdu
  change _ = _ • f y + _ • fderiv ℝ f y (D v) at hdv
  have hyc : form s y y = c := hy
  have hfyc : form s (f y) (f y) = c := hfy
  have hp := hi y hy (D u) (D v) (ht u) (ht v)
  conv_rhs => rw [hu, hv]
  rw [hdu, hdv]
  simp [hyc, hfyc, ht, hft, hp, form_comm s (D u) y,
    form_comm s (fderiv ℝ f y (D u)) (f y)]

private theorem second_zero {s : V n} (hs : ∀ i, s i ≠ 0) {U : Set (V n)}
    (hU : IsOpen U) {F : V n → V n}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ⊤ F x)
    (hi : ∀ x ∈ U, ∀ u v, form s (fderiv ℝ F x u) (fderiv ℝ F x v) = form s u v)
    {x : V n} (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ F) x = 0 := by
  let G := fderiv ℝ F
  let D := fderiv ℝ G x
  have hg : DifferentiableAt ℝ G x :=
    ((hf x hx).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hsymm := (hf x hx).isSymmSndFDerivAt (by simp)
  let K (a b c : V n) := form s (D a b) (G x c)
  have sym (a b c : V n) : K a b c = K b a c := by
    change form s (D a b) (G x c) = form s (D b a) (G x c)
    rw [show D a b = D b a from hsymm a b]
  have skew (a b c : V n) : K a b c + K a c b = 0 := by
    have hd (w : V n) : HasFDerivAt (fun z => G z w) (D.flip w) x := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        hg.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have h := form_derivative_const (hd b) (hd c)
      (Filter.Eventually.mono (hU.mem_nhds hx) fun z hz => hi z hz b c) a
    change form s (D a b) (G x c) + form s (G x b) (D a c) = 0 at h
    rw [form_comm s (G x b)] at h
    exact h
  have hz (a b c : V n) : K a b c = 0 := by
    have h₁ := skew a b c
    have h₂ := skew b a c
    have h₃ := skew c a b
    rw [sym b a c, sym b c a] at h₂
    rw [sym c a b] at h₃
    linarith
  let A := isometryEquiv hs (G x).toLinearMap (hi x hx)
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  change D a b = 0
  apply form_separates hs
  intro z
  obtain ⟨c, rfl⟩ := A.surjective z
  change K a b c = form s 0 (G x c)
  simpa using hz a b c

private theorem radial_value {s : V n} {c : ℝ} (hc : c ≠ 0) {f : V n → V n}
    (hf : ContDiff ℝ ⊤ f) {x : V n} (hx : x ∈ cone s c) :
    fderiv ℝ (radial s c f) x x = radial s c f x := by
  let y := normalize s c x
  have hy : form s y y = c := normalize_mem hc hx
  have ht := normalize_tangent hc hx x
  have hd := normalize_decomp hx x
  have hxy := radius_normalize hx
  have h := congrArg (form s y) (hxy.trans hd)
  change form s y (radius s c x • y) =
    form s y (fderiv ℝ (radius s c) x x • y +
      radius s c x • fderiv ℝ (normalize s c) x x) at h
  change form s y (fderiv ℝ (normalize s c) x x) = 0 at ht
  simp only [form_smul_right, form_add_right, hy, ht, mul_zero, add_zero] at h
  have ha := mul_right_cancel₀ hc h
  rw [← ha, hxy] at hd
  have hD : fderiv ℝ (normalize s c) x x = 0 := by
    have hzero := (add_eq_left.mp hd.symm)
    exact (smul_eq_zero.mp hzero).resolve_left (radius_pos hx).ne'
  rw [radial_decomp hf hx, ← ha, hD, map_zero, smul_zero, add_zero]
  rfl

private theorem radial_linear {s : V n} {c : ℝ} (hc : c ≠ 0) {f : V n → V n}
    {A : V n ≃ₗ[ℝ] V n} (hA : ∀ x ∈ quadric s c, f x = A x)
    {x : V n} (hx : x ∈ cone s c) :
    fderiv ℝ (radial s c f) x = A.toLinearMap.toContinuousLinearMap := by
  have he : radial s c f =ᶠ[𝓝 x] A.toLinearMap.toContinuousLinearMap := by
    apply Filter.Eventually.mono ((cone_open s c).mem_nhds hx)
    intro z hz
    change radius s c z • f (normalize s c z) = A z
    rw [hA _ (normalize_mem hc hz), ← A.map_smul, radius_normalize hz]
  exact ((A.toLinearMap.toContinuousLinearMap.hasFDerivAt (x := x)).congr_of_eventuallyEq he).fderiv

private theorem quadric_isometry {s : V n} {c : ℝ} (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0)
    (hQ : IsConnected (quadric s c)) {f : V n → V n}
    (hf : ContDiff ℝ ⊤ f) (hm : MapsTo f (quadric s c) (quadric s c)) :
    preservesTangentMetric s c f ↔
      ∃! A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ ∀ x ∈ quadric s c, f x = A x := by
  constructor
  · intro hi
    let F := radial s c f
    let G := fderiv ℝ F
    have hF (x : V n) (hx : x ∈ cone s c) : ContDiffAt ℝ ⊤ F x := radial_smooth hf hx
    have hG (x : V n) (hx : x ∈ cone s c) :
        ∀ u v, form s (G x u) (G x v) = form s u v := radial_isometry hc hf hm hi hx
    have hdiff : DifferentiableOn ℝ G (cone s c) := by
      intro x hx
      exact (((hF x hx).fderiv_right (m := 1) (by simp)).differentiableAt
        (by simp)).differentiableWithinAt
    have hzero (x : V n) (hx : x ∈ cone s c) : fderiv ℝ G x = 0 :=
      second_zero hs (cone_open s c) hF hG hx
    obtain ⟨x₀, hx₀⟩ := hQ.nonempty
    have hx₀' := quadric_cone hc hx₀
    have hconst (x : V n) (hx : x ∈ cone s c) : G x = G x₀ :=
      (cone_open s c).is_const_of_fderiv_eq_zero (cone_connected hc hQ).isPreconnected
        hdiff hzero hx hx₀'
    let A := isometryEquiv hs (G x₀).toLinearMap (hG x₀ hx₀')
    refine ⟨A, ⟨hG x₀ hx₀', ?_⟩, ?_⟩
    · intro x hx
      have hx' := quadric_cone hc hx
      have h := radial_value hc hf hx'
      change G x x = radius s c x • f (normalize s c x) at h
      rw [hconst x hx', radius_quadric hc hx, normalize_quadric hc hx, one_smul] at h
      exact h.symm
    · intro B hB
      apply LinearEquiv.ext
      intro z
      exact DFunLike.congr_fun (radial_linear hc hB.2 hx₀').symm z
  · rintro ⟨A, ⟨hA, hAf⟩, _⟩ x hx u v hu hv
    have hd := radial_linear hc hAf (quadric_cone hc hx)
    rw [← radial_tangent hc hf hx hu, ← radial_tangent hc hf hx hv, hd]
    exact hA u v

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_342319.main := by
  constructor
  · intro n s f hs hf
    exact OMA_Helpers.flat s f hs hf
  · intro n s c hs hc
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy
      exact OMA_Helpers.transitive hs hc hx hy
    · intro x hx A B
      constructor
      · intro h
        rw [h, B.symm_apply_apply]
      · intro h
        exact (B.apply_symm_apply (A x)).symm.trans (congrArg B h)
    · intro hQ f h hf hh hm hmh hi
      exact OMA_Helpers.quadric_isometry hs hc hQ hf hm
