import OMAStatements.S_mo_287708

open CategoryTheory AlgebraicTopology
open scoped ContDiff Manifold Topology unitInterval

namespace OMAHelper

open OMA.S_mo_287708
noncomputable section

abbrev Plane := ℝ × ℝ

def sign (a : ℤ) : ℤ := if a % 2 = 0 then 1 else -1

lemma sign_add (a b : ℤ) : sign (a + b) = sign a * sign b := by
  unfold sign
  split_ifs <;> omega

lemma sign_cases (a : ℤ) : sign a = 1 ∨ sign a = -1 := by
  unfold sign
  split <;> simp

structure Deck where
  a : ℤ
  b : ℤ

instance : Group Deck where
  one := ⟨0, 0⟩
  mul g h := ⟨g.a + h.a, g.b + sign g.a * h.b⟩
  inv g := ⟨-g.a, -(sign (-g.a) * g.b)⟩
  mul_assoc g h k := by
    change Deck.mk ((g.a + h.a) + k.a)
      (g.b + sign g.a * h.b + sign (g.a + h.a) * k.b) =
      Deck.mk (g.a + (h.a + k.a)) (g.b + sign g.a * (h.b + sign h.a * k.b))
    rw [sign_add]
    congr 1 <;> ring
  one_mul := by
    rintro ⟨a,b⟩
    change Deck.mk (0 + a) (0 + sign 0 * b) = _
    simp [sign]
  mul_one := by
    rintro ⟨a,b⟩
    change Deck.mk (a + 0) (b + sign a * 0) = _
    simp
  inv_mul_cancel := by
    rintro ⟨a,b⟩
    change Deck.mk (-a + a) (-(sign (-a) * b) + sign (-a) * b) = Deck.mk 0 0
    simp

instance : MulAction Deck Plane where
  smul g x := (g.a + x.1, g.b + (sign g.a : ℝ) * x.2)
  one_smul x := by
    change ((↑(0 : ℤ) + x.1 : ℝ), (↑(0 : ℤ) + (sign 0 : ℝ) * x.2 : ℝ)) = x
    simp [sign]
  mul_smul g h x := by
    change ((↑(g.a + h.a) + x.1 : ℝ),
      (↑(g.b + sign g.a * h.b) + (sign (g.a + h.a) : ℝ) * x.2 : ℝ)) =
      (g.a + (h.a + x.1), g.b + (sign g.a : ℝ) * (h.b + (sign h.a : ℝ) * x.2))
    rw [sign_add]
    push_cast
    congr 1 <;> ring

lemma act (g : Deck) (x : Plane) :
    g • x = (g.a + x.1, g.b + (sign g.a : ℝ) * x.2) := rfl

lemma smooth_act (g : Deck) : ContDiff ℝ ∞ (fun x : Plane => g • x) := by
  simp only [act]
  fun_prop

instance : ContinuousConstSMul Deck Plane := ⟨fun g => (smooth_act g).continuous⟩

instance : IsCancelSMul Deck Plane where
  right_cancel' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ x h
    simp [act] at h
    obtain ⟨rfl, h⟩ := h
    simp_all

lemma bounds {K : Set Plane} (h : IsCompact K) :
    ∃ r : ℝ, ∀ x ∈ K, (-r ≤ x.1 ∧ x.1 ≤ r) ∧ (-r ≤ x.2 ∧ x.2 ≤ r) := by
  obtain ⟨r, hr⟩ := h.isBounded.subset_closedBall 0
  refine ⟨r, fun x hx => ?_⟩
  simpa [Metric.mem_closedBall, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
    using hr hx

instance : ProperlyDiscontinuousSMul Deck Plane := by
  constructor
  intro K L hK hL
  obtain ⟨r, hr⟩ := bounds hK
  obtain ⟨s, hs⟩ := bounds hL
  obtain ⟨n, hn⟩ := exists_int_gt (r + s)
  have hf := Set.finite_Icc (-n) n
  apply ((hf.prod hf).image (fun p => Deck.mk p.1 p.2)).subset
  rintro ⟨a,b⟩ ⟨_, ⟨x, hx, rfl⟩, hy⟩
  specialize hr x hx
  specialize hs _ hy
  simp only [act] at hs
  refine ⟨(a,b), ?_, rfl⟩
  change (-n ≤ a ∧ a ≤ n) ∧ (-n ≤ b ∧ b ≤ n)
  have h : (-(n : ℝ) ≤ a ∧ (a : ℝ) ≤ n) ∧ (-(n : ℝ) ≤ b ∧ (b : ℝ) ≤ n) := by
    rcases sign_cases a with ha | ha <;> simp [ha] at hs <;> constructor <;> constructor <;> linarith
  exact_mod_cast h

abbrev Base := Quotient (MulAction.orbitRel Deck Plane)
def proj : Plane → Base := Quotient.mk _

lemma cover : IsQuotientCoveringMap proj Deck :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

lemma compactBase : CompactSpace Base := by
  let S := Set.Icc (0 : ℝ) 1
  have he : proj '' (S ×ˢ S) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := cover.surjective y
    let a := -⌊x.1⌋
    let z := (sign a : ℝ) * x.2
    let g : Deck := ⟨a, -⌊z⌋⟩
    refine ⟨g • x, ?_, cover.map_smul g⟩
    have ht (t : ℝ) : (↑(-⌊t⌋) + t : ℝ) ∈ S := by
      rw [Int.cast_neg, add_comm, ← sub_eq_add_neg, Int.self_sub_floor]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    exact ⟨ht x.1, ht z⟩
  apply isCompact_univ_iff.mp
  rw [← he]
  exact (isCompact_Icc.prod isCompact_Icc).image cover.continuous

lemma chartExists (y : Base) :
    ∃ e : OpenPartialHomeomorph Base Plane, y ∈ e.source ∧ ⇑e.symm = proj := by
  obtain ⟨x, rfl⟩ := cover.surjective y
  obtain ⟨e, hx, he⟩ := cover.isCoveringMap.isLocalHomeomorph x
  exact ⟨e.symm, by rw [he]; exact e.map_source hx, he.symm⟩

abbrev charts : ChartedSpace Plane Base where
  atlas := {e | ⇑e.symm = proj}
  chartAt y := (chartExists y).choose
  mem_chart_source y := (chartExists y).choose_spec.1
  chart_mem_atlas y := (chartExists y).choose_spec.2

lemma manifoldBase : letI := charts; IsManifold 𝓘(ℝ, Plane) ∞ Base := by
  let _ := charts
  apply isManifold_of_contDiffOn
  intro e d he hd
  change ⇑e.symm = proj at he
  change ⇑d.symm = proj at hd
  intro x hx
  have hx' : e.symm x ∈ d.source := hx.1.2
  have hpx : proj x ∈ d.source := by rwa [← he]
  obtain ⟨g, hg⟩ := cover.apply_eq_iff_mem_orbit.mp
    (show proj (d (proj x)) = proj x by rw [← hd]; exact d.left_inv (by rwa [hd]))
  change g • x = d (proj x) at hg
  have hgt : g • x ∈ d.target := by rw [hg]; exact d.map_source hpx
  apply ContDiffAt.contDiffWithinAt
  apply (smooth_act g).contDiffAt.congr_of_eventuallyEq
  have hc : Continuous (fun y : Plane => g • y) := (smooth_act g).continuous
  filter_upwards [cover.continuous.continuousAt (d.open_source.mem_nhds hpx),
    hc.continuousAt (d.open_target.mem_nhds hgt)] with y hy hgy
  change d (e.symm y) = g • y
  rw [he]
  apply d.symm.injOn (d.map_source hy) hgy
  rw [d.left_inv hy, hd, cover.map_smul]

def rot (g : Deck) : Circle := (-1 : Circle) ^ g.b

lemma rot_mul (g h : Deck) : rot (g * h) = rot g * rot h := by
  change (-1 : Circle) ^ (g.b + sign g.a * h.b) = (-1 : Circle) ^ g.b * (-1 : Circle) ^ h.b
  rw [zpow_add]
  rcases sign_cases g.a with ha | ha
  · simp [ha]
  · rw [ha, zpow_mul]
    simp

def twist : Deck →* Equiv.Perm Circle where
  toFun g := Equiv.mulLeft (rot g)
  map_one' := by
    apply Equiv.ext
    intro x
    change (-1 : Circle) ^ (0 : ℤ) * x = x
    simp
  map_mul' g h := by
    apply Equiv.ext
    intro x
    change rot (g * h) * x = rot g * (rot h * x)
    rw [rot_mul, mul_assoc]

lemma smOne : Smooth (𝓡 1) (1 : Deck →* Equiv.Perm Circle) :=
  fun _ => contMDiff_id

lemma smTwist : Smooth (𝓡 1) twist := by
  intro g
  change ContMDiff (𝓡 1) (𝓡 1) ∞ (fun x : Circle => rot g * x)
  exact contMDiff_const.mul contMDiff_id

lemma sameInv {X : Type} [TopologicalSpace X] (f g : C(X, X)) (F : ContinuousMap.Homotopy f g) :
    SameInvariants f g := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨⟨⟨fun t => F (t, x), by fun_prop⟩, by simp, by simp⟩, ?_⟩
    intro n q
    refine ⟨⟨fun z => F (z.1, q z.2), by fun_prop⟩, by simp, by simp, ?_⟩
    intro t y hy
    simp [GenLoop.boundary q y hy]
  · intro R n
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom f) (g := TopCat.ofHom g) F R n
  · intro R n
    have H := TopCat.Homotopy.singularChainComplexFunctorObjMap (C := AddCommGrpCat.{0})
      (f := TopCat.ofHom f) (g := TopCat.ofHom g) F (AddCommGrpCat.of ℤ)
    exact ((preadditiveYoneda.obj R).mapHomotopy H.op).homologyMap_eq n

lemma same : SameActionInvariants 1 twist smOne smTwist := by
  intro g
  let p := PathConnectedSpace.somePath (1 : Circle) (rot g)
  apply sameInv
  exact {
    toFun := fun z => p z.1 * z.2
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x
      change p 0 * x = x
      rw [p.source, one_mul]
    map_one_left := by
      intro x
      change p 1 * x = rot g * x
      rw [p.target] }

lemma obstruction (f : C(Plane, Circle))
    (hf : ∀ (g : Deck) x, f (g • x) = rot g * f x) : False := by
  obtain ⟨z, hz⟩ := Circle.exp_surjective (f 0)
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 z hz
  let D (g : Deck) := L (g • (0 : Plane)) - L 0
  have shift (g : Deck) (x : Plane) : L (g • x) = D g + L x := by
    have hex (y : Plane) : Circle.exp (L y) = f y := congrFun hL y
    have h : (fun y : Plane => L (g • y) - L y) = fun _ => D g := by
      apply Circle.isCoveringMap_exp.eq_of_comp_eq
        ((L.continuous.comp (smooth_act g).continuous).sub L.continuous) continuous_const _ 0 rfl
      funext y
      simp [Function.comp, Circle.exp_sub, hex, hf]
    exact sub_eq_iff_eq_add.mp (congrFun h x)
  let a : Deck := ⟨1,0⟩
  let b : Deck := ⟨0,1⟩
  have rel : b • (a • (b • (0 : Plane))) = a • (0 : Plane) := by
    simp [act, a, b, sign]
  have h := congrArg L rel
  rw [shift, shift, shift, shift] at h
  have hb : L (b • (0 : Plane)) = L 0 := by
    rw [shift]
    linarith
  have heq : f (b • (0 : Plane)) = f 0 := by
    rw [← hL]
    exact congrArg Circle.exp hb
  rw [hf] at heq
  have hn := mul_right_cancel (heq.trans (one_mul (f 0)).symm)
  change (-1 : Circle) ^ (1 : ℤ) = 1 at hn
  have he := congrArg (fun t : Circle => (t : ℂ)) hn
  norm_num at he

end
end OMAHelper

open OMAHelper

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287708.main) := by
  intro h
  let _ : SecondCountableTopology Base := ContinuousConstSMul.secondCountableTopology
  let _ := compactBase
  let _ := charts
  let _ : IsManifold 𝓘(ℝ, Plane) ∞ Base := manifoldBase
  have he := (h (B := Base) (F := Circle) (G := Deck) 𝓘(ℝ, Plane) (𝓡 1) proj cover).2
  obtain ⟨f, _, hf, _⟩ := he 1 twist smOne smTwist same
  exact obstruction ⟨fun x => f (x, 1), by fun_prop⟩ (fun g x => hf g x 1)
