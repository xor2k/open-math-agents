import OMAStatements.S_mo_115689

open OMA.S_mo_115689
namespace CylinderProof

lemma chartNorm (h : FiberCoordinate) (q : Tube) :
    ‖planeChart h q‖ = Real.exp (-h.coord q.2) := by
  rw [planeChart, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma angleArg (x : Real.Angle) :
    (Complex.arg (x.toCircle : ℂ) : Real.Angle) = x := by
  induction x using Real.Angle.induction_on
  rw [Real.Angle.toCircle_coe, Circle.coe_exp, Complex.arg_exp_mul_I,
    Real.Angle.coe_toIocMod]

lemma chartInj (h : FiberCoordinate) : Function.Injective (planeChart h) := by
  rintro ⟨x,p⟩ ⟨y,q⟩ e
  have hn := congrArg (fun z : ℂ => ‖z‖) e
  change ‖planeChart h (x,p)‖ = ‖planeChart h (y,q)‖ at hn
  rw [chartNorm, chartNorm] at hn
  have ep : p = q := h.injective (neg_injective (Real.exp_injective hn))
  subst q
  simp only [planeChart] at e
  have he := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') e
  have ex : x = y := by rw [← angleArg x, he, angleArg]
  rw [ex]

lemma chartRange (h : FiberCoordinate) :
    Set.range (planeChart h) = (fun z : ℂ => ‖z‖) ⁻¹'
      (Real.exp '' ((fun t : ℝ => -t) '' Set.range h.coord)) := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨_, ⟨_, ⟨q.2,rfl⟩,rfl⟩, (chartNorm h q).symm⟩
  · rintro ⟨_, ⟨_, ⟨p,rfl⟩,rfl⟩, he⟩
    change Real.exp (-h.coord p) = ‖z‖ at he
    refine ⟨(↑z.arg,p), ?_⟩
    simp only [planeChart, he, Real.Angle.toCircle_coe, Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I z

lemma chartOpen (h : FiberCoordinate) : IsOpen (Set.range (planeChart h)) := by
  rw [chartRange]
  apply IsOpen.preimage continuous_norm
  rw [← Real.coe_comp_expOrderIso, Set.image_comp]
  apply isOpen_Ioi.isOpenEmbedding_subtypeVal.isOpenMap
  apply Real.expOrderIso.toHomeomorph.isOpenMap
  exact (Homeomorph.neg ℝ).isOpenMap _ h.openRange

lemma kahler (h : FiberCoordinate) (h0 : deriv h.coord 0 = 1) : KahlerCylinder h := by
  refine ⟨chartInj h, chartOpen h, ?_, ?_, ?_, ?_⟩
  · intro p u
    have ha := (h.deriv_pos p).ne'
    ext <;> simp only [OMA.S_mo_115689.rotation, Prod.fst_neg, Prod.snd_neg] <;> field_simp
  · intro p u v
    unfold symplecticForm OMA.S_mo_115689.rotation metric
    dsimp
    ring
  · rintro p ⟨x,y⟩ hu
    have ha := h.deriv_pos p
    change 0 < x * x / deriv h.coord p + deriv h.coord p * y * y
    rw [mul_assoc (deriv h.coord p)]
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro e
        exact hu (Prod.ext hx e)
      exact add_pos_of_nonneg_of_pos (div_nonneg (mul_self_nonneg _) ha.le)
        (mul_pos ha (mul_self_pos.mpr hy))
    · exact add_pos_of_pos_of_nonneg (div_pos (mul_self_pos.mpr hx) ha)
        (mul_nonneg ha.le (mul_self_nonneg _))
  · intro x y
    simp [symplecticForm, metric, h0]

lemma adapted : IsAdapted standard := by
  intro c v
  have e : (fun z : ℂ => planeChart standard (↑(c + v * z.re), v * z.im)) =
      fun z : ℂ => Complex.exp (((c : ℂ) + v * z) * Complex.I) := by
    funext z
    simp only [planeChart, standard, id_eq, Real.Angle.toCircle_coe, Circle.coe_exp,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp <;> ring
  rw [e]
  fun_prop

noncomputable def alt : FiberCoordinate where
  coord := Real.exp
  smooth := Real.contDiff_exp
  injective := Real.exp_injective
  openRange := by rw [Real.range_exp]; exact isOpen_Ioi
  deriv_pos p := by rw [Real.deriv_exp]; exact Real.exp_pos _

lemma distinct : ¬ Biholomorphic (Set.range (planeChart standard))
    (Set.range (planeChart alt)) := by
  rintro ⟨f,g,hf,_,hl,_,hd,_⟩
  let q : ℂ → Tube := fun z => (↑((0 : ℝ) + 1 * z.re), 1 * z.im)
  let F := planeChart standard ∘ q
  have hm (z : ℂ) : F z ∈ Set.range (planeChart standard) := ⟨q z,rfl⟩
  have dF : Differentiable ℂ F := adapted 0 1
  have d : Differentiable ℂ (f ∘ F) := fun z =>
    (hd.differentiableAt ((chartOpen standard).mem_nhds (hm z))).comp z (dF z)
  have b : Bornology.IsBounded (Set.range (f ∘ F)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨z,rfl⟩
    obtain ⟨w,hw⟩ := hf (hm z)
    rw [Function.comp_apply, ← hw, chartNorm, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Real.exp_pos _).le
  have he : f (F 0) = f (F Complex.I) := d.apply_eq_apply_of_bounded b 0 Complex.I
  have hq : q 0 = q Complex.I := chartInj standard (hl.injOn (hm _) (hm _) he)
  have hs := congrArg Prod.snd hq
  simp [q] at hs

end CylinderProof

open CylinderProof

theorem OMA.solution : type_of% @OMA.S_mo_115689.main := by
  have emb : Topology.IsEmbedding zeroSection :=
    isEmbedding_graph (continuous_const (X := Base) (y := (0 : ℝ)))
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  letI : CompactSpace Base := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  exact ⟨emb, isCompact_range emb.continuous, kahler standard (by simp [standard]),
    adapted, alt, kahler alt (by simp [alt, Real.deriv_exp]), distinct⟩
