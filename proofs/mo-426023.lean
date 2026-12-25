import OMAStatements.S_mo_426023

namespace OMA.P426023

open OMA.S_mo_426023 unitInterval Topology MeasureTheory

/-! ### Forms and curls -/

lemma pd_fderiv {F : E → E} (h : ContDiff ℝ 1 F) (j k : Fin 3) (p : E) :
    pd F j k p = fderiv ℝ F p (Pi.single j 1) k := by
  have h1 : HasFDerivAt F (fderiv ℝ F p) p := (h.differentiable one_ne_zero p).hasFDerivAt
  have h2 : HasLineDerivAt ℝ F (fderiv ℝ F p (Pi.single j 1)) p (Pi.single j 1) :=
    h1.hasLineDerivAt _
  exact (hasDerivAt_pi.1 h2 k).deriv

lemma curl_add {F G : E → E} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (p : E) :
    curl (F + G) p = curl F p + curl G p := by
  have h : ∀ j k, pd (F + G) j k p = pd F j k p + pd G j k p := by
    intro j k
    rw [pd_fderiv (show ContDiff ℝ 1 (F + G) from hF.add hG), pd_fderiv hF, pd_fderiv hG,
      fderiv_add (hF.differentiable one_ne_zero p) (hG.differentiable one_ne_zero p)]
    rfl
  funext i
  fin_cases i <;> simp [curl, h] <;> ring

lemma curl_smul {F : E → E} (hF : ContDiff ℝ 1 F) (c : ℝ) (p : E) :
    curl (c • F) p = c • curl F p := by
  have h : ∀ j k, pd (c • F) j k p = c * pd F j k p := by
    intro j k
    rw [pd_fderiv (show ContDiff ℝ 1 (c • F) from hF.const_smul c), pd_fderiv hF,
      fderiv_const_smul (hF.differentiable one_ne_zero p)]
    rfl
  funext i
  fin_cases i <;> simp [curl, h] <;> ring

lemma form_add {u v : Pairs} (hu : IsForm u) (hv : IsForm v) : IsForm (u + v) := by
  refine ⟨hu.1.add hv.1, fun p => ?_⟩
  have e : lift (u + v).1 = lift u.1 + lift v.1 := rfl
  rw [e, curl_add hu.1 hv.1, ← hu.2, ← hv.2]; rfl

lemma form_smul {u : Pairs} (hu : IsForm u) (c : ℝ) : IsForm (c • u) := by
  refine ⟨hu.1.const_smul c, fun p => ?_⟩
  have e : lift (c • u).1 = c • lift u.1 := rfl
  rw [e, curl_smul hu.1, ← hu.2]; rfl

lemma wedge_add_left (u v w : Pairs) (m) : wedge (u + v) w m = wedge u w m + wedge v w m := by
  simp [wedge]; ring
lemma wedge_add_right (u v w : Pairs) (m) : wedge u (v + w) m = wedge u v m + wedge u w m := by
  simp [wedge]; ring
lemma wedge_smul_left (u v : Pairs) (c : ℝ) (m) : wedge (c • u) v m = c * wedge u v m := by
  simp [wedge]; ring
lemma wedge_smul_right (u v : Pairs) (c : ℝ) (m) : wedge u (c • v) m = c * wedge u v m := by
  simp [wedge]; ring

lemma wedge_exp (u v : Pairs) (t : ℝ) (m) : wedge (u + t • v) (u + t • v) m =
    wedge u u m + t * (wedge u v m + wedge v u m) + t ^ 2 * wedge v v m := by
  simp only [wedge_add_left, wedge_add_right, wedge_smul_left, wedge_smul_right]; ring

lemma cont_wedge {T : Type} [TopologicalSpace T] {a b : T → Pairs} {m : T → T3}
    (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) :
    Continuous fun x => wedge (a x) (b x) (m x) := by
  have h1 : Continuous fun x => (a x).1 (m x) := (continuous_fst.comp ha).eval hm
  have h2 : Continuous fun x => (b x).2 (m x) := (continuous_snd.comp hb).eval hm
  have h1' := fun i => (continuous_pi_iff.1 h1) i
  have h2' := fun i => (continuous_pi_iff.1 h2) i
  exact (((h1' 0).mul (h2' 0)).add ((h1' 1).mul (h2' 1))).add ((h1' 2).mul (h2' 2))

lemma lin_comb {u v w : Pairs} (hv : IsLin u v) (hw : IsLin u w) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : IsLin u (a • v + b • w) := by
  refine ⟨form_add (form_smul hv.1 a) (form_smul hw.1 b), fun m => ?_⟩
  simp only [wedge_add_left, wedge_add_right, wedge_smul_left, wedge_smul_right]
  have h1 := hv.2 m
  have h2 := hw.2 m
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; linarith
  · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]

/-! ### Uniform smallness -/

lemma uniform {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T] {a b : T → Pairs}
    (ha : Continuous a) (hb : Continuous b) (hf : ∀ x, IsFoliation (a x))
    (hl : ∀ x, IsLin (a x) (b x)) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ x,
      IsPos (a x + t • b x) ∧ IsNeg (a x + (-t) • b x) := by
  have c1 : Continuous fun x : T × T3 => wedge (a x.1) (b x.1) x.2 + wedge (b x.1) (a x.1) x.2 :=
    (cont_wedge (ha.comp continuous_fst) (hb.comp continuous_fst) continuous_snd).add
      (cont_wedge (hb.comp continuous_fst) (ha.comp continuous_fst) continuous_snd)
  have c2 : Continuous fun x : T × T3 => |wedge (b x.1) (b x.1) x.2| :=
    (cont_wedge (hb.comp continuous_fst) (hb.comp continuous_fst) continuous_snd).abs
  obtain ⟨x0, -, h0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty c1.continuousOn
  obtain ⟨x1, -, h1⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c2.continuousOn
  set c := wedge (a x0.1) (b x0.1) x0.2 + wedge (b x0.1) (a x0.1) x0.2 with hc
  set C := |wedge (b x1.1) (b x1.1) x1.2| with hC
  have hc0 : 0 < c := (hl x0.1).2 x0.2
  have hC0 : 0 ≤ C := abs_nonneg _
  refine ⟨c / (C + 1), by positivity, fun t t0 t1 x => ?_⟩
  have ht : t * (C + 1) < c := (lt_div_iff₀ (by positivity)).1 t1
  have hform : ∀ r : ℝ, IsForm (a x + r • b x) := fun r =>
    form_add (hf x).1 (form_smul (hl x).1 r)
  have k1 : ∀ m, c ≤ wedge (a x) (b x) m + wedge (b x) (a x) m := fun m =>
    h0 (Set.mem_univ (x, m))
  have k2 : ∀ m, |wedge (b x) (b x) m| ≤ C := fun m => h1 (Set.mem_univ (x, m))
  refine ⟨⟨hform t, fun m => ?_⟩, ⟨hform (-t), fun m => ?_⟩⟩
  · rw [wedge_exp, (hf x).2.2 m]
    have h3 := (abs_le.1 (k2 m)).1
    have h4 := mul_le_mul_of_nonneg_left (k1 m) t0.le
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    nlinarith [mul_pos t0 (sub_pos.2 ht), mul_pos t0 t0]
  · rw [wedge_exp, (hf x).2.2 m]
    have h3 := (abs_le.1 (k2 m)).2
    have h4 := mul_le_mul_of_nonneg_left (k1 m) t0.le
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    nlinarith [mul_pos t0 (sub_pos.2 ht), mul_pos t0 t0]

lemma joined {P : Pairs → Prop} {f : I → Pairs} (hf : Continuous f) (h : ∀ s, P (f s)) :
    JoinedIn {w | P w} (f 0) (f 1) :=
  ⟨⟨⟨f, hf⟩, rfl, rfl⟩, h⟩

lemma exists_t0 (u v) (hu : IsFoliation u) (hl : IsLin u v) :
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → IsPos (u + t • v) ∧ IsNeg (u - t • v) := by
  obtain ⟨t₀, h0, h⟩ := uniform (T := Unit) (a := fun _ => u) (b := fun _ => v) continuous_const
    continuous_const (fun _ => hu) (fun _ => hl)
  refine ⟨t₀, h0, fun t h1 h2 => ⟨(h t h1 h2 ()).1, ?_⟩⟩
  have := (h t h1 h2 ()).2
  rwa [neg_smul, ← sub_eq_add_neg] at this

lemma selection (u : C(I, Pairs)) (hl : ∀ s, ∃ v, IsLin (u s) v) :
    ∃ g : C(I, Pairs), ∀ s, IsLin (u s) (g s) := by
  refine exists_continuous_forall_mem_convex_of_local_const (t := fun s => {v | IsLin (u s) v})
    (fun s v hv w hw a b ha hb hab => lin_comb hv hw ha hb hab) fun s => ?_
  obtain ⟨v, hv⟩ := hl s
  refine ⟨v, ?_⟩
  have hc : Continuous fun x : I × T3 => wedge (u x.1) v x.2 + wedge v (u x.1) x.2 :=
    (cont_wedge (u.continuous.comp continuous_fst) continuous_const continuous_snd).add
      (cont_wedge continuous_const (u.continuous.comp continuous_fst) continuous_snd)
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun s' m => 0 < wedge (u s') v m + wedge v (u s') m) (K := (Set.univ : Set T3))
    (fun m _ => hc.continuousAt.eventually (lt_mem_nhds (hv.2 m)))
  filter_upwards [h] with s' hs'
  exact ⟨hv.1, fun m => hs' m (Set.mem_univ m)⟩

lemma segment (u v w : Pairs) (hu : IsFoliation u) (hv : IsLin u v) (hw : IsLin u w) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      JoinedIn {x | IsPos x} (u + t • v) (u + t • w) ∧
      JoinedIn {x | IsNeg x} (u + (-t) • v) (u + (-t) • w) := by
  have hb : Continuous fun s : I => (1 - (s : ℝ)) • v + (s : ℝ) • w := by fun_prop
  obtain ⟨t₀, h0, h⟩ := uniform (T := I) (a := fun _ => u) continuous_const hb (fun _ => hu)
    (fun s => lin_comb hv hw (by linarith [s.2.2]) s.2.1 (by ring))
  refine ⟨t₀, h0, fun t h1 h2 => ⟨?_, ?_⟩⟩
  · have := joined (P := IsPos) (f := fun s : I => u + t • ((1 - (s : ℝ)) • v + (s : ℝ) • w))
      (by fun_prop) (fun s => (h t h1 h2 s).1)
    simpa using this
  · have := joined (P := IsNeg) (f := fun s : I => u + (-t) • ((1 - (s : ℝ)) • v + (s : ℝ) • w))
      (by fun_prop) (fun s => (h t h1 h2 s).2)
    simpa using this

lemma change_t (u v : Pairs) (hu : IsFoliation u) (hv : IsLin u v) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t t' : ℝ, 0 < t → t < t₀ → 0 < t' → t' < t₀ →
      JoinedIn {x | IsPos x} (u + t • v) (u + t' • v) ∧
      JoinedIn {x | IsNeg x} (u + (-t) • v) (u + (-t') • v) := by
  obtain ⟨t₀, h0, h⟩ := uniform (T := Unit) (a := fun _ => u) (b := fun _ => v) continuous_const
    continuous_const (fun _ => hu) (fun _ => hv)
  refine ⟨t₀, h0, fun t t' h1 h2 h3 h4 => ?_⟩
  have hs : ∀ s : I, 0 < (1 - (s : ℝ)) * t + s * t' ∧ (1 - (s : ℝ)) * t + s * t' < t₀ := by
    intro s
    have a1 := s.2.1
    have a2 := s.2.2
    rcases a1.eq_or_lt with e | e
    · rw [← e]; constructor <;> linarith
    · constructor
      · nlinarith [mul_pos e h3, mul_nonneg (sub_nonneg.2 a2) h1.le]
      · nlinarith [mul_pos e (sub_pos.2 h4), mul_nonneg (sub_nonneg.2 a2) (sub_pos.2 h2).le]
  constructor
  · have := joined (P := IsPos) (f := fun s : I => u + ((1 - (s : ℝ)) * t + s * t') • v)
      (by fun_prop) (fun s => (h _ (hs s).1 (hs s).2 ()).1)
    simpa using this
  · have := joined (P := IsNeg) (f := fun s : I => u + (-((1 - (s : ℝ)) * t + s * t')) • v)
      (by fun_prop) (fun s => (h _ (hs s).1 (hs s).2 ()).2)
    simpa using this

lemma family (u : C(I, Pairs)) (hf : ∀ s, IsFoliation (u s)) (hl : ∀ s, ∃ v, IsLin (u s) v)
      (v₀ v₁) (h₀ : IsLin (u 0) v₀) (h₁ : IsLin (u 1) v₁) :
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t t' : ℝ, 0 < t → t < t₀ → 0 < t' → t' < t₀ →
        JoinedIn {w | IsPos w} (u 0 + t • v₀) (u 1 + t' • v₁) ∧
        JoinedIn {w | IsNeg w} (u 0 - t • v₀) (u 1 - t' • v₁) := by
  obtain ⟨g, hg⟩ := selection u hl
  obtain ⟨a1, p1, q1⟩ := segment (u 0) v₀ (g 0) (hf 0) h₀ (hg 0)
  obtain ⟨a2, p2, q2⟩ := uniform (T := I) u.continuous g.continuous hf hg
  obtain ⟨a3, p3, q3⟩ := segment (u 1) (g 1) v₁ (hf 1) (hg 1) h₁
  obtain ⟨a4, p4, q4⟩ := change_t (u 1) v₁ (hf 1) h₁
  refine ⟨min (min a1 a2) (min a3 a4), by positivity, fun t t' h1 h2 h3 h4 => ?_⟩
  simp only [lt_min_iff] at h2 h4
  have cu := u.continuous
  have cg := g.continuous
  have j1 := q1 t h1 h2.1.1
  have j3 := q3 t h1 h2.2.1
  have j4 := q4 t t' h1 h2.2.2 h3 h4.2.2
  have j2 := joined (P := IsPos) (f := fun s : I => u s + t • g s) (cu.add (cg.const_smul t))
    (fun s => (q2 t h1 h2.1.2 s).1)
  have j2' := joined (P := IsNeg) (f := fun s : I => u s + (-t) • g s)
    (cu.add (cg.const_smul (-t))) (fun s => (q2 t h1 h2.1.2 s).2)
  refine ⟨((j1.1.trans j2).trans j3.1).trans j4.1, ?_⟩
  have := ((j1.2.trans j2').trans j3.2).trans j4.2
  simpa only [neg_smul, ← sub_eq_add_neg] using this

/-! ### The example -/

/-- A continuous 1-periodic function on the circle. -/
def onCircle (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f 1) :
    C(AddCircle (1 : ℝ), ℝ) :=
  ⟨hp.lift, continuous_coinduced_dom.2 hf⟩

lemma onCircle_coe (f : ℝ → ℝ) (hf hp) (x : ℝ) : onCircle f hf hp (x : AddCircle (1 : ℝ)) = f x :=
  hp.lift_coe x

noncomputable def cz : C(AddCircle (1 : ℝ), ℝ) :=
  onCircle (fun x => Real.cos (2 * Real.pi * x)) (by fun_prop) (fun x => by
    show Real.cos (2 * Real.pi * (x + 1)) = Real.cos (2 * Real.pi * x)
    rw [mul_add, mul_one, Real.cos_add_two_pi])

noncomputable def sz : C(AddCircle (1 : ℝ), ℝ) :=
  onCircle (fun x => Real.sin (2 * Real.pi * x)) (by fun_prop) (fun x => by
    show Real.sin (2 * Real.pi * (x + 1)) = Real.sin (2 * Real.pi * x)
    rw [mul_add, mul_one, Real.sin_add_two_pi])

lemma cz_coe (x : ℝ) : cz (x : AddCircle (1 : ℝ)) = Real.cos (2 * Real.pi * x) :=
  onCircle_coe _ _ _ x
lemma sz_coe (x : ℝ) : sz (x : AddCircle (1 : ℝ)) = Real.sin (2 * Real.pi * x) :=
  onCircle_coe _ _ _ x

lemma sq_one (x : AddCircle (1 : ℝ)) : cz x ^ 2 + sz x ^ 2 = 1 := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    show cz (x : AddCircle (1 : ℝ)) ^ 2 + sz (x : AddCircle (1 : ℝ)) ^ 2 = 1
    rw [cz_coe, sz_coe]; exact Real.cos_sq_add_sin_sq _

noncomputable def ex1 : C(I × T3, E) :=
  ⟨fun x => ![(1 + (x.1 : ℝ)) * cz (x.2 2), 0, 1], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · show Continuous fun x : I × T3 => (1 + (x.1 : ℝ)) * cz (x.2 2)
      fun_prop
    · exact continuous_const
    · exact continuous_const⟩

noncomputable def ex2 : C(I × T3, E) :=
  ⟨fun x => ![0, -((1 + (x.1 : ℝ)) * (2 * Real.pi * sz (x.2 2))), 0], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · show Continuous fun x : I × T3 => -((1 + (x.1 : ℝ)) * (2 * Real.pi * sz (x.2 2)))
      fun_prop
    · exact continuous_const⟩

noncomputable def exU : C(I, Pairs) := ex1.curry.prodMk ex2.curry

noncomputable def exV : Pairs :=
  (⟨fun m => ![0, -sz (m 2), 0], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · show Continuous fun x : T3 => -sz (x 2)
      fun_prop
    · exact continuous_const⟩,
  ⟨fun m => ![2 * Real.pi * cz (m 2), 0, 0], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · show Continuous fun x : T3 => 2 * Real.pi * cz (x 2)
      fun_prop
    · exact continuous_const
    · exact continuous_const⟩)

lemma pd_z {F : E → E} {k : Fin 3} {f : ℝ → ℝ} (h : ∀ p, F p k = f (p 2)) (p : E) :
    pd F 0 k p = 0 ∧ pd F 1 k p = 0 ∧ pd F 2 k p = deriv f (p 2) := by
  unfold pd
  simp only [h]
  refine ⟨by simp, by simp, ?_⟩
  have : (fun s : ℝ => f ((p + s • Pi.single (2 : Fin 3) (1 : ℝ) : E) 2)) = fun s => f (p 2 + s) := by
    funext s; simp
  rw [this, deriv_comp_const_add, add_zero]

lemma d_cos (c x : ℝ) : deriv (fun x => c * Real.cos (2 * Real.pi * x)) x =
    -(c * (2 * Real.pi * Real.sin (2 * Real.pi * x))) := by
  have h1 : HasDerivAt (fun x => 2 * Real.pi * x) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  rw [((h1.cos).const_mul c).deriv]; ring

lemma d_sin (x : ℝ) : deriv (fun x => -Real.sin (2 * Real.pi * x)) x =
    -(2 * Real.pi * Real.cos (2 * Real.pi * x)) := by
  have h1 : HasDerivAt (fun x => 2 * Real.pi * x) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun x => -Real.sin (2 * Real.pi * x)) _ x := h1.sin.neg
  rw [h2.deriv]; ring

lemma lift_U (s : I) (p : E) :
    lift (exU s).1 p = ![(1 + s) * Real.cos (2 * Real.pi * p 2), 0, 1] := by
  show ![(1 + (s : ℝ)) * cz ((p 2 : ℝ) : AddCircle (1 : ℝ)), 0, 1] = _
  rw [cz_coe]

lemma form_U (s : I) : IsForm (exU s) := by
  constructor
  · rw [funext (lift_U s), contDiff_pi]
    intro i
    fin_cases i
    · show ContDiff ℝ 1 fun p : E => (1 + (s : ℝ)) * Real.cos (2 * Real.pi * p 2)
      fun_prop
    · exact contDiff_const
    · exact contDiff_const
  · intro p
    have a0 := pd_z (F := lift (exU s).1) (k := 0)
      (f := fun x => (1 + (s : ℝ)) * Real.cos (2 * Real.pi * x)) (fun p => by rw [lift_U]; rfl) p
    have a1 := pd_z (F := lift (exU s).1) (k := 1) (f := fun _ => 0)
      (fun p => by rw [lift_U]; rfl) p
    have a2 := pd_z (F := lift (exU s).1) (k := 2) (f := fun _ => 1)
      (fun p => by rw [lift_U]; rfl) p
    show ![0, -((1 + (s : ℝ)) * (2 * Real.pi * sz ((p 2 : ℝ) : AddCircle (1 : ℝ)))), 0] = _
    rw [sz_coe]
    unfold curl
    rw [a0.2.1, a0.2.2, a1.1, a1.2.2, a2.1, a2.2.1, d_cos, deriv_const]
    simp

lemma lift_V (p : E) : lift exV.1 p = ![0, -Real.sin (2 * Real.pi * p 2), 0] := by
  show ![0, -sz ((p 2 : ℝ) : AddCircle (1 : ℝ)), 0] = _
  rw [sz_coe]

lemma form_V : IsForm exV := by
  constructor
  · rw [funext lift_V, contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const
    · show ContDiff ℝ 1 fun p : E => -Real.sin (2 * Real.pi * p 2)
      fun_prop
    · exact contDiff_const
  · intro p
    have a0 := pd_z (F := lift exV.1) (k := 0) (f := fun _ => 0) (fun p => by rw [lift_V]; rfl) p
    have a1 := pd_z (F := lift exV.1) (k := 1) (f := fun x => -Real.sin (2 * Real.pi * x))
      (fun p => by rw [lift_V]; rfl) p
    have a2 := pd_z (F := lift exV.1) (k := 2) (f := fun _ => 0) (fun p => by rw [lift_V]; rfl) p
    show ![2 * Real.pi * cz ((p 2 : ℝ) : AddCircle (1 : ℝ)), 0, 0] = _
    rw [cz_coe]
    unfold curl
    rw [a0.2.1, a0.2.2, a1.1, a1.2.2, a2.1, a2.2.1, d_sin, deriv_const]
    simp

lemma example_ok : ∃ u : C(I, Pairs), (∀ s, IsFoliation (u s)) ∧ (∀ s, ∃ v, IsLin (u s) v) ∧
      ∀ (s : I) (p : E), lift (u s).1 p = ![(1 + s) * Real.cos (2 * Real.pi * p 2), 0, 1] := by
  refine ⟨exU, fun s => ⟨form_U s, fun m h => ?_, fun m => ?_⟩, fun s => ⟨exV, form_V, fun m => ?_⟩,
    lift_U⟩
  · have := congrFun h 2
    exact one_ne_zero this
  · show (1 + (s : ℝ)) * cz (m 2) * 0 + 0 * _ + 1 * 0 = 0
    ring
  · show 0 < ((1 + (s : ℝ)) * cz (m 2) * (2 * Real.pi * cz (m 2)) + 0 * 0 + 1 * 0) +
      (0 * 0 + -sz (m 2) * -((1 + (s : ℝ)) * (2 * Real.pi * sz (m 2))) + 0 * 0)
    have h := sq_one (m 2)
    have : ((1 + (s : ℝ)) * cz (m 2) * (2 * Real.pi * cz (m 2)) + 0 * 0 + 1 * 0) +
      (0 * 0 + -sz (m 2) * -((1 + (s : ℝ)) * (2 * Real.pi * sz (m 2))) + 0 * 0) =
        (1 + (s : ℝ)) * (2 * Real.pi) := by
      linear_combination (1 + (s : ℝ)) * (2 * Real.pi) * h
    rw [this]
    have := s.2.1
    have := Real.pi_pos
    positivity

/-! ### Parallel planes -/

lemma lift_face (a : C(T3, E)) (i : Fin 3) (x : Fin 2 → ℝ) :
    lift a (i.insertNth (1 : ℝ) x) = lift a (i.insertNth (0 : ℝ) x) := by
  unfold lift
  congr 1
  funext j
  revert j
  rw [Fin.forall_iff_succAbove i]
  refine ⟨?_, fun j => ?_⟩
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

lemma no_lin (u v) (hu : IsForm u) (hc : ∃ c, ∀ m, u.1 m = c) : ¬ IsLin u v := by
  rintro ⟨hv, hl⟩
  obtain ⟨c, hc⟩ := hc
  have hu0 : ∀ p, lift u.2 p = 0 := by
    intro p
    have hz : ∀ j k, pd (lift u.1) j k p = 0 := by
      intro j k
      unfold pd
      have : (fun s : ℝ => lift u.1 (p + s • Pi.single j 1) k) = fun _ => c k := by
        funext s; unfold lift; rw [hc]
      rw [this, deriv_const]
    rw [hu.2]; unfold curl; simp only [hz]
    funext i; fin_cases i <;> simp
  let L := lift v.1
  have hL : ContDiff ℝ 1 L := hv.1
  have hLd : ∀ p, HasFDerivAt L (fderiv ℝ L p) p := fun p =>
    (hL.differentiable one_ne_zero p).hasFDerivAt
  have hcomp : ∀ k p, HasFDerivAt (fun p => L p k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp (fderiv ℝ L p)) p :=
    fun k p => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt.comp p
      (hLd p)
  let D : Fin 3 → E → E →L[ℝ] ℝ := fun k p =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp (fderiv ℝ L p)
  have hD : ∀ j k p, D k p (Pi.single j 1) = pd L j k p := fun j k p => (pd_fderiv hL j k p).symm
  let f : Fin 3 → E → ℝ := ![fun p => c 2 * L p 1 - c 1 * L p 2, fun p => c 0 * L p 2 - c 2 * L p 0,
    fun p => c 1 * L p 0 - c 0 * L p 1]
  let f' : Fin 3 → E → E →L[ℝ] ℝ := ![fun p => c 2 • D 1 p - c 1 • D 2 p,
    fun p => c 0 • D 2 p - c 2 • D 0 p, fun p => c 1 • D 0 p - c 0 • D 1 p]
  have hff : ∀ i p, HasFDerivAt (f i) (f' i p) p := by
    intro i p
    fin_cases i
    · exact ((hcomp 1 p).const_mul (c 2)).sub ((hcomp 2 p).const_mul (c 1))
    · exact ((hcomp 2 p).const_mul (c 0)).sub ((hcomp 0 p).const_mul (c 2))
    · exact ((hcomp 0 p).const_mul (c 1)).sub ((hcomp 1 p).const_mul (c 0))
  let q : E → T3 := fun p i => (p i : AddCircle (1 : ℝ))
  have hq : Continuous q := continuous_pi fun i =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
  have hdiv : ∀ p, ∑ i, f' i p (Pi.single i 1) = wedge u v (q p) + wedge v u (q p) := by
    intro p
    have e1 : wedge v u (q p) = 0 := by
      have h0 : u.2 (q p) = 0 := hu0 p
      unfold wedge; rw [h0]; simp
    have e2 : v.2 (q p) = curl L p := hv.2 p
    rw [e1, add_zero]
    unfold wedge
    rw [e2, hc, Fin.sum_univ_three]
    show (c 2 * D 1 p (Pi.single 0 1) - c 1 * D 2 p (Pi.single 0 1)) +
      (c 0 * D 2 p (Pi.single 1 1) - c 2 * D 0 p (Pi.single 1 1)) +
      (c 1 * D 0 p (Pi.single 2 1) - c 0 * D 1 p (Pi.single 2 1)) =
      c 0 * (pd L 1 2 p - pd L 2 1 p) + c 1 * (pd L 2 0 p - pd L 0 2 p) +
        c 2 * (pd L 0 1 p - pd L 1 0 p)
    simp only [hD]; ring
  have hcont : Continuous fun p => ∑ i, f' i p (Pi.single i 1) := by
    simp only [hdiv]
    exact (cont_wedge continuous_const continuous_const hq).add
      (cont_wedge continuous_const continuous_const hq)
  have hint : IntegrableOn (fun p => ∑ i, f' i p (Pi.single i 1)) (Set.Icc (0 : E) 1) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hdivth := integral_divergence_of_hasFDerivAt_off_countable' (0 : E) 1
    (fun _ => zero_le_one) f f' ∅ Set.countable_empty
    (fun i => (continuous_iff_continuousAt.2 fun p => (hff i p).continuousAt).continuousOn)
    (fun p _ i => hff i p) hint
  have hper : ∀ i (x : Fin 2 → ℝ), f i (i.insertNth (1 : ℝ) x) = f i (i.insertNth (0 : ℝ) x) := by
    intro i x
    have h := lift_face v.1 i x
    have h' : L (i.insertNth (1 : ℝ) x) = L (i.insertNth (0 : ℝ) x) := h
    fin_cases i
    · show c 2 * L _ 1 - c 1 * L _ 2 = c 2 * L _ 1 - c 1 * L _ 2
      rw [h']
    · show c 0 * L _ 2 - c 2 * L _ 0 = c 0 * L _ 2 - c 2 * L _ 0
      rw [h']
    · show c 1 * L _ 0 - c 0 * L _ 1 = c 1 * L _ 0 - c 0 * L _ 1
      rw [h']
  have hz : ∫ p in Set.Icc (0 : E) 1, ∑ i, f' i p (Pi.single i 1) = 0 := by
    rw [hdivth]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Pi.one_apply, Pi.zero_apply, hper, sub_self]
  have hpos : 0 < ∫ p in Set.Icc (0 : E) 1, ∑ i, f' i p (Pi.single i 1) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => by
        show 0 ≤ ∑ i, f' i p (Pi.single i 1)
        rw [hdiv]; exact (hl _).le) hint]
    have : Function.support (fun p => ∑ i, f' i p (Pi.single i 1)) = Set.univ := by
      ext p
      simp only [Function.mem_support, Set.mem_univ, iff_true, hdiv]
      exact (hl _).ne'
    rw [this, Set.univ_inter, Real.volume_Icc_pi]
    simp
  exact hpos.ne' hz

end OMA.P426023

open OMA.P426023 in
theorem OMA.solution : type_of% @OMA.S_mo_426023.main :=
  ⟨exists_t0, family, example_ok, no_lin⟩
