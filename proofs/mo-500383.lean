import OMAStatements.S_mo_500383
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.Normalize

open OMA.S_mo_500383

namespace SinhaLift

noncomputable section

private abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)
variable {m k : ℕ} {M : Set (V m)} {P : Type} [TopologicalSpace P]

private structure Family (M : Set (V m)) (P : Type) [TopologicalSpace P] where
  f : P → V m → V m
  g : P → V m → V m
  cont : Continuous (fun q : P × V m => f q.1 q.2)
  df : ∀ y x, DifferentiableAt ℝ (f y) x
  dg : ∀ y x, DifferentiableAt ℝ (g y) x
  dc : Continuous (fun q : P × V m => fderiv ℝ (f q.1) q.2)
  left : ∀ y x, g y (f y x) = x
  mem : ∀ y x, x ∈ M → f y x ∈ M

private def incl (c : Conf M k) : SinhaCompact M k :=
  ⟨sinhaEmbed M k c, subset_closure ⟨c, rfl⟩⟩

private lemma dense_incl : DenseRange (incl (M := M) (k := k)) := by
  have h : DenseRange (Set.inclusion (subset_closure :
      Set.range (sinhaEmbed M k) ⊆ closure (Set.range (sinhaEmbed M k)))) :=
    (denseRange_inclusion_iff subset_closure).2 subset_rfl
  exact h.comp (Set.rangeFactorization_surjective (f := sinhaEmbed M k)).denseRange
    (continuous_inclusion subset_closure)

private lemma pair_eq (z : SinhaCompact M k) (p : PairIdx k) :
    ‖(z.val.1 p.val.1).val - (z.val.1 p.val.2).val‖ • (z.val.2 p).val =
      (z.val.1 p.val.1).val - (z.val.1 p.val.2).val := by
  let d := fun w : (Fin k → M) × (PairIdx k → Sphere m) =>
    (w.1 p.val.1).val - (w.1 p.val.2).val
  have hd : Continuous d := by unfold d; fun_prop
  have hu : Continuous (fun w : (Fin k → M) × (PairIdx k → Sphere m) =>
      (w.2 p).val) := by fun_prop
  have hs : Set.range (sinhaEmbed M k) ⊆ {w | ‖d w‖ • (w.2 p).val = d w} := by
    rintro _ ⟨c, rfl⟩
    exact NormedSpace.norm_smul_normalize _
  exact closure_minimal hs (isClosed_eq (hd.norm.smul hu) hd) z.property

namespace Family

variable (D : Family M P)

private def avg (y : P) (x b u : V m) : V m :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (D.f y) (b + t • (x - b)) u

private lemma avg_smul (y : P) (x b u : V m) (r : ℝ) :
    D.avg y x b (r • u) = r • D.avg y x b u := by
  simp only [avg, map_smul, intervalIntegral.integral_smul]

private lemma avg_sub (y : P) (x b : V m) :
    D.avg y x b (x - b) = D.f y x - D.f y b := by
  let γ : ℝ → V m := fun t => b + t • (x - b)
  have hγ : ∀ t, HasDerivAt γ (x - b) t := fun t => by
    simpa [γ] using ((hasDerivAt_id t).smul_const (x - b)).const_add b
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (D.f y ∘ γ) (fderiv ℝ (D.f y) (γ t) (x - b)) t := fun t _ =>
    (D.df y (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hc : Continuous (fun t => fderiv ℝ (D.f y) (γ t) (x - b)) :=
    (D.dc.comp ((continuous_const (y := y)).prodMk
      (show Continuous γ from by unfold γ; fun_prop))).clm_apply continuous_const
  simpa [avg, γ] using intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (hc.intervalIntegrable 0 1)

private lemma avg_ne (y : P) (z : SinhaCompact M k) (p : PairIdx k) :
    D.avg y (z.val.1 p.val.1).val (z.val.1 p.val.2).val (z.val.2 p).val ≠ 0 := by
  intro h
  have he := congrArg (D.avg y (z.val.1 p.val.1).val (z.val.1 p.val.2).val) (pair_eq z p)
  rw [D.avg_smul, h, smul_zero, D.avg_sub] at he
  have hinj : Function.Injective (D.f y) := Function.LeftInverse.injective (D.left y)
  have eq := hinj (sub_eq_zero.mp he.symm)
  rw [eq] at h
  let b := (z.val.1 p.val.2).val
  have hz : fderiv ℝ (D.f y) b (z.val.2 p).val = 0 := by
    simpa [avg, b] using h
  have hcomp : (fderiv ℝ (D.g y) (D.f y b)).comp (fderiv ℝ (D.f y) b) =
      ContinuousLinearMap.id ℝ (V m) := by
    rw [← fderiv_comp b (D.dg y (D.f y b)) (D.df y b),
      show D.g y ∘ D.f y = id from funext (D.left y), fderiv_id]
  have hu := DFunLike.congr_fun hcomp (z.val.2 p).val
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hz, map_zero] at hu
  have hn := (z.val.2 p).property
  rw [Metric.mem_sphere, dist_zero_right, ← hu, norm_zero] at hn
  exact zero_ne_one hn

private def point (y : P) (x : M) : M := ⟨D.f y x.val, D.mem y _ x.property⟩

private def raw (y : P) (z : SinhaCompact M k) : (Fin k → M) × (PairIdx k → Sphere m) :=
  (D.point y ∘ z.val.1, fun p =>
    ⟨NormedSpace.normalize (D.avg y (z.val.1 p.val.1).val (z.val.1 p.val.2).val
      (z.val.2 p).val), by
        rw [Metric.mem_sphere, dist_zero_right]
        exact NormedSpace.norm_normalize (D.avg_ne y z p)⟩)

private lemma continuous_raw :
    Continuous (fun q : P × SinhaCompact M k => D.raw q.1 q.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun p => ?_)
  · refine Continuous.subtype_mk ?_ _
    exact D.cont.comp (continuous_fst.prodMk
      (show Continuous (fun q : P × SinhaCompact M k => (q.2.val.1 i).val) by fun_prop))
  · let F := fun (q : P × SinhaCompact M k) (t : ℝ) =>
      fderiv ℝ (D.f q.1) ((q.2.val.1 p.val.2).val +
        t • ((q.2.val.1 p.val.1).val - (q.2.val.1 p.val.2).val)) (q.2.val.2 p).val
    have hc : Continuous F.uncurry := by
      unfold F Function.uncurry
      refine Continuous.clm_apply ?_ (by fun_prop)
      exact D.dc.comp (show Continuous (fun r : (P × SinhaCompact M k) × ℝ =>
        (r.1.1, (r.1.2.val.1 p.val.2).val + r.2 •
          ((r.1.2.val.1 p.val.1).val - (r.1.2.val.1 p.val.2).val))) by fun_prop)
    have hv := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) hc 0 1
    refine Continuous.subtype_mk ?_ _
    exact (hv.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (D.avg_ne q.1 q.2 p))).smul hv

private def move (y : P) (c : Conf M k) : Conf M k :=
  ⟨D.point y ∘ c.val, by
    intro i j h
    apply c.property
    apply Subtype.ext
    have hinj : Function.Injective (D.f y) := Function.LeftInverse.injective (D.left y)
    exact hinj (congrArg Subtype.val h)⟩

private lemma raw_incl (y : P) (c : Conf M k) :
    D.raw y (incl c) = sinhaEmbed M k (D.move y c) := by
  refine Prod.ext rfl (funext fun p => Subtype.ext ?_)
  let x := (c.val p.val.1).val
  let b := (c.val p.val.2).val
  have hn : x - b ≠ 0 := fun h => p.property (c.property (Subtype.ext (sub_eq_zero.mp h)))
  change NormedSpace.normalize (D.avg y x b (‖x - b‖⁻¹ • (x - b))) =
    NormedSpace.normalize (D.f y x - D.f y b)
  rw [D.avg_smul, D.avg_sub, NormedSpace.normalize_smul_of_pos
    (inv_pos.mpr (norm_pos_iff.mpr hn))]

private def push (y : P) (z : SinhaCompact M k) : SinhaCompact M k :=
  ⟨D.raw y z, by
    have hc : Continuous (D.raw (k := k) y) :=
      D.continuous_raw.comp ((continuous_const (y := y)).prodMk continuous_id)
    refine dense_incl.induction_on (p := fun w =>
      D.raw y w ∈ closure (Set.range (sinhaEmbed M k))) z
      (isClosed_closure.preimage hc) ?_
    intro c
    rw [D.raw_incl]
    exact subset_closure ⟨_, rfl⟩⟩

private lemma continuous_push :
    Continuous (fun q : P × SinhaCompact M k => D.push q.1 q.2) :=
  D.continuous_raw.subtype_mk _

private lemma push_incl (y : P) (c : Conf M k) :
    D.push y (incl c) = incl (D.move y c) :=
  Subtype.ext (D.raw_incl y c)

private lemma cancel (E : Family M P) (h : ∀ y x, E.f y (D.f y x) = x)
    (y : P) (z : SinhaCompact M k) : E.push y (D.push y z) = z := by
  have hc (A : Family M P) : Continuous (A.push (k := k) y) :=
    A.continuous_push.comp ((continuous_const (y := y)).prodMk continuous_id)
  refine dense_incl.induction_on (p := fun w => E.push y (D.push y w) = w) z
    (isClosed_eq ((hc E).comp (hc D)) continuous_id) ?_
  intro c
  rw [D.push_incl, E.push_incl]
  exact congrArg incl (Subtype.ext (funext fun i => Subtype.ext (h y (c.val i).val)))

end Family

private lemma trivialize {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (p : X → B) (hp : Continuous p) (a : B) (U : Set B)
    (F G : U → X → X)
    (hf : Continuous (fun q : U × X => F q.1 q.2))
    (hg : Continuous (fun q : U × X => G q.1 q.2))
    (hl : ∀ y z, G y (F y z) = z) (hr : ∀ y z, F y (G y z) = z)
    (hF : ∀ y z, p z = a → p (F y z) = y.val)
    (hG : ∀ y z, p z = y.val → p (G y z) = a) :
    ∃ e : (U × {z // p z = a}) ≃ₜ {z // p z ∈ U},
      ∀ (y : U) (z : {z // p z = a}), p (e (y, z)).val = y.val := by
  let base : {z // p z ∈ U} → U := fun w => ⟨p w.val, w.property⟩
  have hb : Continuous base := (hp.comp continuous_subtype_val).subtype_mk _
  let f : U × {z // p z = a} → {z // p z ∈ U} :=
    fun q => ⟨F q.1 q.2.val, by rw [hF _ _ q.2.property]; exact q.1.property⟩
  let g : {z // p z ∈ U} → U × {z // p z = a} :=
    fun w => (base w, ⟨G (base w) w.val, hG _ _ rfl⟩)
  have hleft : Function.LeftInverse g f := by
    rintro ⟨y, z⟩
    have he : base (f (y, z)) = y := Subtype.ext (hF y _ z.property)
    refine Prod.ext he (Subtype.ext ?_)
    change G (base (f (y, z))) (F y z.val) = z.val
    rw [he, hl]
  have hright : Function.RightInverse g f := fun w => Subtype.ext (hr (base w) w.val)
  have cf : Continuous f :=
    (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have cg : Continuous g :=
    hb.prodMk ((hg.comp (hb.prodMk continuous_subtype_val)).subtype_mk _)
  exact ⟨⟨⟨f, g, hleft, hright⟩, cf, cg⟩, fun y z => hF y _ z.property⟩

end
end SinhaLift

open SinhaLift

theorem OMA.solution : type_of% @OMA.S_mo_500383.main := by
  intro m n M a iso
  let D : Family M iso.U := ⟨iso.φ, iso.ψ, iso.continuous_φ, iso.diff_φ, iso.diff_ψ,
    iso.continuous_fderiv_φ, iso.ψ_φ, iso.φ_mem⟩
  let E : Family M iso.U := ⟨iso.ψ, iso.φ, iso.continuous_ψ, iso.diff_ψ, iso.diff_φ,
    iso.continuous_fderiv_ψ, iso.φ_ψ, iso.ψ_mem⟩
  have hp : Continuous (pr1 (M := M) (n := n)) :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)
  refine trivialize pr1 hp a iso.U D.push E.push D.continuous_push E.continuous_push
    (D.cancel E iso.ψ_φ) (E.cancel D iso.φ_ψ) ?_ ?_
  · intro y z hz
    apply Subtype.ext
    change iso.φ y (pr1 z).val = y.val.val
    rw [hz, iso.φ_base]
  · intro y z hz
    apply Subtype.ext
    change iso.ψ y (pr1 z).val = a.val
    rw [hz, ← iso.φ_base y, iso.ψ_φ]
