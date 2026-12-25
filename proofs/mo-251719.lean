import OMAStatements.S_mo_251719
import Mathlib
open scoped Manifold ContDiff
open TopologicalSpace OMA.S_mo_251719
namespace OMA_Helpers

/-- A point of an open subset, as a point of the open submanifold. -/
def ptU {M : Mfd} (U : Opens M.carrier) (x : M.carrier) (h : x ∈ U) : (M.sub U).carrier :=
  (⟨x, h⟩ : U)

theorem codR {M : Mfd} (U : Opens M.carrier) {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X]
    (f : X → U) (hf : ContMDiff I (𝓡 M.dim) ∞ (fun x => (f x : M.carrier))) :
    ContMDiff I (𝓡 M.dim) ∞ f := by
  intro x
  have h := contMDiffAt_iff_target.1 (hf x)
  exact contMDiffAt_iff_target.2 ⟨(Topology.IsInducing.subtypeVal.continuousAt_iff).2 h.1, h.2⟩

theorem contr (M : Mfd) (x : M.carrier) (O : Set M.carrier) (hO : IsOpen O) (hx : x ∈ O) :
    ∃ U : Opens M.carrier, ∃ hxU : x ∈ U, (U : Set M.carrier) ⊆ O ∧
      ∃ H : (M.sub U).carrier × ℝ → (M.sub U).carrier,
        ContMDiff ((𝓡 (M.sub U).dim).prod 𝓘(ℝ, ℝ)) (𝓡 (M.sub U).dim) ∞ H ∧
        (∀ y, H (y, 0) = y) ∧ ∀ y, H (y, 1) = ptU U x hxU := by
  let e := chartAt (EuclideanSpace ℝ (Fin M.dim)) x
  have hxs : x ∈ e.source := mem_chart_source _ x
  have ho : IsOpen (e.target ∩ e.symm ⁻¹' O) := e.symm.isOpen_inter_preimage hO
  have hm : e x ∈ e.target ∩ e.symm ⁻¹' O := ⟨e.map_source hxs, by simpa [e.left_inv hxs] using hx⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho _ hm
  let U : Opens M.carrier := ⟨e.source ∩ e ⁻¹' Metric.ball (e x) r, e.isOpen_inter_preimage Metric.isOpen_ball⟩
  let φ : ℝ → ℝ := fun t => Real.smoothTransition (1 - t)
  have key : ∀ (y : M.carrier) (t : ℝ), y ∈ U → e x + φ t • (e y - e x) ∈ Metric.ball (e x) r := by
    intro y t hy
    have h1 : ‖e y - e x‖ < r := by simpa [dist_eq_norm] using hy.2
    have h2 : 0 ≤ φ t := Real.smoothTransition.nonneg _
    have h3 : φ t ≤ 1 := Real.smoothTransition.le_one _
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h2]
    nlinarith [norm_nonneg (e y - e x)]
  have hU : ∀ z ∈ Metric.ball (e x) r, e.symm z ∈ U := by
    intro z hz
    refine ⟨e.map_target (hb hz).1, ?_⟩
    change e (e.symm z) ∈ Metric.ball (e x) r
    rw [e.right_inv (hb hz).1]; exact hz
  refine ⟨U, ⟨hxs, Metric.mem_ball_self hr⟩, ?_, 
    fun p => (⟨e.symm (e x + φ p.2 • (e p.1.1 - e x)), hU _ (key _ _ p.1.2)⟩ : U), ?_, ?_, ?_⟩
  · intro y hy
    have := (hb hy.2).2
    change e.symm (e y) ∈ O at this
    rwa [e.left_inv hy.1] at this
  · refine codR U ((𝓡 M.dim).prod 𝓘(ℝ, ℝ)) (X := U × ℝ) _ ?_
    have h1 : ContMDiff (𝓡 M.dim) (𝓡 M.dim) ∞ (fun y : U => e y.1) := by
      have : ContMDiffOn (𝓡 M.dim) (𝓡 M.dim) ∞ e e.source := contMDiffOn_chart
      exact this.comp_contMDiff contMDiff_subtype_val (fun y => y.2.1)
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).contMDiff
    have h3 : ContMDiff ((𝓡 M.dim).prod 𝓘(ℝ, ℝ)) (𝓡 M.dim) ∞
        (fun p : U × ℝ => e x + φ p.2 • (e p.1.1 - e x)) :=
      contMDiff_const.add ((h2.comp contMDiff_snd).smul ((h1.comp contMDiff_fst).sub contMDiff_const))
    have h4 : ContMDiffOn (𝓡 M.dim) (𝓡 M.dim) ∞ e.symm e.target := contMDiffOn_chart_symm
    exact h4.comp_contMDiff h3 (fun p => (hb (key _ _ p.1.2)).1)
  · intro y
    apply Subtype.ext
    change e.symm (e x + φ 0 • (e y.1 - e x)) = y.1
    simp [φ, e.left_inv y.2.1]
  · intro y
    apply Subtype.ext
    change e.symm (e x + φ 1 • (e y.1 - e x)) = x
    simp [φ, e.left_inv hxs]

def bang (M : Mfd) : SMap M pt := ⟨fun _ => (0 : EuclideanSpace ℝ (Fin 0)), contMDiff_const⟩

theorem pt_ext {M : Mfd} (f g : SMap M pt) : f = g :=
  Subtype.ext (funext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

theorem value_bang (F : Presheaf) {M : Mfd} (a : F.obj pt) (x : M.carrier) :
    value F (F.map (bang M) a) x = a := by
  unfold value
  rw [← F.map_comp, pt_ext ((bang M).comp (point M x)) (SMap.id pt), F.map_id]

theorem value_map (F : Presheaf) {M N : Mfd} (f : SMap M N) (s : F.obj N) (x : M.carrier) :
    value F (F.map f s) x = value F s (f.1 x) := by
  unfold value
  rw [← F.map_comp]; rfl

theorem value_res (F : Presheaf) {M : Mfd} (U : Opens M.carrier) (s : F.obj M) (x : M.carrier)
    (h : x ∈ U) : value F (F.map (incl M U) s) (ptU U x h) = value F s x :=
  value_map F (incl M U) s (ptU U x h)

theorem sec (F : Presheaf) (hF : HomotopyInvariant F) (N : Mfd) (c : N.carrier)
    (H : N.carrier × ℝ → N.carrier) (hH : ContMDiff ((𝓡 N.dim).prod 𝓘(ℝ, ℝ)) (𝓡 N.dim) ∞ H)
    (h0 : ∀ y, H (y, 0) = y) (h1 : ∀ y, H (y, 1) = c) (s : F.obj N) :
    s = F.map (bang N) (value F s c) := by
  have := hF N N (SMap.id N) ((point N c).comp (bang N)) H hH h0 h1 s
  rw [F.map_id, F.map_comp] at this
  exact this

theorem good (F : Presheaf) (hF : HomotopyInvariant F) (M : Mfd) (x : M.carrier) (O : Set M.carrier)
    (hO : IsOpen O) (hx : x ∈ O) : ∃ U : Opens M.carrier, x ∈ U ∧ (U : Set M.carrier) ⊆ O ∧
      ∀ s : F.obj M, F.map (incl M U) s = F.map (bang _) (value F s x) := by
  obtain ⟨U, hxU, hUO, H, hH, h0, h1⟩ := contr M x O hO hx
  refine ⟨U, hxU, hUO, fun s => ?_⟩
  have := sec F hF (M.sub U) (ptU U x hxU) H hH h0 h1 (F.map (incl M U) s)
  rwa [value_res] at this

theorem lc (F : Presheaf) (hF : HomotopyInvariant F) (M : Mfd) (s : F.obj M) :
    IsLocallyConstant (value F s) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨U, hxU, -, h⟩ := good F hF M x Set.univ isOpen_univ trivial
  refine ⟨U, U.2, hxU, fun y hy => ?_⟩
  have h2 := value_res F U s y hy
  rw [h s, value_bang] at h2
  exact h2.symm

theorem cover {M : Mfd} (U : M.carrier → Opens M.carrier) (h : ∀ x, x ∈ U x) : (⨆ i, U i) = ⊤ :=
  top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, h x⟩

theorem inj (F : Presheaf) (hS : IsSheaf F) (hF : HomotopyInvariant F) (M : Mfd) (s t : F.obj M)
    (h : value F s = value F t) : s = t := by
  choose U hxU _ hU using fun x => good F hF M x Set.univ isOpen_univ trivial
  refine (hS M M.carrier U (cover U hxU) (fun i => F.map (incl M (U i)) s) ?_).unique
    (fun i => rfl) (fun i => ?_)
  · intro i j
    simp only [← F.map_comp]; rfl
  · rw [hU, hU, h]

theorem empt (F : Presheaf) (hS : IsSheaf F) (M : Mfd) (hM : IsEmpty M.carrier) (s t : F.obj M) : s = t :=
  (hS M Empty (fun i => i.elim) (top_le_iff.1 fun x _ => hM.elim x) (fun i => i.elim)
    (fun i => i.elim)).unique (fun i => i.elim) (fun i => i.elim)

theorem surj (F : Presheaf) (hS : IsSheaf F) (M : Mfd)
    (c : M.carrier → F.obj pt) (hc : IsLocallyConstant c) : ∃ s : F.obj M, value F s = c := by
  choose V hV hxV hVc using (IsLocallyConstant.iff_exists_open c).1 hc
  let U : M.carrier → Opens M.carrier := fun x => ⟨V x, hV x⟩
  obtain ⟨s, hs, -⟩ := hS M M.carrier U (cover U hxV) (fun i => F.map (bang _) (c i)) (by
    intro i j
    by_cases hne : ∃ z, z ∈ U i ⊓ U j
    · obtain ⟨z, hz⟩ := hne
      rw [show c i = c j from (hVc i z hz.1).symm.trans (hVc j z hz.2), ← F.map_comp, ← F.map_comp]
      rfl
    · exact empt F hS _ ⟨fun z : (U i ⊓ U j : Opens M.carrier) => hne ⟨z.1, z.2⟩⟩ _ _)
  refine ⟨s, funext fun x => ?_⟩
  have h2 := value_res F (U x) s x (hxV x)
  rw [hs x, value_bang] at h2
  exact h2.symm

theorem smc {M N : Mfd} (f : SMap M N) : Continuous f.1 := f.2.continuous

def LC (A : Type) : Presheaf where
  obj M := {c : M.carrier → A // IsLocallyConstant c}
  map f s := ⟨s.1 ∘ f.1, s.2.comp_continuous (smc f)⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

theorem LC_sheaf (A : Type) : IsSheaf (LC A) := by
  intro M ι U hU s hs
  have hc : ∀ x : M.carrier, ∃ i, x ∈ U i := fun x => Opens.mem_iSup.1 (hU ▸ Opens.mem_top x)
  choose k hk using hc
  have ag : ∀ i (x : M.carrier) (hx : x ∈ U i),
      (s (k x)).1 (ptU (U (k x)) x (hk x)) = (s i).1 (ptU (U i) x hx) := by
    intro i x hx
    exact congrFun (congrArg Subtype.val (hs (k x) i)) (ptU (U (k x) ⊓ U i) x ⟨hk x, hx⟩)
  refine ⟨⟨fun x => (s (k x)).1 (ptU (U (k x)) x (hk x)), ?_⟩, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨W, hW, hxW, hWc⟩ :=
      (IsLocallyConstant.iff_exists_open _).1 (s (k x)).2 (ptU (U (k x)) x (hk x))
    refine ⟨Subtype.val '' (show Set (U (k x)) from W),
      (U (k x)).2.isOpenMap_subtype_val _ hW, ⟨_, hxW, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (ag (k x) y.1 y.2).trans (hWc y hy)
  · intro i
    exact Subtype.ext (funext fun x : U i => ag i x.1 x.2)
  · intro t ht
    refine Subtype.ext (funext fun x => ?_)
    exact congrFun (congrArg Subtype.val (ht (k x))) (ptU (U (k x)) x (hk x))

theorem LC_hom (A : Type) : HomotopyInvariant (LC A) := by
  intro M N f g H hH h0 h1 s
  refine Subtype.ext (funext fun x => ?_)
  change s.1 (f.1 x) = s.1 (g.1 x)
  rw [← h0, ← h1]
  have hc : Continuous fun t : ℝ => H (x, t) := hH.continuous.comp (by fun_prop)
  exact (s.2.comp_continuous hc).apply_eq_of_preconnectedSpace 0 1

def LC_pt (A : Type) : (LC A).obj pt ≃ A where
  toFun s := s.1 (0 : EuclideanSpace ℝ (Fin 0))
  invFun a := ⟨fun _ => a, IsLocallyConstant.const a⟩
  left_inv s := Subtype.ext (funext fun _ => congrArg s.1 (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))
  right_inv _ := rfl

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_251719.main := by
  refine ⟨fun F hS hF M => ⟨lc F hF M, fun c hc => ?_⟩, fun A => ⟨LC A, LC_sheaf A, LC_hom A, ⟨LC_pt A⟩⟩, ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := surj F hS M c hc
    exact ⟨s, hs, fun t ht => inj F hS hF M t s (ht.trans hs.symm)⟩
  · intro F G hS hF hS' hG η hη hb M
    have hv : ∀ (s : F.obj M) x, value G (η M s) x = η pt (value F s x) := fun s x => (hη _ _ _ _).symm
    constructor
    · intro s t h
      refine inj F hS hF M s t (funext fun x => hb.1 ?_)
      rw [← hv, ← hv, h]
    · intro t
      obtain ⟨s, hs⟩ := surj F hS M ((Equiv.ofBijective _ hb).symm ∘ value G t) ((lc G hG M t).comp _)
      refine ⟨s, inj G hS' hG M _ _ (funext fun x => ?_)⟩
      rw [hv, hs]
      exact (Equiv.ofBijective _ hb).apply_symm_apply _
  · intro R _ _
    constructor
    · intro a b h
      exact Units.ext (Polynomial.C_injective (congrArg Units.val h))
    · intro u
      obtain ⟨r, hr, h⟩ := Polynomial.isUnit_iff.1 u.isUnit
      exact ⟨hr.unit, Units.ext h⟩
  · intro k _
    refine ⟨(LaurentPolynomial.isUnit_T 1).unit, fun a h => ?_⟩
    have h2 : (LaurentPolynomial.T 1 : LaurentPolynomial k) = LaurentPolynomial.C a := h
    have h3 := congrArg LaurentPolynomial.degree h2
    have h4 := LaurentPolynomial.degree_C_le a
    rw [← h3, LaurentPolynomial.degree_T] at h4
    exact absurd h4 (by decide)
