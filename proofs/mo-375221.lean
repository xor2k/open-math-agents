import OMAStatements.S_mo_375221
import Mathlib

open Filter Topology Set
open scoped ContDiff

namespace OMA_Helpers
open OMA.S_mo_375221

lemma regular_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E)
    (L : Submodule ℝ E) (h : ∀ p ∈ s, ∀ᶠ q in 𝓝 p, (q ∈ s ↔ q - p ∈ L)) :
    Regular s (fun _ => (L : Set E)) := by
  intro p hp
  refine ⟨L, fun q => q - p, fun v => v + p, by fun_prop, by fun_prop, by simp, ?_, ?_, ?_⟩
  · filter_upwards [h p hp] with q hq
    exact ⟨by simp, hq⟩
  · exact Eventually.of_forall fun v => by simp
  · have : fderiv ℝ (fun v : E => v + p) 0 = ContinuousLinearMap.id ℝ E := by
      rw [fderiv_add_const]; exact fderiv_id'
    rw [this]; simp

lemma whitney_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s t : Set E)
    (T : E → Set E) (h : ∀ a ∈ s, ∀ b ∈ t, b - a ∈ T b) : WhitneyB s t T := by
  intro p _ ε hε
  refine Eventually.of_forall fun z h1 h2 => ⟨z.2 - z.1, h _ h1 _ h2, ?_⟩
  simp only [sub_self, norm_zero]; positivity

def sX : Fin 3 → Set (ℝ × ℝ) := ![{0}, {p | p.2 = 0 ∧ p.1 ≠ 0}, {p | p.2 ≠ 0}]
def LX : Fin 3 → Submodule ℝ (ℝ × ℝ) := ![⊥, LinearMap.ker (LinearMap.snd ℝ ℝ ℝ), ⊤]
def sY : Fin 2 → Set ℝ := ![{0}, {p | p ≠ 0}]
def LY : Fin 2 → Submodule ℝ ℝ := ![⊥, ⊤]

lemma cl1 {p : ℝ × ℝ} (h : p ∈ closure {p : ℝ × ℝ | p.2 = 0 ∧ p.1 ≠ 0}) : p.2 = 0 := by
  have hc : IsClosed {p : ℝ × ℝ | p.2 = 0} := isClosed_eq continuous_snd continuous_const
  exact closure_minimal (fun q hq => hq.1) hc h

lemma cl2 : (0 : ℝ × ℝ) ∈ closure {p : ℝ × ℝ | p.2 = 0 ∧ p.1 ≠ 0} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(ε/2, 0), ⟨rfl, by positivity⟩, ?_⟩
  simp [Prod.dist_eq, abs_of_pos hε, hε]

lemma cl3 (p : ℝ × ℝ) (hp : p.2 = 0) : p ∈ closure {p : ℝ × ℝ | p.2 ≠ 0} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(p.1, ε/2), by simpa using hε.ne', ?_⟩
  simp [Prod.dist_eq, hp, abs_of_pos hε, hε]

lemma cl4 : (0 : ℝ) ∈ closure {p : ℝ | p ≠ 0} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨ε/2, by simpa using hε.ne', ?_⟩
  simp [abs_of_pos hε, hε]

def X : Strat (ℝ × ℝ) (Fin 3) where
  s := sX
  T := fun i _ => (LX i : Set (ℝ × ℝ))
  inhabited := by
    intro i; fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨(1,0), by simp [sX]⟩
    · exact ⟨(0,1), by simp [sX]⟩
  separate := by
    intro i j p hi hj
    fin_cases i <;> fin_cases j <;> simp_all [sX]
  finiteNear := fun p _ => ⟨univ, univ_mem, Set.toFinite _⟩
  regular := by
    intro i
    apply regular_of
    intro p hp
    fin_cases i
    · refine Eventually.of_forall fun q => ?_
      have : p = 0 := hp
      subst this
      simp [sX, LX]
    · have hp' : p.2 = 0 ∧ p.1 ≠ 0 := hp
      filter_upwards [continuous_fst.continuousAt.eventually_ne hp'.2] with q hq
      simp [sX, LX, hp'.1, hq]
    · have hp' : p.2 ≠ 0 := hp
      filter_upwards [continuous_snd.continuousAt.eventually_ne hp'] with q hq
      simp [sX, LX, hq]
  dimension := fun _ _ _ _ _ => rfl
  frontier := by
    intro i j h
    obtain ⟨p, hp, hq⟩ := h
    fin_cases i <;> fin_cases j
    · exact subset_closure
    · rintro q rfl; exact cl2
    · rintro q rfl; exact cl3 _ rfl
    · simp [sX] at hp hq; simp_all
    · exact subset_closure
    · intro q hq; exact cl3 _ hq.1
    · simp [sX] at hp hq; simp_all
    · exact absurd (cl1 hq) hp
    · exact subset_closure
  whitney := by
    intro i j hij h
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · apply whitney_of
      rintro a rfl b hb
      simpa [LX] using hb.1
    · apply whitney_of
      intro a _ b _
      simp [LX]
    · have := h (show ((1,0) : ℝ × ℝ) ∈ sX 1 by simp [sX])
      simp [sX] at this
    · exact absurd rfl hij
    · apply whitney_of
      intro a _ b _
      simp [LX]
    · have := h (show ((0,1) : ℝ × ℝ) ∈ sX 2 by simp [sX])
      simp [sX] at this
    · have := cl1 (h (show ((0,1) : ℝ × ℝ) ∈ sX 2 by simp [sX]))
      simp at this
    · exact absurd rfl hij

lemma ncl : ¬ (sY 1 ⊆ closure (sY 0)) := by
  intro h
  have := h (show (1:ℝ) ∈ sY 1 by simp [sY])
  simp [sY] at this

def Y : Strat ℝ (Fin 2) where
  s := sY
  T := fun i _ => (LY i : Set ℝ)
  inhabited := by
    intro i; fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [sY]⟩
  separate := by
    intro i j p hi hj
    fin_cases i <;> fin_cases j <;> simp_all [sY]
  finiteNear := fun p _ => ⟨univ, univ_mem, Set.toFinite _⟩
  regular := by
    intro i
    apply regular_of
    intro p hp
    fin_cases i
    · refine Eventually.of_forall fun q => ?_
      have : p = 0 := hp
      subst this
      simp [sY, LY]
    · have hp' : p ≠ 0 := hp
      filter_upwards [continuousAt_id.eventually_ne hp'] with q hq
      simpa [sY, LY] using hq
  dimension := fun _ _ _ _ _ => rfl
  frontier := by
    intro i j h
    obtain ⟨p, hp, hq⟩ := h
    fin_cases i <;> fin_cases j
    · exact subset_closure
    · rintro q rfl; exact cl4
    · simp [sY] at hp hq; simp_all
    · exact subset_closure
  whitney := by
    intro i j hij h
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · apply whitney_of
      intro a _ b _
      simp [LY]
    · exact absurd h ncl
    · exact absurd rfl hij

def tube0 : Tube (sY 0) (fun _ => (LY 0 : Set ℝ)) where
  u := univ
  proj := fun _ => 0
  r := fun t => t ^ 2
  op := isOpen_univ
  contains := subset_univ _
  into := fun _ _ => rfl
  fixes := by rintro p rfl; rfl
  smooth := fun p _ => ⟨by fun_prop, by fun_prop⟩
  radius := fun p _ => ⟨by positivity, by simp [sY]⟩
  critical := by
    rintro p rfl
    ext; simp
  normal := by
    rintro p rfl v hv
    have hv' : v ≠ 0 := by simpa [LY] using hv
    have h1 : (fun q : ℝ => fderiv ℝ (fun t : ℝ => t ^ 2) q v) = fun q => q * (2 * v) := by
      funext q
      have := (hasDerivAt_pow 2 q).hasFDerivAt.fderiv
      rw [this]; simp; ring
    rw [h1]
    have := ((hasDerivAt_id (0:ℝ)).mul_const (2 * v)).hasFDerivAt.fderiv
    simp only [id] at this
    rw [this]
    simp
    have := mul_self_pos.2 hv'
    nlinarith

def tube1 : Tube (sY 1) (fun _ => (LY 1 : Set ℝ)) where
  u := {p | p ≠ 0}
  proj := id
  r := fun _ => 0
  op := isOpen_ne
  contains := fun _ h => h
  into := fun _ h => h
  fixes := fun _ _ => rfl
  smooth := fun p _ => ⟨contDiffAt_id, contDiffAt_const⟩
  radius := fun p hp => ⟨le_rfl, by simpa [sY] using hp⟩
  critical := by intro p _; simp
  normal := by intro p _ v hv; exact absurd (by simp [LY]) hv

def B : Control Y where
  tube := fun i => match i with
    | 0 => tube0
    | 1 => tube1
  commute := by
    intro i j hij h p hp hq
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨rfl, rfl⟩
    · exact absurd h ncl
    · exact absurd rfl hij

def f : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + p.2 ^ 4
def a : Fin 3 → Fin 2 := ![0, 1, 1]

lemma f_smooth : ContDiff ℝ ∞ f := by unfold f; fun_prop

lemma f_deriv (p v : ℝ × ℝ) : fderiv ℝ f p v = 2 * p.1 * v.1 + 4 * p.2 ^ 3 * v.2 := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have := (h1.pow 2).add (h2.pow 4)
  have h3 : fderiv ℝ f p = _ := this.fderiv
  rw [h3]; simp

lemma f_ne {p : ℝ × ℝ} (h : p.1 ≠ 0 ∨ p.2 ≠ 0) : f p ≠ 0 := by
  unfold f
  rcases h with h | h <;> positivity

lemma morph : Morph X Y f a where
  smooth := fun _ _ _ => f_smooth.contDiffAt
  maps := by
    intro i p hp
    fin_cases i
    · have : p = 0 := hp
      subst this
      show f 0 = 0
      simp [f]
    · exact f_ne (Or.inl hp.2)
    · exact f_ne (Or.inr hp)
  sub := by
    intro i p hp w hw
    fin_cases i
    · have : w = 0 := by simpa [Y, LY, a] using hw
      exact ⟨0, by simp [X, LX], by simp [this]⟩
    · have h1 : p.1 ≠ 0 := hp.2
      refine ⟨(w / (2 * p.1), 0), by simp [X, LX], ?_⟩
      rw [f_deriv]; field_simp; try simp
    · have h1 : p.2 ≠ 0 := hp
      refine ⟨(0, w / (4 * p.2 ^ 3)), by simp [X, LX], ?_⟩
      rw [f_deriv]; field_simp; try simp
  proper := by
    intro j K _ hK
    have hu : {p | (∃ i, p ∈ X.s i) ∧ f p ∈ K} = f ⁻¹' K := by
      ext p
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      by_cases h2 : p.2 = 0
      · by_cases h1 : p.1 = 0
        · exact ⟨0, Prod.ext h1 h2⟩
        · exact ⟨1, h2, h1⟩
      · exact ⟨2, h2⟩
    rw [hu]
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
    refine (isCompact_closedBall (0 : ℝ × ℝ) (M + 1)).of_isClosed_subset
      (hK.isClosed.preimage f_smooth.continuous) ?_
    intro p hp
    have h1 := hM hp
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1 ⊢
    have h2 := (abs_le.1 h1).2
    unfold f at h2
    rw [Prod.norm_def]
    simp only [Real.norm_eq_abs, sup_le_iff, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (p.1 - 1), sq_nonneg (p.1 + 1), sq_nonneg (p.2 - 1),
        sq_nonneg (p.2 + 1), sq_nonneg (p.2 ^ 2 - 1), sq_nonneg (p.2 ^ 2), sq_nonneg p.1]

lemma smooth_dir {r : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ContDiffAt ℝ ∞ r p) (v : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun q => fderiv ℝ r q v) p :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma vert (x y : ℝ) : HasDerivAt (fun y : ℝ => (x, y)) ((0:ℝ), (1:ℝ)) y :=
  (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
lemma horiz (x y : ℝ) : HasDerivAt (fun x : ℝ => (x, y)) ((1:ℝ), (0:ℝ)) x :=
  (hasDerivAt_id x).prodMk (hasDerivAt_const x y)

lemma flat {r : ℝ × ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hs : ∀ᶠ q in 𝓝 (x, (0:ℝ)), ContDiffAt ℝ ∞ r q)
    (he : ∀ᶠ y in 𝓝 (0:ℝ), r (x, y) = r (√(x ^ 2 + y ^ 4), 0)) :
    fderiv ℝ (fun q => fderiv ℝ r q (0,1)) (x, 0) (0,1) = 0 := by
  have hφ : ∀ y : ℝ, HasDerivAt (fun y : ℝ => √(x ^ 2 + y ^ 4))
      (4 * y ^ 3 / (2 * √(x ^ 2 + y ^ 4))) y := by
    intro y
    have := ((hasDerivAt_pow 4 y).const_add (x ^ 2)).sqrt (by positivity)
    simpa using this
  have hφ0 : √(x ^ 2 + (0:ℝ) ^ 4) = x := by simp [hx.le]
  have hφ' : HasDerivAt (fun y : ℝ => 4 * y ^ 3 / (2 * √(x ^ 2 + y ^ 4))) 0 0 := by
    have := ((hasDerivAt_pow 3 (0:ℝ)).const_mul 4).div ((hφ 0).const_mul 2)
      (by rw [hφ0]; positivity)
    have h2 : HasDerivAt (fun y : ℝ => 4 * y ^ 3 / (2 * √(x ^ 2 + y ^ 4))) _ 0 := this
    refine h2.congr_deriv ?_
    simp
  have hc : Tendsto (fun y : ℝ => (x, y)) (𝓝 0) (𝓝 (x, 0)) := (vert x 0).continuousAt
  have hd : Tendsto (fun y : ℝ => (√(x ^ 2 + y ^ 4), (0:ℝ))) (𝓝 0) (𝓝 (x, 0)) := by
    have h : ContinuousAt (fun y : ℝ => (√(x ^ 2 + y ^ 4), (0:ℝ))) 0 := by fun_prop
    have h' := h.tendsto
    rwa [hφ0] at h'
  have key : (fun y : ℝ => fderiv ℝ r (x, y) (0,1)) =ᶠ[𝓝 0]
      fun y => fderiv ℝ r (√(x ^ 2 + y ^ 4), 0) (1,0) * (4 * y ^ 3 / (2 * √(x ^ 2 + y ^ 4))) := by
    filter_upwards [hc.eventually hs, hd.eventually hs, he.eventually_nhds] with y h1 h2 h3
    have e1 := (h1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y (vert x y)
    have e2 := (h2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (√(x ^ 2 + y ^ 4)) (horiz (√(x ^ 2 + y ^ 4)) 0)
    have e3 := HasDerivAt.comp y e2 (hφ y)
    exact e1.unique (e3.congr_of_eventuallyEq h3)
  have hs0 := hs.self_of_nhds
  have d1 := ((smooth_dir hs0 (0,1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) (vert x 0)
  have d2 : DifferentiableAt ℝ (fun y : ℝ => fderiv ℝ r (√(x ^ 2 + y ^ 4), 0) (1,0)) 0 := by
    have g1 := (smooth_dir hs0 (1,0)).differentiableAt (by simp)
    have g2 : DifferentiableAt ℝ (fun y : ℝ => (√(x ^ 2 + y ^ 4), (0:ℝ))) 0 :=
      (hφ 0).differentiableAt.prodMk (differentiableAt_const _)
    exact DifferentiableAt.comp (0:ℝ) (by rw [hφ0]; exact g1) g2
  have d3 := (d2.hasDerivAt.mul hφ').congr_of_eventuallyEq key
  have := d1.unique d3
  simpa using this

lemma contra (A : Control X) (hA : Compatible f a A B) : False := by
  have h0 : (0 : ℝ × ℝ) ∈ (A.tube 0).u := (A.tube 0).contains rfl
  have hn := (A.tube 0).normal 0 rfl (0,1) (by simp [X, LX])
  have hr := fun p hp => ((A.tube 0).smooth p hp).2
  have hK := (smooth_dir (smooth_dir (hr 0 h0) (0,1)) (0,1)).continuousAt
  have e1 := (hK.eventually (lt_mem_nhds hn)).and ((A.tube 0).op.mem_nhds h0)
  have ht : Tendsto (fun x : ℝ => (x, (0:ℝ))) (𝓝[>] 0) (𝓝 0) :=
    ((horiz 0 0).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := ((ht.eventually e1).and self_mem_nhdsWithin).exists
  have hx : 0 < x := hx
  refine hx1.ne' (flat hx ?_ ?_)
  · filter_upwards [(A.tube 0).op.mem_nhds hx2] with q hq using hr q hq
  have hp1 : ((x, 0) : ℝ × ℝ) ∈ X.s 1 := ⟨rfl, hx.ne'⟩
  have hu1 := (A.tube 1).contains hp1
  have hfix : (A.tube 1).proj (x, 0) = (x, 0) := (A.tube 1).fixes hp1
  have hπ : Tendsto (A.tube 1).proj (𝓝 (x, 0)) (𝓝 (x, 0)) := by
    have := ((A.tube 1).smooth _ hu1).1.continuousAt.tendsto
    rwa [hfix] at this
  have hpos : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, 0), 0 < q.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hx)
  have hc : Tendsto (fun y : ℝ => (x, y)) (𝓝 0) (𝓝 (x, 0)) := (vert x 0).continuousAt
  filter_upwards [hc.eventually ((A.tube 0).op.mem_nhds hx2),
    hc.eventually ((A.tube 1).op.mem_nhds hu1),
    hc.eventually (hπ.eventually ((A.tube 0).op.mem_nhds hx2)),
    hc.eventually (hπ.eventually hpos)] with y y1 y2 y3 y4
  have hcl : X.s 0 ⊆ closure (X.s 1) := by rintro q rfl; exact cl2
  have c1 := (A.commute 0 1 (by decide) hcl (x, y) ⟨y1, y2⟩ y3).2
  have hex : ∃ k, ((x, y) : ℝ × ℝ) ∈ X.s k := by
    by_cases h : y = 0
    · exact ⟨1, h, hx.ne'⟩
    · exact ⟨2, h⟩
  have c2 : f ((A.tube 1).proj (x, y)) = f (x, y) :=
    hA 1 (x, y) y2 hex (f_ne (Or.inl hx.ne'))
  have c3 : ((A.tube 1).proj (x, y)).2 = 0 := ((A.tube 1).into y2).1
  have c4 : (A.tube 1).proj (x, y) = (√(x ^ 2 + y ^ 4), 0) := by
    refine Prod.ext ?_ c3
    simp only [f, c3] at c2
    show _ = √(x ^ 2 + y ^ 4)
    rw [← c2]
    simp [Real.sqrt_sq y4.le]
  rw [← c1, c4]

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375221.main) := by
  intro H
  obtain ⟨A, hA⟩ := H (ℝ × ℝ) ℝ (Fin 3) (Fin 2) OMA_Helpers.X OMA_Helpers.Y OMA_Helpers.f
    OMA_Helpers.a OMA_Helpers.morph OMA_Helpers.B
  exact OMA_Helpers.contra A hA
