import OMAStatements.S_mo_365773

namespace OMAHelper
open OMA.S_mo_365773 MvPowerSeries

noncomputable def ev (x : K) (f : MvPowerSeries (Fin 1) K) : K :=
  ∑' t : Fin 1 →₀ ℕ, coeff t f * x ^ (t 0)

lemma summ (x : K) (hx : ‖x‖ ≤ 1) (f : MvPowerSeries (Fin 1) K)
    (hf : IsRestricted (fun _ => (1:ℝ)) f) :
    Summable (fun t : Fin 1 →₀ ℕ => coeff t f * x ^ (t 0)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have h : Filter.Tendsto (fun t => ‖coeff t f‖) Filter.cofinite (nhds 0) := by
    unfold IsRestricted at hf; simpa using hf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

instance instNA : NonarchimedeanRing K where
  is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean

lemma summ2 (F G : (Fin 1 →₀ ℕ) → K) (hF : Summable F) (hG : Summable G) :
    Summable (fun p : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) => F p.1 * G p.2) :=
  hF.mul_of_nonarchimedean hG

lemma cauchy (F G : (Fin 1 →₀ ℕ) → K) (hF : Summable F) (hG : Summable G) :
  (∑' n, F n) * (∑' n, G n) = ∑' n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, F kl.1 * G kl.2 :=
  Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (A := Fin 1 →₀ ℕ) (α := K) hF hG (summ2 F G hF hG)

lemma ev_mul (x : K) (hx : ‖x‖ ≤ 1) (f g : MvPowerSeries (Fin 1) K)
    (hf : IsRestricted (fun _ => (1:ℝ)) f) (hg : IsRestricted (fun _ => (1:ℝ)) g) :
    ev x (f * g) = ev x f * ev x g := by
  unfold ev
  rw [cauchy _ _ (summ x hx f hf) (summ x hx g hg)]
  congr 1; funext t
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  subst hp
  simp only [Finsupp.add_apply, pow_add]; ring

lemma ev_C (x : K) (a : K) : ev x (C a) = a := by
  unfold ev
  rw [tsum_eq_single 0]
  · simp
  · intro t ht; simp [coeff_C, ht]

lemma memT (f : Tate 1) : IsRestricted (fun _ => (1:ℝ)) f.1 := f.2

noncomputable def evHom (x : K) (hx : ‖x‖ ≤ 1) : Tate 1 →ₐ[K] K where
  toFun f := ev x f.1
  map_one' := by
    show ev x 1 = 1
    rw [← map_one (C (σ := Fin 1) (R := K)), ev_C]
  map_mul' f g := ev_mul x hx f.1 g.1 (memT f) (memT g)
  map_zero' := by
    show ev x 0 = 0
    rw [← map_zero (C (σ := Fin 1) (R := K)), ev_C]
  map_add' f g := by
    show ev x (f.1 + g.1) = ev x f.1 + ev x g.1
    unfold ev
    rw [← (summ x hx _ (memT f)).tsum_add (summ x hx _ (memT g))]
    congr 1; funext t; simp [add_mul]
  commutes' a := by
    show ev x (C a) = a
    exact ev_C x a

noncomputable def Xt : Tate 1 := ⟨X 0, by
  show IsRestricted _ (X 0)
  exact isRestricted_monomial _ _ _⟩

lemma ev_X (x : K) (hx : ‖x‖ ≤ 1) : evHom x hx Xt = x := by
  show ev x (X 0) = x
  unfold ev
  rw [tsum_eq_single (Finsupp.single 0 1)]
  · simp [coeff_X]
  · intro t ht; simp [coeff_X, ht]

noncomputable def pts : Fin 3 → K := ![0, 1, -1]
lemma pts_le (i : Fin 3) : ‖pts i‖ ≤ 1 := by
  fin_cases i <;> simp [pts]

noncomputable def Q : Tate 1 →ₐ[K] (Point → K) := AlgHom.pi (fun i => evHom (pts i) (pts_le i))

lemma Q_surj : Function.Surjective Q := by
  intro v
  refine ⟨(v 0) • 1 + ((v 1 - v 2) / 2) • Xt + ((v 1 + v 2) / 2 - v 0) • Xt ^ 2, ?_⟩
  funext i
  have hX : Q Xt i = pts i := ev_X _ (pts_le i)
  simp only [map_add, map_smul, map_one, map_pow, Pi.add_apply, Pi.smul_apply, Pi.pow_apply,
    Pi.one_apply, hX, smul_eq_mul]
  have h2 : (2:K) ≠ 0 := two_ne_zero
  fin_cases i <;> simp [pts] <;> field_simp <;> ring

noncomputable def res (U : Open) : (Point → K) →ₐ[K] Sections U :=
  AlgHom.pi (fun x : U => Pi.evalAlgHom K (fun _ : Point => K) x.1)

lemma res_apply (U : Open) (f : Point → K) (x : U) : res U f x = f x.1 := rfl

lemma res_surj (U : Open) : Function.Surjective (res U) := by
  classical
  intro g
  refine ⟨fun y => if h : y ∈ U then g ⟨y, h⟩ else 0, ?_⟩
  funext x
  simp [res_apply, x.2]

lemma affinoid (U : Open) : AffinoidAlgebra U :=
  ⟨1, (res U).comp Q, (res_surj U).comp Q_surj⟩

lemma rational (U : Open) : RationalModel U := by
  classical
  refine ⟨U.indicator 1, ?_, ?_, res U, res_apply U, res_surj U, ?_⟩
  · funext y; by_cases h : y ∈ U <;> simp [h]
  · ext y; by_cases h : y ∈ U <;> simp [h]
  · ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf
      refine ⟨f, ?_⟩
      funext y
      by_cases h : y ∈ U
      · have := congrFun hf ⟨y, h⟩
        simp [res_apply] at this
        simp [h, this]
      · simp [h]
    · rintro ⟨c, rfl⟩
      funext x
      simp [res_apply, x.2]

lemma evalInj (U : Open) : Function.Injective (EvalIdeal U) := by
  intro x y hxy
  by_contra hne
  have h1 : (fun z : U => if z = x then (0:K) else 1) ∈ EvalIdeal U x := by
    simp [EvalIdeal, RingHom.mem_ker]
  rw [hxy] at h1
  simp [EvalIdeal, RingHom.mem_ker] at h1
  exact hne h1.symm

lemma maxl (U : Open) (I : Ideal (Sections U)) :
    I.IsMaximal ↔ ∃ x : U, EvalIdeal U x = I := by
  classical
  constructor
  · intro hI
    by_contra hne
    push Not at hne
    have hmax : ∀ x : U, (EvalIdeal U x).IsMaximal := fun x =>
      RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨fun _ => a, rfl⟩)
    have : ∀ x : U, ∃ f ∈ I, f x ≠ 0 := by
      intro x
      by_contra h
      push Not at h
      have hle : I ≤ EvalIdeal U x := fun f hf => by
        simp [EvalIdeal, RingHom.mem_ker, h f hf]
      exact hne x (hI.eq_of_le (hmax x).ne_top hle).symm
    choose f hfI hfx using this
    haveI : Fintype U := Fintype.ofFinite U
    have hg : (∑ x : U, Pi.single x (f x x)⁻¹ * f x) ∈ I :=
      Ideal.sum_mem _ (fun x _ => I.mul_mem_left _ (hfI x))
    have h1 : (∑ x : U, Pi.single x (f x x)⁻¹ * f x) = 1 := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply, hfx y]
    rw [h1] at hg
    exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr hg)
  · rintro ⟨x, rfl⟩
    exact RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨fun _ => a, rfl⟩)

lemma refines_iff (C : Family) (U : Open) :
    Refines C (On SingletonAtlas U) ↔ ∀ V ∈ C, ∃ x, V ⊆ {x} ∩ U := by
  constructor
  · intro h V hV
    obtain ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, h⟩ := h V hV
    exact ⟨x, h⟩
  · intro h V hV
    obtain ⟨x, hx⟩ := h V hV
    exact ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, hx⟩

lemma gtop : IsGTopology Restricted := by
  refine ⟨fun U C h => h.1, fun U => ⟨Set.sUnion_singleton U, Or.inl rfl⟩, ?_, ?_⟩
  · intro U V C hVU hT
    refine ⟨?_, ?_⟩
    · ext y
      simp only [On, Set.mem_sUnion, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨W, hW, rfl⟩, hy⟩; exact hy.2
      · intro hy
        have : y ∈ ⋃₀ C := hT.1 ▸ hVU hy
        obtain ⟨W, hW, hyW⟩ := this
        exact ⟨_, ⟨W, hW, rfl⟩, hyW, hy⟩
    · rcases hT.2 with rfl | hR
      · left
        simp [On, Set.inter_eq_right.mpr hVU]
      · right
        rw [refines_iff] at hR ⊢
        rintro _ ⟨W, hW, rfl⟩
        obtain ⟨x, hx⟩ := hR W hW
        exact ⟨x, fun y hy => ⟨(hx hy.1).1, hy.2⟩⟩
  · intro U C D hT hD
    refine ⟨?_, ?_⟩
    · ext y
      simp only [Set.mem_sUnion, Set.mem_iUnion]
      constructor
      · rintro ⟨W, ⟨V, hW⟩, hy⟩
        rw [← hT.1]
        have h1 : y ∈ ⋃₀ D V := ⟨W, hW, hy⟩
        rw [(hD V).1] at h1
        exact ⟨V.1, V.2, h1⟩
      · intro hy
        rw [← hT.1] at hy
        obtain ⟨V, hV, hyV⟩ := hy
        have h2 : y ∈ ⋃₀ D ⟨V, hV⟩ := by rw [(hD ⟨V, hV⟩).1]; exact hyV
        obtain ⟨W, hW, hyW⟩ := h2
        exact ⟨W, ⟨⟨V, hV⟩, hW⟩, hyW⟩
    · rcases hT.2 with hC | hR
      · subst hC
        have he : (⋃ V : ({U} : Family), D V) = D ⟨U, rfl⟩ := by
          ext W
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨⟨V, hV⟩, h⟩
            rw [Set.mem_singleton_iff] at hV
            subst hV
            exact h
          · intro h; exact ⟨_, h⟩
        rw [he]
        exact (hD _).2
      · right
        rw [refines_iff] at hR ⊢
        intro W hW
        simp only [Set.mem_iUnion] at hW
        obtain ⟨V, hW⟩ := hW
        obtain ⟨x, hVx⟩ := hR V.1 V.2
        rcases (hD V).2 with hDV | hDV
        · rw [hDV, Set.mem_singleton_iff] at hW
          rw [hW]; exact ⟨x, hVx⟩
        · rw [refines_iff] at hDV
          obtain ⟨z, hz⟩ := hDV W hW
          exact ⟨z, fun y hy => ⟨(hz hy).1, (hVx (hz hy).2).2⟩⟩

lemma sheaf : IsSheaf Restricted := by
  intro U C hT f hf
  have hc : ∀ x : U, ∃ V : C, x.1 ∈ V.1 := fun x => by
    have h : x.1 ∈ ⋃₀ C := by rw [hT.1]; exact x.2
    obtain ⟨V, hV, h⟩ := h
    exact ⟨⟨V, hV⟩, h⟩
  choose Vf hVf using hc
  refine ⟨fun x => f (Vf x) ⟨x.1, hVf x⟩, ?_, ?_⟩
  · intro V x hxV hxU
    exact hf (Vf ⟨x, hxU⟩) V x (hVf _) hxV
  · intro g hg
    funext x
    exact hg (Vf x) x.1 (hVf x) x.2

lemma atlas : HasStrongAffinoidAtlas Restricted := by
  refine ⟨⟨?_, Or.inr ?_⟩, fun x => ⟨affinoid _, fun U hU C => ⟨And.left, fun h => ⟨h, Or.inr ?_⟩⟩⟩⟩
  · ext y; simp [SingletonAtlas]
  · rw [refines_iff]
    rintro _ ⟨x, rfl⟩
    exact ⟨x, fun y hy => ⟨hy, trivial⟩⟩
  · rw [refines_iff]
    intro V hV
    refine ⟨x, fun y hy => ?_⟩
    have hyU : y ∈ U := h ▸ ⟨V, hV, hy⟩
    exact ⟨hU hyU, hyU⟩

lemma notG2 : ¬ G2 Restricted := by
  intro h
  have hcov : IsCover Set.univ ({Set.univ, ∅} : Family) := by
    simp [IsCover]
  have hT := (h Set.univ {Set.univ, ∅} hcov).2
    ⟨{Set.univ}, ⟨Set.sUnion_singleton _, Or.inl rfl⟩, fun V hV => ⟨Set.univ, by simp, by
      rw [Set.mem_singleton_iff] at hV; rw [hV]⟩⟩
  rcases hT.2 with hC | hR
  · have : (∅ : Open) ∈ ({Set.univ} : Family) := hC ▸ (by simp)
    rw [Set.mem_singleton_iff] at this
    exact Set.empty_ne_univ this
  · rw [refines_iff] at hR
    obtain ⟨x, hx⟩ := hR Set.univ (by simp)
    have h0 := (hx (Set.mem_univ (0 : Point))).1
    have h1 := (hx (Set.mem_univ (1 : Point))).1
    rw [Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)

end OMAHelper

open OMAHelper in
theorem OMA.solution : type_of% @OMA.S_mo_365773.main :=
  ⟨fun U => ⟨affinoid U, rational U, evalInj U, maxl U⟩, gtop, sheaf, atlas, notG2⟩
