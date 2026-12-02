import OMAStatements.S_mo_211099

open Set Topology TopologicalSpace

namespace OMA.S_mo_211099

-- Baire category applied to closed balls in the space of continuous functions on K.
private theorem smallOscillationOfSecondCountable
    {Y K : Type*} [TopologicalSpace Y] [BaireSpace Y] [Nonempty Y]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    (F : K → Y → ℝ) (hy : ∀ k, Continuous (F k))
    (hk : ∀ y, Continuous (fun k => F k y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧
      ∀ k, ∀ x ∈ U, ∀ y ∈ U, dist (F k x) (F k y) ≤ ε := by
  let T (y : Y) : C(K, ℝ) := ⟨fun k => F k y, hk y⟩
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense C(K, ℝ)
  let : Countable D := hDc.to_subtype
  let A (g : D) : Set Y := {y | dist (T y) g.val ≤ ε / 2}
  have hA (g : D) : IsClosed (A g) := by
    have he : A g = ⋂ k : K, {y | dist (F k y) (g.val k) ≤ ε / 2} := by
      ext y
      rw [mem_iInter]
      exact ContinuousMap.dist_le (by positivity) (f := T y) (g := g.val)
    rw [he]
    exact isClosed_iInter fun k => isClosed_le ((hy k).dist continuous_const) continuous_const
  have hcover : ⋃ g, A g = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨g, hg, hgy⟩ := hDd.exists_mem_open Metric.isOpen_ball
      (Metric.nonempty_ball.mpr (show 0 < ε / 2 by positivity) :
        (Metric.ball (T y) (ε / 2)).Nonempty)
    have hgy' := Metric.mem_ball.mp hgy
    rw [dist_comm] at hgy'
    exact mem_iUnion.mpr ⟨⟨g, hg⟩, hgy'.le⟩
  obtain ⟨y₀, hy₀⟩ := (dense_iUnion_interior_of_closed hA hcover).nonempty
  obtain ⟨g, hg⟩ := mem_iUnion.mp hy₀
  refine ⟨interior (A g), isOpen_interior, ⟨y₀, hg⟩, ?_⟩
  intro k x hx y hy'
  have hx' : x ∈ A g := interior_subset hx
  have hy'' : y ∈ A g := interior_subset hy'
  change dist (T x) g.val ≤ ε / 2 at hx'
  change dist (T y) g.val ≤ ε / 2 at hy''
  have ht := dist_triangle (T x) g.val (T y)
  rw [dist_comm g.val (T y)] at ht
  have hxy : dist (T x) (T y) ≤ ε := by linarith
  exact (ContinuousMap.dist_apply_le_dist (f := T x) (g := T y) k).trans hxy

private def evaluateOn {X : Type*} (A : Set (X → ℝ)) (x : X) (f : A) : ℝ := f.val x

private theorem continuous_evaluateOn {X : Type*} [TopologicalSpace X]
    {A : Set (X → ℝ)} (hA : ∀ f ∈ A, Continuous f) : Continuous (evaluateOn A) :=
  continuous_pi fun f => hA f.val f.property

private theorem smallOscillation {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] {K : Set (X → ℝ)} (hK : IsCompact K)
    (hc : ∀ f ∈ K, Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      ∀ f ∈ K, ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ ε := by
  classical
  by_contra! hbad
  have bad (U : Set X) (ho : IsOpen U) (hn : U.Nonempty) :
      ∃ f ∈ K, ∃ x ∈ U, ∃ y ∈ U, ε < dist (f x) (f y) :=
    hbad U ho hn
  -- Keep a witness of large oscillation for every basic open set at each stage.
  have extend (A : Set (X → ℝ)) (hA : A.Countable ∧ A ⊆ K) :
      ∃ A' : Set (X → ℝ), (A'.Countable ∧ A' ⊆ K) ∧ A ⊆ A' ∧
        (let : Countable A := hA.1.to_subtype
         ∀ V ∈ countableBasis (A → ℝ), (evaluateOn A ⁻¹' V).Nonempty →
          ∃ f ∈ A', ∃ x ∈ evaluateOn A ⁻¹' V, ∃ y ∈ evaluateOn A ⁻¹' V,
            ε < dist (f x) (f y)) := by
    let : Countable A := hA.1.to_subtype
    let B := {V : countableBasis (A → ℝ) // (evaluateOn A ⁻¹' V.val).Nonempty}
    let : Countable (countableBasis (A → ℝ)) :=
      (countable_countableBasis (A → ℝ)).to_subtype
    have hw (V : B) : ∃ f ∈ K, ∃ x ∈ evaluateOn A ⁻¹' V.val.val,
        ∃ y ∈ evaluateOn A ⁻¹' V.val.val, ε < dist (f x) (f y) :=
      bad _ ((isOpen_of_mem_countableBasis V.val.property).preimage
        (continuous_evaluateOn fun f hf => hc f (hA.2 hf))) V.property
    choose w hwK hwosc using hw
    refine ⟨A ∪ range w, ⟨hA.1.union (countable_range w), union_subset hA.2 ?_⟩,
      subset_union_left, ?_⟩
    · rintro _ ⟨V, rfl⟩
      exact hwK V
    · intro _ V hV hn
      let v : B := ⟨⟨V, hV⟩, hn⟩
      exact ⟨w v, Or.inr (mem_range_self v), hwosc v⟩
  let step (A : {A : Set (X → ℝ) // A.Countable ∧ A ⊆ K}) :
      {A : Set (X → ℝ) // A.Countable ∧ A ⊆ K} :=
    ⟨(extend A.val A.property).choose, (extend A.val A.property).choose_spec.1⟩
  let stages : ℕ → {A : Set (X → ℝ) // A.Countable ∧ A ⊆ K} :=
    Nat.rec ⟨∅, countable_empty, empty_subset K⟩ (fun _ A => step A)
  let A (n : ℕ) := (stages n).val
  have hmono : Monotone A :=
    monotone_nat_of_le_succ fun n => (extend (A n) (stages n).property).choose_spec.2.1
  let S := ⋃ n, A n
  let : Countable S := (countable_iUnion fun n => (stages n).property.1).to_subtype
  have hSK : S ⊆ K := iUnion_subset fun n => (stages n).property.2
  have hLK : closure S ⊆ K := closure_minimal hSK hK.isClosed
  let K₀ := ↥(closure S)
  let : CompactSpace K₀ := isCompact_iff_compactSpace.mp (hK.of_isClosed_subset isClosed_closure hLK)
  let Y := ↥(range (evaluateOn S))
  let q : X → Y := rangeFactorization (evaluateOn S)
  have hq : Continuous q := (continuous_evaluateOn fun f hf => hc f (hSK hf)).rangeFactorization
  have hqs : Function.Surjective q := rangeFactorization_surjective
  let : CompactSpace Y := hqs.compactSpace hq
  let : Nonempty Y := Nonempty.map q inferInstance
  let r := Function.surjInv hqs
  have hr := Function.rightInverse_surjInv hqs
  let F (f : K₀) (y : Y) := f.val (r y)
  have hfiber (f : K₀) {x y : X} (hxy : q x = q y) : f.val x = f.val y := by
    refine closure_minimal (t := {g : X → ℝ | g x = g y}) ?_
      (isClosed_eq (continuous_apply x) (continuous_apply y)) f.property
    intro g hg
    exact congrFun (congrArg Subtype.val hxy) ⟨g, hg⟩
  have hFq (f : K₀) (x : X) : F f (q x) = f.val x := hfiber f (hr (q x))
  have hF (f : K₀) : Continuous (F f) := by
    apply (IsQuotientMap.of_surjective_continuous hqs hq).continuous_iff.mpr
    simpa only [Function.comp_def, hFq] using hc f.val (hLK f.property)
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense Y
  let : Countable D := hDc.to_subtype
  let R (f : K₀) (d : D) : ℝ := F f d.val
  have hR : Continuous R :=
    continuous_pi fun d => (continuous_apply (r d.val)).comp continuous_subtype_val
  have hRi : Function.Injective R := by
    intro f g hfg
    have he : EqOn (F f) (F g) D := fun d hd => congrFun hfg ⟨d, hd⟩
    apply Subtype.ext
    funext x
    rw [← hFq f x, ← hFq g x]
    exact he.closure (hF f) (hF g) (hDd (q x))
  let : SecondCountableTopology K₀ :=
    (hR.isClosedEmbedding hRi).isEmbedding.secondCountableTopology
  obtain ⟨U, hUo, ⟨z, hz⟩, hUosc⟩ := smallOscillationOfSecondCountable F hF
    (fun y => (continuous_apply (r y)).comp continuous_subtype_val) hε
  -- Every neighborhood in the quotient contains a cylinder from a single stage.
  obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨I, V, hI, hIV⟩ := isOpen_pi_iff.mp hWo z.val hz
  have hex (i : S) : ∃ n, i.val ∈ A n := mem_iUnion.mp i.property
  let nOf (i : S) := (hex i).choose
  let n := I.sup nOf
  have hIn (i : S) (hi : i ∈ I) : i.val ∈ A n :=
    hmono (Finset.le_sup (f := nOf) hi) (hex i).choose_spec
  let pr (a : A n → ℝ) (i : I) := a ⟨i.val.val, hIn i.val i.property⟩
  let Wn : Set (A n → ℝ) := ⋂ i : I, (fun a => pr a i) ⁻¹' V i.val
  have hWn : IsOpen Wn :=
    isOpen_iInter_of_finite fun i => (hI i.val i.property).1.preimage (continuous_apply _)
  obtain ⟨x₀, hx₀⟩ := hqs z
  have hx₀W : evaluateOn (A n) x₀ ∈ Wn := by
    refine mem_iInter.mpr fun i => ?_
    have he := (hI i.val i.property).2
    rw [← hx₀] at he
    exact he
  let : Countable (A n) := (stages n).property.1.to_subtype
  obtain ⟨B, hB, hx₀B, hBW⟩ :=
    (isBasis_countableBasis (A n → ℝ)).exists_subset_of_mem_open hx₀W hWn
  obtain ⟨f, hf, x, hx, y, hy, hxy⟩ :=
    (extend (A n) (stages n).property).choose_spec.2.2 B hB ⟨x₀, hx₀B⟩
  have hmem {w : X} (hw : w ∈ evaluateOn (A n) ⁻¹' B) : q w ∈ Subtype.val ⁻¹' W := by
    apply hIV
    intro i hi
    exact mem_iInter.mp (hBW hw) ⟨i, hi⟩
  have hfK : f ∈ closure S := subset_closure (mem_iUnion.mpr ⟨n + 1, hf⟩)
  have h := hUosc ⟨f, hfK⟩ (q x) (hmem hx) (q y) (hmem hy)
  rw [hFq, hFq] at h
  exact (not_lt_of_ge h) hxy

end OMA.S_mo_211099

open OMA.S_mo_211099

theorem OMA.solution : type_of% @OMA.S_mo_211099.main := by
  classical
  intro G X _ _ _ _ _ _ hmin hwap x y hxy p hp hpeq
  let : Nonempty X := ⟨x⟩
  obtain ⟨f, hfx, hfy, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton : IsClosed ({x} : Set X))
    (isClosed_singleton : IsClosed ({y} : Set X)) (disjoint_singleton.mpr hxy)
  have hx₀ : f x = 0 := hfx (mem_singleton x)
  have hy₁ : f y = 1 := hfy (mem_singleton y)
  let E := envelopingSemigroup G X
  let K := (fun q : X → X => (f : X → ℝ) ∘ q) '' E
  have hK : IsCompact K :=
    isClosed_closure.isCompact.image (continuous_pi fun z => f.continuous.comp (continuous_apply z))
  have hc : ∀ k ∈ K, Continuous k := by
    rintro _ ⟨q, hq, rfl⟩
    exact f.continuous.comp (hwap q hq)
  obtain ⟨U, hUo, hUn, hU⟩ := smallOscillation hK hc (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (hmin (p x)).exists_mem_open hUo hUn
  let V := (fun q : X → X => g • q x) ⁻¹' U ∩ (fun q : X → X => g • q y) ⁻¹' U
  have hVo : IsOpen V := (hUo.preimage ((continuous_const_smul g).comp (continuous_apply x))).inter
    (hUo.preimage ((continuous_const_smul g).comp (continuous_apply y)))
  have hpV : p ∈ V := by
    refine ⟨hg, ?_⟩
    change g • p y ∈ U
    rwa [← hpeq]
  obtain ⟨_, ha, ⟨a, rfl⟩⟩ := (mem_closure_iff.mp hp) V hVo hpV
  let b := g * a
  have hbx : b • x ∈ U := by
    change (g * a) • x ∈ U
    rw [mul_smul]
    exact ha.1
  have hby : b • y ∈ U := by
    change (g * a) • y ∈ U
    rw [mul_smul]
    exact ha.2
  have htrans : (fun z : X => f (b⁻¹ • z)) ∈ K :=
    ⟨fun z => b⁻¹ • z, subset_closure (mem_range_self b⁻¹), rfl⟩
  have hdist := hU _ htrans _ hbx _ hby
  simp only [inv_smul_smul, hx₀, hy₁, Real.dist_eq] at hdist
  norm_num at hdist
