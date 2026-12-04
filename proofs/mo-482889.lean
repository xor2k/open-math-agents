import OMAStatements.S_mo_482889
open OMA.S_mo_482889
open scoped TensorProduct InnerProductSpace
open UniformSpace
open scoped ENNReal

section

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

noncomputable def OMA.graphLp (A : E →ₗ.[𝕜] E) : Submodule 𝕜 (WithLp 2 (E × E)) :=
  A.graph.comap (WithLp.linearEquiv 2 𝕜 (E × E)).toLinearMap

lemma OMA.graphLp_test (A : E →ₗ.[𝕜] E)
    {q : WithLp 2 (E × E)} (hq : q ∈ (OMA.graphLp A)ᗮ) (x : A.domain) :
    ⟪(x : E), q.ofLp.1⟫_𝕜 + ⟪A x, q.ofLp.2⟫_𝕜 = 0 := by
  have hx : WithLp.toLp 2 ((x : E), A x) ∈ OMA.graphLp A := A.mem_graph x
  simpa only [WithLp.prod_inner_apply] using
    (Submodule.mem_orthogonal _ _).mp hq _ hx

lemma OMA.graphLp_dense [CompleteSpace E] (A : E →ₗ.[𝕜] E) (hA : A.IsClosed) :
    DenseRange (fun q : ↥((OMA.graphLp A)ᗮ) => (q : WithLp 2 (E × E)).ofLp.2) := by
  let G := OMA.graphLp A
  let snd : WithLp 2 (E × E) →ₗ[𝕜] E :=
    (LinearMap.snd 𝕜 E E).comp (WithLp.linearEquiv 2 𝕜 (E × E)).toLinearMap
  let S := Gᗮ.map snd
  change Dense (Set.range fun q : ↥(Gᗮ) => snd q)
  have he : (Set.range fun q : ↥(Gᗮ) => snd q) = (S : Set E) := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact Submodule.mem_map_of_mem q.property
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  rw [he, Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure]
  have hG : IsClosed (G : Set (WithLp 2 (E × E))) :=
    (show IsClosed (A.graph : Set (E × E)) from hA).preimage
      (WithLp.prod_continuous_ofLp 2 E E)
  have hbot : Sᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    have hg : WithLp.toLp 2 ((0 : E), w) ∈ Gᗮᗮ := by
      apply (Submodule.mem_orthogonal _ _).mpr
      intro q hq
      have hq' : snd q ∈ S := Submodule.mem_map_of_mem hq
      have hz : ⟪q.ofLp.2, w⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal _ _).mp hw (snd q) hq'
      simpa [WithLp.prod_inner_apply] using hz
    rw [Submodule.orthogonal_orthogonal_eq_closure] at hg
    have hg' : WithLp.toLp 2 ((0 : E), w) ∈ G :=
      hG.closure_subset hg
    have hm : ((0 : E), w) ∈ A.graph := hg'
    obtain ⟨y, hy, hy'⟩ := (A.mem_graph_iff).mp hm
    have hy0 : y = 0 := Subtype.ext hy
    simpa [hy0] using hy'.symm
  rw [hbot]
  simp

lemma OMA.inner_pure (a u : E) (b v : F) :
    ⟪pureTensor (𝕜 := 𝕜) a b, pureTensor (𝕜 := 𝕜) u v⟫_𝕜 = ⟪a,u⟫_𝕜 * ⟪b,v⟫_𝕜 := by
  simp only [pureTensor, Completion.inner_coe, TensorProduct.inner_tmul]

lemma OMA.inner_pair_closure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {s : Set (H × H)} {u v : H}
    (hs : ∀ p ∈ s, ⟪p.1, u⟫_𝕜 + ⟪p.2, v⟫_𝕜 = 0)
    {p : H × H} (hp : p ∈ (Submodule.span 𝕜 s).topologicalClosure) :
    ⟪p.1, u⟫_𝕜 + ⟪p.2, v⟫_𝕜 = 0 := by
  have hc : IsClosed {p : H × H | ⟪p.1, u⟫_𝕜 + ⟪p.2, v⟫_𝕜 = 0} :=
    isClosed_eq ((continuous_fst.inner continuous_const).add
      (continuous_snd.inner continuous_const)) continuous_const
  apply closure_minimal _ hc hp
  intro z hz
  change z ∈ Submodule.span 𝕜 s at hz
  change ⟪z.1, u⟫_𝕜 + ⟪z.2, v⟫_𝕜 = 0
  induction hz using Submodule.span_induction with
  | mem z hz => exact hs z hz
  | zero => simp
  | add x y _ _ hx hy =>
    change ⟪x.1 + y.1, u⟫_𝕜 + ⟪x.2 + y.2, v⟫_𝕜 = 0
    rw [inner_add_left, inner_add_left, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    change ⟪c • x.1, u⟫_𝕜 + ⟪c • x.2, v⟫_𝕜 = 0
    rw [inner_smul_left, inner_smul_left, ← mul_add, hx, mul_zero]

lemma OMA.leftGraph_test (A : E →ₗ.[𝕜] E)
    {q : WithLp 2 (E × E)} (hq : q ∈ (OMA.graphLp A)ᗮ) (v : F)
    {x y : HilbertTensor 𝕜 E F} (h : (x,y) ∈ leftGraph A F) :
    ⟪x, pureTensor q.ofLp.1 v⟫_𝕜 + ⟪y, pureTensor q.ofLp.2 v⟫_𝕜 = 0 := by
  apply OMA.inner_pair_closure (p := (x,y)) _ h
  rintro p ⟨z, w, rfl⟩
  change ⟪pureTensor (𝕜 := 𝕜) (z : E) w, _⟫_𝕜 + ⟪pureTensor (A z) w, _⟫_𝕜 = 0
  rw [OMA.inner_pure, OMA.inner_pure, ← add_mul, OMA.graphLp_test A hq z, zero_mul]

lemma OMA.rightGraph_test (B : F →ₗ.[𝕜] F)
    {q : WithLp 2 (F × F)} (hq : q ∈ (OMA.graphLp B)ᗮ) (u : E)
    {x y : HilbertTensor 𝕜 E F} (h : (x,y) ∈ rightGraph E B) :
    ⟪x, pureTensor u q.ofLp.1⟫_𝕜 + ⟪y, pureTensor u q.ofLp.2⟫_𝕜 = 0 := by
  apply OMA.inner_pair_closure (p := (x,y)) _ h
  rintro p ⟨z, w, rfl⟩
  change ⟪pureTensor (𝕜 := 𝕜) z (w : F), _⟫_𝕜 + ⟪pureTensor z (B w), _⟫_𝕜 = 0
  rw [OMA.inner_pure, OMA.inner_pure, ← mul_add, OMA.graphLp_test B hq w, mul_zero]

lemma OMA.continuous_pure_left (v : F) :
    Continuous (fun u : E => pureTensor (𝕜 := 𝕜) u v) := by
  let L : E →ₗ[𝕜] E ⊗[𝕜] F := (TensorProduct.mk 𝕜 E F).flip v
  let M := L.mkContinuous ‖v‖ (fun u => by
    change ‖u ⊗ₜ[𝕜] v‖ ≤ ‖v‖ * ‖u‖
    rw [TensorProduct.norm_tmul, mul_comm])
  exact (Completion.continuous_coe _).comp M.continuous

lemma OMA.continuous_pure_right (u : E) :
    Continuous (fun v : F => pureTensor (𝕜 := 𝕜) u v) := by
  let L : F →ₗ[𝕜] E ⊗[𝕜] F := TensorProduct.mk 𝕜 E F u
  let M := L.mkContinuous ‖u‖ (fun v => by
    change ‖u ⊗ₜ[𝕜] v‖ ≤ ‖u‖ * ‖v‖
    rw [TensorProduct.norm_tmul])
  exact (Completion.continuous_coe _).comp M.continuous

lemma OMA.tensor_eq_of_tests {I J : Type*} {f : I → E} {g : J → F}
    (hf : DenseRange f) (hg : DenseRange g) {s t : HilbertTensor 𝕜 E F}
    (h : ∀ i j, ⟪s, pureTensor (f i) (g j)⟫_𝕜 = ⟪t, pureTensor (f i) (g j)⟫_𝕜) :
    s = t := by
  let d := s - t
  have hp (u : E) (v : F) : ⟪d, pureTensor u v⟫_𝕜 = 0 := by
    refine hg.induction_on (p := fun v => ⟪d, pureTensor u v⟫_𝕜 = 0) v ?_ ?_
    · exact isClosed_eq (continuous_const.inner (OMA.continuous_pure_right u)) continuous_const
    · intro j
      refine hf.induction_on (p := fun u => ⟪d, pureTensor u (g j)⟫_𝕜 = 0) u ?_ ?_
      · exact isClosed_eq
          (continuous_const.inner (OMA.continuous_pure_left (g j))) continuous_const
      · intro i
        exact (inner_sub_left _ _ _).trans (sub_eq_zero.mpr (h i j))
  have hd : ⟪d, d⟫_𝕜 = 0 := by
    refine Completion.denseRange_coe.induction_on (p := fun z => ⟪d, z⟫_𝕜 = 0) d ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    · intro z
      induction z using TensorProduct.induction_on with
      | zero => rw [Completion.coe_zero, inner_zero_right]
      | tmul u v => exact hp u v
      | add x y hx hy =>
        simp only [Completion.coe_add, inner_add_right, hx, hy, add_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hd)

end

theorem OMA.solution : type_of% @OMA.S_mo_482889.main := by
  intro 𝕜 E F _ _ _ _ _ _ _ A B hA hB x a b ab ba hb hab ha hba
  refine OMA.tensor_eq_of_tests (OMA.graphLp_dense A hA) (OMA.graphLp_dense B hB) ?_
  intro q r
  have h₁ := OMA.rightGraph_test B r.property (q.val.ofLp.1) hb
  have h₂ := OMA.leftGraph_test A q.property (r.val.ofLp.2) hab
  have h₃ := OMA.leftGraph_test A q.property (r.val.ofLp.1) ha
  have h₄ := OMA.rightGraph_test B r.property (q.val.ofLp.2) hba
  linear_combination h₂ - h₁ - h₄ + h₃
