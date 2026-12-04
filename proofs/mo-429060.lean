import OMAStatements.S_mo_429060

open OMA.S_mo_429060

lemma mo429060_closed_gluing {ι X : Type*} {Y : ι → Type*}
    (t : ∀ i, TopologicalSpace (Y i)) (f : ∀ i, Y i → X) (A : Set X) :
    @IsClosed X (⨆ i, TopologicalSpace.coinduced (f i) (t i)) A ↔
      ∀ i, @IsClosed (Y i) (t i) (f i ⁻¹' A) := by
  simp only [← isOpen_compl_iff, isOpen_iSup_iff]
  rfl

lemma mo429060_closed_induced {X Y : Type*} (t : TopologicalSpace Y)
    (f : X → Y) (A : Set X)
    (h : @IsClosed X (TopologicalSpace.induced f t) A) :
    ∃ B : Set Y, @IsClosed Y t B ∧ f ⁻¹' B = A := by
  have ho := h.isOpen_compl
  change ∃ U : Set Y, @IsOpen Y t U ∧ f ⁻¹' U = Aᶜ at ho
  obtain ⟨U, hU, he⟩ := ho
  exact ⟨Uᶜ, hU.isClosed_compl, by rw [Set.preimage_compl, he, compl_compl]⟩

lemma mo429060_simplex_continuous {V : Type*} {K : Complex V} (s : Face K) :
    @Continuous (simplex s) (Point K) (simplexTopology s) (primal K) Subtype.val := by
  apply (@continuous_iff_isClosed _ _ (simplexTopology s) (primal K) _).mpr
  intro A hA
  exact (mo429060_closed_gluing simplexTopology (fun i => (Subtype.val : simplex i → Point K))
    A).mp hA s

lemma mo429060_singleton {V : Type*} {K : Complex V} (s : Face K) (v : s.val) :
    ({v.val} : Finset V) ∈ K.faces :=
  K.hered s.val s.property _ (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr v.property)

lemma mo429060_closed_primal {V : Type*} {K : Complex V} {A : Set (Point K)}
    (hA : @IsClosed _ (dual K) A) : @IsClosed _ (primal K) A := by
  classical
  have hb (i : Face K) :
      @IsClosed (block i) (TopologicalSpace.induced Subtype.val (primal K))
        (Subtype.val ⁻¹' A) :=
    (mo429060_closed_gluing (fun i : Face K => TopologicalSpace.induced
      (Subtype.val : block i → Point K) (primal K)) (fun _ => Subtype.val) A).mp hA i
  apply (mo429060_closed_gluing simplexTopology
    (fun i => (Subtype.val : simplex i → Point K)) A).mpr
  intro s
  let _ : TopologicalSpace (simplex s) := simplexTopology s
  let D (v : s.val) : Set (simplex s) := {x | ∀ w, x.val.val w ≤ x.val.val v.val}
  have hD (v : s.val) : IsClosed (D v) := by
    have hc (w : V) : Continuous (fun x : simplex s => x.val.val w) :=
      (continuous_apply w).comp continuous_induced_dom
    have hEq : D v = ⋂ w : V, {x : simplex s | x.val.val w ≤ x.val.val v.val} := by
      ext x
      simp [D]
    rw [hEq]
    exact isClosed_iInter fun w => isClosed_le (hc w) (hc v.val)
  have he (v : s.val) (x : simplex s) :
      x ∈ D v ↔ x.val ∈ block (⟨{v.val}, mo429060_singleton s v⟩ : Face K) := by
    simp [D, block]
  have hp (v : s.val) : IsClosed ((Subtype.val : simplex s → Point K) ⁻¹' A ∩ D v) := by
    let i : Face K := ⟨{v.val}, mo429060_singleton s v⟩
    obtain ⟨B, hB, hEq⟩ := mo429060_closed_induced (primal K)
      (Subtype.val : block i → Point K) _ (hb i)
    have hset : (Subtype.val : simplex s → Point K) ⁻¹' A ∩ D v =
        (Subtype.val : simplex s → Point K) ⁻¹' B ∩ D v := by
      ext x
      change (x.val ∈ A ∧ x ∈ D v) ↔ (x.val ∈ B ∧ x ∈ D v)
      by_cases hx : x ∈ D v
      · let y : block i := ⟨x.val, (he v x).mp hx⟩
        have hy : x.val ∈ B ↔ x.val ∈ A := Set.ext_iff.mp hEq y
        simp [hx, hy]
      · simp [hx]
    rw [hset]
    exact ((@continuous_iff_isClosed _ _ (simplexTopology s) (primal K) _).mp
      (mo429060_simplex_continuous s) B hB).inter (hD v)
  have hcover : (Subtype.val : simplex s → Point K) ⁻¹' A =
      ⋃ v : s.val, (Subtype.val : simplex s → Point K) ⁻¹' A ∩ D v := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image s.val x.val.val (K.nonempty _ s.property)
      refine ⟨⟨v, hv⟩, hx, ?_⟩
      intro w
      by_cases hw : w ∈ s.val
      · exact hmax w hw
      · rw [x.property w hw]
        exact x.val.property.1 v
    · rintro ⟨v, hx, _⟩
      exact hx
  rw [hcover]
  exact isClosed_iUnion_of_finite hp

theorem OMA.solution : type_of% @OMA.S_mo_429060.main := by
  intro V K
  refine ⟨@Homeomorph.mk (Point K) (Point K) (dual K) (primal K) (Equiv.refl _) ?_ ?_,
    fun _ => rfl⟩
  · apply (@continuous_iff_isClosed _ _ (dual K) (primal K) _).mpr
    intro A hA
    apply (mo429060_closed_gluing (fun i : Face K => TopologicalSpace.induced
      (Subtype.val : block i → Point K) (primal K)) (fun _ => Subtype.val) A).mpr
    intro i
    exact (@continuous_iff_isClosed _ _ (TopologicalSpace.induced Subtype.val (primal K))
      (primal K) _).mp continuous_induced_dom A hA
  · apply (@continuous_iff_isClosed _ _ (primal K) (dual K) _).mpr
    intro A hA
    exact mo429060_closed_primal hA
