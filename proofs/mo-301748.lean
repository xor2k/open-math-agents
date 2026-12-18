import OMAStatements.S_mo_301748

open Set OMA.S_mo_301748

namespace OMA.Counter301748

private def disks (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    VectorBornology E where
  bounded := NormBounded
  singleton v := ⟨‖v‖, by rintro _ rfl; exact le_rfl⟩
  mono h := fun ⟨R, hR⟩ => ⟨R, fun x hx => hR x (h hx)⟩
  union := fun ⟨R, hR⟩ ⟨S, hS⟩ =>
    ⟨max R S, fun x hx => hx.elim
      (fun h => (hR x h).trans (le_max_left _ _))
      (fun h => (hS x h).trans (le_max_right _ _))⟩
  smul r := fun ⟨R, hR⟩ =>
    ⟨‖r‖ * R, by
      rintro _ ⟨x, hx, rfl⟩
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg r)⟩
  disk := fun ⟨R, hR⟩ =>
    ⟨Metric.closedBall 0 R,
      fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using hR x hx,
      ⟨R, fun x hx => by rwa [Metric.mem_closedBall, dist_zero_right] at hx⟩,
      convex_closedBall 0 R, balanced_closedBall_zero⟩

private lemma present {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : (disks E).bounded s) : DiskPresentation (disks E) E s := by
  refine ⟨LinearMap.id, Function.injective_id, ?_, s, hs, by simp⟩
  intro t ht
  simpa [disks] using ht

private abbrev FinSeqR := ℕ →₀ ℝ
private abbrev W := lp (fun _ : ℕ => ℝ) ⊤

private noncomputable def incl : FinSeqR →ₗ[ℝ] W where
  toFun x := ⟨fun n => x n, Memℓp.of_exponent_ge (memℓp_zero x.hasFiniteSupport) le_top⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma incl_inj : Function.Injective incl := by
  intro x y h
  exact Finsupp.ext fun n => congrArg (fun w : W => w n) h

private lemma finite_of_embedding {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : E →ₗ[ℝ] FinSeqR) (hk : Function.Injective k) :
    FiniteDimensional ℝ E := by
  let P (s : Finset ℕ) : Submodule ℝ E :=
    { carrier := {x | ∀ n ∉ s, k x n = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy n hn
        simp [map_add, hx n hn, hy n hn]
      smul_mem' := by
        intro r x hx n hn
        simp [hx n hn] }
  have fin (s : Finset ℕ) : FiniteDimensional ℝ (P s) := by
    let f : P s →ₗ[ℝ] (s → ℝ) :=
      { toFun := fun x n => k x.val n.val
        map_add' := by intro x y; funext n; simp
        map_smul' := by intro r x; funext n; simp }
    apply FiniteDimensional.of_injective f
    intro x y h
    apply Subtype.ext
    apply hk
    ext n
    by_cases hn : n ∈ s
    · exact congrFun h ⟨n, hn⟩
    · exact (x.property n hn).trans (y.property n hn).symm
  have closed (s : Finset ℕ) : IsClosed (P s : Set E) := by
    have := fin s
    exact (P s).closed_of_finiteDimensional
  have cover : (⋃ s, (P s : Set E)) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨(k x).support, fun n hn => by simpa using hn⟩
  obtain ⟨s, hs⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  have htop := (P s).eq_top_of_nonempty_interior' hs
  have := fin s
  exact FiniteDimensional.of_injective
    (LinearMap.id.codRestrict (P s) (by intro x; rw [htop]; trivial))
    (fun _ _ h => congrArg Subtype.val h)

private abbrev U := (univ : Set (Fin 0 → ℝ))
private def pt : U := ⟨Fin.elim0, trivial⟩

private noncomputable def oneFn : ScalarSmooth U :=
  ⟨fun _ => 1, by
    change ContDiffOn ℝ ⊤ (zeroExtend (U := U) (fun _ => 1)) U
    exact (contDiffOn_const (c := (1 : ℝ))).congr fun x hx => by simp [zeroExtend, hx]⟩

private noncomputable def ev : ScalarSmooth U →ₗ[ℝ] ℝ where
  toFun x := x.val pt
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma scalar_eq (x : ScalarSmooth U) : x = ev x • oneFn := by
  apply Subtype.ext
  funext y
  change x.val y = x.val pt * 1
  rw [mul_one, Subsingleton.elim y pt]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private abbrev Z (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ↥(VectorSmooth U (disks V))

private noncomputable def value : Z V →ₗ[ℝ] V where
  toFun x := x.val pt
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma value_inj : Function.Injective (value (V := V)) := by
  intro x y h
  apply Subtype.ext
  funext u
  rw [Subsingleton.elim u pt]
  exact h

private lemma constant_mem (v : V) : (fun _ : U => v) ∈ VectorSmooth U (disks V) := by
  apply Submodule.subset_span
  intro x
  refine ⟨univ, isOpen_univ, trivial, V, inferInstance, inferInstance,
    LinearMap.id, fun _ => v, ?_, contDiffOn_const, fun _ _ => rfl⟩
  intro s hs
  simpa [disks] using hs

private lemma eval_bounded {A : VectorBornology (ScalarSmooth U)}
    {C : VectorBornology (Z V)} (hc : Complete C)
    (i : ScalarSmooth U →ₗ[ℝ] V →ₗ[ℝ] Z V) (hi : BoundedBilinear A (disks V) C i)
    {v : V} (hv : i oneFn v ≠ 0) {s : Set (ScalarSmooth U)} (hs : A.bounded s) :
    ∃ R : ℝ, ∀ x ∈ s, ‖ev x‖ ≤ R := by
  obtain ⟨E, _, _, _, k, hk, _, t, ⟨R, hR⟩, hsub⟩ :=
    hc _ (hi _ _ (A.union (A.singleton oneFn) hs) ((disks V).singleton v))
  obtain ⟨e, _, he⟩ := hsub (show i oneFn v ∈ _ from
    ⟨oneFn, Or.inl rfl, v, rfl, rfl⟩)
  have he0 : e ≠ 0 := by
    intro h
    exact hv (he.symm.trans (h ▸ map_zero k : k e = 0))
  refine ⟨R / ‖e‖, fun x hx => ?_⟩
  obtain ⟨y, hy, hyk⟩ := hsub (show i x v ∈ _ from ⟨x, Or.inr hx, v, rfl, rfl⟩)
  have heq : ev x • e = y := by
    apply hk
    rw [map_smul, he, hyk, ← LinearMap.smul_apply, ← map_smul i, ← scalar_eq]
  apply (le_div_iff₀ (norm_pos_iff.mpr he0)).mpr
  rw [← norm_smul, heq]
  exact hR y hy

private lemma impossible [Nontrivial V] (q : V →ₗ[ℝ] FinSeqR) (hq : Function.Injective q)
    (hinf : ¬ FiniteDimensional ℝ V) (f : V →ₗ[ℝ] W)
    (hf : Function.Injective f) (hnorm : ∀ v, ‖f v‖ = ‖v‖)
    (A : VectorBornology (ScalarSmooth U)) (C : VectorBornology (Z V))
    (h : IsCompletedTensor A (disks V) C) : False := by
  obtain ⟨hc, i, hi, hu⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, i oneFn v ≠ 0 := by
    by_contra! hzero
    have izero (x : ScalarSmooth U) (v : V) : i x v = 0 := by
      rw [scalar_eq x, map_smul, LinearMap.smul_apply, hzero v, smul_zero]
    have hid : (LinearMap.id : Z V →ₗ[ℝ] Z V) = 0 := by
      apply (hu _ C hc i hi).unique
      · exact ⟨fun s hs => by simpa using hs, fun _ _ => rfl⟩
      · refine ⟨fun s _ => C.mono ?_ (C.singleton 0), fun x v => (izero x v).symm⟩
        rintro _ ⟨z, _, rfl⟩
        rfl
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (congrArg value (LinearMap.congr_fun hid ⟨_, constant_mem v⟩))
  let b := ev.smulRight f
  have hb : BoundedBilinear A (disks V) (disks W) b := by
    intro s t hs ht
    obtain ⟨R, hR⟩ := eval_bounded hc i hi hv hs
    obtain ⟨S, hS⟩ := ht
    refine ⟨max R 0 * S, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change ‖ev x • f y‖ ≤ _
    rw [norm_smul, hnorm]
    exact mul_le_mul ((hR x hx).trans (le_max_left _ _)) (hS y hy)
      (norm_nonneg y) (le_max_right _ _)
  have hw : Complete (disks W) :=
    fun _ hs => ⟨W, inferInstance, inferInstance, inferInstance, present hs⟩
  obtain ⟨g, ⟨_, hg⟩, _⟩ := hu W (disks W) hw b hb
  let j := i oneFn
  have hj : Function.Injective j := by
    have eq (y : V) : g (j y) = f y :=
      (hg oneFn y).trans (one_smul ℝ (f y))
    intro x y hxy
    apply hf
    rw [← eq x, ← eq y, hxy]
  have hball : (disks V).bounded (Metric.ball 0 1) :=
    ⟨1, fun x hx => le_of_lt (by rwa [Metric.mem_ball, dist_zero_right] at hx)⟩
  obtain ⟨E, _, _, _, k, hk, _, t, _, hsub⟩ :=
    hc _ (hi _ _ (A.singleton oneFn) hball)
  have hfin : FiniteDimensional ℝ E :=
    finite_of_embedding (q.comp (value.comp k)) (hq.comp (value_inj.comp hk))
  have hr : (LinearMap.range k).comap j = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    have sub : Metric.ball (0 : V) 1 ⊆ ((LinearMap.range k).comap j : Set V) := by
      intro y hy
      obtain ⟨e, _, he⟩ := hsub (show j y ∈ _ from ⟨oneFn, rfl, y, hy, rfl⟩)
      exact ⟨e, he⟩
    exact ⟨0, interior_maximal sub Metric.isOpen_ball (Metric.mem_ball_self one_pos)⟩
  have hmem (x : V) : j x ∈ LinearMap.range k := by
    change x ∈ (LinearMap.range k).comap j
    rw [hr]
    trivial
  apply hinf
  have : FiniteDimensional ℝ (LinearMap.range k) := Module.Finite.range k
  let d : V →ₗ[ℝ] LinearMap.range k := LinearMap.codRestrict (LinearMap.range k) j hmem
  have hd : Function.Injective d := fun _ _ hxy => hj (congrArg Subtype.val hxy)
  exact FiniteDimensional.of_injective (V₂ := ↥(LinearMap.range k)) (f := d) hd

end OMA.Counter301748

open OMA.Counter301748

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301748.main) := by
  intro h
  letI := NormedAddCommGroup.induced FinSeqR W incl incl_inj
  letI := NormedSpace.induced ℝ FinSeqR W incl
  have hs : Separated (disks FinSeqR) :=
    fun _ ht => ⟨FinSeqR, inferInstance, inferInstance, present ht⟩
  obtain ⟨A, C, ht⟩ := h 0 U isOpen_univ FinSeqR (disks FinSeqR) hs
  refine impossible LinearMap.id Function.injective_id ?_ incl incl_inj (fun _ => rfl) A C ht
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite
    (fun n : ℕ => Finsupp.single n (1 : ℝ)) (Finsupp.linearIndependent_single_one ℝ ℕ)
