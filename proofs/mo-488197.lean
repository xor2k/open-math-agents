import OMAStatements.S_mo_488197

/-!
# Interchanging limits

Proof that every double-limit continuous subset `Y ⊆ (ℕ → Bool)` is countable
(and hence no nonempty perfect such set exists).
-/

namespace OMA.S_mo_488197_Proof

open Filter Topology OMA.S_mo_488197

/-- Canonical extension of a binary sequence `z : ℕ → Bool` to `Ultrafilter ℕ`. -/
private noncomputable def uext (z : ℕ → Bool) (𝒰 : Ultrafilter ℕ) : Bool :=
  @decide ({n | z n = true} ∈ 𝒰) (Classical.propDecidable _)

private lemma uext_eq_iff (z : ℕ → Bool) (𝒰 : Ultrafilter ℕ) (b : Bool) :
    uext z 𝒰 = b ↔ {n | z n = b} ∈ 𝒰 := by
  cases b
  · have hcompl : {n | z n = true}ᶜ = {n | z n = false} := by
      ext n
      simp
    simp only [uext, decide_eq_false_iff_not, ← Ultrafilter.compl_mem_iff_notMem, hcompl]
  · simp [uext]

private lemma uext_pure (z : ℕ → Bool) (k : ℕ) : uext z (pure k) = z k := by
  rw [uext_eq_iff]
  change {n | z n = z k} ∈ (pure k : Filter ℕ)
  simp

/-- Restriction map from `Ultrafilter ℕ → Bool` to `ℕ → Bool` along principal ultrafilters. -/
private def proj (F : Ultrafilter ℕ → Bool) (n : ℕ) : Bool := F (pure n)

private structure Stage (Y : Set (ℕ → Bool)) (z : ℕ → Bool) (𝒰 : Ultrafilter ℕ) (u v : Bool)
    (n : ℕ) where
  y : Fin n → (ℕ → Bool)
  x : Fin n → ℕ
  hy : ∀ i, y i ∈ Y
  hx : ∀ i, z (x i) = u
  hB : ∀ i, {k | y i k = v} ∈ 𝒰
  h_lt : ∀ i j : Fin n, i < j → y j (x i) = u
  h_le : ∀ i j : Fin n, i ≤ j → y i (x j) = v

private lemma mem_closure_uext_eq {Y : Set (ℕ → Bool)} (hY : DoubleLimitContinuous Y)
    {F : Ultrafilter ℕ → Bool} (hF : F ∈ closure (uext '' Y)) (𝒰 : Ultrafilter ℕ) :
    F 𝒰 = uext (proj F) 𝒰 := by
  by_contra hneq
  set z : ℕ → Bool := proj F
  set u : Bool := uext z 𝒰
  set v : Bool := F 𝒰
  have huv : v ≠ u := hneq
  have hA : {k | z k = u} ∈ (𝒰 : Filter ℕ) := by
    rw [Ultrafilter.mem_coe, ← uext_eq_iff]
  let step : ∀ n, Stage Y z 𝒰 u v n → Stage Y z 𝒰 u v (n + 1) := fun n s => by
    let W : Set (Ultrafilter ℕ → Bool) :=
      {g | g 𝒰 = v} ∩ ⋂ i : Fin n, {g | g (pure (s.x i)) = u}
    have hW_open : IsOpen W := by
      refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun i => ?_)
      · exact (isOpen_discrete ({v} : Set Bool)).preimage
          (continuous_apply (𝒰 : Ultrafilter ℕ) : Continuous fun g : Ultrafilter ℕ → Bool => g 𝒰)
      · exact (isOpen_discrete ({u} : Set Bool)).preimage
          (continuous_apply (pure (s.x i)) :
            Continuous fun g : Ultrafilter ℕ → Bool => g (pure (s.x i)))
    have hF_W : F ∈ W := by
      refine ⟨rfl, Set.mem_iInter.2 fun i => ?_⟩
      exact s.hx i
    have hW_inter := (mem_closure_iff.mp hF) W hW_open hF_W
    have h_exists_y : ∃ y_new ∈ Y, uext y_new ∈ W := by
      rcases hW_inter with ⟨g, hgW, y_new, hyY, rfl⟩
      exact ⟨y_new, hyY, hgW⟩
    let y_new : ℕ → Bool := Classical.choose h_exists_y
    have hy_new_spec : y_new ∈ Y ∧ uext y_new ∈ W := Classical.choose_spec h_exists_y
    have hy_new_Y : y_new ∈ Y := hy_new_spec.1
    have hy_new_W : uext y_new ∈ W := hy_new_spec.2
    have hB_new : {k | y_new k = v} ∈ (𝒰 : Filter ℕ) := by
      rw [Ultrafilter.mem_coe, ← uext_eq_iff]
      exact hy_new_W.1
    have hy_new_prev : ∀ i : Fin n, y_new (s.x i) = u := by
      intro i
      have hi := Set.mem_iInter.1 hy_new_W.2 i
      simpa [uext_pure] using hi
    let S : Set ℕ := {k | z k = u} ∩ {k | y_new k = v} ∩ ⋂ i : Fin n, {k | s.y i k = v}
    have hS_mem : S ∈ (𝒰 : Filter ℕ) := by
      refine Filter.inter_mem (Filter.inter_mem hA hB_new) ?_
      rw [Filter.iInter_mem]
      intro i
      exact s.hB i
    have hS_ne : S.Nonempty := Filter.nonempty_of_mem hS_mem
    let x_new : ℕ := Classical.choose hS_ne
    have hx_new_spec : x_new ∈ S := Classical.choose_spec hS_ne
    have hx_new_z : z x_new = u := hx_new_spec.1.1
    have hx_new_y_new : y_new x_new = v := hx_new_spec.1.2
    have hx_new_prev : ∀ i : Fin n, s.y i x_new = v := fun i =>
      Set.mem_iInter.1 hx_new_spec.2 i
    refine
      { y := Fin.snoc s.y y_new
        x := Fin.snoc s.x x_new
        hy := ?_
        hx := ?_
        hB := ?_
        h_lt := ?_
        h_le := ?_ }
    · refine Fin.lastCases ?_ ?_
      · simpa using hy_new_Y
      · intro i
        simpa using s.hy i
    · refine Fin.lastCases ?_ ?_
      · simpa using hx_new_z
      · intro i
        simpa using s.hx i
    · refine Fin.lastCases ?_ ?_
      · simpa using hB_new
      · intro i
        simpa using s.hB i
    · intro i j hij
      refine Fin.lastCases ?_ ?_ j hij
      · intro hi_lt
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hi_lt)
        simpa using hy_new_prev i'
      · intro j' hij'
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2
          (ne_of_lt (lt_trans hij' (Fin.castSucc_lt_last j')))
        have hlt : i' < j' := Fin.castSucc_lt_castSucc_iff.1 hij'
        simpa using s.h_lt i' j' hlt
    · intro i j hij
      refine Fin.lastCases ?_ ?_ j hij
      · intro _
        refine Fin.lastCases ?_ ?_ i
        · simpa using hx_new_y_new
        · intro i'
          simpa using hx_new_prev i'
      · intro j' hij'
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2
          (ne_of_lt (lt_of_le_of_lt hij' (Fin.castSucc_lt_last j')))
        have hle : i' ≤ j' := Fin.castSucc_le_castSucc_iff.1 hij'
        simpa using s.h_le i' j' hle
  let stage0 : Stage Y z 𝒰 u v 0 :=
    { y := Fin.elim0
      x := Fin.elim0
      hy := fun i => i.elim0
      hx := fun i => i.elim0
      hB := fun i => i.elim0
      h_lt := fun i => i.elim0
      h_le := fun i => i.elim0 }
  let stages : ∀ n, Stage Y z 𝒰 u v n := Nat.rec stage0 step
  let Y_seq : ℕ → (ℕ → Bool) := fun n => (stages (n + 1)).y (Fin.last n)
  let X_seq : ℕ → ℕ := fun n => (stages (n + 1)).x (Fin.last n)
  have h_stages_y : ∀ m k (h : m < k), (stages k).y ⟨m, h⟩ = Y_seq m := by
    intro m k h
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hm : m = k
      · subst hm
        rfl
      · have hm' : m < k := by omega
        have hcast : (⟨m, h⟩ : Fin (k + 1)) = (⟨m, hm'⟩ : Fin k).castSucc := rfl
        rw [hcast]
        change (step k (stages k)).y (⟨m, hm'⟩ : Fin k).castSucc = Y_seq m
        simp only [step, Fin.snoc_castSucc]
        exact ih hm'
  have h_stages_x : ∀ m k (h : m < k), (stages k).x ⟨m, h⟩ = X_seq m := by
    intro m k h
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hm : m = k
      · subst hm
        rfl
      · have hm' : m < k := by omega
        have hcast : (⟨m, h⟩ : Fin (k + 1)) = (⟨m, hm'⟩ : Fin k).castSucc := rfl
        rw [hcast]
        change (step k (stages k)).x (⟨m, hm'⟩ : Fin k).castSucc = X_seq m
        simp only [step, Fin.snoc_castSucc]
        exact ih hm'
  have hY_mem : ∀ n, Y_seq n ∈ Y := fun n => (stages (n + 1)).hy (Fin.last n)
  have h_lt_seq : ∀ m n, m < n → Y_seq n (X_seq m) = u := by
    intro m n hmn
    have h1 := (stages (n + 1)).h_lt ⟨m, by omega⟩ ⟨n, by omega⟩ (Fin.mk_lt_mk.2 hmn)
    rw [h_stages_y n (n + 1) (by omega), h_stages_x m (n + 1) (by omega)] at h1
    exact h1
  have h_le_seq : ∀ n m, n ≤ m → Y_seq n (X_seq m) = v := by
    intro n m hnm
    have h1 := (stages (m + 1)).h_le ⟨n, by omega⟩ ⟨m, by omega⟩ (Fin.mk_le_mk.2 hnm)
    rw [h_stages_y n (m + 1) (by omega), h_stages_x m (m + 1) (by omega)] at h1
    exact h1
  have h_col : ∀ m, ∀ᶠ n in atTop, Y_seq n (X_seq m) = u := by
    intro m
    refine eventually_atTop.2 ⟨m + 1, fun n hn => h_lt_seq m n (by omega)⟩
  have h_row : ∀ n, ∀ᶠ m in atTop, Y_seq n (X_seq m) = v := by
    intro n
    refine eventually_atTop.2 ⟨n, fun m hm => h_le_seq n m hm⟩
  have huv_eq : u = v :=
    hY X_seq Y_seq (fun _ => u) (fun _ => v) u v hY_mem h_col h_row
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  exact huv huv_eq.symm

private lemma continuous_uext_on_closure {Y : Set (ℕ → Bool)} (hY : DoubleLimitContinuous Y)
    (𝒰 : Ultrafilter ℕ) :
    Continuous (fun z : closure Y => uext z.1 𝒰) := by
  let E : Set (Ultrafilter ℕ → Bool) := closure (uext '' Y)
  have hproj_cont : Continuous proj := continuous_pi fun n => continuous_apply (pure n)
  have hE_compact : IsCompact E := isClosed_closure.isCompact
  have hproj_image : proj '' E = closure Y := by
    apply subset_antisymm
    · rintro z ⟨F, hF, rfl⟩
      have hsub : uext '' Y ⊆ proj ⁻¹' closure Y := by
        rintro _ ⟨y, hy, rfl⟩
        have hpy : proj (uext y) = y := by
          ext n
          exact uext_pure y n
        rw [Set.mem_preimage, hpy]
        exact subset_closure hy
      exact (closure_minimal hsub (isClosed_closure.preimage hproj_cont)) hF
    · refine closure_minimal ?_ (hE_compact.image hproj_cont).isClosed
      intro y hy
      refine ⟨uext y, subset_closure ⟨y, hy, rfl⟩, ?_⟩
      ext n
      exact uext_pure y n
  have h_preimage_closed : ∀ b : Bool, IsClosed {z : closure Y | uext z.1 𝒰 = b} := by
    intro b
    let Eb : Set (Ultrafilter ℕ → Bool) := E ∩ {F | F 𝒰 = b}
    have hEb_closed : IsClosed Eb :=
      isClosed_closure.inter ((isClosed_discrete ({b} : Set Bool)).preimage
        (continuous_apply (𝒰 : Ultrafilter ℕ) : Continuous fun F : Ultrafilter ℕ → Bool => F 𝒰))
    have hSb_closed : IsClosed (proj '' Eb) :=
      (hEb_closed.isCompact.image hproj_cont).isClosed
    have h_eq : {z : closure Y | uext z.1 𝒰 = b} = Subtype.val ⁻¹' (proj '' Eb) := by
      ext z
      constructor
      · intro hz
        have hz_mem : z.1 ∈ proj '' E := hproj_image.symm ▸ z.2
        rcases hz_mem with ⟨F, hF, hFz⟩
        refine ⟨F, ⟨hF, ?_⟩, hFz⟩
        change F 𝒰 = b
        rw [mem_closure_uext_eq hY hF 𝒰, hFz]
        exact hz
      · rintro ⟨F, ⟨hF, hFb⟩, hFz⟩
        change uext z.1 𝒰 = b
        rw [← hFz, ← mem_closure_uext_eq hY hF 𝒰]
        exact hFb
    rw [h_eq]
    exact hSb_closed.preimage continuous_subtype_val
  rw [continuous_discrete_rng]
  intro b
  have h_compl : (fun z : closure Y => uext z.1 𝒰) ⁻¹' {b} =
      ({z : closure Y | uext z.1 𝒰 = !b})ᶜ := by
    ext z
    cases b <;> simp
  rw [h_compl]
  exact (h_preimage_closed (!b)).isOpen_compl

private lemma countable_continuousMap_bool (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] : Countable C(X, Bool) := by
  obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable B := hB_cnt.to_subtype
  have h_rep : ∀ f : C(X, Bool), ∃ s : Finset B,
      f ⁻¹' {true} = ⋃ V ∈ s, (V : Set X) := by
    intro f
    have hU_open : IsOpen (f ⁻¹' {true}) := (isOpen_discrete {true}).preimage f.continuous
    have hU_closed : IsClosed (f ⁻¹' {true}) := (isClosed_discrete {true}).preimage f.continuous
    have hU_compact : IsCompact (f ⁻¹' {true}) := hU_closed.isCompact
    let I := {V : B // (V : Set X) ⊆ f ⁻¹' {true}}
    have hcover : f ⁻¹' {true} ⊆ ⋃ i : I, (i.1 : Set X) := by
      intro x hx
      obtain ⟨V, hVB, hxV, hVU⟩ := hB_basis.exists_subset_of_mem_open hx hU_open
      exact Set.mem_iUnion.2 ⟨⟨⟨V, hVB⟩, hVU⟩, hxV⟩
    obtain ⟨t, ht⟩ := hU_compact.elim_finite_subcover (fun i : I => (i.1 : Set X))
      (fun i => hB_basis.isOpen i.1.2) hcover
    refine ⟨t.image Subtype.val, subset_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact Set.mem_iUnion₂.2 ⟨i.1, Finset.mem_image_of_mem _ hi, hxi⟩
    · intro x hx
      obtain ⟨V, hVs, hxV⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hVs
      exact i.2 hxV
  let φ : C(X, Bool) → Finset B := fun f => Classical.choose (h_rep f)
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    have hf := Classical.choose_spec (h_rep f)
    have hg := Classical.choose_spec (h_rep g)
    dsimp only [φ] at hfg
    rw [hfg] at hf
    have hpre : f ⁻¹' {true} = g ⁻¹' {true} := hf.trans hg.symm
    ext x
    have hx : f x = true ↔ g x = true := by
      have hmem : x ∈ f ⁻¹' {true} ↔ x ∈ g ⁻¹' {true} := by rw [hpre]
      simpa using hmem
    cases hfx : f x <;> cases hgx : g x
    · rfl
    · exfalso
      exact Bool.false_ne_true (hfx ▸ hx.2 hgx)
    · exfalso
      exact Bool.false_ne_true (hgx ▸ hx.1 hfx)
    · rfl
  exact hφ_inj.countable

private lemma secondCountable_of_countable_compact_t2 (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Countable X] : SecondCountableTopology X := by
  classical
  let P := {p : X × X // p.1 ≠ p.2}
  have : Countable P := Subtype.countable
  have hsep : ∀ p : P, ∃ UV : Set X × Set X,
      IsOpen UV.1 ∧ IsOpen UV.2 ∧ p.1.1 ∈ UV.1 ∧ p.1.2 ∈ UV.2 ∧ Disjoint UV.1 UV.2 := by
    intro p
    obtain ⟨U, V, hU, hV, hp1, hp2, hUV⟩ := t2_separation p.2
    exact ⟨⟨U, V⟩, hU, hV, hp1, hp2, hUV⟩
  let U : P → Set X := fun p => (Classical.choose (hsep p)).1
  let V : P → Set X := fun p => (Classical.choose (hsep p)).2
  have hU_open : ∀ p, IsOpen (U p) := fun p => (Classical.choose_spec (hsep p)).1
  have hV_open : ∀ p, IsOpen (V p) := fun p => (Classical.choose_spec (hsep p)).2.1
  have hp1 : ∀ p, p.1.1 ∈ U p := fun p => (Classical.choose_spec (hsep p)).2.2.1
  have hp2 : ∀ p, p.1.2 ∈ V p := fun p => (Classical.choose_spec (hsep p)).2.2.2.1
  have hdisj : ∀ p, Disjoint (U p) (V p) := fun p => (Classical.choose_spec (hsep p)).2.2.2.2
  let B : Set (Set X) := Set.range (fun s : Finset P => ⋂ p ∈ s, U p)
  have hB_cnt : B.Countable := Set.countable_range _
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact isOpen_biInter_finset fun p _ => hU_open p
    · intro a O haO hO_open
      have hF_compact : IsCompact Oᶜ := hO_open.isClosed_compl.isCompact
      let F := {y : X // y ∈ Oᶜ}
      have h_ne : ∀ y : F, a ≠ y.1 := fun y hay => y.2 (hay ▸ haO)
      have hcover : Oᶜ ⊆ ⋃ y : F, V ⟨(a, y.1), h_ne y⟩ := by
        intro y hy
        exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hp2 ⟨(a, y), h_ne ⟨y, hy⟩⟩⟩
      obtain ⟨t, ht⟩ := hF_compact.elim_finite_subcover (fun y : F => V ⟨(a, y.1), h_ne y⟩)
        (fun y => hV_open _) hcover
      let f : F → P := fun y => ⟨(a, y.1), h_ne y⟩
      refine ⟨⋂ p ∈ t.image f, U p, ⟨t.image f, rfl⟩, ?_, ?_⟩
      · refine Set.mem_iInter₂.2 fun p hp => ?_
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hp
        exact hp1 _
      · intro z hz
        by_contra hzO
        obtain ⟨y, hy, hzV⟩ := Set.mem_iUnion₂.1 (ht hzO)
        have hp_mem : f y ∈ t.image f := Finset.mem_image_of_mem f hy
        have hzU : z ∈ U (f y) := Set.mem_iInter₂.1 hz (f y) hp_mem
        exact (hdisj _).le_bot ⟨hzU, hzV⟩
  exact hB_basis.secondCountableTopology hB_cnt

private lemma countable_of_doubleLimitContinuous (Y : Set (ℕ → Bool))
    (hY : DoubleLimitContinuous Y) : Y.Countable := by
  let K := closure Y
  have : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let Φ : ℕ → (K → Bool) := fun k z => z.1 k
  let L : Set (K → Bool) := closure (Set.range Φ)
  have : CompactSpace L := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hg_cont : ∀ g : L, Continuous g.1 := by
    intro g
    have h_ne : (Filter.comap Φ (nhds g.1)).NeBot := by
      rw [Filter.comap_neBot_iff]
      intro t ht
      obtain ⟨_, hxt, k, rfl⟩ := (mem_closure_iff_nhds.1 g.2) t ht
      exact ⟨k, hxt⟩
    let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (Filter.comap Φ (nhds g.1))
    have h_tendsto : Filter.Tendsto Φ 𝒰 (nhds g.1) :=
      Filter.tendsto_iff_comap.2 (Ultrafilter.of_le _)
    have h_eq : g.1 = fun z : K => uext z.1 𝒰 := by
      ext z
      have hz_tendsto : Filter.Tendsto (fun k => z.1 k) 𝒰 (nhds (g.1 z)) :=
        (continuous_apply z).continuousAt.tendsto.comp h_tendsto
      have hz_mem : {k | z.1 k = g.1 z} ∈ (𝒰 : Filter ℕ) :=
        hz_tendsto (isOpen_discrete {g.1 z} |>.mem_nhds rfl)
      exact (uext_eq_iff z.1 𝒰 (g.1 z)).2 hz_mem |>.symm
    rw [h_eq]
    exact continuous_uext_on_closure hY 𝒰
  let toCont : L → C(K, Bool) := fun g => ⟨g.1, hg_cont g⟩
  have htoCont_inj : Function.Injective toCont := fun g₁ g₂ h => by
    ext z
    exact congrFun (congrArg DFunLike.coe h) z
  have : Countable C(K, Bool) := countable_continuousMap_bool K
  have : Countable L := htoCont_inj.countable
  have : SecondCountableTopology L := secondCountable_of_countable_compact_t2 L
  have : Countable C(L, Bool) := countable_continuousMap_bool L
  let ev : K → C(L, Bool) := fun z =>
    ⟨fun g => g.1 z, (continuous_apply z).comp continuous_subtype_val⟩
  have hev_inj : Function.Injective ev := by
    intro z₁ z₂ h
    ext k
    have hg : (⟨Φ k, subset_closure ⟨k, rfl⟩⟩ : L).1 z₁ =
        (⟨Φ k, subset_closure ⟨k, rfl⟩⟩ : L).1 z₂ :=
      congrFun (congrArg DFunLike.coe h) ⟨Φ k, subset_closure ⟨k, rfl⟩⟩
    exact hg
  have : Countable K := hev_inj.countable
  exact (Set.countable_coe_iff.1 this).mono subset_closure

private lemma not_exists_perfect_doubleLimitContinuous :
    ¬ ∃ Y : Set (ℕ → Bool), Perfect Y ∧ Y.Nonempty ∧ DoubleLimitContinuous Y := by
  rintro ⟨Y, hP, hne, hDLC⟩
  have hcnt : Y.Countable := countable_of_doubleLimitContinuous Y hDLC
  have : Countable Y := hcnt.to_subtype
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hP.closed.isCompact
  have : BaireSpace Y := BaireSpace.of_t2Space_locallyCompactSpace
  have hU_open : ∀ y : Y, IsOpen ({y}ᶜ : Set Y) := fun _ => isClosed_singleton.isOpen_compl
  have hU_dense : ∀ y : Y, Dense ({y}ᶜ : Set Y) := by
    intro y
    rw [dense_iff_inter_open]
    intro V hV_open ⟨z, hzV⟩
    by_cases hzy : z = y
    · subst hzy
      rw [isOpen_induced_iff] at hV_open
      obtain ⟨W, hW_open, rfl⟩ := hV_open
      obtain ⟨w, ⟨hwW, hwY⟩, hwy⟩ := (accPt_iff_nhds.1 (hP.acc z.1 z.2)) W (hW_open.mem_nhds hzV)
      exact ⟨⟨w, hwY⟩, hwW, fun h => hwy (congrArg Subtype.val h)⟩
    · exact ⟨z, hzV, hzy⟩
  have h_inter_dense : Dense (⋂ y : Y, ({y}ᶜ : Set Y)) :=
    dense_iInter_of_isOpen hU_open hU_dense
  have h_inter_empty : (⋂ y : Y, ({y}ᶜ : Set Y)) = ∅ := by
    ext z
    simp
  rw [h_inter_empty] at h_inter_dense
  obtain ⟨y₀, hy₀⟩ := hne
  have hmem : (⟨y₀, hy₀⟩ : Y) ∈ closure (∅ : Set Y) := h_inter_dense ⟨y₀, hy₀⟩
  simp at hmem

end OMA.S_mo_488197_Proof

theorem OMA.solution : type_of% @OMA.S_mo_488197.main :=
  ⟨OMA.S_mo_488197_Proof.countable_of_doubleLimitContinuous,
    OMA.S_mo_488197_Proof.not_exists_perfect_doubleLimitContinuous⟩
