import OMAStatements.S_mo_381011

open OMA.S_mo_381011
open Set Topology TopologicalSpace

namespace OMA.MappingSpace381011

universe u v w

section Restrictions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def inclusionMap {s t : Set X} (h : s ⊆ t) : C(↑s, ↑t) :=
  ⟨fun x => ⟨x.1, h x.2⟩, continuous_subtype_val.subtype_mk _⟩

def cut {s t : Set X} (h : s ⊆ t) (f : C(↑t, Y)) : C(↑s, Y) :=
  f.comp (inclusionMap h)

lemma continuous_cut {s t : Set X} (h : s ⊆ t) :
    Continuous (cut h : C(↑t, Y) → C(↑s, Y)) :=
  ContinuousMap.continuous_precomp (inclusionMap h)

def onSet (s : Set X) (f : C(X, Y)) : C(↑s, Y) :=
  ⟨fun x => f x.1, f.continuous.comp continuous_subtype_val⟩

lemma union_ext {s t : Set X} {f g : C(↑(s ∪ t), Y)}
    (hl : cut (Y := Y) (subset_union_left : s ⊆ s ∪ t) f =
      cut subset_union_left g)
    (hr : cut (subset_union_right : t ⊆ s ∪ t) f =
      cut subset_union_right g) : f = g := by
  apply ContinuousMap.ext
  intro x
  rcases x.2 with hx | hx
  · exact congrArg (fun k : C(↑s, Y) => k ⟨x.1, hx⟩) hl
  · exact congrArg (fun k : C(↑t, Y) => k ⟨x.1, hx⟩) hr

end Restrictions

section Pasting

variable {X Y P : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
variable {s t : Set X}

noncomputable def pasteValue (f : P → C(↑s, Y)) (g : P → C(↑t, Y))
    (p : P × ↑(s ∪ t)) : Y := by
  classical
  exact if h : p.2.1 ∈ s then f p.1 ⟨p.2.1, h⟩
    else g p.1 ⟨p.2.1, p.2.2.resolve_left h⟩

lemma pasteValue_left (f : P → C(↑s, Y)) (g : P → C(↑t, Y))
    (p : P) (x : ↑s) :
    pasteValue f g (p, ⟨x.1, Or.inl x.2⟩) = f p x := by
  classical
  simp only [pasteValue, dif_pos x.2]

lemma pasteValue_right (f : P → C(↑s, Y)) (g : P → C(↑t, Y))
    (h : ∀ p, cut (inter_subset_left : s ∩ t ⊆ s) (f p) =
      cut (inter_subset_right : s ∩ t ⊆ t) (g p))
    (p : P) (x : ↑t) :
    pasteValue f g (p, ⟨x.1, Or.inr x.2⟩) = g p x := by
  classical
  by_cases hx : x.1 ∈ s
  · simp only [pasteValue, dif_pos hx]
    exact congrArg (fun k : C(↑(s ∩ t), Y) => k ⟨x.1, hx, x.2⟩) (h p)
  · simp only [pasteValue, dif_neg hx]

variable [LocallyCompactSpace ↑s] [LocallyCompactSpace ↑t]

lemma continuous_pasteValue (hs : IsClosed s) (ht : IsClosed t)
    (f : P → C(↑s, Y)) (g : P → C(↑t, Y))
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p, cut (inter_subset_left : s ∩ t ⊆ s) (f p) =
      cut (inter_subset_right : s ∩ t ⊆ t) (g p)) :
    Continuous (pasteValue f g) := by
  let val : P × ↑(s ∪ t) → X := fun p => p.2.1
  have hv : Continuous val := continuous_subtype_val.comp continuous_snd
  let A := val ⁻¹' s
  let B := val ⁻¹' t
  have hA : ContinuousOn (pasteValue f g) A := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun p : ↑A => pasteValue f g p.1)
    have hproj : Continuous (fun p : ↑A => (⟨val p.1, p.2⟩ : ↑s)) :=
      (hv.comp continuous_subtype_val).subtype_mk _
    have heq : (fun p : ↑A => pasteValue f g p.1) =
        fun p : ↑A => f p.1.1 ⟨val p.1, p.2⟩ := by
      funext p
      exact pasteValue_left f g p.1.1 ⟨val p.1, p.2⟩
    rw [heq]
    exact (hf.comp (continuous_fst.comp continuous_subtype_val)).eval hproj
  have hB : ContinuousOn (pasteValue f g) B := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun p : ↑B => pasteValue f g p.1)
    have hproj : Continuous (fun p : ↑B => (⟨val p.1, p.2⟩ : ↑t)) :=
      (hv.comp continuous_subtype_val).subtype_mk _
    have heq : (fun p : ↑B => pasteValue f g p.1) =
        fun p : ↑B => g p.1.1 ⟨val p.1, p.2⟩ := by
      funext p
      exact pasteValue_right f g h p.1.1 ⟨val p.1, p.2⟩
    rw [heq]
    exact (hg.comp (continuous_fst.comp continuous_subtype_val)).eval hproj
  have hcover : A ∪ B = univ := by
    apply Set.eq_univ_of_forall
    intro p
    exact p.2.2
  rw [← continuousOn_univ, ← hcover]
  exact hA.union_of_isClosed hB (hs.preimage hv) (ht.preimage hv)

noncomputable def pasteMaps (hs : IsClosed s) (ht : IsClosed t)
    (f : P → C(↑s, Y)) (g : P → C(↑t, Y))
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p, cut (inter_subset_left : s ∩ t ⊆ s) (f p) =
      cut (inter_subset_right : s ∩ t ⊆ t) (g p)) :
    C(P, C(↑(s ∪ t), Y)) :=
  (⟨pasteValue f g, continuous_pasteValue hs ht f g hf hg h⟩ :
    C(P × ↑(s ∪ t), Y)).curry

lemma pasteMaps_left (hs : IsClosed s) (ht : IsClosed t)
    (f : P → C(↑s, Y)) (g : P → C(↑t, Y))
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p, cut (inter_subset_left : s ∩ t ⊆ s) (f p) =
      cut (inter_subset_right : s ∩ t ⊆ t) (g p)) (p : P) :
    cut (subset_union_left : s ⊆ s ∪ t) (pasteMaps hs ht f g hf hg h p) = f p := by
  apply ContinuousMap.ext
  intro x
  exact pasteValue_left f g p x

lemma pasteMaps_right (hs : IsClosed s) (ht : IsClosed t)
    (f : P → C(↑s, Y)) (g : P → C(↑t, Y))
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p, cut (inter_subset_left : s ∩ t ⊆ s) (f p) =
      cut (inter_subset_right : s ∩ t ⊆ t) (g p)) (p : P) :
    cut (subset_union_right : t ⊆ s ∪ t) (pasteMaps hs ht f g hf hg h p) = g p := by
  apply ContinuousMap.ext
  intro x
  exact pasteValue_right f g h p x

end Pasting

lemma extensionFamily {X : Type u} {E : Type w} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [TietzeExtension.{max u w, w} E] {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t) :
    ∃ e : C(C(↑(s ∩ t), E), C(↑t, E)),
      ∀ f, cut (inter_subset_right : s ∩ t ⊆ t) (e f) = f := by
  letI : CompactSpace ↑(s ∩ t) := isCompact_iff_compactSpace.mp (hs.inter ht).isCompact
  let Z := C(↑(s ∩ t), E) × ↑t
  let val : Z → X := fun z => z.2.1
  have hv : Continuous val := continuous_subtype_val.comp continuous_snd
  let K := val ⁻¹' s
  have hK : IsClosed K := hs.preimage hv
  let j : ↑K → ↑(s ∩ t) := fun z => ⟨val z.1, z.2, z.1.2.2⟩
  have hj : Continuous j := (hv.comp continuous_subtype_val).subtype_mk _
  let ev : C(↑K, E) :=
    ⟨fun z => z.1.1 (j z), (continuous_fst.comp continuous_subtype_val).eval hj⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK ev
  refine ⟨g.curry, ?_⟩
  intro f
  apply ContinuousMap.ext
  intro x
  exact congrArg (fun k : C(↑K, E) => k ⟨(f, ⟨x.1, x.2.2⟩), x.2.1⟩) hg

lemma isOpen_all_values {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    [CompactSpace D] {U : Set Y} (hU : IsOpen U) :
    IsOpen {f : C(D, Y) | ∀ x, f x ∈ U} := by
  have heq : {f : C(D, Y) | ∀ x, f x ∈ U} =
      {f : C(D, Y) | MapsTo f univ U} := by
    apply Set.ext
    intro f
    exact ⟨fun h x _ => h x, fun h x => h (mem_univ x)⟩
  rw [heq]
  exact ContinuousMap.isOpen_setOf_mapsTo isCompact_univ hU

def chartValues {P D Y E : Type*} [TopologicalSpace P] [TopologicalSpace D]
    [TopologicalSpace Y] [TopologicalSpace E] [LocallyCompactSpace D]
    (b : OpenPartialHomeomorph Y E) (f : P → C(D, Y)) (hf : Continuous f)
    (h : ∀ p x, f p x ∈ b.source) : C(P, C(D, E)) :=
  (⟨fun p : P × D => b (f p.1 p.2),
    b.continuousOn.comp_continuous
      ((hf.comp continuous_fst).eval continuous_snd) (fun p => h p.1 p.2)⟩ :
    C(P × D, E)).curry

lemma chart_of_open_embedding {A B Q : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Q] {S : Set A}
    (hS : IsOpen S) (e : ↑S ≃ₜ Q) (i : Q → B) (hi : IsOpenEmbedding i)
    {x : A} (hx : x ∈ S) :
    ∃ c : OpenPartialHomeomorph A B, x ∈ c.source := by
  letI : Nonempty ↑S := ⟨⟨x, hx⟩⟩
  letI : Nonempty Q := ⟨e ⟨x, hx⟩⟩
  let a := IsOpenEmbedding.toOpenPartialHomeomorph
    (Subtype.val : ↑S → A) hS.isOpenEmbedding_subtypeVal
  let b := IsOpenEmbedding.toOpenPartialHomeomorph i hi
  refine ⟨a.symm.trans (e.toOpenPartialHomeomorph.trans b), ?_⟩
  have hxa : x ∈ a.symm.source := by
    change x ∈ a.target
    rw [show a.target = range (Subtype.val : ↑S → A) from
      IsOpenEmbedding.toOpenPartialHomeomorph_target _ _]
    exact ⟨⟨x, hx⟩, rfl⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨hxa, ?_⟩
  change a.symm x ∈ (e.toOpenPartialHomeomorph.trans b).source
  simp [OpenPartialHomeomorph.trans_source, b]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma union_chart {X : Type u} {Y : Type v} {E : Type w} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [NormedAddCommGroup E] [TietzeExtension.{max u w, w} E]
    {s t : Set X} (hs : IsClosed s) (ht : IsClosed t)
    (a : OpenPartialHomeomorph C(↑s, Y) C(↑s, E))
    (b : OpenPartialHomeomorph Y E) (f : C(↑(s ∪ t), Y))
    (ha : cut (subset_union_left : s ⊆ s ∪ t) f ∈ a.source)
    (hb : ∀ x : ↑t, cut (subset_union_right : t ⊆ s ∪ t) f x ∈ b.source) :
    ∃ c : OpenPartialHomeomorph C(↑(s ∪ t), Y) C(↑(s ∪ t), E),
      f ∈ c.source := by
  letI : CompactSpace ↑s := isCompact_iff_compactSpace.mp hs.isCompact
  letI : CompactSpace ↑t := isCompact_iff_compactSpace.mp ht.isCompact
  letI : CompactSpace ↑(s ∩ t) := isCompact_iff_compactSpace.mp (hs.inter ht).isCompact
  obtain ⟨ex, hex⟩ := extensionFamily (E := E) hs ht
  let ys : C(↑(s ∪ t), Y) → C(↑s, Y) := cut subset_union_left
  let yt : C(↑(s ∪ t), Y) → C(↑t, Y) := cut subset_union_right
  let es : C(↑(s ∪ t), E) → C(↑s, E) := cut subset_union_left
  let et : C(↑(s ∪ t), E) → C(↑t, E) := cut subset_union_right
  let S := {g : C(↑(s ∪ t), Y) | ys g ∈ a.source ∧ ∀ x, yt g x ∈ b.source}
  have hS : IsOpen S :=
    (a.open_source.preimage (continuous_cut subset_union_left)).inter
      ((isOpen_all_values b.open_source).preimage (continuous_cut subset_union_right))
  let A : ↑S → C(↑s, E) := fun g => a (ys g.1)
  have hA : Continuous A :=
    a.continuousOn.comp_continuous
      ((continuous_cut subset_union_left).comp continuous_subtype_val) (fun g => g.2.1)
  let B : C(↑S, C(↑t, E)) :=
    chartValues b (fun g => yt g.1)
      ((continuous_cut subset_union_right).comp continuous_subtype_val) (fun g => g.2.2)
  let D : ↑S → C(↑(s ∩ t), E) := fun g =>
    cut inter_subset_right (B g) - cut inter_subset_left (A g)
  have hD : Continuous D :=
    ((continuous_cut inter_subset_right).comp B.continuous).sub
      ((continuous_cut inter_subset_left).comp hA)
  have hforward (g : ↑S) :
      cut (inter_subset_left : s ∩ t ⊆ s) (A g) =
        cut (inter_subset_right : s ∩ t ⊆ t) (B g - ex (D g)) := by
    apply ContinuousMap.ext
    intro x
    have h := congrArg (fun k : C(↑(s ∩ t), E) => k x) (hex (D g))
    change ex (D g) ⟨x.1, x.2.2⟩ =
      B g ⟨x.1, x.2.2⟩ - A g ⟨x.1, x.2.1⟩ at h
    change A g ⟨x.1, x.2.1⟩ =
      B g ⟨x.1, x.2.2⟩ - ex (D g) ⟨x.1, x.2.2⟩
    rw [h]
    abel
  have hcorrected : Continuous (fun g : ↑S => B g - ex (D g)) :=
    B.continuous.sub (ex.continuous.comp hD)
  let F : C(↑S, C(↑(s ∪ t), E)) :=
    pasteMaps hs ht A (fun g => B g - ex (D g)) hA hcorrected hforward
  have Fs (g : ↑S) : es (F g) = A g :=
    pasteMaps_left hs ht A _ hA hcorrected hforward g
  have Ft (g : ↑S) : et (F g) = B g - ex (D g) :=
    pasteMaps_right hs ht A _ hA hcorrected hforward g

  let T₀ := {g : C(↑(s ∪ t), E) | es g ∈ a.target}
  have hT₀ : IsOpen T₀ := a.open_target.preimage (continuous_cut subset_union_left)
  let L : ↑T₀ → C(↑s, Y) := fun g => a.symm (es g.1)
  have hL : Continuous L :=
    a.symm.continuousOn.comp_continuous
      ((continuous_cut subset_union_left).comp continuous_subtype_val) (fun g => g.2)
  let T₁ := {g : ↑T₀ | ∀ x : ↑(s ∩ t), cut inter_subset_left (L g) x ∈ b.source}
  have hT₁ : IsOpen T₁ :=
    (isOpen_all_values b.open_source).preimage ((continuous_cut inter_subset_left).comp hL)
  let O : C(↑T₁, C(↑(s ∩ t), E)) :=
    chartValues b (fun g => cut inter_subset_left (L g.1))
      ((continuous_cut inter_subset_left).comp (hL.comp continuous_subtype_val))
      (fun g => g.2)
  let R : ↑T₁ → C(↑t, E) := fun g =>
    et g.1.1 + ex (O g - cut inter_subset_left (es g.1.1))
  have hR : Continuous R := by
    have hv : Continuous (fun g : ↑T₁ => g.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((continuous_cut subset_union_right).comp hv).add
      (ex.continuous.comp
        (O.continuous.sub ((continuous_cut inter_subset_left).comp
          ((continuous_cut subset_union_left).comp hv))))
  have Rboundary (g : ↑T₁) :
      cut (inter_subset_right : s ∩ t ⊆ t) (R g) = O g := by
    apply ContinuousMap.ext
    intro x
    let d : C(↑(s ∩ t), E) := O g - cut inter_subset_left (es g.1.1)
    have h := congrArg (fun k : C(↑(s ∩ t), E) => k x) (hex d)
    change ex d ⟨x.1, x.2.2⟩ = O g x - es g.1.1 ⟨x.1, x.2.1⟩ at h
    change et g.1.1 ⟨x.1, x.2.2⟩ + ex d ⟨x.1, x.2.2⟩ = O g x
    rw [h, show et g.1.1 ⟨x.1, x.2.2⟩ = es g.1.1 ⟨x.1, x.2.1⟩ from rfl]
    abel
  let T₂ := {g : ↑T₁ | ∀ x, R g x ∈ b.target}
  have hT₂ : IsOpen T₂ := (isOpen_all_values b.open_target).preimage hR
  let J : C(↑T₂, C(↑t, Y)) :=
    chartValues b.symm (fun g => R g.1) (hR.comp continuous_subtype_val) (fun g => g.2)
  let L₂ : ↑T₂ → C(↑s, Y) := fun g => L g.1.1
  have hL₂ : Continuous L₂ :=
    hL.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hbackward (g : ↑T₂) :
      cut (inter_subset_left : s ∩ t ⊆ s) (L₂ g) =
        cut (inter_subset_right : s ∩ t ⊆ t) (J g) := by
    apply ContinuousMap.ext
    intro x
    have h := congrArg (fun k : C(↑(s ∩ t), E) => k x) (Rboundary g.1)
    change R g.1 ⟨x.1, x.2.2⟩ = b (L g.1.1 ⟨x.1, x.2.1⟩) at h
    change L g.1.1 ⟨x.1, x.2.1⟩ = b.symm (R g.1 ⟨x.1, x.2.2⟩)
    rw [h]
    exact (b.left_inv (g.1.2 x)).symm
  let G : C(↑T₂, C(↑(s ∪ t), Y)) :=
    pasteMaps hs ht L₂ J hL₂ J.continuous hbackward
  have Gs (g : ↑T₂) : ys (G g) = L₂ g :=
    pasteMaps_left hs ht L₂ J hL₂ J.continuous hbackward g
  have Gt (g : ↑T₂) : yt (G g) = J g :=
    pasteMaps_right hs ht L₂ J hL₂ J.continuous hbackward g

  let F₀ : ↑S → ↑T₀ := fun g => ⟨F g, by
    change es (F g) ∈ a.target
    rw [Fs]
    exact a.map_source g.2.1⟩
  have LF₀ (g : ↑S) : L (F₀ g) = ys g.1 := by
    change a.symm (es (F g)) = ys g.1
    rw [Fs]
    exact a.left_inv g.2.1
  let F₁ : ↑S → ↑T₁ := fun g => ⟨F₀ g, by
    change ∀ x : ↑(s ∩ t), cut inter_subset_left (L (F₀ g)) x ∈ b.source
    rw [LF₀]
    intro x
    exact g.2.2 ⟨x.1, x.2.2⟩⟩
  have OF₁ (g : ↑S) : O (F₁ g) = cut inter_subset_right (B g) := by
    apply ContinuousMap.ext
    intro x
    change b (cut inter_subset_left (L (F₀ g)) x) =
      b (yt g.1 ⟨x.1, x.2.2⟩)
    rw [LF₀] <;> rfl
  have RF₁ (g : ↑S) : R (F₁ g) = B g := by
    change et (F g) + ex (O (F₁ g) - cut inter_subset_left (es (F g))) = B g
    rw [Fs, Ft, OF₁]
    change B g - ex (D g) + ex (D g) = B g
    abel
  let F' : ↑S → ↑T₂ := fun g => ⟨F₁ g, by
    change ∀ x, R (F₁ g) x ∈ b.target
    rw [RF₁]
    exact fun x => b.map_source (g.2.2 x)⟩
  let G' : ↑T₂ → ↑S := fun g => ⟨G g, by
    change ys (G g) ∈ a.source ∧ ∀ x, yt (G g) x ∈ b.source
    rw [Gs, Gt]
    exact ⟨a.map_target g.1.1.2, fun x => b.map_target (g.2 x)⟩⟩

  have hleft (g : ↑S) : G' (F' g) = g := by
    apply Subtype.ext
    change G (F' g) = g.1
    apply union_ext
    · change ys (G (F' g)) = ys g.1
      rw [Gs]
      exact LF₀ g
    · change yt (G (F' g)) = yt g.1
      rw [Gt]
      apply ContinuousMap.ext
      intro x
      change b.symm (R (F₁ g) x) = yt g.1 x
      rw [RF₁]
      exact b.left_inv (g.2.2 x)
  have hright (g : ↑T₂) : F' (G' g) = g := by
    have hAG : A (G' g) = es g.1.1.1 := by
      change a (ys (G g)) = _
      rw [Gs]
      exact a.right_inv g.1.1.2
    have hBG : B (G' g) = R g.1 := by
      apply ContinuousMap.ext
      intro x
      change b (yt (G g) x) = R g.1 x
      rw [Gt]
      exact b.right_inv (g.2 x)
    have hDG : D (G' g) = O g.1 - cut inter_subset_left (es g.1.1.1) := by
      change cut inter_subset_right (B (G' g)) - cut inter_subset_left (A (G' g)) = _
      rw [hBG, hAG, Rboundary]
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change F (G' g) = g.1.1.1
    apply union_ext
    · change es (F (G' g)) = es g.1.1.1
      rw [Fs, hAG]
    · change et (F (G' g)) = et g.1.1.1
      rw [Ft, hBG, hDG]
      change et g.1.1.1 +
        ex (O g.1 - cut inter_subset_left (es g.1.1.1)) -
        ex (O g.1 - cut inter_subset_left (es g.1.1.1)) = et g.1.1.1
      abel
  let e : ↑S ≃ₜ ↑T₂ :=
    { toFun := F'
      invFun := G'
      left_inv := hleft
      right_inv := hright
      continuous_toFun := ((F.continuous.subtype_mk _).subtype_mk _).subtype_mk _
      continuous_invFun := G.continuous.subtype_mk _ }
  let i : ↑T₂ → C(↑(s ∪ t), E) := fun g => g.1.1.1
  have hi : IsOpenEmbedding i :=
    hT₀.isOpenEmbedding_subtypeVal.comp
      (hT₁.isOpenEmbedding_subtypeVal.comp hT₂.isOpenEmbedding_subtypeVal)
  exact chart_of_open_embedding hS e i hi ⟨ha, hb⟩

def precomposeHomeomorph {A B Y : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
    (e : A ≃ₜ B) : C(B, Y) ≃ₜ C(A, Y) := by
  let forward : C(A, B) := ⟨fun x => e x, e.continuous⟩
  let backward : C(B, A) := ⟨fun x => e.symm x, e.symm.continuous⟩
  refine
    { toFun := fun f => f.comp forward
      invFun := fun f => f.comp backward
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ContinuousMap.continuous_precomp forward
      continuous_invFun := ContinuousMap.continuous_precomp backward }
  · intro f
    apply ContinuousMap.ext
    intro x
    change f (e (e.symm x)) = f x
    exact congrArg (fun y => f y) (e.apply_symm_apply x)
  · intro f
    apply ContinuousMap.ext
    intro x
    change f (e.symm (e x)) = f x
    exact congrArg (fun y => f y) (e.symm_apply_apply x)

set_option maxHeartbeats 0 in
lemma mapping_chart {X : Type u} {Y : Type v} {E : Type w} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [NormedAddCommGroup E] [TietzeExtension.{max u w, w} E]
    (f : C(X, Y))
    (hf : ∀ x, ∃ b : OpenPartialHomeomorph Y E, f x ∈ b.source) :
    ∃ c : OpenPartialHomeomorph C(X, Y) C(X, E), f ∈ c.source := by
  classical
  choose b hb using hf
  have hsmall (x : X) :
      ∃ K : Set X, IsCompact K ∧ x ∈ interior K ∧
        K ⊆ f ⁻¹' (b x).source :=
    exists_compact_subset ((b x).open_source.preimage f.continuous) (hb x)
  choose K hK hxK hKb using hsmall
  have hsub : (univ : Set X) ⊆ ⋃ x, interior (K x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, hxK x⟩
  obtain ⟨I, hI⟩ :=
    isCompact_univ.elim_finite_subcover (fun x => interior (K x)) (fun _ => isOpen_interior) hsub
  have hfull : (⋃ i ∈ I, K i) = (univ : Set X) := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hI (mem_univ x))
    obtain ⟨hmem, hx⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hmem, interior_subset hx⟩⟩
  have hlocal (J : Finset X) :
      ∃ c : OpenPartialHomeomorph C(↑(⋃ i ∈ J, K i), Y) C(↑(⋃ i ∈ J, K i), E),
        onSet (⋃ i ∈ J, K i) f ∈ c.source := by
    induction J using Finset.induction_on with
    | empty =>
      have h : (⋃ i ∈ (∅ : Finset X), K i) = ∅ := by simp
      rw [h]
      let e : C(↑(∅ : Set X), Y) ≃ₜ C(↑(∅ : Set X), E) :=
        { toFun := fun _ => 0
          invFun := fun _ => onSet ∅ f
          left_inv := by
            intro g
            apply ContinuousMap.ext
            intro x
            exact (show False from x.2).elim
          right_inv := by
            intro g
            apply ContinuousMap.ext
            intro x
            exact (show False from x.2).elim
          continuous_toFun := continuous_const
          continuous_invFun := continuous_const }
      exact ⟨e.toOpenPartialHomeomorph, by simp⟩
    | @insert j J _hj ih =>
      have h : (⋃ i ∈ insert j J, K i) = (⋃ i ∈ J, K i) ∪ K j := by
        apply Set.ext
        intro x
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          obtain ⟨hmem, hxi⟩ := mem_iUnion.mp hi
          rcases Finset.mem_insert.mp hmem with rfl | hmem
          · exact Or.inr hxi
          · exact Or.inl (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hmem, hxi⟩⟩)
        · rintro (hx | hx)
          · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
            obtain ⟨hmem, hxi⟩ := mem_iUnion.mp hi
            exact mem_iUnion.mpr
              ⟨i, mem_iUnion.mpr ⟨Finset.mem_insert.mpr (Or.inr hmem), hxi⟩⟩
          · exact mem_iUnion.mpr
              ⟨j, mem_iUnion.mpr ⟨Finset.mem_insert.mpr (Or.inl rfl), hx⟩⟩
      rw [h]
      obtain ⟨a, ha⟩ := ih
      exact union_chart (isClosed_biUnion_finset (fun i _ => (hK i).isClosed))
        (hK j).isClosed a (b j) (onSet ((⋃ i ∈ J, K i) ∪ K j) f) ha
        (fun x => hKb j x.2)
  have h := hlocal I
  rw [hfull] at h
  obtain ⟨c, hc⟩ := h
  let p : C(X, Y) ≃ₜ C(↑(univ : Set X), Y) := precomposeHomeomorph (Homeomorph.Set.univ X)
  let q : C(X, E) ≃ₜ C(↑(univ : Set X), E) := precomposeHomeomorph (Homeomorph.Set.univ X)
  have hp : p f = onSet univ f := by
    apply ContinuousMap.ext
    intro x
    change f ((Homeomorph.Set.univ X) x) = f x.1
    first
    | rfl
    | rw [Homeomorph.Set.univ_apply]
  have hpc : p f ∈ c.source := by
    rw [hp]
    exact hc
  refine ⟨(p.toOpenPartialHomeomorph.trans c).trans q.symm.toOpenPartialHomeomorph, ?_⟩
  simpa [OpenPartialHomeomorph.trans_source] using hpc

set_option maxHeartbeats 0 in
lemma banach_atlas (n : ℕ) (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] :
    ∃ (E : Type (max u v)) (normed : NormedAddCommGroup E),
      letI := normed
      Nonempty (NormedSpace ℝ E) ∧ CompleteSpace E ∧
        Nonempty (ChartedSpace E (ContinuousMap X Y)) := by
  classical
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let V := Fin n → ℝ
  let E := ULift.{v} C(X, V)
  refine ⟨E, inferInstance, ⟨inferInstance⟩, inferInstance, ?_⟩
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ V := PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  let q : C(X, V) ≃ₜ E := Homeomorph.ulift.symm
  have hchart (f : C(X, Y)) : ∃ c : OpenPartialHomeomorph C(X, Y) E, f ∈ c.source := by
    obtain ⟨c, hc⟩ := mapping_chart (E := V) f (fun x => by
      let b := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
      refine ⟨b.trans e.toOpenPartialHomeomorph, ?_⟩
      have hb : f x ∈ b.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) (f x)
      simpa [OpenPartialHomeomorph.trans_source] using hb)
    refine ⟨c.trans q.toOpenPartialHomeomorph, ?_⟩
    simpa [OpenPartialHomeomorph.trans_source] using hc
  choose c hc using hchart
  exact ⟨{ atlas := Set.range c
           chartAt := c
           mem_chart_source := hc
           chart_mem_atlas := fun f => ⟨f, rfl⟩ }⟩

end OMA.MappingSpace381011

theorem OMA.solution : type_of% @OMA.S_mo_381011.main := by
  intro m n M N tm tn hm hn sm sn cm cn hM
  exact ⟨inferInstance, OMA.MappingSpace381011.banach_atlas n M N⟩
