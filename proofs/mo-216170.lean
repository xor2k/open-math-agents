import OMAStatements.S_mo_216170
open OMA.S_mo_216170
open Set
open scoped unitInterval Topology

lemma mo216170_closed {X : Type} [TopologicalSpace X] [T2Space X]
    {S : Set X} (h : IsCofibration S) : IsClosed S := by
  obtain ⟨r, hr, him⟩ := h
  have heq : S = {x : X | r (1, x) = (1, x)} := by
    ext x
    constructor
    · intro hx
      exact hr (1, x) (Or.inr hx)
    · intro hx
      change r (1, x) = (1, x) at hx
      have hh := him (1, x)
      rw [hx] at hh
      exact hh.resolve_left (by simp)
  rw [heq]
  have hc : Continuous (fun x : X => ((1 : I), x)) := continuous_const.prodMk continuous_id
  exact isClosed_eq (r.continuous.comp hc) hc

lemma mo216170_open {X J : Type} [TopologicalSpace X] {S : J → Set X}
    (hl : LocallyFinite S) (hp : ∀ x, ∃! j, x ∈ S j)
    (hc : ∀ j, IsClosed (S j)) (j : J) : IsOpen (S j) := by
  have h : IsClosed (⋃ k : {k : J // k ≠ j}, S k.1) :=
    (hl.comp_injective Subtype.val_injective).isClosed_iUnion (fun k => hc k.1)
  have heq : (S j)ᶜ = ⋃ k : {k : J // k ≠ j}, S k.1 := by
    ext x
    obtain ⟨k, hk, hu⟩ := hp x
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hx
      exact ⟨⟨k, fun e => hx (e ▸ hk)⟩, hk⟩
    · rintro ⟨i, hi⟩ hj
      exact i.2 ((hu i.1 hi).trans (hu j hj).symm)
  exact isClosed_compl_iff.mp (heq ▸ h)

lemma mo216170_glue {X Y J : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (S : J → Set X) (ho : ∀ j, IsOpen (S j))
    (hp : ∀ x, ∃! j, x ∈ S j)
    (hf : ∀ j, IsFibration (restrictTo f (S j))) : IsFibration f := by
  classical
  intro Z _ u H hH
  let T : J → Set Z := fun j => u ⁻¹' S j
  let k : Z → J := fun z => Classical.choose (hp (u z))
  have hk (z : Z) : z ∈ T (k z) := (Classical.choose_spec (hp (u z))).1
  have hu (z : Z) (j : J) (hz : z ∈ T j) : j = k z :=
    (Classical.choose_spec (hp (u z))).2 j hz
  let uj (j : J) : C(T j, S j) :=
    ⟨fun z => ⟨u z, z.2⟩, (u.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let Hj (j : J) : C(I × T j, Y) :=
    ⟨fun p => H (p.1, p.2.1),
      H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hj (j : J) : ∀ z, Hj j (0, z) = restrictTo f (S j) (uj j z) :=
    fun z => hH z.1
  choose L hL0 hLf using fun j => hf j (T j) (uj j) (Hj j) (hj j)
  let g : I × Z → X := fun p => (L (k p.2) (p.1, ⟨p.2, hk p.2⟩)).1
  have hg (j : J) (p : I × Z) (hz : p.2 ∈ T j) :
      g p = (L j (p.1, ⟨p.2, hz⟩)).1 := by
    have he := hu p.2 j hz
    subst j
    rfl
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro p
    let j := k p.2
    have hopen : IsOpen (Prod.snd ⁻¹' T j : Set (I × Z)) :=
      (ho j).preimage (u.continuous.comp continuous_snd)
    have hmem : p ∈ (Prod.snd ⁻¹' T j : Set (I × Z)) := hk p.2
    apply ContinuousOn.continuousAt _ (hopen.mem_nhds hmem)
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun q : (Prod.snd ⁻¹' T j : Set (I × Z)) =>
        (L j (q.1.1, ⟨q.1.2, q.2⟩)).1) :=
      continuous_subtype_val.comp ((L j).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
    convert hc using 1
    funext q
    exact hg j q.1 q.2
  refine ⟨⟨g, hcont⟩, ?_, ?_⟩
  · intro z
    exact congrArg Subtype.val (hL0 (k z) ⟨z, hk z⟩)
  · intro p
    exact hLf (k p.2) (p.1, ⟨p.2, hk p.2⟩)

def mo216170_max (a b : I) : I :=
  ⟨max a.1 b.1, le_trans (unitInterval.nonneg a) (le_max_left _ _),
    max_le (unitInterval.le_one a) (unitInterval.le_one b)⟩

lemma mo216170_max_cont : Continuous (fun p : I × I => mo216170_max p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).max
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp] lemma mo216170_max_zero_left (t : I) : mo216170_max 0 t = t := by
  apply Subtype.ext
  exact max_eq_right (unitInterval.nonneg t)

@[simp] lemma mo216170_max_zero_right (t : I) : mo216170_max t 0 = t := by
  apply Subtype.ext
  exact max_eq_left (unitInterval.nonneg t)

@[simp] lemma mo216170_max_one_left (t : I) : mo216170_max 1 t = 1 := by
  apply Subtype.ext
  exact max_eq_left (unitInterval.le_one t)

@[simp] lemma mo216170_max_one_right (t : I) : mo216170_max t 1 = 1 := by
  apply Subtype.ext
  exact max_eq_right (unitInterval.le_one t)

lemma mo216170_inverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : IsFibration f) (y : Y) :
    ∃ r : C(HomotopyFiber f y, Fiber f y),
      (r.comp (comparison f y)).Homotopic (ContinuousMap.id _) ∧
        ((comparison f y).comp r).Homotopic (ContinuousMap.id _) := by
  let B := HomotopyFiber f y
  let u : C(B, X) :=
    ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  let H : C(I × B, Y) :=
    ⟨fun p => p.2.1.2 p.1, continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_fst)⟩
  obtain ⟨L, hL0, hLf⟩ := hf B u H (fun z => z.2.1)
  let r : C(B, Fiber f y) :=
    ⟨fun z => ⟨L (1, z), (hLf (1, z)).trans z.2.2⟩,
      (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r, ?_, ?_⟩
  · apply ContinuousMap.Homotopic.symm
    let F : C(I × Fiber f y, Fiber f y) :=
      ⟨fun p => ⟨L (p.1, comparison f y p.2), hLf (p.1, comparison f y p.2)⟩,
        (L.continuous.comp (continuous_fst.prodMk
          ((comparison f y).continuous.comp continuous_snd))).subtype_mk _⟩
    refine ⟨⟨F, ?_, ?_⟩⟩
    · intro x
      apply Subtype.ext
      exact hL0 (comparison f y x)
    · intro x
      rfl
  · apply ContinuousMap.Homotopic.symm
    let G : C((I × B) × I, Y) :=
      ⟨fun q => q.1.2.1.2 (mo216170_max q.1.1 q.2), continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst))).prodMk
          (mo216170_max_cont.comp
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
    let P : C(I × B, C(I, Y)) := G.curry
    have hP (p : I × B) (s : I) :
        P p s = p.2.1.2 (mo216170_max p.1 s) := rfl
    let K : C(I × B, B) :=
      ⟨fun p => ⟨(L p, P p), by rw [hP, mo216170_max_zero_right, hLf]; rfl,
        by rw [hP, mo216170_max_one_right]; exact p.2.2.2⟩,
        (L.continuous.prodMk P.continuous).subtype_mk _⟩
    refine ⟨⟨K, ?_, ?_⟩⟩
    · intro z
      apply Subtype.ext
      apply Prod.ext
      · exact hL0 z
      · apply ContinuousMap.ext
        intro s
        change P (0, z) s = z.1.2 s
        rw [hP, mo216170_max_zero_left]
    · intro z
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply ContinuousMap.ext
        intro s
        change P (1, z) s = y
        rw [hP, mo216170_max_one_left]
        exact z.2.2

theorem OMA.solution : type_of% @OMA.S_mo_216170.main := by
  intro X Y J _ _ _ f S hl hp hc hf y
  exact mo216170_inverse f
    (mo216170_glue f S (mo216170_open hl hp (fun j => mo216170_closed (hc j))) hp hf) y
