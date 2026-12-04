import OMAStatements.S_mo_25848
open OMA.S_mo_25848

namespace OMAP25848

def samples (T : Finset Time) : Set Time :=
  ↑(insert start (insert finish T))

def assignments {X : Type*} [MetricSpace X] (K : Set X)
    (S : Set X) (x y : X) (L : NNReal) (T : Finset Time) :
    Set (Time → K) :=
  {f | (f start : X) = x ∧ (f finish : X) = y ∧
    (∀ t ∈ samples T, (f t : X) ∈ S) ∧
    ∀ s ∈ samples T, ∀ t ∈ samples T,
      dist (f s : X) (f t : X) ≤ (L : ℝ) * dist s t}

lemma closed_assignments {X : Type*} [MetricSpace X] (K S : Set X)
    (hS : IsClosed S) (x y : X) (L : NNReal) (T : Finset Time) :
    IsClosed (assignments K S x y L T) := by
  have hc (t : Time) : Continuous (fun f : Time → K => (f t : X)) :=
    continuous_subtype_val.comp (continuous_apply t)
  have heq : assignments K S x y L T =
    ({f : Time → K | (f start : X) = x} ∩
      ({f : Time → K | (f finish : X) = y} ∩
        ((⋂ t, ⋂ _ : t ∈ samples T, {f : Time → K | (f t : X) ∈ S}) ∩
         (⋂ s, ⋂ _ : s ∈ samples T, ⋂ t, ⋂ _ : t ∈ samples T,
           {f : Time → K | dist (f s : X) (f t : X) ≤ (L : ℝ) * dist s t})))) := by
    ext f
    simp only [assignments, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [heq]
  exact (isClosed_eq (hc start) continuous_const).inter
    ((isClosed_eq (hc finish) continuous_const).inter
      ((isClosed_iInter (fun t => isClosed_iInter (fun _ => hS.preimage (hc t)))).inter
        (isClosed_iInter (fun s => isClosed_iInter (fun _ =>
          isClosed_iInter (fun t => isClosed_iInter (fun _ =>
            isClosed_le ((hc s).dist (hc t)) continuous_const)))))))

lemma compact_curve {X : Type*} [MetricSpace X] (K : Set X) (hK : IsCompact K)
    (S : ℕ → Set X) (hS : ∀ n, IsClosed (S n)) (hanti : Antitone S)
    (hsub : ∀ n, S n ⊆ K) (x y : X) (L : NNReal) :
    Fits (⋂ n, S n) x y L ↔ ∀ n T, Test (S n) x y L T := by
  classical
  constructor
  · rintro ⟨f, hx, hy, hf, hd⟩ n T
    exact ⟨fun t => f t, hx, hy, fun t => Set.mem_iInter.mp (hf t) n,
      fun s t => hd s t⟩
  · intro h
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let A : ℕ × Finset Time → Set (Time → K) :=
      fun i => assignments K (S i.1) x y L i.2
    have hclosed (i) : IsClosed (A i) := closed_assignments K _ (hS _) x y L _
    have hne (i : ℕ × Finset Time) : (A i).Nonempty := by
      obtain ⟨p, hx, hy, hp, hd⟩ := h i.1 i.2
      have hs : start ∈ samples i.2 := by simp [samples]
      have he : finish ∈ samples i.2 := by simp [samples]
      have hxK : x ∈ K := hx ▸ hsub i.1 (hp ⟨start, hs⟩)
      let f (t : Time) : K :=
        if ht : t ∈ samples i.2 then ⟨p ⟨t, ht⟩, hsub i.1 (hp ⟨t, ht⟩)⟩
        else ⟨x, hxK⟩
      have hf (t : Time) (ht : t ∈ samples i.2) : (f t : X) = p ⟨t, ht⟩ := by
        simp [f, ht]
      refine ⟨f, (hf start hs).trans hx, (hf finish he).trans hy, ?_, ?_⟩
      · intro t ht
        rw [hf t ht]
        exact hp ⟨t, ht⟩
      · intro s hs t ht
        rw [hf s hs, hf t ht]
        exact hd ⟨s, hs⟩ ⟨t, ht⟩
    have hdir : Directed (· ⊇ ·) A := by
      intro i j
      refine ⟨(max i.1 j.1, i.2 ∪ j.2), ?_, ?_⟩
      · rintro f ⟨hx, hy, hf, hd⟩
        have hle : samples i.2 ⊆ samples (i.2 ∪ j.2) := by
          intro t
          simp [samples]
          tauto
        exact ⟨hx, hy, fun t ht => hanti (le_max_left _ _) (hf t (hle ht)),
          fun s hs t ht => hd s (hle hs) t (hle ht)⟩
      · rintro f ⟨hx, hy, hf, hd⟩
        have hle : samples j.2 ⊆ samples (i.2 ∪ j.2) := by
          intro t
          simp [samples]
          tauto
        exact ⟨hx, hy, fun t ht => hanti (le_max_right _ _) (hf t (hle ht)),
          fun s hs t ht => hd s (hle hs) t (hle ht)⟩
    have hcompact (i) : IsCompact (A i) := (hclosed i).isCompact
    have hall : (⋂ i, A i).Nonempty := by
      exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        A hdir hne hcompact hclosed
    obtain ⟨f, hf⟩ := hall
    have hfi (n : ℕ) (T : Finset Time) : f ∈ assignments K (S n) x y L T :=
      Set.mem_iInter.mp hf (n, T)
    refine ⟨fun t => (f t : X), (hfi 0 ∅).1, (hfi 0 ∅).2.1, ?_, ?_⟩
    · intro t
      exact Set.mem_iInter.mpr (fun n => (hfi n {t}).2.2.1 t (by simp [samples]))
    · intro s t
      exact (hfi 0 {s, t}).2.2.2 s (by simp [samples]) t (by simp [samples])

lemma plane_apply (i : Fin 2) : Continuous (fun p : Plane => p i) := by
  fun_prop

lemma closed_square : IsClosed square := by
  have h : square = ⋂ i : Fin 2, {p : Plane | p i ∈ Set.Icc (0 : ℝ) 1} := by
    ext p
    simp [square]
  rw [h]
  exact isClosed_iInter (fun i => isClosed_Icc.preimage (plane_apply i))

lemma compact_square : IsCompact square := by
  have h : IsCompact (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)) := by
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hc : Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) := by
    fun_prop
  convert h.image hc using 1
  ext p
  constructor
  · intro hp
    refine ⟨WithLp.ofLp p, ?_, by simp⟩
    exact Set.mem_pi.mpr (fun i _ => hp i)
  · rintro ⟨q, hq, rfl⟩
    intro i
    exact Set.mem_pi.mp hq i (Set.mem_univ _)

lemma closed_stage (n : ℕ) : IsClosed (stage n) := by
  apply closed_square.sdiff
  refine isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => ?_)))
  exact (isOpen_Ioo.preimage (plane_apply 0)).inter (isOpen_Ioo.preimage (plane_apply 1))

lemma antitone_stage : Antitone stage := by
  intro m n h p hp
  refine ⟨hp.1, ?_⟩
  intro hbad
  apply hp.2
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hbad
  exact Set.mem_iUnion.mpr ⟨⟨k, lt_of_lt_of_le k.isLt h⟩, hk⟩

end OMAP25848

theorem OMA.solution : type_of% @OMA.S_mo_25848.main := by
  constructor
  · intro X inst K hK S hS hanti hsub x y L
    exact OMAP25848.compact_curve K hK S hS hanti hsub x y L
  · intro x y L
    exact OMAP25848.compact_curve square OMAP25848.compact_square stage
      OMAP25848.closed_stage OMAP25848.antitone_stage (fun _ _ hp => hp.1) x y L
