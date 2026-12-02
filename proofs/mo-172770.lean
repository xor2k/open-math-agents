import OMAStatements.S_mo_172770

namespace OMA.S_mo_172770

open SimpleGraph

universe u v w

variable {V : Type u} {G : SimpleGraph V} {s t : V} {ι : Type v}

private theorem fullPacking :
    HasPacking (G := G) (s := s) (t := t) pathVertices ι ↔
      Subsingleton ι ∧ (Nonempty ι → G.Reachable s t) := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun i j => ?_⟩, fun ⟨i⟩ => (f i).val.reachable⟩
    by_contra hij
    by_cases hst : s = t
    · subst t
      exact hij (f.injective (Subtype.ext
        ((Walk.isPath_iff_nil.mp (f i).property).eq_nil.trans
          (Walk.isPath_iff_nil.mp (f j).property).eq_nil.symm)))
    · exact hf hij (f i).val.start_mem_support ((f j).val.getVert_mem_support 1)
        (Walk.adj_snd (Walk.not_nil_of_ne hst))
  · rintro ⟨hsub, hreach⟩
    let f (i : ι) : G.Path s t := (hreach ⟨i⟩).some.toPath
    exact ⟨⟨f, fun {_ _} _ => hsub.elim _ _⟩, fun {_ _} hij => (hij (hsub.elim _ _)).elim⟩

private theorem internal_getVert (p : G.Path s t) {i : ℕ} (hi : 0 < i)
    (hlt : i < p.val.length) : p.val.getVert i ∈ internalVertices p :=
  ⟨p.val.getVert_mem_support i,
    fun h => hi.ne' ((p.property.getVert_eq_start_iff hlt.le).mp h),
    fun h => hlt.ne ((p.property.getVert_eq_end_iff hlt.le).mp h)⟩

private theorem short_of_no_internal_neighbor (p : G.Path s t) {a : V}
    (ha : a ∈ internalVertices p) (h : ∀ b ∈ internalVertices p, ¬ G.Adj a b) :
    p.val.length = 2 ∧ p.val.getVert 1 = a := by
  obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp ha.1
  have hpos : 0 < i := by
    by_contra! hzero
    exact ha.2.1 (hi.symm.trans ((p.property.getVert_eq_start_iff hle).mpr (by omega)))
  have hlt : i < p.val.length := by
    by_contra! hlast
    exact ha.2.2 (hi.symm.trans (p.val.getVert_of_length_le hlast))
  have hnext : p.val.length ≤ i + 1 := by
    by_contra! hn
    exact h _ (internal_getVert p (by omega) hn) (hi ▸ p.val.adj_getVert_succ hlt)
  have hprev : i ≤ 1 := by
    by_contra! hn
    have hstep : i - 1 + 1 = i := by omega
    have hadj := p.val.adj_getVert_succ (i := i - 1) (by omega)
    rw [hstep, hi] at hadj
    exact h _ (internal_getVert p (by omega) (by omega)) hadj.symm
  have hone : i = 1 := by omega
  exact ⟨by omega, hone ▸ hi⟩

/-- A shared internal vertex with no internal neighbor determines a two-edge path. -/
private theorem interiors_disjoint (p q : G.Path s t) (hne : p ≠ q)
    (hn : NonAdjacent internalVertices p q) :
    Disjoint (internalVertices p) (internalVertices q) := by
  rw [Set.disjoint_left]
  intro a hp hq
  obtain ⟨hpl, hpa⟩ :=
    short_of_no_internal_neighbor p hp (fun b hb hab => hn hb hq hab.symm)
  obtain ⟨hql, hqa⟩ :=
    short_of_no_internal_neighbor q hq (fun b hb => hn hp hb)
  apply hne
  apply Subtype.ext
  apply Walk.ext_getVert
  intro i
  rcases i with _ | (_ | i)
  · simp
  · exact hpa.trans hqa.symm
  · rw [p.val.getVert_of_length_le (by omega), q.val.getVert_of_length_le (by omega)]

private theorem independent_range {W : Type w} {H : SimpleGraph W} (f : ι ↪ W) :
    H.IsIndepSet (Set.range f) ↔ Pairwise (fun i j => ¬ H.Adj (f i) (f j)) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h i j hij
    exact h ⟨i, rfl⟩ ⟨j, rfl⟩ (fun he => hij (f.injective he))
  · rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact h (fun he => hij (congrArg f he))

private theorem conflict_packing (vertices : G.Path s t → Set V) :
    HasPacking vertices ι ↔ HasIndependentSet (conflictGraph vertices) ι := by
  classical
  have flip {p q : G.Path s t} (h : NonAdjacent vertices p q) :
      NonAdjacent vertices q p := fun {_ _} ha hb hab => h hb ha hab.symm
  unfold HasPacking HasIndependentSet
  refine exists_congr fun f => ?_
  rw [independent_range]
  constructor
  · intro h i j hij hc
    rcases hc.2 with hc | hc
    · exact hc (h hij)
    · exact hc (flip (h hij))
  · intro h i j hij
    by_contra hn
    exact h hij ⟨fun he => hij (f.injective he), Or.inl hn⟩

-- adapted from `G_adj` in proofs/Erdos753.erdos_753.variants.alon.lean
private theorem extension_adj_inl {H : SimpleGraph V} {x y : V} :
    (terminalExtension H).Adj (.inl x) (.inl y) ↔ H.Adj x y := by
  simp only [terminalExtension, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun he => h.ne (Sum.inl.inj he), Or.inl h⟩

private theorem extension_terminal_adj (H : SimpleGraph V) (b : Bool) (x : V) :
    (terminalExtension H).Adj (.inr b) (.inl x) :=
  ⟨by simp, Or.inl trivial⟩

private def twoEdgePath (H : SimpleGraph V) (x : V) :
    (terminalExtension H).Path (.inr false) (.inr true) :=
  ⟨Walk.cons (extension_terminal_adj H false x) (extension_terminal_adj H true x).symm.toWalk,
    by simp [Walk.isPath_def]⟩

private theorem internal_twoEdgePath (H : SimpleGraph V) (x : V) :
    internalVertices (twoEdgePath H x) = {Sum.inl x} := by
  ext a
  cases a <;> simp [internalVertices, twoEdgePath]

private theorem extension_internal_exists (H : SimpleGraph V)
    (p : (terminalExtension H).Path (.inr false) (.inr true)) :
    ∃ x : V, Sum.inl x ∈ internalVertices p := by
  have hs := Walk.adj_snd (p := p.val) (Walk.not_nil_of_ne (by simp))
  cases hv : p.val.snd with
  | inl x =>
    exact ⟨x, hv ▸ p.val.getVert_mem_support 1, by simp, by simp⟩
  | inr b =>
    rw [hv] at hs
    simp [terminalExtension] at hs

-- Each original vertex gives a two-edge path, and each terminal path supplies an internal vertex.
private theorem extension_packing (H : SimpleGraph V) :
    HasIndependentSet H ι ↔
      HasPacking (G := terminalExtension H) (s := Sum.inr false) (t := Sum.inr true)
        internalVertices ι := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun i => twoEdgePath H (f i), ?_⟩, ?_⟩
    · intro i j he
      change twoEdgePath H (f i) = twoEdgePath H (f j) at he
      apply f.injective
      have hmem : Sum.inl (f i) ∈ internalVertices (twoEdgePath H (f i)) := by
        rw [internal_twoEdgePath]
        exact Set.mem_singleton _
      rw [he, internal_twoEdgePath, Set.mem_singleton_iff] at hmem
      exact Sum.inl.inj hmem
    · intro i j hij a b ha hb
      change a ∈ internalVertices (twoEdgePath H (f i)) at ha
      change b ∈ internalVertices (twoEdgePath H (f j)) at hb
      rw [internal_twoEdgePath, Set.mem_singleton_iff] at ha hb
      subst a
      subst b
      exact fun h => independent_range f |>.mp hf hij (extension_adj_inl.mp h)
  · rintro ⟨f, hf⟩
    choose x hx using fun i => extension_internal_exists H (f i)
    have hinj : Function.Injective x := by
      intro i j he
      by_contra hij
      exact Set.disjoint_left.mp (interiors_disjoint (f i) (f j)
        (fun h => hij (f.injective h)) (hf hij)) (hx i) (he ▸ hx j)
    refine ⟨⟨x, hinj⟩, (independent_range ⟨x, hinj⟩).mpr ?_⟩
    exact fun {_ _} hij hadj => hf hij (hx _) (hx _) (extension_adj_inl.mpr hadj)

end OMA.S_mo_172770

open OMA.S_mo_172770

theorem OMA.solution : type_of% @OMA.S_mo_172770.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V G s t ι
    exact fullPacking
  · intro V G s t
    exact ⟨interiors_disjoint, fun _ => conflict_packing internalVertices⟩
  · intro V G ι
    exact extension_packing G
