import OMAStatements.S_mo_314661

/-!
Compare the frequencies of a rooted path and several rooted brooms of the same order among
pendant branches. The rooted path is rigid, whereas the brooms admit many permutations of
their terminal leaves. Replacing a marked broom by a path gives a labelled counting bound.
On isomorphism classes the rooted shapes can be permuted, so every shape has the same chance
to be the unique most frequent shape. A grafting count supplies the required occurrence of
the path in the labelled model, and a diagonal choice of the family size gives the limits.
-/

open SimpleGraph Finset Function Filter
open scoped BigOperators

namespace OMA.Mo314661

open Classical

variable {V : Type} [Fintype V]

/-! ## Trees represented by parent maps -/

private def RunsTo (f : V → V) (r : V) : Prop :=
  f r = r ∧ ∀ x, ∃ k : ℕ, f^[k] x = r

private def parentGraph (f : V → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (f x = y ∨ f y = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] in
private theorem parentGraph_adj (f : V → V) (x y : V) :
    (parentGraph f).Adj x y ↔ x ≠ y ∧ (f x = y ∨ f y = x) := Iff.rfl

omit [Fintype V] in
private theorem runs_fixed {f : V → V} {r x : V} (hf : RunsTo f r) (hx : f x = x) :
    x = r := by
  obtain ⟨k, hk⟩ := hf.2 x
  rwa [show f^[k] x = x from (IsFixedPt.iterate hx k)] at hk

omit [Fintype V] in
private theorem runs_two_cycle {f : V → V} {r x : V} (hf : RunsTo f r)
    (hx : f (f x) = x) : x = r := by
  have hfixed : ∀ k : ℕ, f^[k] x = x ∨ f^[k] x = f x := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inr (congrArg f h)
      · exact Or.inl ((congrArg f h).trans hx)
  obtain ⟨k, hk⟩ := hf.2 x
  rcases hfixed k with h | h
  · exact h.symm.trans hk
  · rw [hk] at h
    rw [← h, hf.1] at hx
    exact hx.symm

private theorem parentGraph_tree {f : V → V} {r : V} (hf : RunsTo f r) :
    (parentGraph f).IsTree := by
  classical
  rw [isTree_iff_connected_and_card]
  have : Nonempty V := ⟨r⟩
  have hstep : ∀ x, (parentGraph f).Reachable x (f x) := by
    intro x
    by_cases h : x = f x
    · simp [← h]
    · exact (show (parentGraph f).Adj x (f x) from ⟨h, Or.inl rfl⟩).reachable
  have hpath (x : V) (k : ℕ) : (parentGraph f).Reachable x (f^[k] x) := by
    induction k with
    | zero => exact .rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hstep _)
  have hconn : (parentGraph f).Connected := ⟨by
    intro x y
    obtain ⟨i, hi⟩ := hf.2 x
    obtain ⟨j, hj⟩ := hf.2 y
    exact ((hi ▸ hpath x i : (parentGraph f).Reachable x r)).trans
      ((hj ▸ hpath y j : (parentGraph f).Reachable y r)).symm⟩
  refine ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsurj : Surjective (fun x : {x : V // x ≠ r} =>
      (⟨s(x.1, f x.1), ⟨fun h => x.2 (runs_fixed hf h.symm), Or.inl rfl⟩⟩ :
        (parentGraph f).edgeSet)) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h x y =>
      change x ≠ y ∧ (f x = y ∨ f y = x) at he
      rcases he.2 with h | h
      · refine ⟨⟨x, fun hx => he.1 (by simpa [hx, hf.1] using h)⟩, ?_⟩
        exact Subtype.ext (by simp [h])
      · refine ⟨⟨y, fun hy => he.1 (by simpa [hy, hf.1] using h.symm)⟩, ?_⟩
        exact Subtype.ext (by simp [h, Sym2.eq_swap])
  have hle := Fintype.card_le_of_surjective _ hsurj
  have hr : Fintype.card {x : V // x ≠ r} + 1 = Fintype.card V := by
    have h := Fintype.card_subtype_compl (fun x : V => x = r)
    rw [Fintype.card_subtype_eq] at h
    have hp : 0 < Fintype.card V := Fintype.card_pos
    exact (congrArg (· + 1) h).trans (Nat.sub_add_cancel hp)
  exact Nat.add_le_add_right hle 1 |>.trans_eq hr

omit [Fintype V] in
private theorem parentGraph_inj {f g : V → V} {r : V} (hf : RunsTo f r) (hg : RunsTo g r)
    (he : parentGraph f = parentGraph g) : f = g := by
  have step (x : V) (hx : f x ≠ g x) : f (f x) ≠ g (f x) := by
    have hxr : x ≠ r := fun h => hx (by simp [h, hf.1, hg.1])
    have he' : (parentGraph g).Adj x (f x) := he ▸
      (show (parentGraph f).Adj x (f x) from
        ⟨fun h => hxr (runs_fixed hf h.symm), Or.inl rfl⟩)
    have hgx : g (f x) = x := he'.2.resolve_left (Ne.symm hx)
    exact fun hh => hxr (runs_two_cycle hf (hh.trans hgx))
  funext x
  by_contra hx
  have hne (k : ℕ) : f (f^[k] x) ≠ g (f^[k] x) := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [iterate_succ_apply']; exact step _ ih
  obtain ⟨k, hk⟩ := hf.2 x
  exact hne k (by rw [hk, hf.1, hg.1])

private theorem tree_parentGraph {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    ∃ f, RunsTo f r ∧ parentGraph f = G := by
  classical
  have next (x : V) (hx : x ≠ r) : ∃ y, G.Adj x y ∧ G.dist y r + 1 = G.dist x r := by
    obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist x r
    cases p with
    | nil => exact (hx rfl).elim
    | @cons _ y _ hadj q =>
      refine ⟨y, hadj, ?_⟩
      have h₁ := G.dist_le q
      have h₂ := hG.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable r hadj (hG.connected r x)
      rw [G.dist_comm (u := r) (v := x), G.dist_comm (u := r) (v := y)] at h₂
      rw [Walk.length_cons] at hp
      omega
  let f (x : V) : V := if h : x = r then r else (next x h).choose
  have hfroot : f r = r := by simp [f]
  have hfstep (x : V) (hx : x ≠ r) : G.Adj x (f x) ∧ G.dist (f x) r + 1 = G.dist x r := by
    simpa [f, hx] using (next x hx).choose_spec
  have hrun : RunsTo f r := ⟨hfroot, by
    intro x
    induction h : G.dist x r using Nat.strong_induction_on generalizing x with
    | h d ih =>
      by_cases hx : x = r
      · exact ⟨0, hx⟩
      · obtain ⟨k, hk⟩ := ih _ (by have := (hfstep x hx).2; omega) (f x) rfl
        exact ⟨k + 1, by rwa [iterate_succ_apply]⟩⟩
  refine ⟨f, hrun, ?_⟩
  have hle : parentGraph f ≤ G := by
    intro x y h
    change x ≠ y ∧ (f x = y ∨ f y = x) at h
    have aux (a b : V) (hne : a ≠ b) (hfb : f a = b) : G.Adj a b := by
      have ha : a ≠ r := fun he => hne (by simpa [he, hfroot] using hfb)
      rw [← hfb]
      exact (hfstep a ha).1
    exact h.2.elim (aux x y h.1) (fun hh => (aux y x h.1.symm hh).symm)
  exact hle.antisymm ((isTree_iff_minimal_connected.mp hG).2 (parentGraph_tree hrun).connected hle)

/-! ## Disjoint pendant branches and their replacement -/

omit [Fintype V] in
private theorem Walk.cross_cut {G : SimpleGraph V} (S : Finset V) {x y : V}
    (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c e q ih =>
    by_cases hb : b ∈ S
    · exact ih hb hy
    · exact ⟨a, hx, b, hb, e⟩

private abbrev Block (V : Type) := Finset V × V × V

private abbrev Block.vertices (b : Block V) := b.1
private abbrev Block.root (b : Block V) := b.2.1
private abbrev Block.outer (b : Block V) := b.2.2

private structure Pendant (G : SimpleGraph V) (b : Block V) : Prop where
  root_mem : b.root ∈ b.vertices
  outer_notMem : b.outer ∉ b.vertices
  connected : (G.induce (b.vertices : Set V)).Preconnected
  boundary : ∀ ⦃x y⦄, x ∈ b.vertices → y ∉ b.vertices →
    (G.Adj x y ↔ x = b.root ∧ y = b.outer)

omit [Fintype V] in
private theorem Pendant.bridge {G : SimpleGraph V} {b : Block V} (h : Pendant G b) :
    G.Adj b.root b.outer := (h.boundary h.root_mem h.outer_notMem).2 ⟨rfl, rfl⟩

omit [Fintype V] in
private theorem Pendant.eq_of_vertices {G : SimpleGraph V} {b c : Block V}
    (hb : Pendant G b) (hc : Pendant G c) (h : b.vertices = c.vertices) : b = c := by
  have he := (hc.boundary (h ▸ hb.root_mem) (h ▸ hb.outer_notMem)).1 hb.bridge
  exact Prod.ext h (Prod.ext he.1 he.2)

omit [Fintype V] in
private theorem Pendant.cross_inside {G : SimpleGraph V} {b c : Block V}
    (hb : Pendant G b) (hc : Pendant G c) {x y : V}
    (hx : x ∈ b.vertices) (hxc : x ∈ c.vertices)
    (hy : y ∉ b.vertices) (hyc : y ∈ c.vertices) :
    b.root ∈ c.vertices ∧ b.outer ∈ c.vertices := by
  obtain ⟨p⟩ := hc.connected ⟨x, hxc⟩ ⟨y, hyc⟩
  let S : Finset (↥(c.vertices : Set V)) := univ.filter (fun z => z.1 ∈ b.vertices)
  obtain ⟨a, ha, d, hd, had⟩ := Walk.cross_cut S p (by simpa [S]) (by simpa [S])
  have he := (hb.boundary (by simpa [S] using ha) (by simpa [S] using hd)).1 had
  exact ⟨he.1 ▸ a.2, he.2 ▸ d.2⟩

private theorem Pendant.exists_exit_union {G : SimpleGraph V} {b c : Block V}
    (hG : G.Connected) (hb : Pendant G b) (hsize : b.vertices.card + c.vertices.card < Fintype.card V) :
    ∃ x ∈ b.vertices ∪ c.vertices, ∃ y ∉ b.vertices ∪ c.vertices, G.Adj x y := by
  classical
  let S := b.vertices ∪ c.vertices
  have hcard : S.card < (univ : Finset V).card := by
    rw [card_univ]
    exact (card_union_le _ _).trans_lt hsize
  have hex : ∃ y, y ∉ S := by
    contrapose! hcard
    rw [eq_univ_of_forall hcard]
  obtain ⟨y, hy⟩ := hex
  obtain ⟨p⟩ := hG b.root y
  exact Walk.cross_cut S p (mem_union_left _ hb.root_mem) hy

private theorem Pendant.disjoint {G : SimpleGraph V} {b c : Block V}
    (hG : G.Connected) (hb : Pendant G b) (hc : Pendant G c)
    (he : b.vertices.card = c.vertices.card)
    (hsize : b.vertices.card + c.vertices.card < Fintype.card V) (hne : b ≠ c) :
    Disjoint b.vertices c.vertices := by
  classical
  rw [Finset.disjoint_left]
  intro x hxb hxc
  obtain ⟨y, hyc, hyb⟩ : ∃ y ∈ c.vertices, y ∉ b.vertices := by
    by_contra! h
    exact hne (hb.eq_of_vertices hc (eq_of_subset_of_card_le h he.le).symm)
  obtain ⟨z, hzb, hzc⟩ : ∃ z ∈ b.vertices, z ∉ c.vertices := by
    by_contra! h
    exact hne (hb.eq_of_vertices hc (eq_of_subset_of_card_le h he.ge))
  have hb' := hb.cross_inside hc hxb hxc hyb hyc
  have hc' := hc.cross_inside hb hxc hxb hzc hzb
  obtain ⟨a, ha, d, hd, had⟩ := hb.exists_exit_union hG hsize
  simp only [mem_union, not_or] at ha hd
  rcases ha with ha | ha
  · exact hd.2 ((hb.boundary ha hd.1).1 had |>.2 ▸ hb'.2)
  · exact hd.1 ((hc.boundary ha hd.2).1 had |>.2 ▸ hc'.2)

private theorem Pendant.outer_notMem_other {G : SimpleGraph V} {b c : Block V}
    (hG : G.Connected) (hb : Pendant G b) (hc : Pendant G c)
    (he : b.vertices.card = c.vertices.card)
    (hsize : b.vertices.card + c.vertices.card < Fintype.card V) :
    b.outer ∉ c.vertices := by
  classical
  intro hout
  have hne : b ≠ c := fun h => hb.outer_notMem (h ▸ hout)
  have hr : b.root ∉ c.vertices := fun h => Finset.disjoint_left.1
    (hb.disjoint hG hc he hsize hne) hb.root_mem h
  have h : b.outer = c.root ∧ b.root = c.outer := (hc.boundary hout hr).1 hb.bridge.symm
  obtain ⟨a, ha, d, hd, had⟩ := hb.exists_exit_union hG hsize
  simp only [mem_union, not_or] at ha hd
  rcases ha with ha | ha
  · exact hd.2 ((hb.boundary ha hd.1).1 had |>.2 ▸ hout)
  · exact hd.1 ((hc.boundary ha hd.2).1 had |>.2 ▸ h.2 ▸ hb.root_mem)

private noncomputable def blocks (s : ℕ) (G : SimpleGraph V) : Finset (Block V) :=
  univ.filter (fun b => b.vertices.card = s ∧ Pendant G b)

private theorem mem_blocks {s : ℕ} {G : SimpleGraph V} {b : Block V} :
    b ∈ blocks s G ↔ b.vertices.card = s ∧ Pendant G b := by
  simp [blocks]

private theorem block_disjoint {s : ℕ} {G : SimpleGraph V} (hn : s + s < Fintype.card V)
    (hG : G.Connected) {b c : Block V} (hb : b ∈ blocks s G) (hc : c ∈ blocks s G)
    (hne : b ≠ c) : Disjoint b.vertices c.vertices := by
  obtain ⟨hbs, hb⟩ := mem_blocks.1 hb
  obtain ⟨hcs, hc⟩ := mem_blocks.1 hc
  exact hb.disjoint hG hc (hbs.trans hcs.symm) (by simpa [hbs, hcs]) hne

omit [Fintype V] in
private theorem graph_agree_on_pendant {G H : SimpleGraph V} {b : Block V}
    (h : ∀ x ∈ b.vertices, ∀ y, G.Adj x y ↔ H.Adj x y) :
    Pendant G b ↔ Pendant H b := by
  have he : G.induce (b.vertices : Set V) = H.induce (b.vertices : Set V) := by
    ext x y
    exact h x x.2 y
  constructor <;> intro hp
  · exact ⟨hp.root_mem, hp.outer_notMem, he ▸ hp.connected,
      fun {_ _} hx hy => (h _ hx _).symm.trans (hp.boundary hx hy)⟩
  · exact ⟨hp.root_mem, hp.outer_notMem, he.symm ▸ hp.connected,
      fun {_ _} hx hy => (h _ hx _).trans (hp.boundary hx hy)⟩

omit [Fintype V] in
private theorem iterate_exit {f : V → V} (S : Finset V) {x y : V} {k : ℕ}
    (hx : x ∈ S) (hy : y ∉ S) (he : f^[k] x = y) :
    ∃ a ∈ S, f a ∉ S := by
  induction k generalizing x with
  | zero => exact (hy (he ▸ hx)).elim
  | succ k ih =>
    by_cases h : f x ∈ S
    · exact ih h (by rwa [← iterate_succ_apply])
    · exact ⟨x, hx, h⟩

omit [Fintype V] in
private theorem iter_agree {f g : V → V} (p : V → Prop)
    (hclosed : ∀ x, p x → p (f x)) (h : ∀ x, p x → g x = f x)
    {x : V} (hx : p x) (k : ℕ) : g^[k] x = f^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply, h x hx, ih (hclosed x hx)]

omit [Fintype V] in
private theorem join_iters {f : V → V} {x y z : V}
    (hxy : ∃ k, f^[k] x = y) (hyz : ∃ k, f^[k] y = z) : ∃ k, f^[k] x = z := by
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨j, hj⟩ := hyz
  exact ⟨j + i, by rwa [iterate_add_apply, hi]⟩

private theorem replace_pendant {G : SimpleGraph V} (hG : G.IsTree) {b : Block V}
    (hb : Pendant G b) (A : SimpleGraph (↥(b.vertices : Set V))) (hA : A.IsTree) :
    ∃ H : SimpleGraph V, H.IsTree ∧ H.induce (b.vertices : Set V) = A ∧
      ∀ x y, ¬ (x ∈ b.vertices ∧ y ∈ b.vertices) → (G.Adj x y ↔ H.Adj x y) := by
  classical
  obtain ⟨f, hf, rfl⟩ := tree_parentGraph hG b.outer
  let r : ↥(b.vertices : Set V) := ⟨b.root, hb.root_mem⟩
  obtain ⟨a, ha, rfl⟩ := tree_parentGraph hA r
  let g (x : V) : V := if hx : x ∈ b.vertices then
    if x = b.root then b.outer else (a ⟨x, hx⟩).1 else f x
  have hfbr : f b.root = b.outer := by
    obtain ⟨k, hk⟩ := hf.2 b.root
    obtain ⟨v, hv, hfv⟩ := iterate_exit b.vertices hb.root_mem hb.outer_notMem hk
    have hadj : (parentGraph f).Adj v (f v) := ⟨fun h => hfv (h ▸ hv), Or.inl rfl⟩
    obtain ⟨h₁, h₂⟩ := (hb.boundary hv hfv).1 hadj
    exact h₁ ▸ h₂
  have hfOut (x : V) (hx : x ∉ b.vertices) : f x ∉ b.vertices := by
    intro hfx
    have hadj : (parentGraph f).Adj (f x) x := ⟨fun h => hx (h ▸ hfx), Or.inr rfl⟩
    have he := (hb.boundary hfx hx).1 hadj
    exact hx ((show f x = x by simpa [he.2] using hf.1) ▸ hfx)
  have hgOut (x : V) (hx : x ∉ b.vertices) : g x = f x := by simp [g, hx]
  have hgRoot : g b.root = b.outer := by simp [g, hb.root_mem]
  have hgrun : RunsTo g b.outer := ⟨(hgOut _ hb.outer_notMem).trans hf.1, by
    intro x
    by_cases hx : x ∈ b.vertices
    · suffices hgx : ∃ k, g^[k] x = b.root by exact join_iters hgx ⟨1, hgRoot⟩
      have aux (z : ↥(b.vertices : Set V)) (k : ℕ) (hz : a^[k] z = r) :
          ∃ j, g^[j] z.1 = b.root := by
        induction k generalizing z with
        | zero => exact ⟨0, congrArg Subtype.val hz⟩
        | succ k ih =>
          by_cases hzr : z.1 = b.root
          · exact ⟨0, hzr⟩
          · obtain ⟨j, hj⟩ := ih (a z) (by rwa [← iterate_succ_apply])
            exact ⟨j + 1, by simpa [iterate_succ_apply, g, z.2, hzr] using hj⟩
      obtain ⟨k, hk⟩ := ha.2 ⟨x, hx⟩
      exact aux ⟨x, hx⟩ k hk
    · obtain ⟨k, hk⟩ := hf.2 x
      exact ⟨k, (iter_agree (· ∉ b.vertices) hfOut hgOut hx k).trans hk⟩⟩
  refine ⟨parentGraph g, parentGraph_tree hgrun, ?_, ?_⟩
  · ext x y
    change (parentGraph g).Adj x.1 y.1 ↔ (parentGraph a).Adj x y
    have horient (x y : ↥(b.vertices : Set V)) (hxy : x ≠ y) :
        g x.1 = y.1 ↔ a x = y := by
      by_cases hx : x.1 = b.root
      · have hx' : x = r := Subtype.ext hx
        rw [hx', show g r.1 = b.outer from hgRoot, ha.1]
        exact iff_of_false (fun h => hb.outer_notMem (h.symm ▸ y.2))
          (fun h => hxy (hx'.trans h))
      · rw [show g x.1 = (a x).1 by have hxmem : x.1 ∈ b.vertices := x.2; simp only [g, dif_pos hxmem, if_neg hx]]
        exact ⟨Subtype.ext, congrArg Subtype.val⟩
    simp only [parentGraph_adj]
    by_cases he : x = y
    · simp [he]
    · have hne : x.1 ≠ y.1 := fun h => he (Subtype.ext h)
      rw [and_iff_right hne, and_iff_right he, horient x y he, horient y x (Ne.symm he)]
  · intro x y hxy
    have hs (x y : V) (hxy : ¬ (x ∈ b.vertices ∧ y ∈ b.vertices)) (hne : x ≠ y) :
        f x = y ↔ g x = y := by
      by_cases hx : x ∈ b.vertices
      · have hy : y ∉ b.vertices := fun hy => hxy ⟨hx, hy⟩
        constructor
        · intro h
          have he := (hb.boundary hx hy).1 (show (parentGraph f).Adj x y from ⟨hne, Or.inl h⟩)
          rw [he.1, he.2, hgRoot]
        · intro h
          by_cases hr : x = b.root
          · rwa [hr, hgRoot, ← hfbr, ← hr] at h
          · have hgx : g x ∈ b.vertices := by simp [g, hx, hr]
            exact (hy (h ▸ hgx)).elim
      · rw [hgOut _ hx]
    simp only [parentGraph_adj]
    by_cases he : x = y
    · simp [he]
    · simp [hs x y hxy he, hs y x (fun h => hxy h.symm) (Ne.symm he)]

private theorem replace_blocks {s : ℕ} (hn : s + s < Fintype.card V)
    {G H : SimpleGraph V} (hG : G.Connected) (hH : H.Connected) {b : Block V}
    (hb : b ∈ blocks s G) (hc : H.induce (b.vertices : Set V) |>.Preconnected)
    (he : ∀ x y, ¬ (x ∈ b.vertices ∧ y ∈ b.vertices) → (G.Adj x y ↔ H.Adj x y)) :
    blocks s G = blocks s H := by
  obtain ⟨hbs, hbp⟩ := mem_blocks.1 hb
  have hb' : b ∈ blocks s H := mem_blocks.2 ⟨hbs, hbp.root_mem, hbp.outer_notMem, hc,
    fun {x y} hx hy => (he x y (fun h => hy h.2)).symm.trans (hbp.boundary hx hy)⟩
  ext c
  by_cases h : c = b
  · subst c
    simp [hb, hb']
  · have aux : ∀ (I J : SimpleGraph V), I.Connected → b ∈ blocks s I → c ∈ blocks s I →
        (∀ x y, ¬(x ∈ b.vertices ∧ y ∈ b.vertices) → (I.Adj x y ↔ J.Adj x y)) →
        c ∈ blocks s J := by
      intro I J hI hbi hci e
      have hd := block_disjoint hn hI hci hbi h
      exact mem_blocks.2 ⟨(mem_blocks.1 hci).1,
        (graph_agree_on_pendant (fun x hx y => e x y
          (fun h' => Finset.disjoint_left.mp hd hx h'.1))).1 (mem_blocks.1 hci).2⟩
    exact ⟨fun hci => aux G H hG hb hci he,
      fun hci => aux H G hH hb' hci (fun x y hxy => (he x y hxy).symm)⟩

private def SameFrame (s : ℕ) (G H : SimpleGraph V) : Prop :=
  blocks s G = blocks s H ∧
  ∀ x y, (∀ b ∈ blocks s G, ¬ (x ∈ b.vertices ∧ y ∈ b.vertices)) → (G.Adj x y ↔ H.Adj x y)

private theorem SameFrame.refl (s : ℕ) (G : SimpleGraph V) : SameFrame s G G :=
  ⟨rfl, fun _ _ _ => Iff.rfl⟩

private theorem SameFrame.trans {s : ℕ} {G H J : SimpleGraph V}
    (h : SameFrame s G H) (h' : SameFrame s H J) : SameFrame s G J :=
  ⟨h.1.trans h'.1, fun x y hxy => (h.2 x y hxy).trans (h'.2 x y (h.1 ▸ hxy))⟩

private theorem SameFrame.eq_of_induce {s : ℕ} {G H : SimpleGraph V}
    (h : SameFrame s G H) (hi : ∀ b ∈ blocks s G,
      G.induce (b.vertices : Set V) = H.induce (b.vertices : Set V)) : G = H := by
  ext x y
  by_cases hxy : ∃ b ∈ blocks s G, x ∈ b.vertices ∧ y ∈ b.vertices
  · obtain ⟨b, hb, hx, hy⟩ := hxy
    exact Iff.of_eq (congrArg (fun A : SimpleGraph (↥(b.vertices : Set V)) => A.Adj ⟨x, hx⟩ ⟨y, hy⟩)
      (hi b hb))
  · exact h.2 x y (fun b hb h' => hxy ⟨b, hb, h'⟩)

private theorem reassemble {s : ℕ} (hn : s + s < Fintype.card V) {G : SimpleGraph V}
    (hG : G.IsTree) (S : Finset (Block V)) (hS : S ⊆ blocks s G)
    (A : ∀ b : Block V, SimpleGraph (↥(b.vertices : Set V)))
    (hA : ∀ b ∈ S, (A b).IsTree) :
    ∃ H, H.IsTree ∧ SameFrame s G H ∧
      ∀ b ∈ blocks s G, H.induce (b.vertices : Set V) =
        if b ∈ S then A b else G.induce (b.vertices : Set V) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨G, hG, SameFrame.refl s G, by simp⟩
  | @insert b S hb ih =>
    obtain ⟨H, hH, hf, hHi⟩ := ih (fun x hx => hS (mem_insert_of_mem hx))
      (fun x hx => hA x (mem_insert_of_mem hx))
    have hbG : b ∈ blocks s G := hS (mem_insert_self _ _)
    have hbH : b ∈ blocks s H := hf.1 ▸ hbG
    obtain ⟨J, hJ, hJi, hjout⟩ := replace_pendant hH (mem_blocks.1 hbH).2 (A b)
      (hA b (mem_insert_self _ _))
    have hs : SameFrame s H J := ⟨replace_blocks hn hH.connected hJ.connected hbH
      (by rw [hJi]; exact (hA b (mem_insert_self _ _)).connected.preconnected) hjout,
      fun x y hxy => hjout x y (hxy b hbH)⟩
    refine ⟨J, hJ, hf.trans hs, fun c hc => ?_⟩
    by_cases he : c = b
    · subst c
      simpa using hJi
    · have hd := block_disjoint hn hH.connected (show c ∈ blocks s H from hf.1 ▸ hc) hbH he
      have heq : J.induce (c.vertices : Set V) = H.induce (c.vertices : Set V) := by
        ext x y
        exact (hjout x y (fun h => Finset.disjoint_left.mp hd x.2 h.1)).symm
      simpa only [mem_insert, he, false_or, heq] using hHi c hc

/-! ## Rooted paths and brooms -/

private def parentGraph_equiv {W : Type} (f : V → V) (g : W → W) (e : V ≃ W)
    (he : ∀ x, e (f x) = g (e x)) : parentGraph f ≃g parentGraph g where
  toEquiv := e
  map_rel_iff' := by
    intro x y
    change (e x ≠ e y ∧ (g (e x) = e y ∨ g (e y) = e x)) ↔
      (x ≠ y ∧ (f x = y ∨ f y = x))
    rw [← he, ← he]
    simp

omit [Fintype V] in
private theorem intertwine_iter {W : Type} {f : V → V} {g : W → W} {e : V → W}
    (he : ∀ x, e (f x) = g (e x)) (k : ℕ) (x : V) : e (f^[k] x) = g^[k] (e x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply', he, ih]

omit [Fintype V] in
private theorem parentGraph_iso_intertwine {W : Type} [Fintype W] {f : V → V} {g : W → W}
    {r : V} {t : W} (hf : RunsTo f r) (hg : RunsTo g t)
    (e : parentGraph f ≃g parentGraph g) (ht : e r = t) : ∀ x, e (f x) = g (e x) := by
  let f' (y : W) := e (f (e.symm y))
  have he (x : V) : e (f x) = f' (e x) := by simp [f']
  have heq : parentGraph f' = parentGraph g := by
    let iso := parentGraph_equiv f f' e.toEquiv he
    ext x y
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    exact (iso.map_rel_iff).trans e.map_rel_iff.symm
  have h : RunsTo f' t := by
    refine ⟨?_, ?_⟩
    · rw [← ht, ← he, hf.1]
    · intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      obtain ⟨k, hk⟩ := hf.2 x
      exact ⟨k, by rw [← intertwine_iter he, hk, ht]⟩
  intro x
  exact (he x).trans (congrFun (parentGraph_inj h hg heq) (e x))

private def broomParent {s : ℕ} (h : ℕ) (v : Fin (s + 1)) : Fin (s + 1) :=
  ⟨min h (v.val - 1), (min_le_right _ _).trans_lt (by omega)⟩

private theorem broomParent_val {s : ℕ} (h : ℕ) (v : Fin (s + 1)) :
    (broomParent h v).val = min h (v.val - 1) := rfl

private theorem broomParent_iter {s : ℕ} (h : ℕ) (v : Fin (s + 1)) (k : ℕ) :
    ((broomParent h)^[k + 1] v).val = min h (v.val - 1) - k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', broomParent_val, ih]
    have hb : min h (v.val - 1) - k - 1 ≤ h := (Nat.sub_le ..).trans
      ((Nat.sub_le ..).trans (min_le_left _ _))
    rw [min_eq_right hb]
    omega

private theorem broom_runs {s : ℕ} (h : ℕ) : RunsTo (@broomParent s h) 0 := by
  refine ⟨Fin.ext (by simp [broomParent_val]), fun v => ⟨h + 1, Fin.ext ?_⟩⟩
  rw [broomParent_iter]
  simp [Nat.sub_eq_zero_of_le (min_le_left _ _)]

private theorem broom_depth {s h : ℕ} (hs : h < s) :
    ¬ ∀ v : Fin (s + 1), (broomParent h)^[h] v = 0 := by
  intro ht
  let v : Fin (s + 1) := ⟨h + 1, by omega⟩
  have he := congrArg Fin.val (ht v)
  cases h with
  | zero => simp [v] at he
  | succ h =>
    rw [broomParent_iter] at he
    simp [v] at he

private theorem broom_apart {s h i : ℕ} (hh : h < s) (hi : i < s)
    (e : parentGraph (@broomParent s h) ≃g parentGraph (@broomParent s i)) (he : e 0 = 0) :
    h = i := by
  have aux {a b : ℕ} (hb : b < s)
      (e : parentGraph (@broomParent s a) ≃g parentGraph (@broomParent s b))
      (he : e 0 = 0) (hlt : a < b) : False := by
    have hc := parentGraph_iso_intertwine (broom_runs a) (broom_runs b) e he
    refine broom_depth hb (fun v => ?_)
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [← intertwine_iter hc, show (broomParent a)^[b] w = 0 from Fin.ext ?_, he]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    rw [broomParent_iter]
    exact Nat.sub_eq_zero_of_le ((min_le_left _ _).trans (by omega))
  rcases lt_trichotomy h i with hlt | hEq | hgt
  · exact (aux hi e he hlt).elim
  · exact hEq
  · exact (aux hh e.symm (e.symm_apply_eq.2 he.symm) hgt).elim

private theorem broom_path_rigid {s : ℕ}
    (e : parentGraph (@broomParent s (s - 1)) ≃g parentGraph (@broomParent s (s - 1)))
    (he : e 0 = 0) (v : Fin (s + 1)) : e v = v := by
  have hc := parentGraph_iso_intertwine (broom_runs (s - 1)) (broom_runs (s - 1)) e he
  have hzero (x : Fin (s + 1)) (k : ℕ) : (broomParent (s - 1))^[k] x = 0 ↔ x.val ≤ k := by
    cases k with
    | zero =>
      change x = 0 ↔ x.val ≤ 0
      exact ⟨fun h => by rw [h]; simp, fun h => Fin.ext (by simpa using h)⟩
    | succ k =>
      have hb : x.val - 1 ≤ s - 1 := by omega
      rw [Fin.ext_iff, broomParent_iter, min_eq_right hb]
      simp only [Fin.val_zero]
      omega
  apply Fin.ext
  have h (k : ℕ) : (e v).val ≤ k ↔ v.val ≤ k := by
    rw [← hzero, ← hzero, ← intertwine_iter hc]
    exact ⟨fun h => e.injective (h.trans he.symm), fun h => (congrArg e h).trans he⟩
  exact le_antisymm ((h _).2 le_rfl) ((h _).1 le_rfl)

private theorem broom_many_aut {s h L : ℕ} (hs : h + L ≤ s) :
    Nonempty (Fin L ↪ {e : parentGraph (@broomParent s h) ≃g parentGraph (@broomParent s h) //
      e 0 = 0}) := by
  classical
  by_cases hL : L = 0
  · subst L
    exact ⟨⟨fun i => Fin.elim0 i, fun a => Fin.elim0 a⟩⟩
  let a : Fin (s + 1) := ⟨h + 1, by omega⟩
  let b (i : Fin L) : Fin (s + 1) := ⟨h + 1 + i.val, by omega⟩
  have away (i : Fin L) (v : Fin (s + 1)) (hv : v.val ≤ h) :
      Equiv.swap a (b i) v = v := by
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun he => by have := congrArg Fin.val he; change v.val = h + 1 at this; omega
    · exact fun he => by have := congrArg Fin.val he; change v.val = h + 1 + i.val at this; omega
  have hc (i : Fin L) (v : Fin (s + 1)) :
      Equiv.swap a (b i) (broomParent h v) = broomParent h (Equiv.swap a (b i) v) := by
    rw [away i _ (min_le_left _ _)]
    by_cases h₁ : v = a
    · subst v
      rw [Equiv.swap_apply_left]
      apply Fin.ext
      simp [broomParent_val, a, b]
    by_cases h₂ : v = b i
    · subst v
      rw [Equiv.swap_apply_right]
      apply Fin.ext
      simp [broomParent_val, a, b]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  let aut (i : Fin L) := parentGraph_equiv _ _ (Equiv.swap a (b i)) (hc i)
  refine ⟨⟨fun i => ⟨aut i, away i 0 (by simp)⟩, ?_⟩⟩
  intro i j he
  have hh := congrArg (fun e : {e : parentGraph (@broomParent s h) ≃g
      parentGraph (@broomParent s h) // e 0 = 0} => (e.1 a).val) he
  change (Equiv.swap a (b i) a).val = (Equiv.swap a (b j) a).val at hh
  simp only [Equiv.swap_apply_left] at hh
  apply Fin.ext
  change h + 1 + i.val = h + 1 + j.val at hh
  omega

/-! ## Bypassing vertices and grafting a rooted tree -/

private def Low (f : V → V) (x : V) : Prop := ∀ ⦃u v : V⦄, f u = x → f v = x → u = v

private theorem many_low (f : V → V) : Fintype.card V ≤ 2 * (univ.filter (Low f)).card := by
  classical
  let H : Finset V := univ.filter (fun x => ¬ Low f x)
  have get (x : H) : ∃ u v, u ≠ v ∧ f u = x ∧ f v = x := by
    have hx : ¬ Low f x := (mem_filter.1 x.2).2
    by_contra hn
    apply hx
    intro u v hu hv
    by_contra hne
    exact hn ⟨u, v, hne, hu, hv⟩
  choose a b hab using get
  let tag (x : H × Bool) : V := if x.2 then a x.1 else b x.1
  have htag (x : H × Bool) : f (tag x) = x.1 := by
    rcases x with ⟨x, i⟩
    cases i <;> simp [tag, (hab x).2.1, (hab x).2.2]
  have hinj : Injective tag := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    have hxy : x = y := Subtype.ext ((htag (x, i)).symm.trans
      ((congrArg f he).trans (htag (y, j))))
    subst y
    cases i <;> cases j <;> simp [tag, (hab x).1, Ne.symm (hab x).1] at he ⊢
  have hle := Fintype.card_le_of_injective tag hinj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hle
  have hc := (univ : Finset V).card_filter_add_card_filter_not (Low f)
  rw [card_univ] at hc
  change (univ.filter (Low f)).card + H.card = _ at hc
  omega

private theorem many_independent_low {f : V → V} {r : V} (hf : RunsTo f r) :
    ∃ B : Finset V, Fintype.card V ≤ 4 * B.card + 2 ∧
      (∀ x ∈ B, Low f x ∧ x ≠ r) ∧ ∀ x ∈ B, f x ∉ B := by
  classical
  let B := (univ.filter (Low f)).erase r
  let c := (parentGraph_tree hf).coloringTwoOfVert r
  let B₀ := B.filter (fun x => c x = 0)
  let B₁ := B.filter (fun x => c x ≠ 0)
  have hb (x : V) (hx : x ∈ B) : Low f x ∧ x ≠ r :=
    ⟨(mem_filter.1 (mem_erase.1 hx).2).2, (mem_erase.1 hx).1⟩
  have hB : Fintype.card V ≤ 2 * B.card + 2 := by
    have h := many_low f
    have h' := card_insert_le (a := r) (s := B)
    have h'' : (univ.filter (Low f)).card ≤ B.card + 1 :=
      (card_mono (show (univ.filter (Low f)) ⊆ insert r B from by
        intro x hx
        by_cases h : x = r
        · exact mem_insert.2 (Or.inl h)
        · exact mem_insert.2 (Or.inr (mem_erase.2 ⟨h, hx⟩)))).trans h'
    omega
  have hsum : B₀.card + B₁.card = B.card := B.card_filter_add_card_filter_not _
  have hindep (x y : V) (hx : x ∈ B) (hxy : c x = c y) : f x ≠ y := by
    intro h
    have hne : x ≠ y := fun he => (hb x hx).2 (runs_fixed hf (h.trans he.symm))
    exact c.valid (show (parentGraph f).Adj x y from ⟨hne, Or.inl h⟩) hxy
  by_cases h : B₁.card ≤ B₀.card
  · refine ⟨B₀, by omega, fun x hx => hb x (mem_filter.1 hx).1, ?_⟩
    intro x hx hy
    exact hindep x (f x) (mem_filter.1 hx).1
      ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) rfl
  · refine ⟨B₁, by omega, fun x hx => hb x (mem_filter.1 hx).1, ?_⟩
    intro x hx hy
    have hc (z : V) (hz : z ∈ B₁) : c z = 1 := Fin.eq_one_of_ne_zero (c z) ((mem_filter.1 hz).2)
    exact hindep x (f x) (mem_filter.1 hx).1 ((hc x hx).trans (hc (f x) hy).symm) rfl

private noncomputable def graft (f : V → V) (S : Finset V) (w : V)
    (a : (↥(S : Set V)) → (↥(S : Set V))) (q : ↥(S : Set V)) (x : V) : V :=
  if hx : x ∈ S then if x = q.1 then w else (a ⟨x, hx⟩).1
    else if f x ∈ S then f (f x) else f x

omit [Fintype V] in
private theorem graft_outside {f : V → V} {S : Finset V} {w : V}
    {a : (↥(S : Set V)) → (↥(S : Set V))} {q : ↥(S : Set V)}
    (hi : ∀ x ∈ S, f x ∉ S) {x : V} (hx : x ∉ S) : graft f S w a q x ∉ S := by
  classical
  by_cases hh : f x ∈ S
  · simpa [graft, hx, hh] using hi (f x) hh
  · simp [graft, hx, hh]

omit [Fintype V] in
private theorem graft_runs {f : V → V} {r w : V} {S : Finset V}
    {a : (↥(S : Set V)) → (↥(S : Set V))} {q : ↥(S : Set V)}
    (hf : RunsTo f r) (ha : RunsTo a q) (hr : r ∉ S) (hw : w ∉ S)
    (hi : ∀ x ∈ S, f x ∉ S) : RunsTo (graft f S w a q) r := by
  classical
  let g := graft f S w a q
  have hroot : g r = r := by simp [g, graft, hr, hf.1]
  have out (x : V) (k : ℕ) (hx : x ∉ S) (he : f^[k] x = r) : ∃ j, g^[j] x = r := by
    induction k using Nat.strong_induction_on generalizing x with
    | h k ih =>
      cases k with
      | zero => exact ⟨0, he⟩
      | succ k =>
        rw [iterate_succ_apply] at he
        by_cases hfx : f x ∈ S
        · cases k with
          | zero => exact (hr (he ▸ hfx)).elim
          | succ k =>
            rw [iterate_succ_apply] at he
            obtain ⟨j, hj⟩ := ih k (by omega) (f (f x)) (hi _ hfx) he
            exact ⟨j+1, by simpa [iterate_succ_apply, g, graft, hx, hfx] using hj⟩
        · obtain ⟨j, hj⟩ := ih k (by omega) (f x) hfx he
          exact ⟨j+1, by simpa [iterate_succ_apply, g, graft, hx, hfx] using hj⟩
  have ins (x : ↥(S : Set V)) (k : ℕ) (he : a^[k] x = q) : ∃ j, g^[j] x.1 = q.1 := by
    induction k generalizing x with
    | zero => exact ⟨0, congrArg Subtype.val he⟩
    | succ k ih =>
      by_cases hx : x.1 = q.1
      · exact ⟨0, hx⟩
      · rw [iterate_succ_apply] at he
        obtain ⟨j, hj⟩ := ih (a x) he
        exact ⟨j+1, by
          rw [iterate_succ_apply, show g x.1 = (a x).1 from by
            have hm : x.1 ∈ S := x.2
            simp [g, graft, hm, hx]]
          exact hj⟩
  have outside (x : V) (hx : x ∉ S) : ∃ j, g^[j] x = r :=
    let ⟨k, hk⟩ := hf.2 x; out x k hx hk
  refine ⟨hroot, fun x => ?_⟩
  by_cases hx : x ∈ S
  · obtain ⟨k, hk⟩ := ha.2 ⟨x, hx⟩
    have hq : q.1 ∈ S := q.2
    exact join_iters (ins ⟨x, hx⟩ k hk) (join_iters
      (show ∃ j : ℕ, g^[j] q.1 = w from ⟨1, by simp [g, graft, hq]⟩) (outside w hw))
  · exact outside x hx

omit [Fintype V] in
private theorem graft_pendant {f : V → V} {S : Finset V} {w : V}
    {a : (↥(S : Set V)) → (↥(S : Set V))} {q : ↥(S : Set V)}
    (ha : RunsTo a q) (hw : w ∉ S) (hi : ∀ x ∈ S, f x ∉ S) :
    Pendant (parentGraph (graft f S w a q)) (S, q.1, w) ∧
      (parentGraph (graft f S w a q)).induce (S : Set V) = parentGraph a := by
  classical
  let g := graft f S w a q
  have hq : q.1 ∈ S := q.2
  have hgq : g q.1 = w := by simp [g, graft, hq]
  have horient (x y : ↥(S : Set V)) (hne : x ≠ y) : g x.1 = y.1 ↔ a x = y := by
    by_cases hx : x = q
    · subst x
      rw [hgq, ha.1]
      exact iff_of_false (fun h => hw (h.symm ▸ y.2)) hne
    · have hxm : x.1 ∈ S := x.2
      have hx' : x.1 ≠ q.1 := fun h => hx (Subtype.ext h)
      rw [show g x.1 = (a x).1 by simp [g, graft, hxm, hx']]
      exact ⟨Subtype.ext, congrArg Subtype.val⟩
  have he : (parentGraph g).induce (S : Set V) = parentGraph a := by
    ext x y
    change (parentGraph g).Adj x.1 y.1 ↔ (parentGraph a).Adj x y
    simp only [parentGraph_adj]
    by_cases h : x = y
    · simp [h]
    · have h' : x.1 ≠ y.1 := fun hh => h (Subtype.ext hh)
      rw [and_iff_right h, and_iff_right h', horient x y h, horient y x (Ne.symm h)]
  refine ⟨⟨hq, hw, by rw [he]; exact (parentGraph_tree ha).connected.preconnected, ?_⟩, he⟩
  intro x y hx hy
  change (x ≠ y ∧ (g x = y ∨ g y = x)) ↔ x = q.1 ∧ y = w
  have hne : x ≠ y := fun h => hy (h ▸ hx)
  have hgy : g y ≠ x := fun h => (graft_outside hi hy) (h.symm ▸ hx)
  rw [and_iff_right hne, or_iff_left hgy]
  by_cases h : x = q.1
  · subst x
    simp [hgq, eq_comm]
  · have hgx : g x ∈ S := by simp [g, graft, hx, h]
    exact iff_of_false (fun he => hy (he ▸ hgx)) (fun he => h he.1)

/-! ## Transport and gluing of rooted isomorphisms -/

private abbrev mapBlock (e : V ≃ V) (b : Block V) : Block V :=
  (b.vertices.map e.toEmbedding, e b.root, e b.outer)

omit [Fintype V] in
private theorem mapBlock_mem (e : V ≃ V) (b : Block V) (x : V) :
    e x ∈ (mapBlock e b).vertices ↔ x ∈ b.vertices := by
  change e x ∈ b.vertices.map e.toEmbedding ↔ x ∈ b.vertices
  simp

omit [Fintype V] in
private theorem mapBlock_symm (e : V ≃ V) (b : Block V) :
    mapBlock e.symm (mapBlock e b) = b := by
  apply Prod.ext
  · ext x
    simpa only [e.symm_apply_apply, mapBlock_mem] using mapBlock_mem e.symm (mapBlock e b) (e x)
  · exact Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)

omit [Fintype V] in
private theorem mapBlock_bijOn (e : V ≃ V) (b : Block V) :
    Set.BijOn e (b.vertices : Set V) ((mapBlock e b).vertices : Set V) := by
  refine ⟨fun x hx => (mapBlock_mem e b x).2 hx, e.injective.injOn, ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := e.surjective x
  exact ⟨y, (mapBlock_mem e b y).1 hx, rfl⟩

private theorem Pendant.map {G H : SimpleGraph V} (e : G ≃g H) {b : Block V}
    (hb : Pendant G b) : Pendant H (mapBlock e.toEquiv b) := by
  refine ⟨(mapBlock_mem _ _ _).2 hb.root_mem, fun h => hb.outer_notMem ((mapBlock_mem _ _ _).1 h),
    (e.induce (mapBlock_bijOn _ _)).preconnected_iff.mp hb.connected, ?_⟩
  intro x y hx hy
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  rw [e.map_rel_iff]
  change G.Adj u v ↔ e.toEquiv u = e.toEquiv b.root ∧ e.toEquiv v = e.toEquiv b.outer
  simpa only [e.toEquiv.injective.eq_iff] using hb.boundary
    ((mapBlock_mem e.toEquiv b u).1 hx) (fun h => hy ((mapBlock_mem e.toEquiv b v).2 h))

private theorem blocks_map_iff {s : ℕ} {G H : SimpleGraph V} (e : G ≃g H) (b : Block V) :
    mapBlock e.toEquiv b ∈ blocks s H ↔ b ∈ blocks s G := by
  rw [mem_blocks, mem_blocks]
  have he : mapBlock e.symm.toEquiv (mapBlock e.toEquiv b) = b := mapBlock_symm e.toEquiv b
  change ((b.vertices.map e.toEquiv.toEmbedding).card = s ∧ Pendant H (mapBlock e.toEquiv b)) ↔ _
  rw [card_map]
  exact and_congr_right (fun _ => ⟨fun hp => he ▸ Pendant.map e.symm hp, fun hp => Pendant.map e hp⟩)

private def HasShape {U : Type} (G : SimpleGraph V) (b : Block V)
    (A : SimpleGraph U) (o : U) : Prop :=
  ∃ e : A ≃g G.induce (b.vertices : Set V), (e o).1 = b.root

private theorem hasShape_map_iff {U : Type} {G H : SimpleGraph V} (e : G ≃g H)
    (b : Block V) (A : SimpleGraph U) (o : U) :
    HasShape H (mapBlock e.toEquiv b) A o ↔ HasShape G b A o := by
  let r := e.induce (mapBlock_bijOn e.toEquiv b)
  constructor <;> rintro ⟨u, hu⟩
  · refine ⟨r.symm.comp u, ?_⟩
    change e.symm ((u o).1) = b.root
    rw [hu]
    exact e.symm_apply_apply _
  · exact ⟨r.comp u, congrArg e hu⟩

omit [Fintype V] in
private theorem shape_unique {U : Type} {G : SimpleGraph V} {b : Block V}
    {A B : SimpleGraph U} {o : U} (ha : HasShape G b A o) (hb : HasShape G b B o) :
    ∃ e : A ≃g B, e o = o := by
  obtain ⟨ea, hea⟩ := ha
  obtain ⟨eb, heb⟩ := hb
  exact ⟨eb.symm.comp ea, eb.symm_apply_eq.2 (Subtype.ext (hea.trans heb.symm))⟩

private theorem shape_available {U : Type} [Fintype U] {G : SimpleGraph V} {b : Block V}
    {s : ℕ} (hb : b ∈ blocks s G) (hU : Fintype.card U = s) (A : SimpleGraph U) (o : U) :
    ∃ B : SimpleGraph (↥(b.vertices : Set V)), ∃ e : A ≃g B, (e o).1 = b.root := by
  classical
  have hcard : Fintype.card U = Fintype.card (↥(b.vertices : Set V)) := by
    simpa [hU] using (mem_blocks.1 hb).1.symm
  let u := Fintype.equivOfCardEq hcard
  let r : ↥(b.vertices : Set V) := ⟨b.root, (mem_blocks.1 hb).2.root_mem⟩
  let e := u.trans (Equiv.swap (u o) r)
  exact ⟨A.map e, Iso.map e A, by change (e o).1 = b.root; simp [e, r]⟩

private theorem iso_glue {s : ℕ} {G H : SimpleGraph V} (hG : G.Connected) (hH : H.Connected)
    (hn : s + s < Fintype.card V) (e : V ≃ V)
    (hblocks : ∀ b, mapBlock e b ∈ blocks s H ↔ b ∈ blocks s G)
    (hout : ∀ x y, (∀ b ∈ blocks s G, ¬ (x ∈ b.vertices ∧ y ∈ b.vertices)) →
      (H.Adj (e x) (e y) ↔ G.Adj x y))
    (hloc : ∀ b ∈ blocks s G, ∃ p : G.induce (b.vertices : Set V) ≃g
      H.induce ((mapBlock e b).vertices : Set V),
      ∀ x, x.1 = b.root → (p x).1 = e b.root) : Nonempty (G ≃g H) := by
  classical
  let B := {b // b ∈ blocks s G}
  let p (b : B) := (hloc b.1 b.2).choose
  have hroot (b : B) (x : ↥(b.1.vertices : Set V)) :
      (p b x).1 = e b.1.root ↔ x.1 = b.1.root := by
    have hb := (mem_blocks.1 b.2).2
    have hp := (hloc b.1 b.2).choose_spec ⟨b.1.root, hb.root_mem⟩ rfl
    constructor
    · intro h
      exact congrArg Subtype.val ((p b).injective (Subtype.ext (h.trans hp.symm)))
    · exact (hloc b.1 b.2).choose_spec x
  let m (x : V) : V := if hx : ∃ b : B, x ∈ b.1.vertices then
    (p hx.choose ⟨x, hx.choose_spec⟩).1 else e x
  have inside (b : B) {x : V} (hx : x ∈ b.1.vertices) : m x = (p b ⟨x, hx⟩).1 := by
    have he : ∃ b : B, x ∈ b.1.vertices := ⟨b, hx⟩
    have hb : he.choose = b := by
      by_contra h
      exact Finset.disjoint_left.mp (block_disjoint hn hG he.choose.2 b.2
        (fun h' => h (Subtype.ext h'))) he.choose_spec hx
    subst b
    simp only [m, dif_pos he]
  have outside (x : V) (hx : ∀ b : B, x ∉ b.1.vertices) : m x = e x := by
    exact dif_neg (fun ⟨b, hb⟩ => hx b hb)
  have hm (b : B) (x : V) : m x ∈ (mapBlock e b.1).vertices ↔ x ∈ b.1.vertices := by
    constructor
    · intro hx
      by_cases he : ∃ c : B, x ∈ c.1.vertices
      · obtain ⟨c, hc⟩ := he
        by_cases h : c = b
        · exact h ▸ hc
        · have hne : mapBlock e c.1 ≠ mapBlock e b.1 := fun hh => h (Subtype.ext (by
            simpa only [mapBlock_symm] using congrArg (mapBlock e.symm) hh))
          exact (Finset.disjoint_left.mp (block_disjoint hn hH ((hblocks _).2 c.2)
            ((hblocks _).2 b.2) hne) (by rw [inside c hc]; exact (p c ⟨x, hc⟩).2) hx).elim
      · rw [outside x (fun c hc => he ⟨c, hc⟩)] at hx
        exact (mapBlock_mem _ _ _).1 hx
    · intro hx
      rw [inside b hx]
      exact (p b ⟨x, hx⟩).2
  have houter (b : B) : m b.1.outer = e b.1.outer := by
    apply outside
    intro c
    obtain ⟨hbs, hb⟩ := mem_blocks.1 b.2
    obtain ⟨hcs, hc⟩ := mem_blocks.1 c.2
    exact hb.outer_notMem_other hG hc (hbs.trans hcs.symm) (by simpa [hbs, hcs])
  have hi : Injective m := by
    intro x y he
    by_cases h : ∃ b : B, x ∈ b.1.vertices
    · obtain ⟨b, hx⟩ := h
      have hy := (hm b y).1 (he ▸ (hm b x).2 hx)
      rw [inside b hx, inside b hy] at he
      exact congrArg Subtype.val ((p b).injective (Subtype.ext he))
    · have h' (b : B) : y ∉ b.1.vertices := fun hy => h ⟨b, (hm b x).1 (he.symm ▸ (hm b y).2 hy)⟩
      rw [outside x (fun b hb => h ⟨b, hb⟩), outside y h'] at he
      exact e.injective he
  have adj (x y : V) (b : B) (hx : x ∈ b.1.vertices) : H.Adj (m x) (m y) ↔ G.Adj x y := by
    by_cases hy : y ∈ b.1.vertices
    · rw [inside b hx, inside b hy]
      exact (p b).map_rel_iff
    · have hb := (mem_blocks.1 b.2).2
      have hb' := (mem_blocks.1 ((hblocks _).2 b.2)).2
      rw [hb.boundary hx hy, hb'.boundary ((hm _ _).2 hx) (fun h => hy ((hm _ _).1 h))]
      change (m x = e b.1.root ∧ m y = e b.1.outer) ↔ x = b.1.root ∧ y = b.1.outer
      rw [inside b hx, hroot b ⟨x, hx⟩, ← houter b, hi.eq_iff]
  refine ⟨{ toEquiv := Equiv.ofBijective m ⟨hi, Finite.injective_iff_surjective.1 hi⟩
            map_rel_iff' := ?_ }⟩
  intro x y
  change H.Adj (m x) (m y) ↔ G.Adj x y
  by_cases hx : ∃ b : B, x ∈ b.1.vertices
  · obtain ⟨b, hb⟩ := hx
    exact adj x y b hb
  by_cases hy : ∃ b : B, y ∈ b.1.vertices
  · obtain ⟨b, hb⟩ := hy
    exact (H.adj_comm _ _).trans ((adj y x b hb).trans (G.adj_comm _ _))
  rw [outside x (fun b hb => hx ⟨b, hb⟩), outside y (fun b hb => hy ⟨b, hb⟩)]
  exact hout x y (fun b hb h => hx ⟨⟨b, hb⟩, h.1⟩)

/-! ## The labelled count for avoiding a fixed shape -/

private noncomputable def shapeBlocks {U : Type} (s : ℕ) (G : SimpleGraph V)
    (A : SimpleGraph U) (o : U) : Finset (Block V) :=
  (blocks s G).filter (fun b => HasShape G b A o)

private noncomputable def shortcutCode (f : V → V) (x : V) : V ⊕ V :=
  if h : ∃ v, f v = x then Sum.inr h.choose else Sum.inl (f x)

private theorem shortcutCode_spec {f : V → V} {x : V} (hx : Low f x) :
    (∀ y, shortcutCode f x = Sum.inl y → y = f x) ∧
    (∀ y, shortcutCode f x = Sum.inr y ↔ f y = x) := by
  classical
  by_cases h : ∃ v, f v = x
  · simp only [shortcutCode, dif_pos h, reduceCtorEq, false_implies, Sum.inr.injEq]
    refine ⟨fun _ => trivial, fun y => ?_⟩
    exact ⟨fun he => he ▸ h.choose_spec, fun hy => hx h.choose_spec hy⟩
  · simp only [shortcutCode, dif_neg h, Sum.inl.injEq, reduceCtorEq]
    exact ⟨fun y he => he.symm, fun y => iff_of_false id (fun hy => h ⟨y, hy⟩)⟩

private theorem graft_recover {S : Finset V} {w : V} {q : ↥(S : Set V)}
    {a : ↥(S : Set V) → ↥(S : Set V)} {f f' : V → V}
    (hl : ∀ x ∈ S, Low f x) (hl' : ∀ x ∈ S, Low f' x)
    (hi : ∀ x ∈ S, f x ∉ S) (_hi' : ∀ x ∈ S, f' x ∉ S)
    (hg : graft f S w a q = graft f' S w a q)
    (hc : ∀ x ∈ S, shortcutCode f x = shortcutCode f' x) : f = f' := by
  classical
  funext x
  by_cases hx : x ∈ S
  · have h := hc x hx
    cases he : shortcutCode f x with
    | inl y =>
      exact ((shortcutCode_spec (hl x hx)).1 y he).symm.trans
        ((shortcutCode_spec (hl' x hx)).1 y (h.symm.trans he))
    | inr y =>
      have hy := (shortcutCode_spec (hl x hx)).2 y |>.1 he
      have hy' := (shortcutCode_spec (hl' x hx)).2 y |>.1 (h.symm.trans he)
      have hyn : y ∉ S := fun hs => hi y hs (hy.symm ▸ hx)
      simpa [graft, hyn, hy, hy', hx] using congrFun hg y
  · by_cases hfx : f x ∈ S
    · have h := (shortcutCode_spec (hl _ hfx)).2 x |>.2 rfl
      exact ((shortcutCode_spec (hl' _ hfx)).2 x |>.1 ((hc _ hfx).symm.trans h)).symm
    · have hfx' : f' x ∉ S := by
        intro h
        have he := (shortcutCode_spec (hl' _ h)).2 x |>.2 rfl
        exact hfx (((shortcutCode_spec (hl _ h)).2 x |>.1 ((hc _ h).trans he)).symm ▸ h)
      simpa [graft, hx, hfx, hfx'] using congrFun hg x

private theorem graft_few_new {U : Type} {S : Finset V} {w r : V} {q : ↥(S : Set V)}
    {a : ↥(S : Set V) → ↥(S : Set V)} {f : V → V} {A : SimpleGraph U} {o : U} {s : ℕ}
    (hn : s + s < Fintype.card V) (hs : S.card = s)
    (hl : ∀ x ∈ S, Low f x) (hg : RunsTo (graft f S w a q) r)
    (hnone : (shapeBlocks s (parentGraph f) A o).card = 0) :
    (shapeBlocks s (parentGraph (graft f S w a q)) A o).card ≤ 6 * s := by
  classical
  let g := graft f S w a q
  let C := (univ.filter fun v => f v ∈ S) ∪ S
  let D := C ∪ C.image f ∪ C.image g
  have hC : C.card ≤ 2 * s := by
    have h₁ : (univ.filter fun v => f v ∈ S).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        exact (mem_filter.1 hx).2
      · intro x hx y hy he
        exact hl (f x) (mem_filter.1 hx).2 rfl he.symm
    have h₂ := card_union_le (univ.filter fun v => f v ∈ S) S
    change C.card ≤ _ at h₂
    omega
  have hD : D.card ≤ 6 * s := by
    have h₁ := card_union_le (C ∪ C.image f) (C.image g)
    have h₂ := card_union_le C (C.image f)
    have h₃ : (C.image f).card ≤ C.card := card_image_le
    have h₄ : (C.image g).card ≤ C.card := card_image_le
    change D.card ≤ _ at h₁
    omega
  have eq_parent (x : V) (hx : x ∉ C) : g x = f x := by
    have h : f x ∉ S ∧ x ∉ S := by simpa [C] using hx
    simp [g, graft, h.1, h.2]
  have agree (x : V) (hx : x ∉ D) (y : V) :
      (parentGraph f).Adj x y ↔ (parentGraph g).Adj x y := by
    have hxc : x ∉ C := fun h => hx (mem_union_left _ (mem_union_left _ h))
    have he : f y = x ↔ g y = x := by
      by_cases hy : y ∈ C
      · refine iff_of_false (fun he => hx ?_) (fun he => hx ?_)
        · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨y, hy, he⟩))
        · exact mem_union_right _ (mem_image.2 ⟨y, hy, he⟩)
      · rw [eq_parent y hy]
    simp only [parentGraph_adj, eq_parent x hxc, he]
  let E := shapeBlocks s (parentGraph g) A o
  have hit (b : E) : ∃ x ∈ D, x ∈ b.1.vertices := by
    by_contra! h
    have he := graph_agree_on_pendant (fun x hx y => agree x (fun hd => h x hd hx) y)
    have heq : (parentGraph f).induce (b.1.vertices : Set V) =
        (parentGraph g).induce (b.1.vertices : Set V) := by
      ext x y
      exact agree x (fun hd => h x hd x.2) y
    obtain ⟨hbs, hbp⟩ := mem_blocks.1 (mem_filter.1 b.2).1
    have hb : b.1 ∈ shapeBlocks s (parentGraph f) A o := mem_filter.2
      ⟨mem_blocks.2 ⟨hbs, he.2 hbp⟩, by
        unfold HasShape
        rw [heq]
        exact (mem_filter.1 b.2).2⟩
    simp [card_eq_zero.mp hnone] at hb
  have inj : Injective (fun b : E => (⟨(hit b).choose, (hit b).choose_spec.1⟩ : D)) := by
    intro b c he
    apply Subtype.ext
    by_contra hne
    have hc := (hit c).choose_spec.2
    have he' : (hit b).choose = (hit c).choose := congrArg Subtype.val he
    rw [← he'] at hc
    exact Finset.disjoint_left.mp (block_disjoint hn (parentGraph_tree hg).connected
      (mem_filter.1 b.2).1 (mem_filter.1 c.2).1 hne) (hit b).choose_spec.2 hc
  exact (by simpa using Fintype.card_le_of_injective _ inj : E.card ≤ D.card).trans hD

open OMA.S_mo_314661

private theorem mem_trees {n : ℕ} {G : SimpleGraph (Fin n)} : G ∈ trees n ↔ G.IsTree := by
  simp [trees]

/-- From a tree that avoids the prescribed rooted shape, choose an independent set of bypassable
vertices of the required size and an attachment vertex. Grafting on that set creates a marked
branch, and the original parent map is determined by one bypass record per grafted vertex. -/
private theorem avoid_shape_count {U : Type} [Fintype U] (A : SimpleGraph U) (hA : A.IsTree)
    (o : U) (n : ℕ) (hn : 8 ≤ n) (hns : 2 * Fintype.card U < n) :
    let s := Fintype.card U
    ((trees n).filter (fun G => (shapeBlocks s G A o).card = 0)).card *
      (n / 8).choose s * (n - s) ≤ (trees n).card * (6 * s) * (2 * n) ^ s := by
  classical
  dsimp only
  let s := Fintype.card U
  let r : Fin n := ⟨0, by omega⟩
  let bad := (trees n).filter (fun G => (shapeBlocks s G A o).card = 0)
  let f (G : bad) := (tree_parentGraph (mem_trees.1 (mem_filter.1 G.2).1) r).choose
  have hf (G : bad) : RunsTo (f G) r ∧ parentGraph (f G) = G.1 :=
    (tree_parentGraph (mem_trees.1 (mem_filter.1 G.2).1) r).choose_spec
  have exists_B (G : bad) : ∃ B : Finset (Fin n), B.card = n / 8 ∧
      (∀ x ∈ B, Low (f G) x ∧ x ≠ r) ∧ ∀ x ∈ B, f G x ∉ B := by
    obtain ⟨B, hc, hl, hi⟩ := many_independent_low (hf G).1
    rw [Fintype.card_fin] at hc
    obtain ⟨C, hCB, hC⟩ := exists_subset_card_eq (show n / 8 ≤ B.card by omega)
    exact ⟨C, hC, fun x hx => hl x (hCB hx), fun x hx hx' => hi x (hCB hx) (hCB hx')⟩
  let B (G : bad) := (exists_B G).choose
  have hB (G : bad) := (exists_B G).choose_spec
  let D := Σ G : bad, Σ S : ↥((B G).powersetCard s), {w : Fin n // w ∉ S.1}
  let few (H : SimpleGraph (Fin n)) := (shapeBlocks s H A o).filter
    (fun _ => (shapeBlocks s H A o).card ≤ 6 * s)
  let E := Σ H : ↥(trees n), ↥(few H.1) × (U → (Fin n ⊕ Fin n))
  obtain ⟨p, hp, rfl⟩ := tree_parentGraph hA o
  let e (S : Finset (Fin n)) (hs : S.card = s) : U ≃ ↥(S : Set (Fin n)) :=
    Fintype.equivOfCardEq (by simpa using hs.symm)
  let a (S : Finset (Fin n)) (hs : S.card = s) (x : ↥(S : Set (Fin n))) := e S hs (p ((e S hs).symm x))
  have arun (S : Finset (Fin n)) (hs : S.card = s) : RunsTo (a S hs) (e S hs o) := by
    have he (x : U) : e S hs (p x) = a S hs (e S hs x) := by simp [a]
    refine ⟨by rw [← he, hp.1], ?_⟩
    intro x
    obtain ⟨y, rfl⟩ := (e S hs).surjective x
    obtain ⟨k, hk⟩ := hp.2 y
    exact ⟨k, by rw [← intertwine_iter he, hk]⟩
  let S (d : D) : Finset (Fin n) := d.2.1.1
  have hS (d : D) : (S d).card = s := (mem_powersetCard.1 d.2.1.2).2
  have hsub (d : D) : S d ⊆ B d.1 := (mem_powersetCard.1 d.2.1.2).1
  let q (d : D) := e (S d) (hS d) o
  let g (d : D) := graft (f d.1) (S d) d.2.2.1 (a (S d) (hS d)) (q d)
  have low (d : D) (x : Fin n) (hx : x ∈ S d) : Low (f d.1) x :=
    ((hB d.1).2.1 x (hsub d hx)).1
  have ind (d : D) (x : Fin n) (hx : x ∈ S d) : f d.1 x ∉ S d :=
    fun hy => (hB d.1).2.2 x (hsub d hx) (hsub d hy)
  have grun (d : D) : RunsTo (g d) r := graft_runs (hf d.1).1 (arun (S d) (hS d))
    (fun hr => ((hB d.1).2.1 r (hsub d hr)).2 rfl) d.2.2.2 (ind d)
  let b (d : D) : Block (Fin n) := (S d, (q d).1, d.2.2.1)
  have hb (d : D) : b d ∈ few (parentGraph (g d)) := by
    obtain ⟨hpend, hind⟩ := graft_pendant (arun (S d) (hS d)) d.2.2.2 (ind d)
    let he : parentGraph p ≃g parentGraph (a (S d) (hS d)) :=
      parentGraph_equiv _ _ (e (S d) (hS d)) (by simp [a])
    have hshape : HasShape (parentGraph (g d)) (b d) (parentGraph p) o := by
      change ∃ u : parentGraph p ≃g (parentGraph (g d)).induce (S d : Set (Fin n)), _
      rw [hind]
      refine ⟨he, ?_⟩
      change (e (S d) (hS d) o).1 = (q d).1
      rfl
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_blocks.2 ⟨hS d, hpend⟩, hshape⟩, ?_⟩
    apply graft_few_new (by rw [Fintype.card_fin]; omega) (hS d) (low d) (grun d)
    rw [(hf d.1).2]
    exact (mem_filter.1 d.1.2).2
  let code (d : D) (x : U) := shortcutCode (f d.1) (e (S d) (hS d) x).1
  let send (d : D) : E := ⟨⟨parentGraph (g d), mem_trees.2 (parentGraph_tree (grun d))⟩,
    ⟨⟨b d, hb d⟩, code d⟩⟩
  have hinj : Injective send := by
    intro d d' he
    have hg : g d = g d' := parentGraph_inj (grun d) (grun d')
      (congrArg (fun z : E => z.1.1) he)
    have hb' : b d = b d' := congrArg (fun z : E => z.2.1.1) he
    have hs : S d = S d' := congrArg Prod.fst hb'
    have hw : d.2.2.1 = d'.2.2.1 := congrArg (fun z : Block (Fin n) => z.outer) hb'
    have hc : code d = code d' := congrArg (fun z : E => z.2.2) he
    have heq : f d.1 = f d'.1 := by
      have aux {S T : Finset (Fin n)} (hs₁ : S.card = s) (hs₂ : T.card = s)
          (hst : S = T) {w v : Fin n} (hwv : w = v) {f₁ f₂ : Fin n → Fin n}
          (hl₁ : ∀ x ∈ S, Low f₁ x) (hl₂ : ∀ x ∈ T, Low f₂ x)
          (hi₁ : ∀ x ∈ S, f₁ x ∉ S) (hi₂ : ∀ x ∈ T, f₂ x ∉ T)
          (hg : graft f₁ S w (a S hs₁) (e S hs₁ o) = graft f₂ T v (a T hs₂) (e T hs₂ o))
          (hc : ∀ x : U, shortcutCode f₁ (e S hs₁ x).1 = shortcutCode f₂ (e T hs₂ x).1) : f₁ = f₂ := by
        subst T v
        apply graft_recover hl₁ hl₂ hi₁ hi₂ hg
        intro x hx
        obtain ⟨y, hy⟩ := (e S hs₁).surjective ⟨x, hx⟩
        simpa [hy] using hc y
      exact aux (hS d) (hS d') hs hw (low d) (low d') (ind d) (ind d') hg (congrFun hc)
    have hG : d.1.1 = d'.1.1 := by rw [← (hf d.1).2, ← (hf d'.1).2, heq]
    rcases d with ⟨G, T, w⟩
    rcases d' with ⟨G', T', w'⟩
    have hGG : G = G' := Subtype.ext hG
    subst G'
    have htt : T = T' := Subtype.ext hs
    subst T'
    cases (Subtype.ext hw : w = w')
    rfl
  have hcardD : Fintype.card D = bad.card * (n / 8).choose s * (n - s) := by
    rw [Fintype.card_sigma]
    have hterm (G : bad) : Fintype.card (Σ S : ↥((B G).powersetCard s), {w : Fin n // w ∉ S.1}) =
        (n / 8).choose s * (n - s) := by
      rw [Fintype.card_sigma]
      have hc (S : ↥((B G).powersetCard s)) : Fintype.card {w : Fin n // w ∉ S.1} = n - s := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        simp [(mem_powersetCard.1 S.2).2]
      simp_rw [hc]
      have he := (hB G).1
      change (B G).card = n / 8 at he
      simp [card_powersetCard, he]
    simp_rw [hterm]
    simp [Nat.mul_assoc]
  have hcardE : Fintype.card E ≤ (trees n).card * (6 * s) * (2 * n) ^ s := by
    rw [Fintype.card_sigma]
    have hterm (H : ↥(trees n)) : Fintype.card (↥(few H.1) × (U → (Fin n ⊕ Fin n))) ≤
        (6 * s) * (2 * n) ^ s := by
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
      rw [two_mul]
      apply Nat.mul_le_mul_right
      by_cases h : (shapeBlocks s H.1 (parentGraph p) o).card ≤ 6 * s <;> simp [few, h]
    exact (sum_le_sum (fun H _ => hterm H)).trans_eq (by simp [Nat.mul_assoc])
  have h := (Fintype.card_le_of_injective send hinj).trans hcardE
  rwa [hcardD] at h

/-! ## Permutations of rooted branch shapes -/

private structure Patterns (U I : Type) where
  root : U
  shape : I → SimpleGraph U
  tree : ∀ i, (shape i).IsTree
  apart : ∀ {i j} (e : shape i ≃g shape j), e root = root → i = j

variable {U I : Type} [Fintype U] [Fintype I]

private abbrev Patterns.fits (P : Patterns U I) (G : SimpleGraph V) (b : Block V) (i : I) :=
  HasShape G b (P.shape i) P.root

private noncomputable def Patterns.slots (P : Patterns U I) (G : SimpleGraph V) (i : I) :=
  shapeBlocks (Fintype.card U) G (P.shape i) P.root

private noncomputable def Patterns.used (P : Patterns U I) (G : SimpleGraph V) :=
  (blocks (Fintype.card U) G).filter (fun b => ∃ i, P.fits G b i)

private def Patterns.wins (P : Patterns U I) (i : I) (G : SimpleGraph V) : Prop :=
  ∀ j, j ≠ i → (P.slots G j).card < (P.slots G i).card

omit [Fintype V] [Fintype U] [Fintype I] in
private theorem Patterns.fits_unique (P : Patterns U I) {G : SimpleGraph V} {b : Block V}
    {i j : I} (hi : P.fits G b i) (hj : P.fits G b j) : i = j := by
  obtain ⟨e, he⟩ := shape_unique hi hj
  exact P.apart e he

omit [Fintype I] in
private theorem Patterns.slots_card_iso (P : Patterns U I) {G H : SimpleGraph V}
    (e : G ≃g H) (i : I) : (P.slots G i).card = (P.slots H i).card := by
  classical
  have hm (b : Block V) : mapBlock e.toEquiv b ∈ P.slots H i ↔ b ∈ P.slots G i := by
    simp only [Patterns.slots, shapeBlocks, mem_filter, blocks_map_iff,
      hasShape_map_iff]
  refine card_bij (fun b _ => mapBlock e.toEquiv b) (fun b hb => (hm b).2 hb) ?_ ?_
  · intro b _ c _ h
    simpa only [mapBlock_symm] using congrArg (mapBlock e.toEquiv.symm) h
  · intro b hb
    have he := mapBlock_symm e.toEquiv.symm b
    refine ⟨mapBlock e.toEquiv.symm b, (hm _).1 (he.symm ▸ hb), he⟩

omit [Fintype I] in
private theorem Patterns.wins_iso (P : Patterns U I) (i : I) {G H : SimpleGraph V}
    (e : G ≃g H) : P.wins i G ↔ P.wins i H := by
  simp only [Patterns.wins, P.slots_card_iso e]

private def Patterns.shuffle (P : Patterns U I) (π : Equiv.Perm I) (G H : SimpleGraph V) : Prop :=
  SameFrame (Fintype.card U) G H ∧ ∀ b ∈ blocks (Fintype.card U) G,
    (∀ i, P.fits G b i ↔ P.fits H b (π i)) ∧
    ((¬ ∃ i, P.fits G b i) → G.induce (b.vertices : Set V) = H.induce (b.vertices : Set V))

private theorem Patterns.shuffle_exists (P : Patterns U I) (π : Equiv.Perm I) {G : SimpleGraph V}
    (hG : G.IsTree) (hn : Fintype.card U + Fintype.card U < Fintype.card V) :
    ∃ H, H.IsTree ∧ P.shuffle π G H := by
  classical
  let S := P.used G
  have hv (b : Block V) (hb : b ∈ S) : ∃ A : SimpleGraph (↥(b.vertices : Set V)),
      ∃ e : P.shape (π (mem_filter.1 hb).2.choose) ≃g A, (e P.root).1 = b.root :=
    shape_available (mem_filter.1 hb).1 rfl _ _
  let A (b : Block V) : SimpleGraph (↥(b.vertices : Set V)) :=
    if hb : b ∈ S then (hv b hb).choose else G.induce (b.vertices : Set V)
  obtain ⟨H, hH, hf, hi⟩ := reassemble hn hG S (filter_subset _ _) A (by
    intro b hb
    rw [show A b = (hv b hb).choose by simp [A, hb]]
    exact (hv b hb).choose_spec.choose.isTree_iff.mp (P.tree _))
  refine ⟨H, hH, hf, fun b hb => ?_⟩
  by_cases h : b ∈ S
  · have hs : P.fits G b (mem_filter.1 h).2.choose := (mem_filter.1 h).2.choose_spec
    have hs' : P.fits H b (π (mem_filter.1 h).2.choose) := by
      change ∃ e : P.shape (π (mem_filter.1 h).2.choose) ≃g H.induce (b.vertices : Set V), _
      rw [hi b hb, if_pos h, show A b = (hv b h).choose by simp [A, h]]
      exact (hv b h).choose_spec
    refine ⟨fun i => ⟨fun hx => ?_, fun hx => ?_⟩, fun hn => (hn ⟨_, hs⟩).elim⟩
    · rwa [P.fits_unique hx hs]
    · rwa [π.injective (P.fits_unique hx hs')]
  · have he := (hi b hb).trans (if_neg h)
    have hno : ¬∃ i, P.fits G b i := fun hx => h (mem_filter.2 ⟨hb, hx⟩)
    refine ⟨fun i => iff_of_false (fun hx => hno ⟨i, hx⟩) (fun hx => hno ⟨π i, ?_⟩), fun _ => he.symm⟩
    unfold Patterns.fits HasShape at *
    rwa [← he]

omit [Fintype I] in
private theorem Patterns.shuffle_symm (P : Patterns U I) {π : Equiv.Perm I} {G H : SimpleGraph V}
    (h : P.shuffle π G H) : P.shuffle π.symm H G := by
  refine ⟨⟨h.1.1.symm, fun x y hxy => (h.1.2 x y (h.1.1.symm ▸ hxy)).symm⟩, ?_⟩
  intro b hb
  obtain ⟨hf, hi⟩ := h.2 b (h.1.1.symm ▸ hb)
  have he (j : I) : P.fits H b j ↔ P.fits G b (π.symm j) := by
    simpa using (hf (π.symm j)).symm
  exact ⟨he, fun hn => (hi (fun ⟨i, hi⟩ => hn ⟨π i, (hf i).mp hi⟩)).symm⟩

omit [Fintype I] in
private theorem Patterns.shuffle_slots (P : Patterns U I) {π : Equiv.Perm I} {G H : SimpleGraph V}
    (h : P.shuffle π G H) (i : I) : P.slots G i = P.slots H (π i) := by
  ext b
  simp only [Patterns.slots, shapeBlocks, mem_filter]
  exact ⟨fun ⟨hb, hs⟩ => ⟨h.1.1 ▸ hb, ((h.2 b hb).1 i).mp hs⟩,
    fun ⟨hb, hs⟩ => ⟨h.1.1.symm ▸ hb, ((h.2 b (h.1.1.symm ▸ hb)).1 i).mpr hs⟩⟩

omit [Fintype I] in
private theorem Patterns.shuffle_wins (P : Patterns U I) {π : Equiv.Perm I} {G H : SimpleGraph V}
    (h : P.shuffle π G H) {i : I} (hi : P.wins i G) : P.wins (π i) H := by
  intro j hj
  obtain ⟨k, rfl⟩ := π.surjective j
  rw [← P.shuffle_slots h, ← P.shuffle_slots h]
  exact hi k (fun he => hj (congrArg π he))

private theorem Patterns.shuffle_iso (P : Patterns U I) {π : Equiv.Perm I}
    {G G' H H' : SimpleGraph V} (hH : H.Connected) (hH' : H'.Connected)
    (hn : Fintype.card U + Fintype.card U < Fintype.card V)
    (h : P.shuffle π G H) (h' : P.shuffle π G' H') (e : G ≃g G') : Nonempty (H ≃g H') := by
  have hm (b : Block V) : mapBlock e.toEquiv b ∈ blocks (Fintype.card U) G' ↔
      b ∈ blocks (Fintype.card U) G := blocks_map_iff e b
  have hm' (b : Block V) : mapBlock e.toEquiv b ∈ blocks (Fintype.card U) H' ↔
      b ∈ blocks (Fintype.card U) H := by simpa only [← h.1.1, ← h'.1.1] using hm b
  refine iso_glue hH hH' hn e.toEquiv hm' ?_ ?_
  · intro x y he
    have heG : ∀ b ∈ blocks (Fintype.card U) G, ¬ (x ∈ b.vertices ∧ y ∈ b.vertices) := h.1.1.symm ▸ he
    have heG' (b : Block V) (hb : b ∈ blocks (Fintype.card U) G') :
        ¬ (e x ∈ b.vertices ∧ e y ∈ b.vertices) := by
      have hh := mapBlock_symm e.toEquiv.symm b
      let a := mapBlock e.toEquiv.symm b
      have ha : a ∈ blocks (Fintype.card U) G := (hm a).1 (hh.symm ▸ hb)
      rw [← hh]
      change ¬ (e.toEquiv x ∈ (mapBlock e.toEquiv a).vertices ∧
        e.toEquiv y ∈ (mapBlock e.toEquiv a).vertices)
      simpa only [mapBlock_mem] using heG a ha
    exact (h'.1.2 (e x) (e y) heG').symm.trans
      (e.map_rel_iff.trans (h.1.2 x y heG))
  · intro b hb
    have hbG : b ∈ blocks (Fintype.card U) G := h.1.1.symm ▸ hb
    have hbG' := (hm b).2 hbG
    let c := mapBlock e.toEquiv b
    by_cases he : ∃ i, P.fits G b i
    · obtain ⟨i, hi⟩ := he
      have hG'i : P.fits G' c i := (hasShape_map_iff e b _ _).2 hi
      obtain ⟨p, hp⟩ := ((h.2 b hbG).1 i).mp hi
      obtain ⟨q, hq⟩ := ((h'.2 c hbG').1 i).mp hG'i
      refine ⟨q.comp p.symm, fun x hx => ?_⟩
      have hp' : p.symm x = P.root := p.symm_apply_eq.2 (Subtype.ext (hx.trans hp.symm))
      change (q (p.symm x)).1 = e b.root
      exact (congrArg (fun y => (q y).1) hp').trans hq
    · have he' : ¬∃ i, P.fits G' c i := fun ⟨i, hi⟩ => he ⟨i, (hasShape_map_iff e b _ _).1 hi⟩
      rw [← (h.2 b hbG).2 he, ← (h'.2 c hbG').2 he']
      exact ⟨e.induce (mapBlock_bijOn e.toEquiv b), fun x hx => congrArg e hx⟩

/-! ## Counting isomorphism classes -/

private def graphSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨f.comp e⟩⟩

private abbrev graphClass {n : ℕ} (G : SimpleGraph (Fin n)) : Quotient (graphSetoid n) :=
  Quotient.mk _ G

private theorem equal_class {n : ℕ} {G H : SimpleGraph (Fin n)} :
    graphClass G = graphClass H ↔ Nonempty (G ≃g H) := Quotient.eq

private noncomputable def selectedClasses (n : ℕ) (Q : SimpleGraph (Fin n) → Prop) :=
  ((trees n).filter Q).image graphClass

private theorem class_weight_sum {n : ℕ} (Q : SimpleGraph (Fin n) → Prop)
    (hQ : ∀ {G H : SimpleGraph (Fin n)}, G ≃g H → (Q G ↔ Q H)) :
    (∑ G ∈ (trees n).filter Q, (1 : ℝ) / (classSize G : ℝ)) = (selectedClasses n Q).card := by
  classical
  let S := (trees n).filter Q
  let C := selectedClasses n Q
  let w (G : SimpleGraph (Fin n)) : ℝ := 1 / (classSize G : ℝ)
  have membership (G : SimpleGraph (Fin n)) (hG : G ∈ S) : graphClass G ∈ C :=
    mem_image.2 ⟨G, hG, rfl⟩
  change ∑ G ∈ S, w G = (C.card : ℝ)
  rw [← sum_fiberwise_of_maps_to membership w]
  trans ∑ c ∈ C, (1 : ℝ)
  · apply sum_congr rfl
    intro c hc
    obtain ⟨G, hG, rfl⟩ := mem_image.1 hc
    let X := (trees n).filter (fun H => Nonempty (G ≃g H))
    have he : S.filter (fun H => graphClass H = graphClass G) = X := by
      ext H
      simp only [S, X, mem_filter, equal_class]
      constructor
      · rintro ⟨⟨hht, _⟩, ⟨e⟩⟩
        exact ⟨hht, ⟨e.symm⟩⟩
      · rintro ⟨hht, ⟨e⟩⟩
        exact ⟨⟨hht, (hQ e).mp (mem_filter.1 hG).2⟩, ⟨e.symm⟩⟩
    have hcard : 0 < X.card := card_pos.mpr ⟨G, mem_filter.2 ⟨(mem_filter.1 hG).1, ⟨Iso.refl⟩⟩⟩
    have hw (H : SimpleGraph (Fin n)) (hh : H ∈ X) : w H = 1 / (X.card : ℝ) := by
      obtain ⟨e⟩ := (mem_filter.1 hh).2
      have heq : ((trees n).filter (fun J => Nonempty (H ≃g J))) = X := by
        ext J
        simp only [X, mem_filter]
        exact and_congr_right (fun _ => ⟨fun ⟨f⟩ => ⟨f.comp e⟩, fun ⟨f⟩ => ⟨f.comp e.symm⟩⟩)
      simp only [w, classSize, heq]
    rw [he, sum_congr rfl hw, sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (by exact_mod_cast hcard.ne')
  · simp

private theorem probUnlabelled_classes {n : ℕ} (Q : SimpleGraph (Fin n) → Prop)
    (hQ : ∀ {G H : SimpleGraph (Fin n)}, G ≃g H → (Q G ↔ Q H)) :
    probUnlabelled n Q = (selectedClasses n Q).card / ((selectedClasses n (fun _ => True)).card : ℝ) := by
  classical
  rw [probUnlabelled, class_weight_sum Q hQ, ← class_weight_sum (fun _ => True) (fun _ => Iff.rfl)]
  simp

private theorem Patterns.unlabelled_bound (P : Patterns U I) (i₀ : I) (n : ℕ)
    (hn : Fintype.card U + Fintype.card U < n) :
    probUnlabelled n (P.wins i₀) ≤ 1 / (Fintype.card I : ℝ) := by
  classical
  let C := selectedClasses n (P.wins i₀)
  let T := selectedClasses n (fun _ => True)
  have hrep (x : C) : ∃ G, G ∈ (trees n).filter (P.wins i₀) ∧ graphClass G = x.1 :=
    mem_image.1 x.2
  let repr (x : C) := (hrep x).choose
  have hre (x : C) := (hrep x).choose_spec
  let π (i : I) : Equiv.Perm I := Equiv.swap i₀ i
  have hsh (x : C × I) : ∃ H, H.IsTree ∧ P.shuffle (π x.2) (repr x.1) H :=
    P.shuffle_exists _ (mem_trees.1 (mem_filter.1 (hre x.1).1).1) (by simpa)
  let H (x : C × I) := (hsh x).choose
  have hH (x : C × I) := (hsh x).choose_spec
  have hw (x : C × I) : P.wins x.2 (H x) := by
    simpa [π] using P.shuffle_wins (hH x).2 (mem_filter.1 (hre x.1).1).2
  let send (x : C × I) : T := ⟨graphClass (H x), by
    change graphClass (H x) ∈ selectedClasses n (fun _ => True)
    simp only [selectedClasses, filter_true, mem_image]
    exact ⟨H x, mem_trees.2 (hH x).1, rfl⟩⟩
  have hinj : Injective send := by
    intro x y he
    obtain ⟨e⟩ := equal_class.1 (congrArg Subtype.val he)
    have hxy : x.2 = y.2 := by
      by_contra hn
      have hx := (P.wins_iso x.2 e).1 (hw x) y.2 (Ne.symm hn)
      exact (not_lt_of_ge hx.le) (hw y x.2 hn)
    have hX := P.shuffle_symm (hH x).2
    have hY : P.shuffle (π x.2).symm (H y) (repr y.1) :=
      Eq.mp (congrArg (fun i => P.shuffle (π i).symm (H y) (repr y.1)) hxy.symm)
        (P.shuffle_symm (hH y).2)
    have hiso := P.shuffle_iso (mem_trees.1 (mem_filter.1 (hre x.1).1).1).connected
      (mem_trees.1 (mem_filter.1 (hre y.1).1).1).connected (by simpa) hX hY e
    exact Prod.ext (Subtype.ext ((hre x.1).2.symm.trans ((equal_class.2 hiso).trans (hre y.1).2))) hxy
  have hc : C.card * Fintype.card I ≤ T.card := by
    simpa using Fintype.card_le_of_injective send hinj
  rw [probUnlabelled_classes _ (P.wins_iso i₀)]
  change (C.card : ℝ) / (T.card : ℝ) ≤ _
  by_cases hT : T.card = 0
  · simp [hT]
  · rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hT) (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i₀⟩)]
    simpa using (show (C.card : ℝ) * (Fintype.card I : ℝ) ≤ (T.card : ℝ) by exact_mod_cast hc)

/-! ## The labelled weight of the competing shapes -/

private theorem map_eq_of_iso {X Y : Type} {A : SimpleGraph X} {B : SimpleGraph Y}
    (e : A ≃g B) : A.map e.toEquiv = B := by
  ext x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  exact ((Iso.map e.toEquiv A).map_rel_iff).trans e.map_rel_iff.symm

private theorem map_inj_of_rigid {X Y : Type} {A : SimpleGraph X} {r : X}
    (rigid : ∀ (e : A ≃g A), e r = r → ∀ x, e x = x) (p q : X ≃ Y) (hpq : p r = q r)
    (he : A.map p = A.map q) : p = q := by
  let j : A ≃g A.map p :=
    { toEquiv := q
      map_rel_iff' := by
        intro x y
        rw [he]
        exact (Iso.map q A).map_rel_iff }
  have hj (x : X) : j x = q x := rfl
  let e := j.symm.comp (Iso.map p A)
  have he' (x : X) : j (e x) = p x := j.apply_symm_apply (p x)
  have hr : e r = r := j.injective ((he' r).trans (hpq.trans (hj r).symm))
  ext x
  exact (he' x).symm.trans ((congrArg j (rigid e hr x)).trans (hj x))

private theorem same_slots_after_replacement {n : ℕ} (P : Patterns U I)
    {G H : SimpleGraph (Fin n)} (hG : G.Connected) (hH : H.Connected)
    (hn : Fintype.card U + Fintype.card U < n) {b : Block (Fin n)}
    (hb : b ∈ P.used G) (hc : H.induce (b.vertices : Set (Fin n)) |>.Preconnected)
    (hb' : ∃ i, P.fits H b i)
    (hout : ∀ x y, ¬ (x ∈ b.vertices ∧ y ∈ b.vertices) → (G.Adj x y ↔ H.Adj x y)) :
    P.used G = P.used H := by
  have hf := replace_blocks (by simpa using hn) hG hH (mem_filter.1 hb).1 hc hout
  ext c
  by_cases hh : c = b
  · subst c
    exact iff_of_true hb (mem_filter.2 ⟨hf ▸ (mem_filter.1 hb).1, hb'⟩)
  · simp only [Patterns.used, mem_filter, ← hf]
    refine and_congr_right (fun h => ?_)
    have hd := block_disjoint (by simpa using hn) hG h (mem_filter.1 hb).1 hh
    have he : G.induce (c.vertices : Set (Fin n)) = H.induce (c.vertices : Set (Fin n)) := by
      ext x y
      exact hout x y (fun h => Finset.disjoint_left.mp hd x.2 h.1)
    have match_eq (i : I) : P.fits G c i ↔ P.fits H c i := by
      unfold Patterns.fits HasShape
      rw [he]
    exact exists_congr match_eq

private noncomputable def Patterns.lowSlots (P : Patterns U I) (i₀ : I) (G : SimpleGraph V) :=
  (P.used G).filter (fun b => ¬P.fits G b i₀)

/-- Give each marked branch the reciprocal of the number of eligible branches in its tree.
Replacing a marked competing shape by the rigid shape preserves this weight. Distinct rooted
automorphisms of the competing shape give distinct labellings of the replacement. -/
private theorem Patterns.mass_bound (P : Patterns U I) (i₀ : I) (L n : ℕ)
    (hn : Fintype.card U + Fintype.card U < n)
    (rigid : ∀ e : P.shape i₀ ≃g P.shape i₀, e P.root = P.root → ∀ x, e x = x)
    (large : ∀ i, i ≠ i₀ → Nonempty (Fin L ↪ {e : P.shape i ≃g P.shape i // e P.root = P.root})) :
    (L : ℝ) * (∑ G ∈ trees n, ((P.lowSlots i₀ G).card : ℝ) / (P.used G).card) ≤
      (Fintype.card I : ℝ) * ((trees n).card : ℝ) := by
  classical
  let src := ((trees n).sigma (P.lowSlots i₀)) ×ˢ (univ : Finset (Fin L))
  let dst := ((trees n).sigma (fun G => P.slots G i₀)) ×ˢ (univ : Finset I)
  let b (d : src) : Block (Fin n) := d.1.1.2
  let G (d : src) : SimpleGraph (Fin n) := d.1.1.1
  have ht (d : src) : (G d).IsTree := mem_trees.1 (mem_sigma.1 (mem_product.1 d.2).1).1
  have hl (d : src) : b d ∈ P.lowSlots i₀ (G d) := (mem_sigma.1 (mem_product.1 d.2).1).2
  let i (d : src) : I := (mem_filter.1 (mem_filter.1 (hl d)).1).2.choose
  have hi (d : src) : P.fits (G d) (b d) (i d) := (mem_filter.1 (mem_filter.1 (hl d)).1).2.choose_spec
  have hne (d : src) : i d ≠ i₀ := fun h => (mem_filter.1 (hl d)).2 (h ▸ hi d)
  let a (d : src) := (large (i d) (hne d)).some d.1.2
  let e (d : src) := (hi d).choose.comp (a d).1
  have he (d : src) : (e d P.root).1 = (b d).root := by
    change (((hi d).choose) ((a d).1 P.root)).1 = _
    rw [(a d).2]
    exact (hi d).choose_spec
  let A (d : src) := (P.shape i₀).map (e d).toEquiv
  have hA (d : src) : (A d).IsTree := (Iso.map (e d).toEquiv _).isTree_iff.mp (P.tree i₀)
  have hex (d : src) := replace_pendant (ht d)
    (mem_blocks.1 (mem_filter.1 (mem_filter.1 (hl d)).1).1).2 (A d) (hA d)
  let H (d : src) := (hex d).choose
  have hH (d : src) := (hex d).choose_spec
  have hiH (d : src) : P.fits (H d) (b d) i₀ := by
    change ∃ p : P.shape i₀ ≃g (H d).induce ((b d).vertices : Set (Fin n)), _
    rw [(hH d).2.1]
    exact ⟨Iso.map (e d).toEquiv _, he d⟩
  have hused (d : src) : P.used (G d) = P.used (H d) := same_slots_after_replacement P
    (ht d).connected (hH d).1.connected hn (mem_filter.1 (hl d)).1
    (by rw [(hH d).2.1]; exact (hA d).connected.preconnected) ⟨i₀, hiH d⟩ (hH d).2.2
  let send (d : src) : dst := ⟨(⟨H d, b d⟩, i d), mem_product.2
    ⟨mem_sigma.2 ⟨mem_trees.2 (hH d).1, mem_filter.2
      ⟨(mem_filter.1 (show b d ∈ P.used (H d) from hused d ▸ (mem_filter.1 (hl d)).1)).1,
        hiH d⟩⟩, mem_univ _⟩⟩
  have hinj : Injective send := by
    intro d d' hh
    have hB : b d = b d' := congrArg (fun x : dst => x.1.1.2) hh
    have hT : H d = H d' := congrArg (fun x : dst => x.1.1.1) hh
    have hI : i d = i d' := congrArg (fun x : dst => x.1.2) hh
    have aux {G G' H H' : SimpleGraph (Fin n)} {b b' : Block (Fin n)} {j j' : I}
        (hb : b = b') (hH : H = H') (hj : j = j')
        (p : P.shape j ≃g G.induce (b.vertices : Set (Fin n)))
        (p' : P.shape j' ≃g G'.induce (b'.vertices : Set (Fin n)))
        (hpr : (p P.root).1 = b.root) (hpr' : (p' P.root).1 = b'.root)
        (h₁ : H.induce (b.vertices : Set (Fin n)) = (P.shape i₀).map p.toEquiv)
        (h₁' : H'.induce (b'.vertices : Set (Fin n)) = (P.shape i₀).map p'.toEquiv)
        (ho : ∀ x y, ¬ (x ∈ b.vertices ∧ y ∈ b.vertices) → (G.Adj x y ↔ H.Adj x y))
        (ho' : ∀ x y, ¬ (x ∈ b'.vertices ∧ y ∈ b'.vertices) → (G'.Adj x y ↔ H'.Adj x y)) :
        G = G' ∧ (∀ x, (p x).1 = (p' x).1) := by
      subst b' H' j'
      have hp := map_inj_of_rigid rigid p.toEquiv p'.toEquiv (Subtype.ext (hpr.trans hpr'.symm))
        (h₁.symm.trans h₁')
      have heq : G.induce (b.vertices : Set (Fin n)) = G'.induce (b.vertices : Set (Fin n)) := by
        rw [← map_eq_of_iso p, ← map_eq_of_iso p', hp]
      refine ⟨?_, fun x => congrArg (fun t : U ≃ ↥(b.vertices : Set (Fin n)) => (t x).1) hp⟩
      ext x y
      by_cases h : x ∈ b.vertices ∧ y ∈ b.vertices
      · exact Iff.of_eq (congrArg (fun B : SimpleGraph (↥(b.vertices : Set (Fin n))) =>
          B.Adj ⟨x, h.1⟩ ⟨y, h.2⟩) heq)
      · exact (ho _ _ h).trans (ho' _ _ h).symm
    obtain ⟨hG, hp⟩ := aux hB hT hI (e d) (e d') (he d) (he d') (hH d).2.1
      (hH d').2.1 (hH d).2.2 (hH d').2.2
    have marked : d.1.1 = d'.1.1 := Sigma.ext hG (heq_of_eq hB)
    have ht : d.1.2 = d'.1.2 := by
      let d₀ : src := ⟨(d'.1.1, d.1.2), mem_product.2 ⟨(mem_product.1 d'.2).1, mem_univ _⟩⟩
      have hd : d = d₀ := Subtype.ext (Prod.ext marked rfl)
      rw [hd] at hp
      have hauto : a d₀ = a d' := by
        apply Subtype.ext
        ext x
        apply (hi d').choose.injective
        apply Subtype.ext
        exact hp x
      exact (large (i d') (hne d')).some.injective hauto
    exact Subtype.ext (Prod.ext marked ht)
  let W (p : (Σ _ : SimpleGraph (Fin n), Block (Fin n)) × I) : ℝ := ((P.used p.1.1).card : ℝ)⁻¹
  have hsum : (∑ d ∈ src, ((P.used d.1.1).card : ℝ)⁻¹) ≤ ∑ d ∈ dst, W d := by
    let F (d : src) := (send d).1
    have hF : Injective F := Subtype.val_injective.comp hinj
    have hs : (univ.image F) ⊆ dst := by
      intro x hx
      obtain ⟨d, _, rfl⟩ := mem_image.1 hx
      exact (send d).2
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => by positivity))
    rw [sum_image hF.injOn]
    rw [← sum_attach src]
    apply sum_congr rfl
    intro d _
    change ((P.used (G d)).card : ℝ)⁻¹ = ((P.used (H d)).card : ℝ)⁻¹
    rw [hused d]
  have hdst : (∑ d ∈ dst, W d) ≤ (Fintype.card I : ℝ) * ((trees n).card : ℝ) := by
    simp only [dst, W, sum_product, sum_const, card_univ, nsmul_eq_mul, sum_sigma]
    calc
      _ = ∑ G ∈ trees n, (Fintype.card I : ℝ) *
          ((P.slots G i₀).card / ((P.used G).card : ℝ)) := by
        apply sum_congr rfl
        intro G _
        rw [div_eq_mul_inv]
        ring
      _ ≤ ∑ _G ∈ trees n, (Fintype.card I : ℝ) := by
        apply sum_le_sum
        intro G _
        have hc : (P.slots G i₀).card ≤ (P.used G).card := card_mono (fun b hb =>
          mem_filter.2 ⟨(mem_filter.1 hb).1, ⟨i₀, (mem_filter.1 hb).2⟩⟩)
        by_cases h : (P.used G).card = 0
        · simp [h]
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left
            ((div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).2 (by exact_mod_cast hc))
            (show 0 ≤ (Fintype.card I : ℝ) by positivity)
      _ = _ := by simp [mul_comm]
  refine le_trans (le_of_eq ?_) (hsum.trans hdst)
  simp only [src, sum_product, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sigma,
    div_eq_mul_inv, mul_sum]
  apply sum_congr rfl
  intro G _
  ring

/-! ## Probability bounds and the diagonal limit -/

private theorem trees_card_pos (n : ℕ) (hn : 0 < n) : 0 < (trees n).card := by
  let r : Fin n := ⟨0, hn⟩
  let f (_ : Fin n) := r
  exact card_pos.2 ⟨parentGraph f, mem_trees.2 (parentGraph_tree (r := r)
    ⟨rfl, fun _ => ⟨1, rfl⟩⟩)⟩

private theorem avoid_shape_small (A : SimpleGraph U) (hA : A.IsTree) (o : U)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    probLabelled n (fun G => (shapeBlocks (Fintype.card U) G A o).card = 0) ≤ ε := by
  classical
  let s := Fintype.card U
  let C : ℝ := (6 * (s : ℝ)) * 32 ^ s * s.factorial
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop (max (16 * (s + 1)) (M + s))] with n hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hns : s ≤ n := by omega
  have hnpos : 0 < ((n - s : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (show s < n by omega)
  have hchoose : (n : ℝ) ^ s ≤ 16 ^ s * (s.factorial : ℝ) * ((n / 8).choose s : ℝ) := by
    have hh : n ^ s ≤ 16 ^ s * (n / 8).descFactorial s := calc
      n ^ s = ∏ _i ∈ range s, n := by simp
      _ ≤ ∏ i ∈ range s, (16 * (n / 8 - i)) := prod_le_prod' (fun i hi => by
        have := mem_range.1 hi
        omega)
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range, Nat.descFactorial_eq_prod_range]
    rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc] at hh
    exact_mod_cast hh
  let B := ((trees n).filter (fun G => (shapeBlocks s G A o).card = 0)).card
  let T := (trees n).card
  have hT : 0 < (T : ℝ) := by exact_mod_cast trees_card_pos n (by omega)
  have hc : (B : ℝ) * ((n / 8).choose s : ℝ) * ((n - s : ℕ) : ℝ) ≤
      (T : ℝ) * (6 * (s : ℝ)) * (2 * (n : ℝ)) ^ s := by
    exact_mod_cast avoid_shape_count A hA o n (by omega) (by change 2 * s < n; omega)
  have hh : (B : ℝ) * (n : ℝ) ^ s * ((n - s : ℕ) : ℝ) ≤
      (T : ℝ) * C * (n : ℝ) ^ s := calc
    _ ≤ (B : ℝ) * (16 ^ s * (s.factorial : ℝ) * ((n / 8).choose s : ℝ)) *
        ((n - s : ℕ) : ℝ) := by gcongr
    _ = (16 ^ s * (s.factorial : ℝ)) *
        ((B : ℝ) * ((n / 8).choose s : ℝ) * ((n - s : ℕ) : ℝ)) := by ring
    _ ≤ (16 ^ s * (s.factorial : ℝ)) * ((T : ℝ) * (6 * (s : ℝ)) * (2 * (n : ℝ)) ^ s) := by
      gcongr
    _ = _ := by
      unfold C
      rw [mul_pow, show (32 : ℝ) = 16 * 2 by norm_num, mul_pow]
      ring
  have hh' : (B : ℝ) * ((n - s : ℕ) : ℝ) ≤ (T : ℝ) * C := by
    apply (mul_le_mul_iff_left₀ (pow_pos hn₀ s)).1
    calc
      _ = (B : ℝ) * (n : ℝ) ^ s * ((n - s : ℕ) : ℝ) := by ring
      _ ≤ _ := hh
  rw [probLabelled]
  have he (d : DecidablePred (fun G : SimpleGraph (Fin n) =>
      (shapeBlocks (Fintype.card U) G A o).card = 0)) :
      (@Finset.filter _ _ d (trees n)).card = B := by
    unfold B
    apply congrArg Finset.card
    ext G
    simp [s]
  rw [he]
  change (B : ℝ) / (T : ℝ) ≤ ε
  rw [div_le_iff₀ hT]
  apply (mul_le_mul_iff_left₀ hnpos).1
  refine hh'.trans ?_
  have hMN : (M : ℝ) ≤ ((n - s : ℕ) : ℝ) := by exact_mod_cast (show M ≤ n - s by omega)
  have hC : C ≤ ε * ((n - s : ℕ) : ℝ) := by
    have h := (div_lt_iff₀ hε).1 (lt_of_lt_of_le hM hMN)
    simpa [mul_comm] using h.le
  calc
    _ ≤ (T : ℝ) * (ε * ((n - s : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hC hT.le
    _ = _ := by ring

private theorem Patterns.failure_bound (P : Patterns U I) (i₀ : I) (L n : ℕ)
    (hL : 0 < L) (hn : Fintype.card U + Fintype.card U < n)
    (rigid : ∀ e : P.shape i₀ ≃g P.shape i₀, e P.root = P.root → ∀ x, e x = x)
    (large : ∀ i, i ≠ i₀ → Nonempty (Fin L ↪ {e : P.shape i ≃g P.shape i // e P.root = P.root})) :
    1 - probLabelled n (P.wins i₀) ≤
      probLabelled n (fun G => (P.slots G i₀).card = 0) + 2 * (Fintype.card I : ℝ) / L := by
  classical
  let t := trees n
  let X := t.filter (fun G => ¬ P.wins i₀ G)
  let Y := t.filter (fun G => (P.slots G i₀).card = 0)
  let f (G : SimpleGraph (Fin n)) : ℝ := ((P.lowSlots i₀ G).card : ℝ) / (P.used G).card
  have hX : (X.card : ℝ) ≤ (Y.card : ℝ) + 2 * ∑ G ∈ t, f G := by
    -- Each tree with a nonempty collection of prescribed branches and no winning path
    -- has at least half of its prescribed branches in the other shapes.
    change ((t.filter (fun G => ¬ P.wins i₀ G)).card : ℝ) ≤
      ((t.filter (fun G => (P.slots G i₀).card = 0)).card : ℝ) + 2 * ∑ G ∈ t, f G
    calc
      _ = ∑ G ∈ t, (if ¬P.wins i₀ G then (1 : ℝ) else 0) := (sum_boole _ _).symm
      _ ≤ ∑ G ∈ t, ((if (P.slots G i₀).card = 0 then (1 : ℝ) else 0) + 2 * f G) := by
        apply sum_le_sum
        intro G hG
        have hf : 0 ≤ f G := by positivity
        by_cases hw : P.wins i₀ G
        · simp only [hw, not_true_eq_false, if_false]
          positivity
        simp only [hw, not_false_eq_true, if_true]
        by_cases h0 : (P.slots G i₀).card = 0
        · simp [h0, hf]
        · simp only [h0, if_false, zero_add]
          simp only [Patterns.wins, not_forall, not_lt] at hw
          obtain ⟨i, hi, hle⟩ := hw
          have hlow : P.slots G i ⊆ P.lowSlots i₀ G := by
            intro b hb
            obtain ⟨hb, hp⟩ := mem_filter.1 hb
            exact mem_filter.2 ⟨mem_filter.2 ⟨hb, ⟨i, hp⟩⟩, fun h => hi (P.fits_unique hp h)⟩
          have he : (P.used G).filter (fun b => P.fits G b i₀) = P.slots G i₀ := by
            ext b
            simp only [Patterns.used, Patterns.slots, shapeBlocks, mem_filter]
            exact ⟨fun ⟨⟨hb, _⟩, hs⟩ => ⟨hb, hs⟩, fun ⟨hb, hs⟩ => ⟨⟨hb, ⟨i₀, hs⟩⟩, hs⟩⟩
          have hsum := (P.used G).card_filter_add_card_filter_not (fun b => P.fits G b i₀)
          rw [he] at hsum
          change _ + (P.lowSlots i₀ G).card = _ at hsum
          have hm : (P.used G).card ≤ 2 * (P.lowSlots i₀ G).card := by
            have := card_mono hlow
            omega
          have hh : 0 < ((P.used G).card : ℝ) := by
            exact_mod_cast (show 0 < (P.used G).card by omega)
          dsimp [f]
          rw [← mul_div_assoc, le_div_iff₀ hh, one_mul]
          exact_mod_cast hm
      _ = (Y.card : ℝ) + 2 * ∑ G ∈ t, f G := by rw [sum_add_distrib, sum_boole, mul_sum]
  have hT : 0 < (t.card : ℝ) := by exact_mod_cast trees_card_pos n (by omega)
  have hcomp : 1 - probLabelled n (P.wins i₀) = (X.card : ℝ) / t.card := by
    rw [sub_eq_iff_eq_add, probLabelled, ← add_div]
    refine (eq_div_iff hT.ne').2 ?_
    have he := t.card_filter_add_card_filter_not (P.wins i₀)
    change (t.filter (P.wins i₀)).card + X.card = t.card at he
    have heR : ((t.filter (P.wins i₀)).card : ℝ) + X.card = t.card := by exact_mod_cast he
    simpa [add_comm] using heR.symm
  have hm := P.mass_bound i₀ L n hn rigid large
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
  have hmass : 2 * (∑ G ∈ t, f G) ≤ (2 * (Fintype.card I : ℝ) / L) * t.card := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hLR).2
    have h := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 2 by norm_num)
    convert h using 1 <;> ring
  rw [hcomp, probLabelled]
  have he (d : DecidablePred (fun G : SimpleGraph (Fin n) => (P.slots G i₀).card = 0)) :
      (@Finset.filter _ _ d (trees n)).card = Y.card := by
    unfold Y t
    apply congrArg Finset.card
    ext G
    simp
  rw [he]
  change (X.card : ℝ) / t.card ≤ (Y.card : ℝ) / t.card + 2 * (Fintype.card I : ℝ) / L
  rw [div_le_iff₀ hT, add_mul, div_mul_cancel₀ _ hT.ne']
  exact hX.trans (add_le_add (le_refl _) hmass)

private def stageMultiplicity (k : ℕ) : ℕ := 4 * (k + 1)^2

private def stageSize (k : ℕ) : ℕ := k + stageMultiplicity k + 2

private def stageHeight (k : ℕ) (i : Fin (k + 1)) : ℕ :=
  if i = 0 then stageSize k - 1 else i.val

private def stagePatterns (k : ℕ) : Patterns (Fin (stageSize k + 1)) (Fin (k + 1)) where
  root := 0
  shape i := parentGraph (broomParent (stageHeight k i))
  tree i := parentGraph_tree (broom_runs (stageHeight k i))
  apart := by
    intro i j e he
    have hh (u : Fin (k + 1)) : stageHeight k u < stageSize k := by
      have hu := u.isLt
      by_cases h : u = 0
      · rw [stageHeight, if_pos h]
        unfold stageSize
        omega
      · rw [stageHeight, if_neg h]
        unfold stageSize
        omega
    have hs := broom_apart (hh i) (hh j) e he
    have hi := i.isLt
    have hj := j.isLt
    by_cases h₁ : i = 0 <;> by_cases h₂ : j = 0
    · exact h₁.trans h₂.symm
    · simp [stageHeight, h₁, h₂] at hs
      unfold stageSize at hs
      omega
    · simp [stageHeight, h₁, h₂] at hs
      unfold stageSize at hs
      omega
    · apply Fin.ext
      simpa [stageHeight, h₁, h₂] using hs

private theorem stage_rigid (k : ℕ) (e : (stagePatterns k).shape 0 ≃g (stagePatterns k).shape 0)
    (he : e (stagePatterns k).root = (stagePatterns k).root) (x : Fin (stageSize k + 1)) : e x = x := by
  exact broom_path_rigid e he x

private theorem stage_many (k : ℕ) (i : Fin (k + 1)) (hi : i ≠ 0) :
    Nonempty (Fin (stageMultiplicity k) ↪
      {e : (stagePatterns k).shape i ≃g (stagePatterns k).shape i //
        e (stagePatterns k).root = (stagePatterns k).root}) := by
  apply broom_many_aut
  rw [stageHeight, if_neg hi]
  have := i.isLt
  unfold stageSize
  omega

private theorem stage_estimates (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      1 - probLabelled n ((stagePatterns k).wins 0) ≤ 1 / ((k : ℝ) + 1) ∧
      probUnlabelled n ((stagePatterns k).wins 0) ≤ 1 / ((k : ℝ) + 1) := by
  have hp : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
  let P := stagePatterns k
  have hL : 0 < stageMultiplicity k := by unfold stageMultiplicity; positivity
  filter_upwards [avoid_shape_small (P.shape 0) (P.tree 0) P.root hp,
    eventually_gt_atTop (2 * (stageSize k + 1))] with n ha hn
  have hn' : Fintype.card (Fin (stageSize k + 1)) + Fintype.card (Fin (stageSize k + 1)) < n := by
    simpa [two_mul] using hn
  constructor
  · have h := P.failure_bound 0 (stageMultiplicity k) n hL hn' (stage_rigid k) (stage_many k)
    have h' := h.trans (add_le_add ha le_rfl)
    have calc_eq : 1 / (2 * ((k : ℝ) + 1)) + 2 * (Fintype.card (Fin (k + 1)) : ℝ) /
        (stageMultiplicity k : ℝ) = 1 / ((k : ℝ) + 1) := by
      simp only [Fintype.card_fin, stageMultiplicity, Nat.cast_mul, Nat.cast_pow, Nat.cast_succ]
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    exact h'.trans_eq calc_eq
  · simpa using P.unlabelled_bound 0 n hn'

private theorem probLabelled_le_one (n : ℕ) (Q : SimpleGraph (Fin n) → Prop) :
    probLabelled n Q ≤ 1 := by
  classical
  by_cases h : (trees n).card = 0
  · simp [probLabelled, h]
  · change (((trees n).filter Q).card : ℝ) / ((trees n).card : ℝ) ≤ 1
    exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).2
      (by exact_mod_cast card_le_card (filter_subset Q (trees n)))

private theorem probUnlabelled_nonneg (n : ℕ) (Q : SimpleGraph (Fin n) → Prop) :
    0 ≤ probUnlabelled n Q := by
  unfold probUnlabelled
  positivity

end OMA.Mo314661

open OMA.Mo314661 OMA.S_mo_314661 in
theorem OMA.solution : type_of% @OMA.S_mo_314661.main := by
  classical
  have hex (k : ℕ) := eventually_atTop.1 (stage_estimates k)
  choose N hN using hex
  let S (n : ℕ) := (range (n + 1)).filter (fun k => N k ≤ n)
  let a (n : ℕ) := if h : (S n).Nonempty then (S n).max' h else 0
  let P (n : ℕ) := (stagePatterns (a n)).wins (V := Fin n) 0
  have bound (k n : ℕ) (hn : max k (N k) ≤ n) : k ≤ a n ∧ N (a n) ≤ n := by
    have hk : k ∈ S n := by
      simp only [S, mem_filter, mem_range]
      exact ⟨by omega, le_trans (le_max_right _ _) hn⟩
    have hs : (S n).Nonempty := ⟨k, hk⟩
    simp only [a, dif_pos hs]
    exact ⟨le_max' _ _ hk, (mem_filter.1 (max'_mem _ hs)).2⟩
  have converge (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ n ≥ M,
      1 - probLabelled n (P n) < ε ∧ probUnlabelled n (P n) < ε := by
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ⟨max k (N k), fun n hn => ?_⟩
    obtain ⟨hka, ha⟩ := bound k n hn
    obtain ⟨hl, hu⟩ := hN (a n) n ha
    have hlt : 1 / ((a n : ℝ) + 1) < ε := by
      apply (div_lt_iff₀ (by positivity)).2
      have h := (div_lt_iff₀ hε).1 hk
      have hle : (k : ℝ) ≤ (a n : ℝ) := by exact_mod_cast hka
      nlinarith
    exact ⟨hl.trans_lt hlt, hu.trans_lt hlt⟩
  refine ⟨P, fun n G H ⟨e⟩ => (stagePatterns (a n)).wins_iso 0 e, Or.inr ⟨?_, ?_⟩⟩
  · apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨M, hM⟩ := converge ε hε
    refine ⟨M, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (probLabelled_le_one n _)), neg_sub]
    exact (hM n hn).1
  · apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨M, hM⟩ := converge ε hε
    refine ⟨M, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probUnlabelled_nonneg n _)]
    exact (hM n hn).2
