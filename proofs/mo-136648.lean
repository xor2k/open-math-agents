import OMAStatements.S_mo_136648

/-!
# Proof of orbit-counting formulas for graphs with specified root-distance profiles

This file proves `OMA.S_mo_136648.main` by establishing the general identity
`classCount d rooted trees cap = labeledSum d rooted trees cap` for all `k`, `d`,
`rooted`, `trees`, and `cap`:
1. `fixedLayers d G` is equivalent to `∀ v, G.dist (root d) v = level v` for connected `G`.
2. Every isomorphism class of eligible graphs contains a representative in `fixedLayers`.
3. Within each isomorphism class, counting layer-preserving relabelings from a fixed
   layered representative in two ways (by image graph vs. by preimage of `root d`) equates
   `∏ i, (d i)!` with the automorphism-weighted sum over layered representatives.
-/

namespace OMA.P_mo_136648

open OMA.S_mo_136648 Finset
open scoped BigOperators Classical

private lemma level_eq_zero_iff {k : ℕ} {d : Fin k → ℕ} (v : Vertex d) :
    level (d := d) v = 0 ↔ v = root d := by
  cases v with
  | inl u =>
    cases u
    simp [level, root]
  | inr p =>
    simp [level, root]

private lemma card_level_eq {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    {v : Vertex d | level (d := d) v = i.val + 1}.ncard = d i := by
  have heq : {v : Vertex d | level (d := d) v = i.val + 1} =
      Set.range (fun j : Fin (d i) => (Sum.inr ⟨i, j⟩ : Vertex d)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro hv
      cases v with
      | inl _ => simp [level] at hv
      | inr p =>
        simp only [level] at hv
        have hi : p.1 = i := Fin.ext (by omega)
        subst hi
        exact ⟨p.2, rfl⟩
    · rintro ⟨j, rfl⟩
      simp [level]
  rw [heq, Set.ncard_range_of_injective]
  · simp
  · intro j₁ j₂ h
    injection h with h1
    exact eq_of_heq (Sigma.ext_iff.mp h1).2

private lemma set_ncard_eq_fintype_card {α : Type*} [Fintype α] (P : α → Prop) :
    {x : α | P x}.ncard = Fintype.card {x : α // P x} := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rfl

private lemma iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    H.dist (e u) (e v) = G.dist u v := by
  apply le_antisymm
  · by_cases hr : G.Reachable u v
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      exact (H.dist_le (p.map e.toHom)).trans (by rw [SimpleGraph.Walk.length_map, hp])
    · have hr' : ¬ H.Reachable (e u) (e v) := fun h =>
        hr ((SimpleGraph.Iso.reachable_iff (φ := e)).mp h)
      rw [SimpleGraph.dist_eq_zero_of_not_reachable hr']
      exact Nat.zero_le _
  · by_cases hr' : H.Reachable (e u) (e v)
    · obtain ⟨q, hq⟩ := hr'.exists_walk_length_eq_dist
      have hlen : (q.map e.symm.toHom).length = q.length := SimpleGraph.Walk.length_map e.symm.toHom q
      have hle : G.dist u v ≤ (q.map e.symm.toHom).length := by
        simpa using G.dist_le (q.map e.symm.toHom)
      exact hle.trans (by rw [hlen, hq])
    · have hr : ¬ G.Reachable u v := fun h =>
        hr' ((SimpleGraph.Iso.reachable_iff (φ := e)).mpr h)
      rw [SimpleGraph.dist_eq_zero_of_not_reachable hr]
      exact Nat.zero_le _

private lemma iso_diam_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.diam = H.diam := by
  have he : G.ediam = H.ediam := by
    simp only [SimpleGraph.ediam_eq_iSup_iSup_edist]
    apply le_antisymm
    · refine iSup_le fun u => iSup_le fun v => ?_
      have h1 : G.edist u v = H.edist (e u) (e v) := by
        by_cases hr : G.Reachable u v
        · have hr' := (SimpleGraph.Iso.reachable_iff (φ := e)).mpr hr
          rw [← hr.coe_dist_eq_edist, ← hr'.coe_dist_eq_edist, iso_dist_eq e]
        · have hr' : ¬ H.Reachable (e u) (e v) := fun h =>
            hr ((SimpleGraph.Iso.reachable_iff (φ := e)).mp h)
          rw [SimpleGraph.edist_eq_top_of_not_reachable hr,
            SimpleGraph.edist_eq_top_of_not_reachable hr']
      rw [h1]
      exact le_iSup_of_le (e u) (le_iSup_of_le (e v) le_rfl)
    · refine iSup_le fun u' => iSup_le fun v' => ?_
      have h1 : H.edist u' v' = G.edist (e.symm u') (e.symm v') := by
        have h2 := iso_dist_eq e.symm u' v'
        by_cases hr : H.Reachable u' v'
        · have hr' := (SimpleGraph.Iso.reachable_iff (φ := e.symm)).mpr hr
          rw [← hr.coe_dist_eq_edist, ← hr'.coe_dist_eq_edist, h2]
        · have hr' : ¬ G.Reachable (e.symm u') (e.symm v') := fun h =>
            hr ((SimpleGraph.Iso.reachable_iff (φ := e.symm)).mp h)
          rw [SimpleGraph.edist_eq_top_of_not_reachable hr,
            SimpleGraph.edist_eq_top_of_not_reachable hr']
      rw [h1]
      exact le_iSup_of_le (e.symm u') (le_iSup_of_le (e.symm v') le_rfl)
  simp only [SimpleGraph.diam, he]

private lemma graphConditions_invariant {k : ℕ} {d : Fin k → ℕ} {trees : Bool} {cap : Option ℕ}
    {G H : Graph d} (e : G ≃g H) :
    graphConditions trees cap G ↔ graphConditions trees cap H := by
  simp only [graphConditions]
  refine and_congr (SimpleGraph.Iso.connected_iff e) ?_
  refine and_congr (by rw [iso_diam_eq e]) ?_
  refine and_congr (imp_congr_right fun _ => SimpleGraph.Iso.isTree_iff e) ?_
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  constructor
  · intro hv w
    have hset : H.neighborSet w = e '' G.neighborSet (e.symm w) := by
      ext z
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
      constructor
      · intro hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        exact e.map_rel_iff.mp (by simpa using hz)
      · rintro ⟨y, hy, rfl⟩
        have he : e (e.symm w) = w := e.apply_symm_apply w
        rw [← he]
        exact e.map_rel_iff.mpr hy
    rw [hset, Set.ncard_image_of_injective _ e.injective]
    exact hv (e.symm w)
  · intro hw v
    have hset : G.neighborSet v = e.symm '' H.neighborSet (e v) := by
      ext z
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
      constructor
      · intro hz
        refine ⟨e z, ?_, e.symm_apply_apply z⟩
        exact e.map_rel_iff.mpr hz
      · rintro ⟨y, hy, rfl⟩
        have he : e.symm (e v) = v := e.symm_apply_apply v
        rw [← he]
        exact e.symm.map_rel_iff.mpr hy
    rw [hset, Set.ncard_image_of_injective _ e.symm.injective]
    exact hw (e v)

private lemma profile_invariant {k : ℕ} {d : Fin k → ℕ} {G H : Graph d} (e : G ≃g H)
    (r : Vertex d) :
    profile d G r ↔ profile d H (e r) := by
  simp only [profile]
  refine forall_congr' fun i => ?_
  have hset : {v : Vertex d | H.dist (e r) v = i.val + 1} =
      e '' {u : Vertex d | G.dist r u = i.val + 1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      rw [← iso_dist_eq e r (e.symm v), e.apply_symm_apply]
      exact hv
    · rintro ⟨u, hu, rfl⟩
      rwa [iso_dist_eq e]
  rw [hset, Set.ncard_image_of_injective _ e.injective]

private lemma rootCount_invariant {k : ℕ} {d : Fin k → ℕ} {G H : Graph d} (e : G ≃g H)
    (rooted : Bool) :
    (if rooted = true then 1 else {v : Vertex d | profile d G v}.ncard) =
      (if rooted = true then 1 else {v : Vertex d | profile d H v}.ncard) := by
  by_cases hr : rooted = true
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    have hset : {w : Vertex d | profile d H w} = e '' {v : Vertex d | profile d G v} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        rwa [profile_invariant e, e.apply_symm_apply]
      · rintro ⟨v, hv, rfl⟩
        rwa [← profile_invariant e]
    rw [hset, Set.ncard_image_of_injective _ e.injective]

private lemma fixedLayers_iff_dist {k : ℕ} (d : Fin k → ℕ) (G : Graph d) (hconn : G.Connected) :
    fixedLayers d G ↔ ∀ v : Vertex d, G.dist (root d) v = level (d := d) v := by
  constructor
  · rintro ⟨h1, h2⟩ v
    have hreach : ∀ (l : ℕ) (w : Vertex d), level (d := d) w = l →
        G.dist (root d) w ≤ level (d := d) w := by
      intro l
      induction l with
      | zero =>
        intro w hw
        rw [level_eq_zero_iff] at hw
        subst hw
        simp [level]
      | succ l ih =>
        intro w hw
        have hne : w ≠ root d := by
          intro hweq
          rw [hweq] at hw
          simp [root, level] at hw
        obtain ⟨u, hwu, hu⟩ := h2 w hne
        have hul : level (d := d) u = l := by omega
        have ihu := ih u hul
        have hstep : G.dist u w ≤ 1 := G.dist_le (SimpleGraph.Walk.cons hwu.symm .nil)
        have htri := hconn.dist_triangle (u := root d) (v := u) (w := w)
        omega
    have hle : G.dist (root d) v ≤ level (d := d) v := hreach (level (d := d) v) v rfl
    have hwalk : ∀ {a b : Vertex d} (p : G.Walk a b),
        level (d := d) b ≤ level (d := d) a + p.length := by
      intro a b p
      induction p with
      | nil => simp
      | @cons x y z hxy q ih =>
        have hle1 : level (d := d) y ≤ level (d := d) x + 1 := h1 y x hxy.symm
        simp only [SimpleGraph.Walk.length_cons]
        omega
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (root d) v
    have hge := hwalk p
    have h0 : level (d := d) (root d) = 0 := rfl
    rw [h0, zero_add, hp] at hge
    omega
  · intro hdist
    constructor
    · intro u v huv
      have htri := hconn.dist_triangle (u := root d) (v := v) (w := u)
      have hstep : G.dist v u ≤ 1 := G.dist_le (SimpleGraph.Walk.cons huv.symm .nil)
      rw [hdist u, hdist v] at htri
      omega
    · intro v hv
      have hpos : 0 < G.dist (root d) v := hconn.pos_dist_of_ne hv.symm
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (root d) v
      have hrev_len : 0 < p.reverse.length := by
        rw [SimpleGraph.Walk.length_reverse, hp]
        exact hpos
      cases hrev : p.reverse with
      | nil =>
        rw [hrev, SimpleGraph.Walk.length_nil] at hrev_len
        omega
      | @cons _ u _ hadj q =>
        refine ⟨u, hadj, ?_⟩
        have hq_len : q.length + 1 = p.length := by
          have := congr_arg SimpleGraph.Walk.length hrev
          simp [SimpleGraph.Walk.length_reverse] at this
          omega
        have hdu : G.dist (root d) u ≤ q.length := by
          rw [SimpleGraph.dist_comm]
          exact G.dist_le q
        have hdv : G.dist (root d) v ≤ G.dist (root d) u + 1 := by
          have htri := hconn.dist_triangle (u := root d) (v := u) (w := v)
          have hstep : G.dist u v ≤ 1 := G.dist_le (SimpleGraph.Walk.cons hadj.symm .nil)
          omega
        rw [hdist u, hdist v] at hdv
        rw [hp, hdist v] at hq_len
        rw [hdist u] at hdu
        omega

private lemma profile_of_fixedLayers {k : ℕ} {d : Fin k → ℕ} {G : Graph d}
    (hconn : G.Connected) (hfl : fixedLayers d G) :
    profile d G (root d) := by
  intro i
  have hdist := (fixedLayers_iff_dist d G hconn).mp hfl
  simp_rw [hdist]
  exact card_level_eq d i

private noncomputable def buildLayeredPerm {k : ℕ} (d : Fin k → ℕ) (G : Graph d)
    (hconn : G.Connected) (hdiam : G.diam = k) (r : Vertex d) (hprof : profile d G r) :
    {e : Equiv.Perm (Vertex d) // e r = root d ∧
      ∀ v : Vertex d, G.dist r v = level (d := d) (e v)} := by
  have hediam : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hdist_le : ∀ v : Vertex d, G.dist r v ≤ k := fun v => by
    simpa [hdiam] using G.dist_le_diam hediam (u := r) (v := v)
  have heq_card : ∀ i : Fin k,
      Fintype.card {v : Vertex d // G.dist r v = i.val + 1} = d i := fun i => by
    have h1 := set_ncard_eq_fintype_card (fun v : Vertex d => G.dist r v = i.val + 1)
    have h2 : Fintype.card {v : Vertex d // G.dist r v = i.val + 1} =
        {v : Vertex d | G.dist r v = i.val + 1}.ncard := by
      convert h1.symm
    rw [h2]
    exact hprof i
  let α : ∀ i : Fin k, {v : Vertex d // G.dist r v = i.val + 1} ≃ Fin (d i) := fun i =>
    Fintype.equivFinOfCardEq (heq_card i)
  let e : Equiv.Perm (Vertex d) :=
    { toFun := fun v =>
        if hv : v = r then root d
        else
          let hpos : 0 < G.dist r v := hconn.pos_dist_of_ne (Ne.symm hv)
          let hle : G.dist r v ≤ k := hdist_le v
          let i : Fin k := ⟨G.dist r v - 1, by omega⟩
          let j : Fin (d i) := α i ⟨v, by simp [i]; omega⟩
          Sum.inr ⟨i, j⟩
      invFun := fun w =>
        match w with
        | .inl _ => r
        | .inr ⟨i, j⟩ => ((α i).symm j).1
      left_inv := fun v => by
        by_cases hv : v = r
        · simp [hv, root]
        · simp [hv]
      right_inv := fun w => by
        cases w with
        | inl u =>
          cases u
          simp [root]
        | inr p =>
          obtain ⟨i, j⟩ := p
          have hmem : G.dist r ((α i).symm j).1 = i.val + 1 := ((α i).symm j).2
          have hne : ((α i).symm j).1 ≠ r := by
            intro heq
            rw [heq, SimpleGraph.dist_self] at hmem
            omega
          simp only [hne, ↓reduceDIte]
          have hi : (⟨G.dist r ((α i).symm j).1 - 1, by
              have := hdist_le ((α i).symm j).1
              have := hconn.pos_dist_of_ne (Ne.symm hne)
              omega⟩ : Fin k) = i := by
            ext; simp [hmem]
          have hsub : ∀ (i' : Fin k) (hi' : i' = i) (v : Vertex d)
              (hv' : G.dist r v = i'.val + 1) (hv : G.dist r v = i.val + 1),
              (⟨i', α i' ⟨v, hv'⟩⟩ : Σ a : Fin k, Fin (d a)) = ⟨i, α i ⟨v, hv⟩⟩ := by
            intro i' hi' v hv' hv
            subst hi'
            rfl
          congr 1
          rw [hsub _ hi _ _ hmem]
          simp }
  refine ⟨e, ?_, ?_⟩
  · simp [e]
  · intro v
    by_cases hv : v = r
    · subst hv; simp [e, root, level]
    · dsimp only [e, Equiv.coe_fn_mk]
      rw [dif_neg hv]
      simp only [level]
      have hpos : 0 < G.dist r v := hconn.pos_dist_of_ne (Ne.symm hv)
      have hle : G.dist r v ≤ k := hdist_le v
      omega

private def levelFibEquiv {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    {v : Vertex d // level (d := d) v = i.val + 1} ≃ Fin (d i) where
  toFun := fun ⟨v, hv⟩ => match v with
    | .inl _ => False.elim (by simp [level] at hv)
    | .inr p => cast (congrArg Fin (congrArg d (Fin.ext (by simp [level] at hv; omega)))) p.2
  invFun := fun j => ⟨Sum.inr ⟨i, j⟩, by simp [level]⟩
  left_inv := fun ⟨v, hv⟩ => by
    cases v with
    | inl _ => simp [level] at hv
    | inr p =>
      rcases p with ⟨p1, p2⟩
      have hi : p1 = i := Fin.ext (by simp [level] at hv; omega)
      subst hi
      rfl
  right_inv := fun j => by
    dsimp only
    simp [cast_eq]

private def levelPermEquiv {k : ℕ} (d : Fin k → ℕ) :
    {q : Equiv.Perm (Vertex d) // q (root d) = root d ∧
      ∀ v : Vertex d, level (d := d) (q v) = level (d := d) v} ≃
    (∀ i : Fin k, Equiv.Perm (Fin (d i))) where
  toFun := fun ⟨q, _, hlev⟩ i =>
    let q_sub : Equiv.Perm {v : Vertex d // level (d := d) v = i.val + 1} :=
      { toFun := fun v => ⟨q v.1, (hlev v.1).trans v.2⟩
        invFun := fun v => ⟨q.symm v.1, by
          have h1 := hlev (q.symm v.1)
          rw [q.apply_symm_apply] at h1
          exact h1.symm.trans v.2⟩
        left_inv := fun v => by ext1; simp
        right_inv := fun v => by ext1; simp }
    (levelFibEquiv d i).symm.trans (q_sub.trans (levelFibEquiv d i))
  invFun := fun π =>
    ⟨{ toFun := fun v => match v with
         | .inl u => .inl u
         | .inr ⟨i, j⟩ => .inr ⟨i, π i j⟩
       invFun := fun v => match v with
         | .inl u => .inl u
         | .inr ⟨i, j⟩ => .inr ⟨i, (π i).symm j⟩
       left_inv := fun v => by cases v with | inl u => rfl | inr p => simp
       right_inv := fun v => by cases v with | inl u => rfl | inr p => simp },
     rfl,
     fun v => by cases v with | inl u => rfl | inr p => rfl⟩
  left_inv := fun ⟨q, hroot, hlev⟩ => by
    ext1
    ext v
    cases v with
    | inl u =>
      cases u
      exact hroot.symm
    | inr p =>
      rcases p with ⟨i, j⟩
      dsimp only [Equiv.coe_fn_mk, Equiv.trans_apply]
      have h1 : level (d := d) (q (Sum.inr ⟨i, j⟩)) = i.val + 1 := by
        simpa [level] using hlev (Sum.inr ⟨i, j⟩)
      exact congr_arg Subtype.val ((levelFibEquiv d i).symm_apply_apply ⟨q (Sum.inr ⟨i, j⟩), h1⟩)
  right_inv := fun π => by
    ext i j
    dsimp only [Equiv.coe_fn_mk, Equiv.trans_apply]
    simp [levelFibEquiv]

private lemma card_layeredPerms {k : ℕ} (d : Fin k → ℕ) :
    Fintype.card {q : Equiv.Perm (Vertex d) // q (root d) = root d ∧
      ∀ v : Vertex d, level (d := d) (q v) = level (d := d) v} =
      ∏ i : Fin k, (d i).factorial := by
  rw [Fintype.card_congr (levelPermEquiv d), Fintype.card_pi]
  simp [Fintype.card_perm]

private lemma isoClass_refl {k : ℕ} (d : Fin k → ℕ) (rooted : Bool) (G : Graph d) :
    G ∈ isoClass d rooted G :=
  ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩

private lemma isoClass_symm {k : ℕ} {d : Fin k → ℕ} {rooted : Bool} {G H : Graph d}
    (h : H ∈ isoClass d rooted G) : G ∈ isoClass d rooted H := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun hr => ?_⟩
  rw [e.symm_apply_eq]
  exact (he hr).symm

private lemma isoClass_trans {k : ℕ} {d : Fin k → ℕ} {rooted : Bool} {G H J : Graph d}
    (h1 : H ∈ isoClass d rooted G) (h2 : J ∈ isoClass d rooted H) :
    J ∈ isoClass d rooted G := by
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  refine ⟨e1.trans e2, fun hr => ?_⟩
  simp [he1 hr, he2 hr]

private lemma isoClass_eq_of_mem {k : ℕ} {d : Fin k → ℕ} {rooted : Bool} {G H : Graph d}
    (h : H ∈ isoClass d rooted G) : isoClass d rooted H = isoClass d rooted G := by
  ext J
  constructor
  · intro hJ; exact isoClass_trans h hJ
  · intro hJ; exact isoClass_trans (isoClass_symm h) hJ

private lemma fiber_aut_card {k : ℕ} {d : Fin k → ℕ} {rooted : Bool} {G₀ H : Graph d}
    (hiso : H ∈ isoClass d rooted G₀) :
    Fintype.card {p : Equiv.Perm (Vertex d) //
      (rooted = true → p (root d) = root d) ∧ G₀.map p = H} =
      automorphisms d rooted H := by
  obtain ⟨e₀, he₀⟩ := hiso
  rw [automorphisms, set_ncard_eq_fintype_card]
  let φ : {p : Equiv.Perm (Vertex d) // (rooted = true → p (root d) = root d) ∧ G₀.map p = H} ≃
      {q : Equiv.Perm (Vertex d) // (rooted = true → q (root d) = root d) ∧
        ∀ u v, H.Adj (q u) (q v) ↔ H.Adj u v} :=
    { toFun := fun ⟨p, hp_root, hp_map⟩ =>
        ⟨e₀.toEquiv.symm.trans p,
         (fun hr => by
           change p (e₀.symm (root d)) = root d
           have he₀s : e₀.symm (root d) = root d := by
             rw [e₀.symm_apply_eq]; exact (he₀ hr).symm
           rw [he₀s]
           exact hp_root hr),
         (fun u v => by
           change H.Adj (p (e₀.symm u)) (p (e₀.symm v)) ↔ H.Adj u v
           have hadj1 : H.Adj (p (e₀.symm u)) (p (e₀.symm v)) ↔
               G₀.Adj (e₀.symm u) (e₀.symm v) := by
             have hmem : ∀ w z, H.Adj w z ↔ (G₀.map p).Adj w z := fun w z => by rw [hp_map]
             rw [hmem]
             have hiso := (SimpleGraph.Iso.map p G₀).map_rel_iff (a := e₀.symm u) (b := e₀.symm v)
             simpa [SimpleGraph.Iso.map_apply] using hiso
           have hadj2 : G₀.Adj (e₀.symm u) (e₀.symm v) ↔ H.Adj u v :=
             RelIso.map_rel_iff e₀.symm
           exact hadj1.trans hadj2)⟩,
      invFun := fun ⟨q, hq_root, hq_adj⟩ =>
        let p : Equiv.Perm (Vertex d) := e₀.toEquiv.trans q
        ⟨p,
         (fun hr => by
           change q (e₀ (root d)) = root d
           rw [he₀ hr, hq_root hr]),
         (by
           ext u v
           have hadjp : (G₀.map p).Adj u v ↔ G₀.Adj (p.symm u) (p.symm v) := by
             have hiso := (SimpleGraph.Iso.map p G₀).map_rel_iff (a := p.symm u) (b := p.symm v)
             simpa [SimpleGraph.Iso.map_apply] using hiso
           rw [hadjp]
           change G₀.Adj (e₀.symm (q.symm u)) (e₀.symm (q.symm v)) ↔ H.Adj u v
           rw [e₀.symm.map_rel_iff]
           exact (hq_adj (q.symm u) (q.symm v)).symm.trans (by simp))⟩,
      left_inv := fun ⟨p, _, _⟩ => by
        ext1; ext v
        change (e₀.toEquiv.symm.trans p) (e₀ v) = p v
        rw [Equiv.trans_apply]
        exact congrArg p (e₀.symm_apply_apply v),
      right_inv := fun ⟨q, _, _⟩ => by
        ext1; ext v
        change (e₀.toEquiv.trans q) (e₀.symm v) = q v
        simp [e₀.apply_symm_apply] }
  convert Fintype.card_congr φ

private lemma class_weighted_sum_eq_one {k : ℕ} (d : Fin k → ℕ) (rooted trees : Bool)
    (cap : Option ℕ) {G₁ : Graph d}
    (hG₁ : graphConditions trees cap G₁ ∧
      ∃ r : Vertex d, (rooted = true → r = root d) ∧ profile d G₁ r) :
    (∑ H ∈ (Finset.univ.filter fun G : Graph d =>
        (graphConditions trees cap G ∧ fixedLayers d G) ∧
          isoClass d rooted G = isoClass d rooted G₁),
        (automorphisms d rooted H : ℚ) /
          (if rooted = true then 1 else ({v : Vertex d | profile d H v}.ncard : ℚ))) /
      (∏ i : Fin k, ((d i).factorial : ℚ)) = 1 := by
  let L : Set (Graph d) := {G : Graph d | graphConditions trees cap G ∧ fixedLayers d G}
  obtain ⟨hcond₁, r₁, hr₁, hprof₁⟩ := hG₁
  obtain ⟨e₁, he₁_root, he₁_dist⟩ := buildLayeredPerm d G₁ hcond₁.1 hcond₁.2.1 r₁ hprof₁
  let G₀ : Graph d := G₁.map e₁
  let hiso₁₀ : G₁ ≃g G₀ := SimpleGraph.Iso.map e₁ G₁
  have hG₀_cl : G₀ ∈ isoClass d rooted G₁ := by
    refine ⟨hiso₁₀, fun hr => ?_⟩
    have hr1 : r₁ = root d := hr₁ hr
    rw [SimpleGraph.Iso.map_apply, ← hr1, he₁_root, hr1]
  have hcl_eq : isoClass d rooted G₁ = isoClass d rooted G₀ :=
    (isoClass_eq_of_mem hG₀_cl).symm
  have hG₀_cond : graphConditions trees cap G₀ := (graphConditions_invariant hiso₁₀).mp hcond₁
  have hG₀_fl : fixedLayers d G₀ := by
    rw [fixedLayers_iff_dist d G₀ hG₀_cond.1]
    intro v
    have hv := he₁_dist (e₁.symm v)
    have hdist : G₀.dist (root d) v = G₁.dist r₁ (e₁.symm v) := by
      have htmp := iso_dist_eq hiso₁₀ r₁ (e₁.symm v)
      rw [SimpleGraph.Iso.map_apply, SimpleGraph.Iso.map_apply, he₁_root, e₁.apply_symm_apply] at htmp
      exact htmp
    rw [hdist, hv, e₁.apply_symm_apply]
  have hG₀_L : G₀ ∈ L := ⟨hG₀_cond, hG₀_fl⟩
  let Good := {p : Equiv.Perm (Vertex d) // (rooted = true → p (root d) = root d) ∧ G₀.map p ∈ L}
  let GoodFin : Finset (Equiv.Perm (Vertex d)) := Finset.univ.filter fun p : Equiv.Perm (Vertex d) =>
    (rooted = true → p (root d) = root d) ∧ G₀.map p ∈ L
  have hGood_card : Fintype.card Good = GoodFin.card := by
    rw [Fintype.card_subtype]
  have hsum1 : (Fintype.card Good : ℚ) =
      ∑ H ∈ (Finset.univ.filter fun G : Graph d =>
          (graphConditions trees cap G ∧ fixedLayers d G) ∧
            isoClass d rooted G = isoClass d rooted G₁),
        (automorphisms d rooted H : ℚ) := by
    rw [hGood_card]
    let T := Finset.univ.filter fun G : Graph d =>
      (graphConditions trees cap G ∧ fixedLayers d G) ∧
        isoClass d rooted G = isoClass d rooted G₁
    have hmaps : ∀ p ∈ GoodFin, G₀.map p ∈ T := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hiso_p : G₀.map p ∈ isoClass d rooted G₀ :=
        ⟨SimpleGraph.Iso.map p G₀, fun hr => by
          simp [SimpleGraph.Iso.map_apply, hp.2.1 hr]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hp.2.2, ?_⟩
      rw [hcl_eq]
      exact isoClass_eq_of_mem hiso_p
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [Finset.mem_filter] at hH
    have hisoH : H ∈ isoClass d rooted G₀ := by
      rw [← hcl_eq, ← hH.2.2]
      exact isoClass_refl d rooted H
    have hcard_fib : (GoodFin.filter (fun p : Equiv.Perm (Vertex d) => G₀.map p = H)).card =
        Fintype.card {p : Equiv.Perm (Vertex d) //
          (rooted = true → p (root d) = root d) ∧ G₀.map p = H} := by
      rw [Fintype.card_subtype]
      refine congrArg Finset.card ?_
      ext p
      simp only [GoodFin, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hH.2.1⟩, h2⟩⟩
    have hfib_aut := fiber_aut_card hisoH
    rw [hcard_fib]
    exact_mod_cast hfib_aut
  let Elig := {r : Vertex d // (rooted = true → r = root d) ∧ profile d G₀ r}
  have hGood_equiv : Good ≃
      Elig × {q : Equiv.Perm (Vertex d) // q (root d) = root d ∧
        ∀ v : Vertex d, level (d := d) (q v) = level (d := d) v} := by
    let e_of : ∀ r : Elig, {e : Equiv.Perm (Vertex d) // e r.1 = root d ∧
        ∀ v : Vertex d, G₀.dist r.1 v = level (d := d) (e v)} := fun r =>
      buildLayeredPerm d G₀ hG₀_cond.1 hG₀_cond.2.1 r.1 r.2.2
    refine
      { toFun := fun g =>
          let p := g.1
          let r : Vertex d := p.symm (root d)
          have hr_cond : rooted = true → r = root d := fun hr => by
            rw [p.symm_apply_eq]
            exact (g.2.1 hr).symm
          let hp_iso : G₀ ≃g G₀.map p := SimpleGraph.Iso.map p G₀
          have hp_dist : ∀ u : Vertex d, G₀.dist r u = level (d := d) (p u) := by
            intro u
            have hp_cond : graphConditions trees cap (G₀.map p) :=
              (graphConditions_invariant hp_iso).mp hG₀_cond
            have hp_fl : fixedLayers d (G₀.map p) := g.2.2.2
            have hd := (fixedLayers_iff_dist d (G₀.map p) hp_cond.1).mp hp_fl (p u)
            have hd2 := iso_dist_eq hp_iso r u
            rw [SimpleGraph.Iso.map_apply, SimpleGraph.Iso.map_apply] at hd2
            have hpr : p r = root d := by simp [r]
            rw [hpr] at hd2
            omega
          have hr_prof : profile d G₀ r := by
            intro i
            have hset : {v : Vertex d | level (d := d) v = i.val + 1} =
                p '' {u : Vertex d | G₀.dist r u = i.val + 1} := by
              ext v
              simp only [Set.mem_ofPred_eq, Set.mem_image]
              constructor
              · intro hv
                refine ⟨p.symm v, ?_, p.apply_symm_apply v⟩
                rw [hp_dist, p.apply_symm_apply]
                exact hv
              · rintro ⟨u, hu, rfl⟩
                rw [← hp_dist]
                exact hu
            rw [← card_level_eq d i, hset, Set.ncard_image_of_injective _ p.injective]
          let r' : Elig := ⟨r, hr_cond, hr_prof⟩
          let e₀ := (e_of r').1
          let q : Equiv.Perm (Vertex d) := e₀.symm.trans p
          have hq_root : q (root d) = root d := by
            have he0s : e₀.symm (root d) = r := by
              rw [Equiv.symm_apply_eq]
              exact (e_of r').2.1.symm
            simp [q, he0s, r]
          have hq_lev : ∀ v : Vertex d, level (d := d) (q v) = level (d := d) v := by
            intro v
            simp only [q, Equiv.trans_apply]
            rw [← hp_dist (e₀.symm v), (e_of r').2.2 (e₀.symm v), e₀.apply_symm_apply]
          (r', ⟨q, hq_root, hq_lev⟩)
        invFun := fun x =>
          let r := x.1
          let q : Equiv.Perm (Vertex d) := x.2.1
          have hq_root : q (root d) = root d := x.2.2.1
          have hq_lev : ∀ v : Vertex d, level (d := d) (q v) = level (d := d) v := x.2.2.2
          let e₀ := (e_of r).1
          let p : Equiv.Perm (Vertex d) := e₀.trans q
          have hp_root : rooted = true → p (root d) = root d := fun hr => by
            have hr1 : r.1 = root d := r.2.1 hr
            have he0 : e₀ (root d) = root d := by
              convert (e_of r).2.1
              exact hr1.symm
            simp only [p, Equiv.trans_apply, he0, hq_root]
          let hp_iso : G₀ ≃g G₀.map p := SimpleGraph.Iso.map p G₀
          have hp_cond : graphConditions trees cap (G₀.map p) :=
            (graphConditions_invariant hp_iso).mp hG₀_cond
          have hp_fl : fixedLayers d (G₀.map p) := by
            rw [fixedLayers_iff_dist d (G₀.map p) hp_cond.1]
            intro v
            have hd := iso_dist_eq hp_iso r.1 (p.symm v)
            rw [SimpleGraph.Iso.map_apply, SimpleGraph.Iso.map_apply, p.apply_symm_apply] at hd
            have hp_r : p r.1 = root d := by
              simp only [p, Equiv.trans_apply]
              rw [(e_of r).2.1, hq_root]
            rw [hp_r] at hd
            rw [hd, show G₀.dist r.1 (p.symm v) = level (d := d) v from by
              rw [(e_of r).2.2 (p.symm v)]
              have hq_inv : ∀ w, level (d := d) (q.symm w) = level (d := d) w := fun w => by
                have h := hq_lev (q.symm w)
                rw [q.apply_symm_apply] at h
                exact h.symm
              have hp_symm : p.symm v = e₀.symm (q.symm v) := rfl
              rw [hp_symm, e₀.apply_symm_apply, hq_inv]]
          ⟨p, hp_root, hp_cond, hp_fl⟩
        left_inv := fun g => by
          ext1
          ext v
          dsimp only
          rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
        right_inv := fun ⟨r, ⟨q, hq_root, hq_lev⟩⟩ => by
          have hr_eq : ((e_of r).1.trans q).symm (root d) = r.1 := by
            simp only [Equiv.symm_trans_apply]
            have hqsymm : q.symm (root d) = root d := by
              rw [Equiv.symm_apply_eq]; exact hq_root.symm
            rw [hqsymm, Equiv.symm_apply_eq]
            exact (e_of r).2.1.symm
          have hrr : ∀ r' : Elig, r'.1 = r.1 →
              (e_of r').1.symm.trans ((e_of r).1.trans q) = q := fun r' hr' => by
            cases r'; cases r; simp only at hr'; subst hr'; ext v; simp
          ext1
          · ext1; exact hr_eq
          · ext1; dsimp only; exact hrr _ hr_eq }
  have hsum2 : (Fintype.card Good : ℚ) =
      (if rooted = true then (1 : ℚ) else ({v : Vertex d | profile d G₀ v}.ncard : ℚ)) *
        (∏ i : Fin k, ((d i).factorial : ℚ)) := by
    rw [Fintype.card_congr hGood_equiv, Fintype.card_prod, card_layeredPerms d]
    have hElig_card : Fintype.card Elig =
        if rooted = true then 1 else {v : Vertex d | profile d G₀ v}.ncard := by
      by_cases hr : rooted = true
      · simp only [hr, ↓reduceIte]
        have huniq : Unique Elig :=
          { default := ⟨root d, fun _ => rfl, profile_of_fixedLayers hG₀_cond.1 hG₀_fl⟩
            uniq := fun ⟨r, hr1, _⟩ => by ext1; exact hr1 hr }
        exact Fintype.card_unique
      · simp only [hr, ↓reduceIte]
        have h1 := set_ncard_eq_fintype_card (fun v : Vertex d => profile d G₀ v)
        have h2 : {v : Vertex d | profile d G₀ v}.ncard =
            Fintype.card {v : Vertex d // profile d G₀ v} := by
          convert h1
        rw [h2]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun ⟨r, _, hprof⟩ => ⟨r, hprof⟩
            invFun := fun ⟨r, hprof⟩ => ⟨r, fun h => False.elim (hr h), hprof⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
    rw [hElig_card]
    push_cast
    rfl
  have hR_pos : (0 : ℚ) <
      (if rooted = true then (1 : ℚ) else ({v : Vertex d | profile d G₀ v}.ncard : ℚ)) := by
    by_cases hr : rooted = true
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      have hmem : root d ∈ {v : Vertex d | profile d G₀ v} :=
        profile_of_fixedLayers hG₀_cond.1 hG₀_fl
      have hpos : 0 < {v : Vertex d | profile d G₀ v}.ncard :=
        (Set.ncard_pos (hs := Set.toFinite _)).mpr ⟨root d, hmem⟩
      exact Nat.cast_pos.mpr hpos
  have hR_eq : ∀ H ∈ (Finset.univ.filter fun G : Graph d =>
        (graphConditions trees cap G ∧ fixedLayers d G) ∧
          isoClass d rooted G = isoClass d rooted G₁),
      (if rooted = true then (1 : ℚ) else ({v : Vertex d | profile d H v}.ncard : ℚ)) =
        (if rooted = true then (1 : ℚ) else ({v : Vertex d | profile d G₀ v}.ncard : ℚ)) := by
    intro H hH
    rw [Finset.mem_filter] at hH
    have hisoH : H ∈ isoClass d rooted G₀ := by
      rw [← hcl_eq, ← hH.2.2]
      exact isoClass_refl d rooted H
    obtain ⟨e, _⟩ := hisoH
    exact_mod_cast (rootCount_invariant e rooted).symm
  have hprod_pos : (0 : ℚ) < ∏ i : Fin k, ((d i).factorial : ℚ) := by
    refine Finset.prod_pos fun i _ => ?_
    exact Nat.cast_pos.mpr (Nat.factorial_pos (d i))
  have hsum_div :
      ∑ H ∈ (Finset.univ.filter fun G : Graph d =>
          (graphConditions trees cap G ∧ fixedLayers d G) ∧
            isoClass d rooted G = isoClass d rooted G₁),
        (automorphisms d rooted H : ℚ) /
          (if rooted = true then 1 else ({v : Vertex d | profile d H v}.ncard : ℚ)) =
      (∑ H ∈ (Finset.univ.filter fun G : Graph d =>
          (graphConditions trees cap G ∧ fixedLayers d G) ∧
            isoClass d rooted G = isoClass d rooted G₁),
        (automorphisms d rooted H : ℚ)) /
        (if rooted = true then (1 : ℚ) else ({v : Vertex d | profile d G₀ v}.ncard : ℚ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [hR_eq H hH]
  rw [hsum_div, ← hsum1, hsum2]
  field_simp [hR_pos.ne', hprod_pos.ne']

private lemma classCount_eq_labeledSum (k : ℕ) (d : Fin k → ℕ) (rooted trees : Bool)
    (cap : Option ℕ) :
    (classCount d rooted trees cap : ℚ) = labeledSum d rooted trees cap := by
  let X : Set (Graph d) := {G : Graph d | graphConditions trees cap G ∧
    ∃ r : Vertex d, (rooted = true → r = root d) ∧ profile d G r}
  let C : Finset (Set (Graph d)) := (isoClass d rooted '' X).toFinset
  have hclassCount : (classCount d rooted trees cap : ℚ) = (C.card : ℚ) := by
    rw [classCount, Set.ncard_eq_toFinset_card']
  let Lfin : Finset (Graph d) := Finset.univ.filter fun G : Graph d =>
    graphConditions trees cap G ∧ fixedLayers d G
  have hmaps : ∀ G ∈ Lfin, isoClass d rooted G ∈ C := by
    intro G hG
    rw [Finset.mem_filter] at hG
    rw [Set.mem_toFinset]
    exact ⟨G, ⟨hG.2.1, root d, fun _ => rfl, profile_of_fixedLayers hG.2.1.1 hG.2.2⟩, rfl⟩
  let w : Graph d → ℚ := fun G =>
    (automorphisms d rooted G : ℚ) /
      (if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ))
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps w
  have hclass_val : ∀ cl ∈ C, (∑ G ∈ Lfin.filter (fun G => isoClass d rooted G = cl), w G) /
      (∏ i : Fin k, ((d i).factorial : ℚ)) = 1 := by
    intro cl hcl
    rw [Set.mem_toFinset] at hcl
    obtain ⟨G₁, hG₁, rfl⟩ := hcl
    have hfilt_eq : Lfin.filter (fun G => isoClass d rooted G = isoClass d rooted G₁) =
        Finset.univ.filter (fun G : Graph d =>
          (graphConditions trees cap G ∧ fixedLayers d G) ∧
            isoClass d rooted G = isoClass d rooted G₁) := by
      ext G
      simp [Lfin, and_assoc]
    rw [hfilt_eq]
    exact class_weighted_sum_eq_one d rooted trees cap hG₁
  have hsum_classes : (∑ cl ∈ C, (∑ G ∈ Lfin.filter (fun G => isoClass d rooted G = cl), w G) /
      (∏ i : Fin k, ((d i).factorial : ℚ))) = (C.card : ℚ) := by
    rw [Finset.sum_congr rfl hclass_val, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hclassCount, ← hsum_classes, ← Finset.sum_div, hfib]
  rw [labeledSum]
  have hlab : (∑ G ∈ Lfin, w G) =
      ∑ G : Graph d, if graphConditions trees cap G ∧ fixedLayers d G then w G else 0 := by
    rw [Finset.sum_filter]
  rw [hlab]

end OMA.P_mo_136648

theorem OMA.solution : type_of% @OMA.S_mo_136648.main := by
  open OMA.S_mo_136648 OMA.P_mo_136648 in
  intro k d c
  exact ⟨classCount_eq_labeledSum k d true true none,
    classCount_eq_labeledSum k d true true (some c),
    classCount_eq_labeledSum k d false false none⟩
