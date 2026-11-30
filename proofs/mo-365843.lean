import OMAStatements.S_mo_365843
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

namespace OMA.Mo365843

open Finset SimpleGraph S_mo_365843

variable {V W : Type*}

private theorem reachable_map_or_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ ⦃x y⦄, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y))
    {x y : V} (h : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | cons e _ ih =>
    rcases hf e with he | he
    · rwa [he]
    · exact he.reachable.trans ih

private theorem connected_lift {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (surj : Function.Surjective f) (hH : H.Connected)
    (same : ∀ x y, f x = f y → G.Reachable x y)
    (cross : ∀ i j, H.Adj i j → ∃ x y, f x = i ∧ f y = j ∧ G.Adj x y) :
    G.Connected := by
  obtain ⟨i⟩ := hH.nonempty
  obtain ⟨x, _⟩ := surj i
  let : Nonempty V := ⟨x⟩
  refine { preconnected := ?_ }
  intro u v
  obtain ⟨p⟩ := hH (f u) (f v)
  suffices lift : ∀ {i j} (_ : H.Walk i j) x y, f x = i → f y = j → G.Reachable x y from
    lift p u v rfl rfl
  intro i j q
  induction q with
  | nil => exact fun x y hx hy => same x y (hx.trans hy.symm)
  | @cons i k j e q ih =>
    intro x y hx hy
    obtain ⟨a, b, ha, hb, hab⟩ := cross i k e
    exact (same x a (hx.trans ha.symm)).trans (hab.reachable.trans (ih b y hb hy))

section FiniteGraph

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private theorem mem_boundary {S : Finset V} {y : V} :
    y ∈ boundary G S ↔ y ∉ S ∧ ∃ x ∈ S, G.Adj x y := by
  classical
  simp [boundary]

private noncomputable def closed (S : Finset V) := S ∪ boundary G S

private theorem mem_closed {S : Finset V} {y : V} :
    y ∈ closed G S ↔ y ∈ S ∨ ∃ x ∈ S, G.Adj x y := by
  classical
  simp only [closed, mem_union, mem_boundary]
  tauto

private theorem subset_closed (S : Finset V) : S ⊆ closed G S :=
  fun _ h => (mem_closed G).2 (Or.inl h)

private theorem closed_mono {S T : Finset V} (h : S ⊆ T) : closed G S ⊆ closed G T := by
  intro y hy
  rcases (mem_closed G).1 hy with hy | ⟨x, hx, e⟩
  · exact (mem_closed G).2 (Or.inl (h hy))
  · exact (mem_closed G).2 (Or.inr ⟨x, h hx, e⟩)

private theorem boundary_eq_sdiff (S : Finset V) :
    boundary G S = closed G S \ S := by
  ext y
  simp only [mem_sdiff, mem_closed, mem_boundary]
  tauto

private theorem boundary_card (S : Finset V) :
    (boundary G S).card + S.card = (closed G S).card := by
  rw [boundary_eq_sdiff]
  exact card_sdiff_add_card_eq_card (subset_closed G S)

variable [DecidableRel G.Adj]

private theorem boundary_singleton (x : V) :
    boundary G {x} = G.neighborFinset x := by
  ext y
  simp only [mem_boundary, mem_singleton, exists_eq_left, mem_neighborFinset]
  exact ⟨And.right, fun h => ⟨h.ne.symm, h⟩⟩

private theorem closed_insert {S : Finset V} {x : V} (hx : x ∈ closed G S) :
    closed G (insert x S) = G.neighborFinset x ∪ closed G S := by
  ext y
  simp only [mem_closed, mem_insert, mem_union, mem_neighborFinset]
  constructor
  · rintro ((rfl | hy) | ⟨z, rfl | hz, e⟩)
    · exact Or.inr ((mem_closed G).1 hx)
    · exact Or.inr (Or.inl hy)
    · exact Or.inl e
    · exact Or.inr (Or.inr ⟨z, hz, e⟩)
  · rintro (e | hy | ⟨z, hz, e⟩)
    · exact Or.inr ⟨x, Or.inl rfl, e⟩
    · exact Or.inl (Or.inr hy)
    · exact Or.inr ⟨z, Or.inr hz, e⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem connected_singleton (x : V) :
    (G.induce (({x} : Finset V) : Set V)).Connected := by
  have : Nonempty {y // y ∈ (({x} : Finset V) : Set V)} := ⟨⟨x, by simp⟩⟩
  have : Subsingleton {y // y ∈ (({x} : Finset V) : Set V)} :=
    ⟨fun ⟨y, hy⟩ ⟨z, hz⟩ => Subtype.ext
      ((mem_singleton.1 hy).trans (mem_singleton.1 hz).symm)⟩
  exact Connected.of_subsingleton

omit [Fintype V] [DecidableRel G.Adj] in
private theorem connected_insert {S : Finset V} {x y : V}
    (hS : (G.induce (S : Set V)).Connected) (hy : y ∈ S) (e : G.Adj y x) :
    (G.induce ((insert x S : Finset V) : Set V)).Connected := by
  rw [coe_insert, ← Set.union_singleton, ← Finset.coe_singleton]
  exact connected_induce_union hS.preconnected (connected_singleton G x).preconnected
    (show y ∈ (S : Set V) from hy) (show x ∈ (({x} : Finset V) : Set V) by simp) e

private theorem crossing {S : Finset V} (hG : G.Preconnected) (hS : S.Nonempty)
    (hne : S ≠ univ) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  by_contra! h
  obtain ⟨a, ha⟩ := hS
  have inv : ∀ {x y}, G.Walk x y → x ∈ S → y ∈ S := by
    intro x y p
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun hx => ih (by by_contra hn; exact h _ hx _ hn e)
  apply hne
  exact eq_univ_of_forall fun y => (hG a y).elim fun p => inv p ha

private noncomputable def fresh (S : Finset V) (x : V) := G.neighborFinset x \ closed G S

private noncomputable def dead (S : Finset V) :=
  (boundary G S).filter fun x => G.neighborFinset x ⊆ closed G S

private theorem mem_dead {S : Finset V} {x : V} :
    x ∈ dead G S ↔ x ∈ boundary G S ∧ G.neighborFinset x ⊆ closed G S := by
  classical
  simp [dead]

private theorem dead_mono {S T : Finset V} (h : S ⊆ T)
    (hLive : ∀ x ∈ T, x ∉ S → x ∉ dead G S) :
    dead G S ⊆ dead G T := by
  intro x hx
  obtain ⟨hxB, hxN⟩ := (mem_dead G).1 hx
  rw [boundary_eq_sdiff] at hxB
  obtain ⟨hxC, hxS⟩ := mem_sdiff.1 hxB
  refine (mem_dead G).2 ⟨?_, hxN.trans (closed_mono G h)⟩
  rw [boundary_eq_sdiff]
  exact mem_sdiff.2 ⟨closed_mono G h hxC, fun hxT => hLive x hxT hxS hx⟩

private theorem closed_insert_card {S : Finset V} {x : V} (hx : x ∈ closed G S) :
    (closed G (insert x S)).card = (fresh G S x).card + (closed G S).card := by
  rw [closed_insert G hx, ← card_sdiff_add_card]
  rfl

/-- The covered set grows while its size stays bounded by three times the boundary size
plus the number of boundary vertices with no neighbor outside the covered set. -/
private theorem large_boundary (hG : G.Connected) (hdeg : ∀ x, 3 ≤ G.degree x) :
    ∃ S : Finset V, (G.induce (S : Set V)).Connected ∧
      Fintype.card V ≤ 4 * (boundary G S).card := by
  classical
  let good : Finset (Finset V) := (univ : Finset V).powerset.filter fun (S : Finset V) =>
    (G.induce (S : Set V)).Connected ∧
    (closed G S).card ≤ 3 * (boundary G S).card + (dead G S).card
  have hgood : good.Nonempty := by
    obtain ⟨x⟩ := hG.nonempty
    refine ⟨{x}, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), connected_singleton G x, ?_⟩⟩
    have hc := boundary_card G {x}
    rw [boundary_singleton G, card_singleton] at hc
    rw [boundary_singleton G]
    have hd := hdeg x
    change 3 ≤ (G.neighborFinset x).card at hd
    omega
  obtain ⟨S, hS, hmax⟩ := exists_max_image good (fun (S : Finset V) => (closed G S).card) hgood
  obtain ⟨hconn, hpot⟩ := (mem_filter.1 hS).2
  have extend : ∀ T : Finset V, (G.induce (T : Set V)).Connected →
      (closed G T).card ≤ 3 * (boundary G T).card + (dead G T).card →
      (closed G S).card < (closed G T).card → False := by
    intro T ht hp hg
    exact (not_lt_of_ge (hmax _ (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), ht, hp⟩))) hg
  refine ⟨S, hconn, ?_⟩
  by_cases hall : closed G S = univ
  · have hd : (dead G S).card ≤ (boundary G S).card := by
      unfold dead
      exact card_le_card (filter_subset _ _)
    rw [hall, card_univ] at hpot
    omega
  exfalso
  obtain ⟨⟨a, ha⟩⟩ := hconn.nonempty
  obtain ⟨x, hxC, y, hyC, e⟩ :=
    crossing G hG.preconnected ⟨a, subset_closed G S ha⟩ hall
  have hxS : x ∉ S := fun h => hyC ((mem_closed G).2 (Or.inr ⟨x, h, e⟩))
  obtain ⟨z, hzS, ez⟩ := ((mem_closed G).1 hxC).resolve_left hxS
  have hxy : y ∈ fresh G S x := mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 e, hyC⟩
  have hyNext : y ∈ closed G (insert x S) :=
    (mem_closed G).2 (Or.inr ⟨x, mem_insert_self _ _, e⟩)
  let T := insert x S
  have hTc : (G.induce (T : Set V)).Connected := connected_insert G hconn hzS ez
  have hTcard : T.card = S.card + 1 := card_insert_of_notMem hxS
  have hTC := closed_insert_card G hxC
  change (closed G T).card = (fresh G S x).card + (closed G S).card at hTC
  have hSB := boundary_card G S
  have hTB := boundary_card G T
  have hxLive : x ∉ dead G S :=
    fun h => hyC ((mem_dead G).1 h |>.2 ((mem_neighborFinset _ _ _).2 e))
  have hdST : dead G S ⊆ dead G T := by
    refine dead_mono G (subset_insert _ _) ?_
    intro u hu huS
    exact ((mem_insert.1 hu).resolve_right huS).symm ▸ hxLive
  have hd := card_le_card hdST
  by_cases hk : 2 ≤ (fresh G S x).card
  · apply extend T hTc <;> omega
  have hOne : fresh G S x = {y} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.2 hxy)
    simpa using (show (fresh G S x).card ≤ 1 by omega)
  have hOneCard : (fresh G S x).card = 1 := by rw [hOne, card_singleton]
  by_cases hsecond : ∃ u ∈ closed G S, u ≠ x ∧ G.Adj u y
  · obtain ⟨u, huC, hux, euy⟩ := hsecond
    have huS : u ∉ S := fun h => hyC ((mem_closed G).2 (Or.inr ⟨u, h, euy⟩))
    have huT : u ∉ T := by simp [T, huS, hux]
    by_cases hdead : u ∈ dead G T
    · have hnot : u ∉ dead G S :=
        fun h => hyC ((mem_dead G).1 h |>.2 ((mem_neighborFinset _ _ _).2 euy))
      have hlt : (dead G S).card < (dead G T).card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hdST, fun he => hnot (he ▸ hdead)⟩)
      apply extend T hTc <;> omega
    · have hother : ∃ v, G.Adj u v ∧ v ∉ closed G T := by
        by_contra! h
        apply hdead
        refine (mem_dead G).2 ⟨?_, fun v hv => h v ((mem_neighborFinset _ _ _).1 hv)⟩
        rw [boundary_eq_sdiff]
        exact mem_sdiff.2 ⟨closed_mono G (subset_insert _ _) huC, huT⟩
      obtain ⟨v, huv, hv⟩ := hother
      have hvC : v ∉ closed G S := fun h => hv (closed_mono G (subset_insert _ _) h)
      have hpair : {y, v} ⊆ fresh G S u := by
        intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 euy, hyC⟩
        · obtain rfl := mem_singleton.1 hw
          exact mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 huv, hvC⟩
      have htwo := card_le_card hpair
      rw [card_pair (show y ≠ v from fun he => hv (he ▸ hyNext))] at htwo
      obtain ⟨w, hwS, ew⟩ := ((mem_closed G).1 huC).resolve_left huS
      have hcard := closed_insert_card G huC
      have hb := boundary_card G (insert u S)
      have hs := card_insert_of_notMem huS
      have hd' := card_le_card (dead_mono G (subset_insert u S) (by
        intro j hj hjS
        obtain rfl := (mem_insert.1 hj).resolve_right hjS
        exact fun h => hyC ((mem_dead G).1 h |>.2 ((mem_neighborFinset _ _ _).2 euy))))
      apply extend (insert u S) (connected_insert G hconn hwS ew) <;> omega
  · push Not at hsecond
    have hn : G.neighborFinset y ⊆ insert x (fresh G T y) := by
      intro u hu
      have eu := (mem_neighborFinset _ _ _).1 hu
      by_cases hux : u = x
      · exact mem_insert.2 (Or.inl hux)
      · refine mem_insert.2 (Or.inr (mem_sdiff.2 ⟨hu, ?_⟩))
        intro huT
        rw [closed_insert G hxC, mem_union] at huT
        rcases huT with huT | huT
        · have huFresh : u ∈ fresh G S x :=
            mem_sdiff.2 ⟨huT, fun huC => hsecond u huC hux eu.symm⟩
          rw [hOne, mem_singleton] at huFresh
          exact eu.ne huFresh.symm
        · exact hsecond u huT hux eu.symm
    have htwo := card_le_card hn
    have hxFresh : x ∉ fresh G T y :=
      fun h => (mem_sdiff.1 h).2 (subset_closed G T (mem_insert_self _ _))
    rw [card_insert_of_notMem hxFresh] at htwo
    have hdy := hdeg y
    change 3 ≤ (G.neighborFinset y).card at hdy
    have hyT : y ∉ T := fun h => hyC (by
      rcases mem_insert.1 h with rfl | h
      · exact hxC
      · exact subset_closed G S h)
    have hyy : (closed G (insert y T)).card = (fresh G T y).card + (closed G T).card :=
      closed_insert_card G hyNext
    have hbb := boundary_card G (insert y T)
    have hss := card_insert_of_notMem hyT
    have hdd := card_le_card (dead_mono G (subset_insert y T) (by
      intro u hu huT
      have he := (mem_insert.1 hu).resolve_right huT
      subst u
      intro h
      have hz : fresh G T y = ∅ := sdiff_eq_empty_iff_subset.2 ((mem_dead G).1 h).2
      rw [hz, card_empty] at htwo
      omega))
    apply extend (insert y T) (connected_insert G hTc (mem_insert_self _ _) e) <;> omega

end FiniteGraph

private noncomputable def fiber [Fintype V] (f : V → W) (w : W) : Finset V := by
  classical
  exact univ.filter fun v => f v = w

private theorem mem_fiber [Fintype V] {f : V → W} {w : W} {v : V} :
    v ∈ fiber f w ↔ f v = w := by
  classical
  simp [fiber]

private theorem fiber_card_component [Fintype V] (H : SimpleGraph V) (x : V) :
    (fiber H.connectedComponentMk (H.connectedComponentMk x)).card = componentSize H x := by
  classical
  unfold componentSize
  congr 1
  ext y
  simp [mem_fiber, ConnectedComponent.eq, reachable_comm]

private def contracted (G H : SimpleGraph V) : SimpleGraph H.ConnectedComponent where
  Adj c d := c ≠ d ∧ ∃ x y, H.connectedComponentMk x = c ∧
    H.connectedComponentMk y = d ∧ G.Adj x y
  symm := ⟨by
    rintro c d ⟨hne, x, y, hx, hy, e⟩
    exact ⟨hne.symm, y, x, hy, hx, e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Each vertex sees at least three other components, since three components including
its own can hold at most (3B-1) neighbors. -/
private theorem threshold {n B : ℕ} (G X : SimpleGraph (Fin n)) (hG : G.Connected)
    (hB : ∀ v, componentSize (G ⊓ X) v ≤ B) (hdeg : ∀ v, 3 * B ≤ degreeN G v) :
    ∃ S : Finset (Fin n), ((G ⊔ X).induce (S : Set (Fin n))).Connected ∧
      n ≤ 4 * B * (clean G X S).card := by
  classical
  let H := G ⊓ X
  let q := H.connectedComponentMk
  let C := contracted G H
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have surj : Function.Surjective q := fun c => c.exists_rep
  have hfib (c : H.ConnectedComponent) : (fiber q c).card ≤ B := by
    obtain ⟨x, rfl⟩ := surj c
    rw [fiber_card_component H]
    exact hB x
  have hC : C.Connected := by
    obtain ⟨v⟩ := hG.nonempty
    refine (connected_iff_exists_forall_reachable C).2 ⟨q v, ?_⟩
    intro c
    obtain ⟨w, rfl⟩ := surj c
    apply reachable_map_or_eq q _ (hG v w)
    intro x y e
    by_cases h : q x = q y
    · exact Or.inl h
    · exact Or.inr ⟨h, x, y, rfl, rfl, e⟩
  have hCdeg (c : H.ConnectedComponent) : 3 ≤ C.degree c := by
    obtain ⟨v, rfl⟩ := surj c
    let A := insert (q v) (C.neighborFinset (q v))
    let U := A.biUnion (fiber q)
    have hAv : q v ∈ A := mem_insert_self _ _
    have hvU : v ∈ U := mem_biUnion.2 ⟨q v, hAv, mem_fiber.2 rfl⟩
    have hsub : insert v (G.neighborFinset v) ⊆ U := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact hvU
      · refine mem_biUnion.2 ⟨q w, ?_, mem_fiber.2 rfl⟩
        by_cases h : q v = q w
        · exact mem_insert.2 (Or.inl h.symm)
        · exact mem_insert.2 (Or.inr ((mem_neighborFinset _ _ _).2
            ⟨h, v, w, rfl, rfl, (mem_neighborFinset _ _ _).1 hw⟩))
    have hA : A.card = C.degree (q v) + 1 :=
      card_insert_of_notMem (fun h => C.irrefl ((mem_neighborFinset _ _ _).1 h))
    have hcard := (card_le_card hsub).trans
      (card_biUnion_le_card_mul A (fiber q) B (fun c _ => hfib c))
    rw [card_insert_of_notMem (fun h => G.irrefl ((mem_neighborFinset _ _ _).1 h)),
      card_neighborFinset_eq_degree, hA] at hcard
    have hv := hdeg v
    change 3 * B ≤ G.degree v at hv
    by_contra! h
    have hmult := Nat.mul_le_mul_right B (show C.degree (q v) + 1 ≤ 3 by omega)
    omega
  obtain ⟨A, hA, hbound⟩ := large_boundary C hC hCdeg
  let S : Finset (Fin n) := univ.filter fun v => q v ∈ A
  have hS (v : Fin n) : v ∈ S ↔ q v ∈ A := by simp [S]
  let f : ↥(S : Set (Fin n)) → ↥(A : Set H.ConnectedComponent) :=
    fun v => ⟨q v, (hS v).1 v.property⟩
  have hconn : ((G ⊔ X).induce (S : Set (Fin n))).Connected := by
    refine connected_lift f ?_ hA ?_ ?_
    · intro c
      obtain ⟨v, hv⟩ := surj c
      exact ⟨⟨v, (hS v).2 (hv ▸ c.property)⟩, Subtype.ext hv⟩
    · intro v w h
      have he : q v = q w := congrArg Subtype.val h
      let c := q v
      have hv : (v : Fin n) ∈ c.supp := (ConnectedComponent.mem_supp_iff _ _).2 rfl
      have hw : (w : Fin n) ∈ c.supp := (ConnectedComponent.mem_supp_iff _ _).2 he.symm
      let incl : c.toSimpleGraph →g (G ⊔ X).induce (S : Set (Fin n)) :=
        { toFun := fun u => ⟨u, (hS u).2 (by
            have hu : q u = q v := (ConnectedComponent.mem_supp_iff _ _).1 u.property
            rw [hu]
            exact (hS v).1 v.property)⟩
          map_rel' := fun {a b} e => Or.inl e.1 }
      exact (c.connected_toSimpleGraph ⟨v, hv⟩ ⟨w, hw⟩).map incl
    · intro c d h
      obtain ⟨_, v, w, hv, hw, e⟩ := h
      change q v = (c : H.ConnectedComponent) at hv
      change q w = (d : H.ConnectedComponent) at hw
      exact ⟨⟨v, (hS v).2 (hv ▸ c.property)⟩, ⟨w, (hS w).2 (hw ▸ d.property)⟩,
        Subtype.ext hv, Subtype.ext hw, Or.inl e⟩
  have hclean : boundary C A ⊆ (clean G X S).image q := by
    intro c hc
    obtain ⟨hcA, d, hdA, _, v, w, hv, hw, e⟩ := (mem_boundary C).1 hc
    change q v = d at hv
    change q w = c at hw
    have hvS := (hS v).2 (hv.symm ▸ hdA)
    have hwS : w ∉ S := fun h => hcA (hw ▸ (hS w).1 h)
    refine mem_image.2 ⟨w, mem_sdiff.2 ⟨(mem_boundary G).2 ⟨hwS, v, hvS, e⟩, ?_⟩, hw⟩
    intro h
    obtain ⟨_, u, hu, eu⟩ := (mem_boundary H).1 h
    have he : q u = q w := ConnectedComponent.sound eu.reachable
    exact hwS ((hS w).2 (he ▸ (hS u).1 hu))
  have hsize : n ≤ Fintype.card H.ConnectedComponent * B := by
    have hcover : (univ : Finset (Fin n)) ⊆
        (univ : Finset H.ConnectedComponent).biUnion (fiber q) :=
      fun v _ => mem_biUnion.2 ⟨q v, mem_univ _, mem_fiber.2 rfl⟩
    simpa using (card_le_card hcover).trans
      (card_biUnion_le_card_mul univ (fiber q) B (fun c _ => hfib c))
  refine ⟨S, hconn, ?_⟩
  have hcleancard := (card_le_card hclean).trans card_image_le
  calc
    n ≤ Fintype.card H.ConnectedComponent * B := hsize
    _ ≤ (4 * (boundary C A).card) * B := Nat.mul_le_mul_right B hbound
    _ = 4 * B * (boundary C A).card := by ac_rfl
    _ ≤ 4 * B * (clean G X S).card := Nat.mul_le_mul_left _ hcleancard


/-- In a graph of maximum degree two, adjoining an adjacent vertex exposes at most
one new vertex, so the boundary never increases. -/
private theorem small_boundary [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2) (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) : (boundary G S).card ≤ 2 := by
  classical
  let good : Finset (Finset V) := S.powerset.filter fun (A : Finset V) =>
    (G.induce (A : Set V)).Connected ∧ (boundary G A).card ≤ 2
  obtain ⟨⟨a, ha⟩⟩ := hS.nonempty
  have hgood : good.Nonempty := by
    refine ⟨{a}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 ha),
      connected_singleton G a, ?_⟩⟩
    rw [boundary_singleton G, card_neighborFinset_eq_degree]
    exact hdeg a
  obtain ⟨A, hA, hmax⟩ := exists_max_image good Finset.card hgood
  obtain ⟨hAS, hc, hb⟩ := mem_filter.1 hA
  have hsub := mem_powerset.1 hAS
  suffices A = S by rwa [← this]
  by_contra hne
  let : Fintype ↥(S : Set V) := Fintype.ofFinite _
  let inside : Finset ↥(S : Set V) := univ.filter fun u => (u : V) ∈ A
  have hin (u : ↥(S : Set V)) : u ∈ inside ↔ (u : V) ∈ A := by simp [inside]
  have hne' : inside ≠ univ := by
    intro he
    apply hne
    refine Subset.antisymm hsub fun v hv => (hin ⟨v, hv⟩).1 ?_
    rw [he]
    exact mem_univ _
  obtain ⟨⟨u, huS⟩⟩ := hc.nonempty
  obtain ⟨v, hv, w, hw, e⟩ := crossing (G.induce (S : Set V)) hS.preconnected
    ⟨⟨u, hsub huS⟩, (hin _).2 huS⟩ hne'
  have hvA := (hin v).1 hv
  have hwA : (w : V) ∉ A := fun h => hw ((hin w).2 h)
  have he : G.Adj v w := e
  have hwC : (w : V) ∈ closed G A := (mem_closed G).2 (Or.inr ⟨v, hvA, he⟩)
  have hvN : (v : V) ∈ G.neighborFinset w := (mem_neighborFinset _ _ _).2 he.symm
  have hfresh : insert (v : V) (fresh G A w) ⊆ G.neighborFinset w := by
    intro y hy
    exact (mem_insert.1 hy).elim (fun h => h.symm ▸ hvN) fun h => (mem_sdiff.1 h).1
  have hcard := card_le_card hfresh
  have hvFresh : (v : V) ∉ fresh G A w :=
    fun h => (mem_sdiff.1 h).2 (subset_closed G A hvA)
  rw [card_insert_of_notMem hvFresh, card_neighborFinset_eq_degree] at hcard
  have hd := hdeg w
  have hnew := closed_insert_card G hwC
  have hnewB := boundary_card G (insert (w : V) A)
  have hnewA := card_insert_of_notMem hwA
  have hold := boundary_card G A
  have hbetter : insert (w : V) A ∈ good := mem_filter.2
    ⟨mem_powerset.2 (insert_subset w.property hsub), connected_insert G hc hvA he,
      by omega⟩
  have hle := hmax _ hbetter
  omega

private def bagEdges (V W : Type*) : SimpleGraph (V × W) where
  Adj x y := x.1 = y.1 ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private def crossEdges (C : SimpleGraph V) (W : Type*) : SimpleGraph (V × W) where
  Adj x y := C.Adj x.1 y.1
  symm := ⟨fun _ _ h => (show C.Adj _ _ from h).symm⟩
  loopless := ⟨fun _ => C.irrefl⟩

private theorem bag_reachable {x y : V × W} :
    (bagEdges V W).Reachable x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons e _ ih => exact e.1.trans ih
  · intro he
    by_cases h : x = y
    · subst y
      exact Reachable.rfl
    · exact (show (bagEdges V W).Adj x y from ⟨he, h⟩).reachable

/-- A cycle of complete bags has a clean boundary contained in at most two untouched bags. -/
private theorem sharp (b m : ℕ) :
    ∃ G X : SimpleGraph (Fin (m + 3) × Fin (b + 1)),
      G.Connected ∧ (∀ v, componentSize (G ⊓ X) v = b + 1) ∧
      (∀ v, degreeN G v = 3 * (b + 1) - 1) ∧
      ∀ S : Finset (Fin (m + 3) × Fin (b + 1)),
        ((G ⊔ X).induce (S : Set (Fin (m + 3) × Fin (b + 1)))).Connected →
        (clean G X S).card ≤ 2 * (b + 1) := by
  classical
  let I := Fin (m + 3)
  let J := Fin (b + 1)
  let C := cycleGraph (m + 3)
  let X := bagEdges I J
  let G := X ⊔ crossEdges C J
  have hXG : X ≤ G := le_sup_left
  have hmeet : G ⊓ X = X := inf_eq_right.mpr hXG
  have hjoin : G ⊔ X = G := sup_eq_left.mpr hXG
  have hdC (i : I) : C.degree i = 2 := cycleGraph_degree_three_le
  have hg (x y : I × J) : G.Adj x y ↔ (x.1 = y.1 ∧ x ≠ y) ∨ C.Adj x.1 y.1 := Iff.rfl
  have hConn : G.Connected := by
    apply connected_lift Prod.fst (fun i => ⟨(i, 0), rfl⟩) (cycleGraph_connected (n := m + 2))
    · intro x y he
      exact ((bag_reachable.2 he).mono hXG)
    · intro i j e
      exact ⟨(i, 0), (j, 0), rfl, rfl, (hg _ _).2 (Or.inr e)⟩
  refine ⟨G, X, hConn, ?_, ?_, ?_⟩
  · intro v
    rw [hmeet]
    unfold componentSize
    have he : (univ.filter fun w => X.Reachable v w) =
        ({v.1} : Finset I) ×ˢ (univ : Finset J) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
      exact bag_reachable.trans eq_comm
    rw [he, card_product, card_singleton, one_mul, card_univ]
    exact Fintype.card_fin _
  · intro v
    let A : Finset I := insert v.1 (C.neighborFinset v.1)
    have hcardA : A.card = 3 := by
      rw [show A = insert v.1 (C.neighborFinset v.1) from rfl,
        card_insert_of_notMem (fun h => C.irrefl ((mem_neighborFinset _ _ _).1 h)),
        card_neighborFinset_eq_degree, hdC]
    have he : insert v (G.neighborFinset v) = A ×ˢ (univ : Finset J) := by
      ext w
      simp only [mem_insert, mem_neighborFinset, hg, mem_product, mem_univ, and_true, A]
      constructor
      · rintro (rfl | ⟨he, _⟩ | he)
        · exact Or.inl rfl
        · exact Or.inl he.symm
        · exact Or.inr he
      · rintro (he | he)
        · by_cases hw : w = v
          · exact Or.inl hw
          · exact Or.inr (Or.inl ⟨he.symm, Ne.symm hw⟩)
        · exact Or.inr (Or.inr he)
    have hcards := congrArg Finset.card he
    rw [card_insert_of_notMem (fun h => G.irrefl ((mem_neighborFinset _ _ _).1 h)),
      card_neighborFinset_eq_degree, card_product, hcardA, card_univ, Fintype.card_fin] at hcards
    have hdegN : degreeN G v = G.degree v := by
      unfold degreeN SimpleGraph.degree
      congr 1
      ext w
      simp only [mem_neighborFinset]
    rw [hdegN]
    omega
  · intro S hS
    rw [hjoin] at hS
    let A : Finset I := S.image Prod.fst
    let f : ↥(S : Set (I × J)) → ↥(A : Set I) :=
      fun x => ⟨x.val.1, mem_image.2 ⟨x.val, x.property, rfl⟩⟩
    have hA : (C.induce (A : Set I)).Connected := by
      obtain ⟨v⟩ := hS.nonempty
      refine (connected_iff_exists_forall_reachable _).2 ⟨f v, ?_⟩
      intro j
      obtain ⟨w, hw, he⟩ := mem_image.1 j.property
      have h := reachable_map_or_eq f (G := G.induce (S : Set (I × J)))
        (H := C.induce (A : Set I)) (fun {x y} e =>
          ((hg x y).1 e).elim (fun e => Or.inl (Subtype.ext e.1)) Or.inr)
        (hS v ⟨w, hw⟩)
      have hj : f ⟨w, hw⟩ = j := Subtype.ext he
      exact hj ▸ h
    have hbound := small_boundary C (fun i => (hdC i).le) A hA
    have hsub : clean G X S ⊆ (boundary C A) ×ˢ (univ : Finset J) := by
      intro w hw
      obtain ⟨hwG, hwX⟩ := mem_sdiff.1 hw
      rw [hmeet] at hwX
      obtain ⟨hwS, v, hv, e⟩ := (mem_boundary G).1 hwG
      have hwA : w.1 ∉ A := by
        intro h
        obtain ⟨u, hu, he⟩ := mem_image.1 h
        apply hwX
        exact (mem_boundary X).2 ⟨hwS, u, hu, he, fun h => hwS (h ▸ hu)⟩
      have eC : C.Adj v.1 w.1 := by
        rcases (hg v w).1 e with he | he
        · exact False.elim (hwA (mem_image.2 ⟨v, hv, he.1⟩))
        · exact he
      exact mem_product.2 ⟨(mem_boundary C).2 ⟨hwA, v.1, mem_image_of_mem _ hv, eC⟩, mem_univ _⟩
    have hcard := card_le_card hsub
    rw [card_product, card_univ, Fintype.card_fin] at hcard
    exact hcard.trans (Nat.mul_le_mul_right _ hbound)

end OMA.Mo365843

theorem OMA.solution : type_of% @OMA.S_mo_365843.main :=
  ⟨fun _ _ => Mo365843.threshold, Mo365843.sharp⟩
