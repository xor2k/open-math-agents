import OMAStatements.S_mo_247518

namespace OMA
namespace EndEdges

open SimpleGraph S_mo_247518

variable {V : Type} {G : SimpleGraph V}

private theorem walk_eq (t : G.IsTree) {x y : V} {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val
    ((t.isAcyclic.subsingleton_path x y).elim (⟨p, hp⟩ : G.Path x y) ⟨q, hq⟩)

private noncomputable def treePath (t : G.IsTree) (x y : V) : G.Path x y :=
  ⟨(t.connected x y).exists_isPath.choose, (t.connected x y).exists_isPath.choose_spec⟩

private theorem closed_of_walks (t : G.IsTree) {A : Set V}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∃ q : G.Walk x y, ∀ z ∈ q.support, z ∈ A) :
    PathClosed G A := by
  classical
  intro x y hx hy p hp z hz
  obtain ⟨q, hq⟩ := h x hx y hy
  have he := walk_eq t hp q.toPath.property
  exact hq z (q.support_toPath_subset_support (he ▸ hz))

private theorem closed_of_root (t : G.IsTree) {A : Set V} {r : V}
    (reach : ∀ x ∈ A, ∃ p : G.Walk r x, ∀ z ∈ p.support, z ∈ A) :
    PathClosed G A := by
  refine closed_of_walks t (fun x hx y hy => ?_)
  obtain ⟨p, hp⟩ := reach x hx
  obtain ⟨q, hq⟩ := reach y hy
  refine ⟨p.reverse.append q, fun z hz => ?_⟩
  rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
  · exact hp z (by simpa [Walk.support_reverse] using hz)
  · exact hq z hz

private theorem end_iff {A : Set V} (hA : PathClosed G A) (u v : V) :
    EndEdge G A u v ↔ OnlyNeighbor G A u v := by
  constructor
  · rintro ⟨hu, hv, huv, h⟩
    refine ⟨hu, hv, huv, fun w hw huw => ?_⟩
    have hm := h w hw huw.ne.symm huw.toWalk huw.isPath_toWalk
    simpa [huw.support_toWalk, huv.ne.symm, eq_comm] using hm
  · rintro ⟨hu, hv, huv, h⟩
    refine ⟨hu, hv, huv, ?_⟩
    intro z hz hzu p hp
    cases p with
    | nil => exact (hzu rfl).elim
    | cons huw q =>
      rename_i w
      have hw : w ∈ (Walk.cons huw q).support :=
        List.mem_cons_of_mem _ q.start_mem_support
      have he := h w (hA hu hz _ hp hw) huw
      subst v
      exact hw

private theorem remove_iff (t : G.IsTree) {A : Set V} (hA : PathClosed G A)
    {u : V} (hu : u ∈ A) (hne : ∃ z ∈ A, z ≠ u) :
    PathClosed G (A \ {u}) ↔ ∃! v, EndEdge G A u v := by
  constructor
  · intro hd
    obtain ⟨z, hz, hzu⟩ := hne
    obtain ⟨p, hp⟩ := treePath t u z
    cases p with
    | nil => exact (hzu rfl).elim
    | cons huv q =>
      rename_i v
      have hv : v ∈ A := hA hu hz _ hp (List.mem_cons_of_mem _ q.start_mem_support)
      have hon : OnlyNeighbor G A u v := by
        refine ⟨hu, hv, huv, fun w hw huw => ?_⟩
        by_contra hwv
        let p : G.Walk w v := .cons huw.symm huv.toWalk
        have hp' : p.IsPath := (Walk.cons_isPath_iff _ _).mpr
          ⟨huv.isPath_toWalk, by simp [huv.support_toWalk, huw.ne.symm, hwv]⟩
        have hm : u ∈ p.support := List.mem_cons_of_mem _ huv.toWalk.start_mem_support
        exact (hd ⟨hw, by simpa using huw.ne.symm⟩
          ⟨hv, by simpa using huv.ne.symm⟩ p hp' hm).2 (Set.mem_singleton u)
      exact ⟨v, (end_iff hA u v).2 hon, fun w hw =>
        hon.2.2.2 w hw.2.1 hw.2.2.1⟩
  · rintro ⟨v, hv, _⟩
    have hon := (end_iff hA u v).1 hv
    have reach : ∀ x ∈ A \ {u}, ∃ q : G.Walk v x,
        ∀ z ∈ q.support, z ∈ A \ {u} := by
      intro x hx
      obtain ⟨p, hp⟩ := treePath t u x
      cases p with
      | nil => exact (hx.2 (Set.mem_singleton u)).elim
      | cons huw q =>
        rename_i w
        have hw : w ∈ A := hA hu hx.1 _ hp (List.mem_cons_of_mem _ q.start_mem_support)
        have hwv := hon.2.2.2 w hw huw
        subst w
        refine ⟨q, fun z hz => ⟨hA hu hx.1 _ hp (List.mem_cons_of_mem _ hz), ?_⟩⟩
        rintro ⟨⟩
        exact (Walk.cons_isPath_iff _ _).mp hp |>.2 hz
    exact closed_of_root t reach

private theorem subset_hull (S : Set V) : S ⊆ hull G S :=
  fun _ hx _ _ hSB => hSB hx

private theorem hull_closed (S : Set V) : PathClosed G (hull G S) := by
  intro x y hx hy p hp z hz B hB hSB
  exact hB (hx B hB hSB) (hy B hB hSB) p hp hz

private theorem hull_finite (t : G.IsTree) {S : Set V} (hS : S.Finite) (r : V) :
    (hull G S).Finite := by
  classical
  let T : Set V := ⋃ s ∈ S, {z | z ∈ (treePath t r s).val.support}
  have hT : T.Finite := hS.biUnion (fun s _ => List.finite_toSet _)
  have hST : S ⊆ T := by
    intro s hs
    exact Set.mem_iUnion₂.mpr ⟨s, hs, (treePath t r s).val.end_mem_support⟩
  have reach : ∀ x ∈ T, ∃ p : G.Walk r x, ∀ z ∈ p.support, z ∈ T := by
    intro x hx
    obtain ⟨s, hs, (hm : x ∈ (treePath t r s).val.support)⟩ := Set.mem_iUnion₂.mp hx
    let q := (treePath t r s).val
    exact ⟨q.takeUntil x hm, fun z hz =>
      Set.mem_iUnion₂.mpr ⟨s, hs, q.support_takeUntil_subset_support hm hz⟩⟩
  have hclosed : PathClosed G T := closed_of_root t reach
  exact hT.subset (fun _ hx => hx T hclosed hST)

private theorem end_outside (t : G.IsTree) {A B : Set V} (hAf : A.Finite)
    (hA : PathClosed G A) (hB : PathClosed G B) {r : V} (hr : r ∈ A)
    (hrB : ∀ w ∈ A, w ∈ B → r ∈ B)
    (hne : ∃ x ∈ A, x ∉ B ∧ x ≠ r) :
    ∃ u v, EndEdge G A u v ∧ u ∉ B := by
  classical
  let D := {x ∈ A | x ∉ B ∧ x ≠ r}
  have hD : D.Finite := hAf.subset (fun _ hx => hx.1)
  obtain ⟨u, hu, hmax⟩ := Set.exists_max_image D
    (fun x => (treePath t x r).val.length) hD hne
  have huA : u ∈ A := hu.1
  have huB : u ∉ B := hu.2.1
  have hur : u ≠ r := hu.2.2
  obtain ⟨p, hp⟩ := treePath t u r
  have hlength : (treePath t u r).val.length = p.length :=
    congrArg Walk.length (walk_eq t (treePath t u r).property hp)
  cases p with
  | nil => exact (hur rfl).elim
  | cons huv p =>
    rename_i v
    have hv : v ∈ A := hA huA hr _ hp (List.mem_cons_of_mem _ p.start_mem_support)
    refine ⟨u, v, (end_iff hA u v).2 ⟨huA, hv, huv, ?_⟩, huB⟩
    intro w hw huw
    let q := (treePath t w r).val
    have hq : q.IsPath := (treePath t w r).property
    by_cases hm : u ∈ q.support
    · have hwB : w ∉ B := fun hb => huB (hB hb (hrB w hw hb) q hq hm)
      have hdrop := walk_eq t (hq.dropUntil hm) hp
      have hsum := congrArg Walk.length (q.take_spec hm)
      rw [Walk.length_append, hdrop] at hsum
      have hpos : 0 < (q.takeUntil u hm).length :=
        Nat.pos_of_ne_zero (fun he => huw.ne.symm (Walk.eq_of_length_eq_zero he))
      have hlt : (Walk.cons huv p).length < q.length := by omega
      have hwr : w ≠ r := by
        intro he
        subst w
        have hnil := walk_eq t hq (Walk.IsPath.nil (G := G) (u := r))
        simp [hnil] at hlt
      have hle := hmax w (show w ∈ D from ⟨hw, hwB, hwr⟩)
      change q.length ≤ (treePath t u r).val.length at hle
      rw [hlength] at hle
      exact (Nat.not_lt_of_ge hle hlt).elim
    · have he := walk_eq t ((Walk.cons_isPath_iff huw q).2 ⟨hq, hm⟩) hp
      simpa only [Walk.snd_cons] using congrArg Walk.snd he

private theorem end_in_support (t : G.IsTree) {S : Set V} {u v : V}
    (he : EndEdge G (hull G S) u v) : u ∈ S := by
  by_contra hnu
  have hA := hull_closed (G := G) S
  have hdel := (remove_iff t hA he.1 ⟨v, he.2.1, he.2.2.1.ne.symm⟩).2
    ⟨v, he, fun w hw => ((end_iff hA u v).1 he).2.2.2 w hw.2.1 hw.2.2.1⟩
  have hsub : S ⊆ hull G S \ {u} := fun x hx =>
    ⟨subset_hull S hx, fun hxu => hnu ((Set.mem_singleton_iff.mp hxu) ▸ hx)⟩
  exact (he.1 _ hdel hsub).2 (Set.mem_singleton u)

private theorem side_neighbor (t : G.IsTree) {A₁ A₂ : Set V}
    (h₁ : PathClosed G A₁) (h₂ : PathClosed G A₂)
    {u v z : V} (hu₁ : u ∈ A₁) (hu₂ : u ∉ A₂) (hv : v ∈ A₁ ∪ A₂)
    (huv : G.Adj u v) (hz₁ : z ∈ A₁) (hz₂ : z ∈ A₂) : v ∈ A₁ := by
  by_contra hv₁
  have hv₂ := hv.resolve_left hv₁
  obtain ⟨p, hp⟩ := treePath t u z
  have hvp : v ∉ p.support := fun hm => hv₁ (h₁ hu₁ hz₁ p hp hm)
  exact hu₂ (h₂ hv₂ hz₂ (.cons huv.symm p)
    ((Walk.cons_isPath_iff _ _).2 ⟨hp, hvp⟩) (List.mem_cons_of_mem _ p.start_mem_support))

end EndEdges
end OMA

open SimpleGraph OMA.S_mo_247518 OMA.EndEdges

theorem OMA.solution : type_of% @OMA.S_mo_247518.main := by
  intro V G t
  refine ⟨fun A hA u v => end_iff hA u v, fun A hA u hu hne => remove_iff t hA hu hne, ?_⟩
  intro S A₁ A₂ hf hs h₁ h₂ hUnion
  dsimp only
  let A := hull G S
  let B := A₁ ∩ A₂
  have hA : PathClosed G A := hull_closed S
  have hB : PathClosed G B := by
    intro x y hx hy p hp z hz
    exact ⟨h₁ hx.1 hy.1 p hp hz, h₂ hx.2 hy.2 p hp hz⟩
  have hS : S ⊆ A := subset_hull S
  constructor
  · intro u v he
    have hu := end_in_support t he
    refine ⟨hu, fun hout => ?_⟩
    have hv (z : V) (hz : z ∈ B) : v ∈ A₁ ∪ A₂ := by
      have hclosed : PathClosed G (A₁ ∪ A₂) := by
        apply closed_of_root t (r := z)
        intro x hx
        obtain ⟨p, hp⟩ := treePath t z x
        refine ⟨p, fun y hy => ?_⟩
        rcases hx with hx | hx
        · exact Or.inl (h₁ hz.1 hx p hp hy)
        · exact Or.inr (h₂ hz.2 hx p hp hy)
      exact he.2.1 _ hclosed hUnion
    rcases hUnion hu with hu₁ | hu₂
    · have hnu₂ : u ∉ A₂ := fun h => hout ⟨hu₁, h⟩
      exact Or.inl ⟨⟨hu₁, hnu₂⟩, fun ⟨z, hz⟩ =>
        side_neighbor t h₁ h₂ hu₁ hnu₂ (hv z hz) he.2.2.1 hz.1 hz.2⟩
    · have hnu₁ : u ∉ A₁ := fun h => hout ⟨h, hu₂⟩
      exact Or.inr ⟨⟨hu₂, hnu₁⟩, fun ⟨z, hz⟩ =>
        side_neighbor t h₂ h₁ hu₂ hnu₁
          ((Set.union_comm A₁ A₂) ▸ hv z hz) he.2.2.1 hz.2 hz.1⟩
  · constructor
    · intro hn
      obtain ⟨x, hx, hxB⟩ := Set.not_subset.mp hn
      have hAf : A.Finite := hull_finite t hf x
      by_cases hAB : (A ∩ B).Nonempty
      · obtain ⟨r, hr, hrB⟩ := hAB
        exact end_outside t hAf hA hB hr (fun _ _ _ => hrB)
          ⟨x, hS hx, hxB, fun h => hxB (h ▸ hrB)⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := hs
        have hroot : ∃ r ∈ A, x ≠ r := by
          by_cases hxa : x = a
          · exact ⟨b, hS hb, hxa.trans_ne hab⟩
          · exact ⟨a, hS ha, hxa⟩
        obtain ⟨r, hr, hxr⟩ := hroot
        exact end_outside t hAf hA hB hr (fun w hw hwB => (hAB ⟨w, hw, hwB⟩).elim)
          ⟨x, hS hx, hxB, hxr⟩
    · rintro ⟨u, v, he, hout⟩ hSB
      exact hout (hSB (end_in_support t he))
