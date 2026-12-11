import OMAStatements.S_mo_323719
import Mathlib.Data.Fintype.EquivFin

namespace OMA.S_mo_323719.Helpers

open OMA.S_mo_323719

private def pick {n : ℕ} (i : Fin (n + 1)) : Fin 1 →o Fin (n + 1) :=
  ⟨fun _ => i, fun _ _ _ => le_rfl⟩

private def blend {V W : Type} (f g : V → W) (v : V) (t : Fin 2) : W :=
  if t = 0 then f v else g v

private lemma blend_zero {V W : Type} (f g : V → W) (v : V) :
    blend f g v 0 = f v := by simp [blend]

private lemma blend_one {V W : Type} (f g : V → W) (v : V) :
    blend f g v 1 = g v := if_neg (by decide : (1 : Fin 2) ≠ 0)

private lemma image_nonempty {V : Type} [DecidableEq V] {n : ℕ}
    (v : Fin (n + 1) → V) : (Finset.univ.image v).Nonempty :=
  ⟨v 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

private lemma blend_simplex {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    {f g : SimplicialMap K L} (hc : AreContiguous f g)
    {n : ℕ} (v : Fin (n + 1) → V) (hv : K.simplices (Finset.univ.image v))
    (t : Fin (n + 1) →o Fin 2) :
    L.simplices (Finset.univ.image (fun i => blend f.toFun g.toFun (v i) (t i))) := by
  refine L.down_closed (hc _ hv) ?_ (image_nonempty _)
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  have hvi : v i ∈ Finset.univ.image v :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  unfold blend
  split_ifs
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v i, hvi, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v i, hvi, rfl⟩)

private lemma sym_forward {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    {f g : SimplicialMap K L} (hc : AreContiguous f g) :
    ElemSimplicialHomotopy (symSSetMap f) (symSSetMap g) := by
  refine ⟨⟨fun n p =>
    ⟨fun i => blend f.toFun g.toFun (p.1.1 i)
      ((show Fin (n + 1) →o Fin 2 from p.2) i),
      blend_simplex hc p.1.1 p.1.2 p.2⟩, fun _ _ => Subtype.ext rfl⟩, ?_, ?_⟩
  · intro n x
    exact Subtype.ext (funext fun i => blend_zero f.toFun g.toFun (x.1 i))
  · intro n x
    exact Subtype.ext (funext fun i => blend_one f.toFun g.toFun (x.1 i))

private lemma sym_coordinate {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    {f g : SimplicialMap K L}
    (H : SSetHom (ssetProd (symSSet K) (deltaSimplex 1)) (symSSet L))
    (h₀ : ∀ n (v : (symSSet K).obj n), H.app n (v, constZero n) = (symSSetMap f).app n v)
    (h₁ : ∀ n (v : (symSSet K).obj n), H.app n (v, constOne n) = (symSSetMap g).app n v)
    {n : ℕ} (v : (symSSet K).obj n) (t : Fin (n + 1) →o Fin 2) (i : Fin (n + 1)) :
    (H.app n (v, t)).1 i = blend f.toFun g.toFun (v.1 i) (t i) := by
  have hn := H.naturality (pick i) (v, t)
  change H.app 0 ((symSSet K).map (pick i) v, t.comp (pick i)) =
    (symSSet L).map (pick i) (H.app n (v, t)) at hn
  by_cases ht : t i = 0
  · have he : t.comp (pick i) = constZero 0 :=
      OrderHom.ext _ _ (funext fun _ => ht)
    rw [he, h₀] at hn
    rw [blend, if_pos ht]
    exact (congrArg (fun w : (symSSet L).obj 0 => w.1 0) hn).symm
  · have ht' : t i = 1 := by
      have hv : (t i).val ≠ 0 := fun h => ht (Fin.ext h)
      apply Fin.ext
      change (t i).val = 1
      have hb := (t i).isLt
      omega
    have he : t.comp (pick i) = constOne 0 :=
      OrderHom.ext _ _ (funext fun _ => ht')
    rw [he, h₁] at hn
    rw [blend, if_neg ht]
    exact (congrArg (fun w : (symSSet L).obj 0 => w.1 0) hn).symm

private lemma sym_reverse {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    {f g : SimplicialMap K L}
    (h : ElemSimplicialHomotopy (symSSetMap f) (symSSetMap g)) : AreContiguous f g := by
  obtain ⟨H, h₀, h₁⟩ := h
  intro σ hσ
  have hp := Finset.card_pos.mpr (K.nonempty_of_mem hσ)
  let m := σ.card
  have hm : 0 < m := hp
  let e : σ ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let n := 2 * m - 1
  have hn : n + 1 = 2 * m := by dsimp [n]; omega
  let index (i : Fin (n + 1)) : Fin m :=
    if hi : i.val < m then ⟨i.val, hi⟩ else ⟨i.val - m, by omega⟩
  let v : (symSSet K).obj n :=
    ⟨fun i => (e.symm (index i)).1, K.down_closed hσ
      (by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact (e.symm (index i)).2)
      (image_nonempty _)⟩
  let t : Fin (n + 1) →o Fin 2 :=
    ⟨fun i => if i.val < m then 0 else 1, by
      intro i j hij
      change i.val ≤ j.val at hij
      dsimp only
      split_ifs <;> first | decide | omega⟩
  let w := H.app n (v, t)
  refine L.down_closed w.2 ?_ ?_
  · intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      let j := e ⟨x, hx⟩
      have hj := j.isLt
      let i : Fin (n + 1) := ⟨j.val, by omega⟩
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      have hi : index i = j := by
        change (if h : j.val < m then ⟨j.val, h⟩ else _) = j
        rw [dif_pos hj]
      have ht : t i = 0 := if_pos hj
      change (H.app n (v, t)).1 i = _
      rw [sym_coordinate H h₀ h₁, ht, blend, if_pos rfl]
      change f.toFun (e.symm (index i)).1 = f.toFun x
      rw [hi, e.symm_apply_apply]
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      let j := e ⟨x, hx⟩
      have hj := j.isLt
      let i : Fin (n + 1) := ⟨m + j.val, by omega⟩
      have hi' : ¬ i.val < m := by dsimp [i]; omega
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      have hi : index i = j := by
        dsimp only [index]
        rw [dif_neg hi']
        apply Fin.ext
        change m + j.val - m = j.val
        omega
      have ht : t i = 1 := if_neg hi'
      change (H.app n (v, t)).1 i = _
      rw [sym_coordinate H h₀ h₁, ht, blend, if_neg (by decide : (1 : Fin 2) ≠ 0)]
      change g.toFun (e.symm (index i)).1 = g.toFun x
      rw [hi, e.symm_apply_apply]
  · obtain ⟨x, hx⟩ := K.nonempty_of_mem hσ
    exact ⟨f.toFun x, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩

private lemma sym_bridge {V W : Type} [DecidableEq V] [DecidableEq W]
    (K : SimplicialComplex V) (L : SimplicialComplex W) (f g : SimplicialMap K L) :
    AreContiguous f g ↔ ElemSimplicialHomotopy (symSSetMap f) (symSSetMap g) :=
  ⟨sym_forward, sym_reverse⟩

private lemma ordered_blend {V W : Type} [LinearOrder V] [LinearOrder W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (f g : SimplicialMap K L) (hf : Monotone f.toFun) (hg : Monotone g.toFun)
    (hle : ∀ v, f.toFun v ≤ g.toFun v)
    (hs : ∀ n (v : (ordSSet K).obj n) (t : Fin (n + 1) →o Fin 2),
      L.simplices (Finset.univ.image (fun i => blend f.toFun g.toFun (v.1 i) (t i)))) :
    ElemSimplicialHomotopy (ordSSetMap f hf) (ordSSetMap g hg) := by
  refine ⟨⟨fun n p =>
    ⟨⟨fun i => blend f.toFun g.toFun (p.1.1 i)
      ((show Fin (n + 1) →o Fin 2 from p.2) i), ?_⟩, hs n p.1 p.2⟩,
    fun _ _ => Subtype.ext rfl⟩, ?_, ?_⟩
  · intro i j hij
    let t : Fin (n + 1) →o Fin 2 := p.2
    change blend f.toFun g.toFun (p.1.1 i) (t i) ≤ blend f.toFun g.toFun (p.1.1 j) (t j)
    have hv := p.1.1.monotone hij
    have ht : (t i).val ≤ (t j).val := t.monotone hij
    unfold blend
    split_ifs with hi hj hj
    · exact hf hv
    · exact (hf hv).trans (hle _)
    · have hni : (t i).val ≠ 0 := fun h => hi (Fin.ext h)
      have hz : (t j).val = 0 := congrArg Fin.val hj
      omega
    · exact hg hv
  · intro n x
    exact Subtype.ext (OrderHom.ext _ _ (funext fun i => blend_zero f.toFun g.toFun (x.1 i)))
  · intro n x
    exact Subtype.ext (OrderHom.ext _ _
      (funext fun i => blend_one f.toFun g.toFun (x.1 i)))

private lemma ordered_forward (V W : Type) [LinearOrder V] [LinearOrder W]
    (K : SimplicialComplex V) (L : SimplicialComplex W) (f g : SimplicialMap K L)
    (hf : Monotone f.toFun) (hg : Monotone g.toFun)
    (hle : ∀ v, f.toFun v ≤ g.toFun v) (hc : AreContiguous f g) :
    ElemSimplicialHomotopy (ordSSetMap f hf) (ordSSetMap g hg) :=
  ordered_blend f g hf hg hle (fun _ v t => blend_simplex hc v.1 v.2 t)

private def full (V : Type) : SimplicialComplex V where
  simplices σ := σ.Nonempty
  nonempty_of_mem h := h
  down_closed _ _ h := h

private def forbidden {V : Type} (a b : V) : SimplicialComplex V where
  simplices σ := σ.Nonempty ∧ ¬ (a ∈ σ ∧ b ∈ σ)
  nonempty_of_mem h := h.1
  down_closed h hs he := ⟨he, fun h' => h.2 ⟨hs h'.1, hs h'.2⟩⟩

private lemma ordered_counter :
    ∃ (K : SimplicialComplex (Fin 2)) (L : SimplicialComplex (Fin 4))
      (f g : SimplicialMap K L) (hf : Monotone f.toFun) (hg : Monotone g.toFun),
      (∀ v : Fin 2, f.toFun v ≤ g.toFun v) ∧
      ElemSimplicialHomotopy (ordSSetMap f hf) (ordSSetMap g hg) ∧
      ¬ AreContiguous f g := by
  let a (v : Fin 2) : Fin 4 := ⟨v.val, by have := v.isLt; omega⟩
  let b (v : Fin 2) : Fin 4 := ⟨v.val + 2, by have := v.isLt; omega⟩
  let L := forbidden (1 : Fin 4) 2
  let f : SimplicialMap (full (Fin 2)) L :=
    ⟨a, fun h => ⟨h.image _, fun h' => by
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h'.2
      have hh := congrArg Fin.val hv
      change v.val = 2 at hh
      have := v.isLt
      omega⟩⟩
  let g : SimplicialMap (full (Fin 2)) L :=
    ⟨b, fun h => ⟨h.image _, fun h' => by
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h'.1
      have hh := congrArg Fin.val hv
      change v.val + 2 = 1 at hh
      omega⟩⟩
  have hf : Monotone f.toFun := fun _ _ h => h
  have hg : Monotone g.toFun := fun _ _ h => Nat.add_le_add_right h 2
  have hle : ∀ v, f.toFun v ≤ g.toFun v := fun _ => Nat.le_add_right _ _
  refine ⟨full (Fin 2), L, f, g, hf, hg, hle, ordered_blend f g hf hg hle ?_, ?_⟩
  · intro n v t
    refine ⟨image_nonempty _, ?_⟩
    rintro ⟨h₁, h₂⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h₂
    change blend a b (v.1 i) (t i) = 1 at hi
    change blend a b (v.1 j) (t j) = 2 at hj
    have hi' := congrArg Fin.val hi
    have hj' := congrArg Fin.val hj
    unfold blend at hi' hj'
    have hvi := (v.1 i).isLt
    have hvj := (v.1 j).isLt
    split_ifs at hi' hj' with hti htj
    all_goals
      first
      | (change _ = 1 at hi'; change _ = 2 at hj'; dsimp [a, b] at hi' hj'; omega)
      | (have hij : i ≤ j := by
           by_contra hn
           have h := t.monotone (le_of_not_ge hn)
           change (t j).val ≤ (t i).val at h
           have hz : (t i).val = 0 := congrArg Fin.val hti
           have hne : (t j).val ≠ 0 := fun hh => htj (Fin.ext hh)
           omega
         have h := v.1.monotone hij
         change (v.1 i).val ≤ (v.1 j).val at h
         dsimp [a, b] at hi' hj'
         omega)
  · intro hc
    have hu : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
    exact (hc Finset.univ hu).2
      ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩),
       Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)⟩

private lemma refl_homotopy (X Y : SSet) (f : SSetHom X Y) :
    ElemSimplicialHomotopy f f :=
  ⟨⟨fun n p => f.app n p.1, fun θ p => f.naturality θ p.1⟩, fun _ _ => rfl, fun _ _ => rfl⟩

private def terminal (n : ℕ) : Fin (n + 1) →o Fin 1 :=
  ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

private def fromVertex {Y : SSet} (y : Y.obj 0) : SSetHom (deltaSimplex 0) Y :=
  ⟨fun _ α => Y.map α y, fun θ α => Y.map_comp θ α y⟩

private lemma fromVertex_at {Y : SSet} (y : Y.obj 0) :
    (fromVertex y).app 0 (terminal 0) = y := by
  change Y.map (terminal 0) y = y
  have he : terminal 0 = (OrderHom.id : Fin 1 →o Fin 1) :=
    OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  rw [he, Y.map_id]

private lemma app_at_vertex {Y : SSet} (f : SSetHom (deltaSimplex 0) Y)
    (n : ℕ) (α : (deltaSimplex 0).obj n) :
    f.app n α = Y.map (terminal n) (f.app 0 (terminal 0)) := by
  have he : α = (deltaSimplex 0).map (terminal n) (terminal 0) :=
    OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  rw [he]
  exact f.naturality (terminal n) (terminal 0)

private lemma edge_iff {Y : SSet} (f g : SSetHom (deltaSimplex 0) Y) :
    ElemSimplicialHomotopy f g ↔
      ∃ e : Y.obj 1, Y.map (constZero 0) e = f.app 0 (terminal 0) ∧
        Y.map (constOne 0) e = g.app 0 (terminal 0) := by
  constructor
  · rintro ⟨H, h₀, h₁⟩
    let p : (ssetProd (deltaSimplex 0) (deltaSimplex 1)).obj 1 :=
      (terminal 1, OrderHom.id)
    exact ⟨H.app 1 p, (H.naturality (constZero 0) p).symm.trans (h₀ 0 (terminal 0)),
      (H.naturality (constOne 0) p).symm.trans (h₁ 0 (terminal 0))⟩
  · rintro ⟨e, h₀, h₁⟩
    refine ⟨⟨fun _ p => Y.map p.2 e, fun θ p => Y.map_comp θ p.2 e⟩, ?_, ?_⟩
    · intro n α
      change Y.map ((constZero 0).comp (terminal n)) e = _
      rw [Y.map_comp, h₀, app_at_vertex]
    · intro n α
      change Y.map ((constOne 0).comp (terminal n)) e = _
      rw [Y.map_comp, h₁, app_at_vertex]

private lemma vertex_edge_iff {Y : SSet} (a b : Y.obj 0) :
    ElemSimplicialHomotopy (fromVertex a) (fromVertex b) ↔
      ∃ e : Y.obj 1, Y.map (constZero 0) e = a ∧ Y.map (constOne 0) e = b := by
  rw [edge_iff, fromVertex_at, fromVertex_at]

private lemma delta_asymm :
    ∃ f g : SSetHom (deltaSimplex 0) (deltaSimplex 1),
      ElemSimplicialHomotopy f g ∧ ¬ ElemSimplicialHomotopy g f := by
  have h := vertex_edge_iff (Y := deltaSimplex 1) (constZero 0) (constOne 0)
  have hr := vertex_edge_iff (Y := deltaSimplex 1) (constOne 0) (constZero 0)
  refine ⟨_, _, h.mpr ⟨OrderHom.id, rfl, rfl⟩, ?_⟩
  intro hh
  obtain ⟨e, he₀, he₁⟩ := hr.mp hh
  let t : Fin 2 →o Fin 2 := e
  let eval (z : (deltaSimplex 1).obj 0) := (show Fin 1 →o Fin 2 from z) 0
  have hz : t 0 = 1 := congrArg eval he₀
  have ho : t 1 = 0 := congrArg eval he₁
  have hm := t.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [hz, ho] at hm
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hm

private lemma horn_nontrans :
    ∃ f g h : SSetHom (deltaSimplex 0) horn21,
      ElemSimplicialHomotopy f g ∧ ElemSimplicialHomotopy g h ∧
      ¬ ElemSimplicialHomotopy f h := by
  let e₀₁ : horn21.obj 1 := ⟨face2_2, by decide⟩
  let e₁₂ : horn21.obj 1 := ⟨face2_0, by decide⟩
  let a := horn21.map (constZero 0) e₀₁
  let b := horn21.map (constOne 0) e₀₁
  let c := horn21.map (constOne 0) e₁₂
  refine ⟨fromVertex a, fromVertex b, fromVertex c, (vertex_edge_iff a b).mpr
    ⟨e₀₁, rfl, rfl⟩, (vertex_edge_iff b c).mpr ⟨e₁₂, rfl, rfl⟩, ?_⟩
  intro h
  obtain ⟨e, h₀, h₁⟩ := (vertex_edge_iff a c).mp h
  exact e.2 ⟨⟨0, congrArg (fun z : horn21.obj 0 => z.1 0) h₀⟩,
    ⟨1, congrArg (fun z : horn21.obj 0 => z.1 0) h₁⟩⟩

private lemma sym_symmetric (V W : Type) [DecidableEq V] [DecidableEq W]
    (K : SimplicialComplex V) (L : SimplicialComplex W) (f g : SimplicialMap K L)
    (h : ElemSimplicialHomotopy (symSSetMap f) (symSSetMap g)) :
    ElemSimplicialHomotopy (symSSetMap g) (symSSetMap f) := by
  apply sym_forward
  intro σ hσ
  rw [Finset.union_comm]
  exact sym_reverse h σ hσ

private lemma sym_nontrans :
    ∃ (K : SimplicialComplex (Fin 1)) (L : SimplicialComplex (Fin 3))
      (f g h : SimplicialMap K L),
      ElemSimplicialHomotopy (symSSetMap f) (symSSetMap g) ∧
      ElemSimplicialHomotopy (symSSetMap g) (symSSetMap h) ∧
      ¬ ElemSimplicialHomotopy (symSSetMap f) (symSSetMap h) := by
  let L := forbidden (0 : Fin 3) 2
  let c (v : Fin 3) : SimplicialMap (full (Fin 1)) L :=
    ⟨fun _ => v, fun h => ⟨h.image _, fun h' => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h'.1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h'.2
      exact (by decide : (0 : Fin 3) ≠ 2) (hi.symm.trans hj)⟩⟩
  have hc (a b x : Fin 3) (ha : x ≠ a) (hb : x ≠ b) (σ : Finset (Fin 1)) :
      x ∉ σ.image (c a).toFun ∪ σ.image (c b).toFun := by
    intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ha hi.symm
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact hb hi.symm
  refine ⟨full (Fin 1), L, c 0, c 1, c 2, sym_forward ?_, sym_forward ?_, ?_⟩
  · intro σ hσ
    refine ⟨(hσ.image _).mono Finset.subset_union_left, fun hh => ?_⟩
    exact hc 0 1 2 (by decide) (by decide) σ hh.2
  · intro σ hσ
    refine ⟨(hσ.image _).mono Finset.subset_union_left, fun hh => ?_⟩
    exact hc 1 2 0 (by decide) (by decide) σ hh.1
  · intro h
    have hu : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ _⟩
    exact (sym_reverse h Finset.univ hu).2
      ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩),
       Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)⟩

private lemma constant_edge_face {Y : SSet} (y : Y.obj 0) (t : Fin 1 →o Fin 2) :
    Y.map t (Y.map (terminal 1) y) = y := by
  rw [← Y.map_comp]
  have he : (terminal 1).comp t = (OrderHom.id : Fin 1 →o Fin 1) :=
    OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  rw [he, Y.map_id]

private lemma kan_symmetric {Y : SSet} (hY : SatisfiesKan2 Y)
    (f g : SSetHom (deltaSimplex 0) Y) (hfg : ElemSimplicialHomotopy f g) :
    ElemSimplicialHomotopy g f := by
  obtain ⟨e, he₀, he₁⟩ := (edge_iff f g).mp hfg
  let y := f.app 0 (terminal 0)
  let d := Y.map (terminal 1) y
  obtain ⟨σ, hd, he⟩ := hY.1 d e ((constant_edge_face y (constZero 0)).trans he₀.symm)
  refine (edge_iff g f).mpr ⟨Y.map face2_0 σ, ?_, ?_⟩
  · rw [← Y.map_comp]
    change Y.map (face2_2.comp (constOne 0)) σ = _
    rw [Y.map_comp, he, he₁]
  · rw [← Y.map_comp]
    change Y.map (face2_1.comp (constOne 0)) σ = _
    rw [Y.map_comp, hd]
    exact constant_edge_face y (constOne 0)

private lemma kan_transitive {Y : SSet} (hY : SatisfiesKan2 Y)
    (f g h : SSetHom (deltaSimplex 0) Y)
    (hfg : ElemSimplicialHomotopy f g) (hgh : ElemSimplicialHomotopy g h) :
    ElemSimplicialHomotopy f h := by
  obtain ⟨e, he₀, he₁⟩ := (edge_iff f g).mp hfg
  obtain ⟨d, hd₀, hd₁⟩ := (edge_iff g h).mp hgh
  obtain ⟨σ, hd, he⟩ := hY.2 d e (hd₀.trans he₁.symm)
  refine (edge_iff f h).mpr ⟨Y.map face2_1 σ, ?_, ?_⟩
  · rw [← Y.map_comp]
    change Y.map (face2_2.comp (constZero 0)) σ = _
    rw [Y.map_comp, he, he₀]
  · rw [← Y.map_comp]
    change Y.map (face2_0.comp (constOne 0)) σ = _
    rw [Y.map_comp, hd, hd₁]

end OMA.S_mo_323719.Helpers

open OMA.S_mo_323719.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_323719.main :=
  ⟨fun _ _ _ _ => sym_bridge,
    ⟨ordered_forward, ordered_counter⟩,
    ⟨refl_homotopy, delta_asymm, horn_nontrans⟩,
    ⟨sym_symmetric, sym_nontrans⟩,
    fun Y hY => ⟨refl_homotopy _ Y, kan_symmetric hY, kan_transitive hY⟩⟩
