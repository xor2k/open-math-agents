import OMAStatements.S_mo_451749

namespace OMA.Mo451749
open OMA.S_mo_451749
open SimpleGraph

universe u

private lemma walk_of_bound {V : Type u} {X : SimpleGraph V} {a b : V} {n : ℕ}
    (h : X.edist a b ≤ (n : ℕ∞)) : ∃ p : X.Walk a b, p.length ≤ n := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) h)
  exact ⟨p, ENat.natCast_le_natCast.mp (hp.trans_le h)⟩

private lemma hom_bound {V W : Type u} {X : SimpleGraph V} {Y : SimpleGraph W}
    (f : X →g Y) {a b : V} {n : ℕ} (h : X.edist a b ≤ (n : ℕ∞)) :
    Y.edist (f a) (f b) ≤ (n : ℕ∞) := by
  obtain ⟨p, hp⟩ := walk_of_bound h
  exact (edist_le (p.map f)).trans (by simpa using ENat.natCast_le_natCast.mpr hp)

private lemma iso_bound {V W : Type u} {X : SimpleGraph V} {Y : SimpleGraph W}
    (f : X ≃g Y) {a b : V} {n : ℕ} :
    Y.edist (f a) (f b) ≤ (n : ℕ∞) ↔ X.edist a b ≤ (n : ℕ∞) :=
  ⟨fun h => by simpa using hom_bound f.symm.toHom h, hom_bound f.toHom⟩

private lemma triangle_bound {V : Type u} {X : SimpleGraph V} {a b c : V} {k n R : ℕ}
    (hab : X.edist a b ≤ (k : ℕ∞)) (hbc : X.edist b c ≤ (n : ℕ∞))
    (hkn : k + n ≤ R) : X.edist a c ≤ (R : ℕ∞) := by
  exact X.edist_triangle.trans ((add_le_add hab hbc).trans
    (by simpa only [ENat.natCast_add] using ENat.natCast_le_natCast.mpr hkn))

private lemma induced_bound (G : RootedGraph.{u}) {R k n : ℕ} {a b : G.ball R}
    (ha : G.graph.edist G.root a ≤ (k : ℕ∞)) (hkn : k + n ≤ R) :
    (G.graph.induce (G.ball R)).edist a b ≤ (n : ℕ∞) ↔
      G.graph.edist a b ≤ (n : ℕ∞) := by
  constructor
  · exact hom_bound (Embedding.induce (G := G.graph) (G.ball R)).toHom
  · intro h
    classical
    obtain ⟨p, hp⟩ := walk_of_bound h
    have hs : ∀ x ∈ p.support, x ∈ G.ball R := by
      intro x hx
      exact triangle_bound ha ((edist_le (p.takeUntil x hx)).trans
        (ENat.natCast_le_natCast.mpr ((p.length_takeUntil_le_length hx).trans hp))) hkn
    have hl : (p.induce (G.ball R) hs).length = p.length := by
      have he := congrArg Walk.length (p.map_induce hs)
      change ((p.induce (G.ball R) hs).map _).length = p.length at he
      rwa [Walk.length_map] at he
    exact (edist_le (p.induce (G.ball R) hs)).trans
      (ENat.natCast_le_natCast.mpr (hl.trans_le hp))

private def restrictIso {V W : Type u} {X : SimpleGraph V} {Y : SimpleGraph W}
    (f : X ≃g Y) {s : Set V} {t : Set W} (h : ∀ x, x ∈ s ↔ f x ∈ t) :
    X.induce s ≃g Y.induce t :=
  f.induce ⟨fun x hx => (h x).mp hx, f.injective.injOn, fun y hy =>
    ⟨f.symm y, (h _).mpr (by simpa using hy), f.apply_symm_apply y⟩⟩

private lemma whole_ball {G H : RootedGraph.{u}} (f : G.graph ≃g H.graph)
    (hf : f G.root = H.root) (r : ℕ) : SameBall r G H := by
  have hm (x : G.V) : x ∈ G.ball r ↔ f x ∈ H.ball r := by
    change G.graph.edist G.root x ≤ (r : ℕ∞) ↔ H.graph.edist H.root (f x) ≤ (r : ℕ∞)
    rw [← hf, iso_bound f]
  exact ⟨restrictIso f hm, Subtype.ext hf⟩

private def innerBall (G : RootedGraph.{u}) {R : ℕ} (a : G.ball R) (n : ℕ) :
    Set (G.ball R) :=
  {b | (G.graph.induce (G.ball R)).edist a b ≤ (n : ℕ∞)}

private def innerBallIso (G : RootedGraph.{u}) {R k n : ℕ} (a : G.ball R)
    (ha : G.graph.edist G.root a ≤ (k : ℕ∞)) (hkn : k + n ≤ R) :
    (G.graph.induce (G.ball R)).induce (innerBall G a n) ≃g
      (G.reroot a).graph.induce ((G.reroot a).ball n) where
  toEquiv := {
    toFun := fun b => ⟨b.val.val, (induced_bound G ha hkn).mp b.property⟩
    invFun := fun b =>
      ⟨⟨b.val, triangle_bound ha b.property hkn⟩, (induced_bound G ha hkn).mpr b.property⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

private lemma restrict_ball {G H : RootedGraph.{u}} {R k n : ℕ}
    (f : G.graph.induce (G.ball R) ≃g H.graph.induce (H.ball R))
    (a : G.ball R) (ha : G.graph.edist G.root a ≤ (k : ℕ∞))
    (hb : H.graph.edist H.root (f a) ≤ (k : ℕ∞)) (hkn : k + n ≤ R) :
    SameBall n (G.reroot a) (H.reroot (f a)) := by
  have hm (x : G.ball R) : x ∈ innerBall G a n ↔ f x ∈ innerBall H (f a) n :=
    (iso_bound f).symm
  refine ⟨(innerBallIso G a ha hkn).symm.trans ((restrictIso f hm).trans
    (innerBallIso H (f a) hb hkn)), ?_⟩
  rfl

private lemma root_bound {G : RootedGraph.{u}} {R : ℕ} :
    G.graph.edist G.root (G.ballRoot R) ≤ (0 : ℕ∞) := by
  simp [RootedGraph.ballRoot]

private lemma move_ball {G H : RootedGraph.{u}} (v : G.V) {k n : ℕ}
    (hv : G.graph.edist G.root v ≤ (k : ℕ∞)) (h : SameBall (k + n) G H) :
    ∃ w : H.V, SameBall n (G.reroot v) (H.reroot w) := by
  obtain ⟨f, hf⟩ := h
  let a : G.ball (k + n) := ⟨v, hv.trans (ENat.natCast_le_natCast.mpr (Nat.le_add_right k n))⟩
  have hi := (induced_bound G (a := G.ballRoot (k + n)) (b := a)
    root_bound (k := 0) (n := k) (by omega)).mpr hv
  have hj := (iso_bound f).mpr hi
  rw [hf] at hj
  have hb := hom_bound (Embedding.induce (G := H.graph) (H.ball (k + n))).toHom hj
  exact ⟨(f a).val, restrict_ball f a hv hb le_rfl⟩

private lemma ball_refl (G : RootedGraph.{u}) (r : ℕ) : SameBall r G G :=
  ⟨SimpleGraph.Iso.refl, rfl⟩

private lemma ball_trans {G H K : RootedGraph.{u}} {r : ℕ} :
    SameBall r G H → SameBall r H K → SameBall r G K := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩
  exact ⟨f.trans g, show g (f (G.ballRoot r)) = K.ballRoot r by rw [hf, hg]⟩

private lemma class_ball {G H : RootedGraph.{u}} (he : rootedClass G = rootedClass H)
    (r : ℕ) : SameBall r G H := by
  obtain ⟨f, hf⟩ := Quotient.exact he
  exact whole_ball f hf r

private lemma orbit_closure {G H : RootedGraph.{u}} :
    rootedClass H ∈ LocalClosure (rerootingOrbit G) ↔
      ∀ r : ℕ, ∃ v : G.V, SameBall r H (G.reroot v) := by
  constructor
  · rintro ⟨K, hK, h⟩ r
    obtain ⟨L, ⟨v, hv⟩, hL⟩ := h r
    exact ⟨v, ball_trans (class_ball hK.symm r) (ball_trans hL (class_ball hv.symm r))⟩
  · intro h
    refine ⟨H, rfl, fun r => ?_⟩
    obtain ⟨v, hv⟩ := h r
    exact ⟨G.reroot v, ⟨v, rfl⟩, hv⟩

private lemma orbit_closed (G : RootedGraph.{u}) :
    LocalClosed (LocalClosure (rerootingOrbit G)) := by
  rintro x ⟨H, rfl, h⟩
  apply orbit_closure.mpr
  intro r
  obtain ⟨K, hK, hHK⟩ := h r
  obtain ⟨v, hv⟩ := orbit_closure.mp hK r
  exact ⟨v, ball_trans hHK hv⟩

private lemma orbit_invariant (G : RootedGraph.{u}) :
    RerootInvariant (LocalClosure (rerootingOrbit G)) := by
  intro H hH
  rintro x ⟨v, rfl⟩
  apply orbit_closure.mpr
  intro n
  obtain ⟨p, hp⟩ := H.connected.exists_walk_length_eq_edist H.root v
  obtain ⟨w, hw⟩ := orbit_closure.mp hH (p.length + n)
  obtain ⟨z, hz⟩ := move_ball (H := G.reroot w) v hp.ge hw
  exact ⟨z, hz⟩

end OMA.Mo451749

open OMA.S_mo_451749 OMA.Mo451749 in
theorem OMA.solution : type_of% @OMA.S_mo_451749.main := by
  intro A
  constructor
  · rintro ⟨hne, hc, hi, hm⟩
    refine ⟨hne, hc, hi, fun G H hG hH => ?_⟩
    have hsub : LocalClosure (rerootingOrbit G) ⊆ A := by
      rintro x ⟨K, hK, h⟩
      exact hc ⟨K, hK, fun r => by
        obtain ⟨L, hL, hr⟩ := h r
        exact ⟨L, hi G hG hL, hr⟩⟩
    have hself : rootedClass G ∈ LocalClosure (rerootingOrbit G) :=
      orbit_closure.mpr fun r => ⟨G.root, ball_refl G r⟩
    have he := hm _ hsub ⟨rootedClass G, hself⟩ (orbit_closed G) (orbit_invariant G)
    exact orbit_closure.mp (he.symm ▸ hH)
  · rintro ⟨hne, hc, hi, hd⟩
    refine ⟨hne, hc, hi, fun B hsub hB hBc hBi => Set.Subset.antisymm hsub ?_⟩
    obtain ⟨x, hx⟩ := hB
    obtain ⟨G, rfl⟩ := Quotient.exists_rep x
    have hG : rootedClass G ∈ B := hx
    intro y hy
    obtain ⟨H, rfl⟩ := Quotient.exists_rep y
    have hH : rootedClass H ∈ A := hy
    apply hBc
    refine ⟨H, rfl, fun r => ?_⟩
    obtain ⟨v, hv⟩ := hd G H (hsub hG) hH r
    exact ⟨G.reroot v, hBi G hG ⟨v, rfl⟩, hv⟩
