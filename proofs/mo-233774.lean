import OMAStatements.S_mo_233774

namespace OMA.S_mo_233774.Sol

private theorem funExtG {G H : Grpd} {F K : GrpdHom G H}
    (ho : F.onObj = K.onObj)
    (hf : ∀ x y (f : G.Hom x y), HEq (F.onHom f) (K.onHom f)) : F = K := by
  cases F
  cases K
  dsimp only at ho
  cases ho
  congr
  funext x y f
  exact eq_of_heq (hf x y f)

private theorem isoExt {G H : Grpd} {F K : GrpdHom G H}
    {α β : GrpdNatIso F K} (h : ∀ x, α.app x = β.app x) : α = β := by
  cases α
  cases β
  congr
  exact funext h

private theorem isoHEq {G H : Grpd} {F K F' K' : GrpdHom G H}
    {α : GrpdNatIso F K} {β : GrpdNatIso F' K'}
    (h : F = F') (e : K = K')
    (p : ∀ x, HEq (α.app x) (β.app x)) : HEq α β := by
  cases h
  cases e
  exact heq_of_eq (isoExt fun x => eq_of_heq (p x))

private theorem nerveExt {G : Grpd} {n : Nat} {s t : NerveSimplex G n}
    (hv : ∀ i, s.verts i = t.verts i)
    (he : ∀ i j h, HEq (s.edge i j h) (t.edge i j h)) : s = t := by
  cases s
  cases t
  have h := funext hv
  dsimp only at h
  cases h
  congr
  funext i j hij
  exact eq_of_heq (he i j hij)

private theorem ssExt {A B : SSet} {F K : SSetHom A B}
    (h : ∀ n x, F.app n x = K.app n x) : F = K := by
  cases F
  cases K
  congr
  exact funext fun n => funext (h n)

variable {T A M : Grpd}

private theorem square {F K L : GrpdHom A M} (α : GrpdNatIso F K) (β : GrpdNatIso K L)
    {a b c : A.Obj} (f : A.Hom a b) (g : A.Hom b c) :
    M.comp (M.comp (α.app a) (K.onHom f)) (M.comp (β.app b) (L.onHom g)) =
    M.comp (M.comp (α.app a) (β.app a)) (L.onHom (A.comp f g)) := by
  rw [M.comp_assoc, ← M.comp_assoc (K.onHom f), β.nat, M.comp_assoc (β.app a),
    ← M.comp_assoc, L.map_comp]

private def uncG (F : GrpdHom T (mapGrpd A M)) : GrpdHom (prodGrpd T A) M where
  onObj p := (F.onObj p.1).onObj p.2
  onHom {p q} f := M.comp ((F.onHom f.1).app p.2) ((F.onObj q.1).onHom f.2)
  map_id p := by
    change M.comp ((F.onHom (T.id p.1)).app p.2) ((F.onObj p.1).onHom (A.id p.2)) = _
    rw [F.map_id, (F.onObj p.1).map_id]
    exact M.id_comp _
  map_comp {p q r} f g := by
    change M.comp ((F.onHom (T.comp f.1 g.1)).app p.2) ((F.onObj r.1).onHom (A.comp f.2 g.2)) = _
    rw [F.map_comp]
    exact (square (F.onHom f.1) (F.onHom g.1) f.2 g.2).symm

private def pairMap (H : GrpdHom (prodGrpd T A) M)
    {x y : T.Obj} {a b : A.Obj} (f : T.Hom x y) (g : A.Hom a b) :
    M.Hom (H.onObj (x,a)) (H.onObj (y,b)) :=
  H.onHom (x := (x,a)) (y := (y,b)) (f,g)

private theorem pairComp (H : GrpdHom (prodGrpd T A) M)
    {x y z : T.Obj} {a b c : A.Obj} (f : T.Hom x y) (g : A.Hom a b)
    (u : T.Hom y z) (v : A.Hom b c) :
    M.comp (pairMap H f g) (pairMap H u v) = pairMap H (T.comp f u) (A.comp g v) :=
  (H.map_comp (x := (x,a)) (y := (y,b)) (z := (z,c)) (f,g) (u,v)).symm

private def curG (H : GrpdHom (prodGrpd T A) M) : GrpdHom T (mapGrpd A M) where
  onObj t := {
    onObj := fun a => H.onObj (t,a)
    onHom := fun g => pairMap H (T.id t) g
    map_id := fun a => H.map_id (t,a)
    map_comp := fun g h => by rw [pairComp, T.id_comp]
  }
  onHom {x y} f := {
    app := fun a => pairMap H f (A.id a)
    nat := fun {a b} g => by
      change M.comp (pairMap H (T.id x) g) (pairMap H f (A.id b)) =
        M.comp (pairMap H f (A.id a)) (pairMap H (T.id y) g)
      rw [pairComp, pairComp, T.id_comp, T.comp_id, A.id_comp, A.comp_id]
  }
  map_id t := by
    apply isoExt
    intro a
    exact H.map_id (t,a)
  map_comp f g := by
    apply isoExt
    intro a
    change pairMap H (T.comp f g) (A.id a) = M.comp (pairMap H f (A.id a)) (pairMap H g (A.id a))
    rw [pairComp, A.id_comp]

private theorem leftG (F : GrpdHom T (mapGrpd A M)) : curG (uncG F) = F := by
  have ho : (curG (uncG F)).onObj = F.onObj := by
    funext t
    apply funExtG
    · rfl
    intro a b g
    apply heq_of_eq
    change M.comp ((F.onHom (T.id t)).app a) ((F.onObj t).onHom g) = _
    rw [F.map_id]
    exact M.id_comp _
  apply funExtG ho
  intro x y f
  apply isoHEq (congrFun ho x) (congrFun ho y)
  intro a
  apply heq_of_eq
  change M.comp ((F.onHom f).app a) ((F.onObj y).onHom (A.id a)) = _
  rw [(F.onObj y).map_id]
  exact M.comp_id _

private theorem rightG (H : GrpdHom (prodGrpd T A) M) : uncG (curG H) = H := by
  apply funExtG
  · rfl
  intro p q f
  apply heq_of_eq
  change M.comp (pairMap H f.1 (A.id p.2)) (pairMap H (T.id q.1) f.2) = pairMap H f.1 f.2
  rw [pairComp, T.comp_id, A.id_comp]

private theorem refineEquiv (U V N : Type) (p : U → N) (q : V → N) (r : V → U)
    (hr : ∀ v, p (r v) = q v) (s : U → V) (M : Grpd) (h : ∀ u, p (r (s u)) = p u) :
    ∃ E : GrpdEquiv (cocycleGrpd p M) (cocycleGrpd q M), E.toFun = cocyclePullback r hr M := by
  have hs : ∀ u, q (s u) = p u := fun u => (hr (s u)).symm.trans (h u)
  let η : ∀ u, CechHom p u (r (s u)) := fun u => ⟨(h u).symm⟩
  let ε : ∀ v, CechHom q (s (r v)) v := fun v => ⟨(hs (r v)).trans (hr v)⟩
  refine ⟨{
    toFun := cocyclePullback r hr M
    invFun := cocyclePullback s hs M
    unit := {
      app := fun F => {
        app := fun u => F.onHom (η u)
        nat := fun {u v} f => by
          exact (F.map_comp f (η v)).symm.trans
            (F.map_comp (η u) ((cechRefine r hr).onHom ((cechRefine s hs).onHom f)))
      }
      nat := fun α => by
        apply isoExt
        intro u
        exact (α.nat (η u)).symm
    }
    counit := {
      app := fun F => {
        app := fun v => F.onHom (ε v)
        nat := fun {u v} f => by
          exact (F.map_comp ((cechRefine s hs).onHom ((cechRefine r hr).onHom f)) (ε v)).symm.trans
            (F.map_comp (ε u) f)
      }
      nat := fun α => by
        apply isoExt
        intro v
        exact (α.nat (ε v)).symm
    }
  }, rfl⟩

private theorem mon (G : ConcreteGroup) (c d : G.Carrier × G.Carrier) (α : MVCoboundary G c d) :
    G.mul α.h1 (mvMonodromy G c) = G.mul (mvMonodromy G d) α.h1 := by
  unfold mvMonodromy
  have e := congrArg (fun t => G.mul (G.inv d.2) (G.mul t (G.inv c.2))) α.eq_neg
  rw [G.mul_assoc α.h1, G.mul_inv, G.mul_one, G.mul_assoc d.2,
    ← G.mul_assoc (G.inv d.2) d.2, G.inv_mul, G.one_mul] at e
  rw [← G.mul_assoc, α.eq_pos, G.mul_assoc, ← e, ← G.mul_assoc]

private theorem mvExt {G : ConcreteGroup} {c d : G.Carrier × G.Carrier}
    {α β : MVCoboundary G c d} (h : α.h0 = β.h0) (e : α.h1 = β.h1) : α = β := by
  cases α
  cases β
  congr 1

private theorem conjExt {G : ConcreteGroup} {x y : G.Carrier}
    {α β : ConjHom G x y} (h : α.h = β.h) : α = β := by
  cases α
  cases β
  congr 1

private def loops (G : ConcreteGroup) : GrpdEquiv (mvCocycleGrpd G) (inertiaGrpd G) where
  toFun := {
    onObj := mvMonodromy G
    onHom := fun α => ⟨α.h1, mon G _ _ α⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  invFun := {
    onObj := fun x => (x, G.one)
    onHom := fun α => ⟨α.h, α.h, α.conj_eq, by rw [G.mul_one, G.one_mul]⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  unit := {
    app := fun c => ⟨c.2, G.one, by
      change G.mul G.one c.1 = G.mul (G.mul c.1 (G.inv c.2)) c.2
      rw [G.one_mul, G.mul_assoc, G.inv_mul, G.mul_one], rfl⟩
    nat := fun α => by
      apply mvExt
      · exact α.eq_neg.symm
      · exact (G.one_mul α.h1).trans (G.mul_one α.h1).symm
  }
  counit := {
    app := fun x => ⟨G.one, by
      change G.mul G.one (G.mul x (G.inv G.one)) = G.mul x G.one
      have e := (G.one_mul (G.inv G.one)).symm.trans (G.mul_inv G.one)
      rw [e, G.one_mul]⟩
    nat := fun α => by
      apply conjExt
      exact (G.one_mul α.h).trans (G.mul_one α.h).symm
  }

private theorem mobius : MVCoboundary z2Group (false, true) (false, false) → False := by
  rintro ⟨a,b,h,e⟩
  change Bool at a b
  cases a <;> cases b <;> cases h <;> cases e

section
variable {K X Y : SSet}

private def uncS (F : SSetHom K (mapSSet X Y)) : SSetHom (prodSSet K X) Y where
  app n p := (F.app n p.1).app n (simplexId n, p.2)
  nat {m n} f p := by
    change (F.app m (K.map f p.1)).app m (simplexId m, X.map f p.2) = _
    rw [F.nat]
    exact (F.app n p.1).nat f (simplexId n, p.2)

private def curS (H : SSetHom (prodSSet K X) Y) : SSetHom K (mapSSet X Y) where
  app k x := {
    app := fun r p => H.app r (K.map p.1 x, p.2)
    nat := fun {m n} g p => by
      change H.app m (K.map (simplexComp p.1 g) x, X.map g p.2) = _
      rw [K.map_comp g p.1 x]
      exact H.nat g (K.map p.1 x, p.2)
  }
  nat {m n} f x := by
    apply ssExt
    intro r p
    change H.app r (K.map p.1 (K.map f x), p.2) = H.app r (K.map (simplexComp f p.1) x, p.2)
    rw [K.map_comp p.1 f x]

private theorem leftS (F : SSetHom K (mapSSet X Y)) : curS (uncS F) = F := by
  apply ssExt
  intro k x
  apply ssExt
  intro r p
  change (F.app r (K.map p.1 x)).app r (simplexId r, p.2) = (F.app k x).app r p
  rw [F.nat p.1 x]
  rfl

private theorem rightS (H : SSetHom (prodSSet K X) Y) : uncS (curS H) = H := by
  apply ssExt
  intro n p
  change H.app n (K.map (simplexId n) p.1, p.2) = H.app n p
  rw [K.map_id]
  rfl

private def makeIso (F : SSetHom X Y) (g : ∀ n, Y.obj n → X.obj n)
    (l : ∀ n x, g n (F.app n x) = x) (r : ∀ n y, F.app n (g n y) = y) : SSetIso X Y where
  toFun := F
  invFun := {
    app := g
    nat := fun {m n} f y => by
      have e := F.nat f (g n y)
      rw [r] at e
      exact (congrArg (g m) e.symm).trans (l m _)
  }
  left_inv := l
  right_inv := r
end

private def cechIso {U N : Type} (p : U → N) :
    SSetIso (cechNerve p) (nerveGrpd (cechGrpd p)) where
  toFun := {
    app := fun _ s => ⟨s.verts, fun i j _ => ⟨s.fiber i j⟩, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
    nat := fun _ _ => rfl
  }
  invFun := {
    app := fun _ s => ⟨s.verts, fun i j =>
      if h : i.val ≤ j.val then (s.edge i j h).eq
      else (s.edge j i (Nat.le_of_not_le h)).eq.symm⟩
    nat := fun _ _ => rfl
  }
  left_inv _ _ := rfl
  right_inv _ _ := rfl

variable {k n : Nat}

private def line (i j : Fin (k+1)) (h : i.val ≤ j.val) : SimplexHom 1 k where
  toFun
    | ⟨0,_⟩ => i
    | ⟨1,_⟩ => j
  mono
    | ⟨0,_⟩, ⟨0,_⟩, _ => Nat.le_refl _
    | ⟨0,_⟩, ⟨1,_⟩, _ => h
    | ⟨1,_⟩, ⟨0,_⟩, e => False.elim (Nat.not_succ_le_zero _ e)
    | ⟨1,_⟩, ⟨1,_⟩, _ => Nat.le_refl _

private def triangle (i j l : Fin (k+1)) (h : i.val ≤ j.val) (e : j.val ≤ l.val) :
    SimplexHom 2 k where
  toFun
    | ⟨0,_⟩ => i
    | ⟨1,_⟩ => j
    | ⟨2,_⟩ => l
  mono := by
    rintro ⟨_|_|_|u,hu⟩ ⟨_|_|_|v,hv⟩ huv <;> dsimp only at huv <;> try omega
    all_goals first | exact Nat.le_refl _ | exact h | exact e | exact Nat.le_trans h e

private def point (a : A.Obj) : NerveSimplex A 0 where
  verts _ := a
  edge _ _ _ := A.id a
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := A.id_comp _

private def arrow {a b : A.Obj} (f : A.Hom a b) : NerveSimplex A 1 where
  verts
    | ⟨0,_⟩ => a
    | ⟨1,_⟩ => b
  edge
    | ⟨0,_⟩, ⟨0,_⟩, _ => A.id a
    | ⟨0,_⟩, ⟨1,_⟩, _ => f
    | ⟨1,_⟩, ⟨1,_⟩, _ => A.id b
    | ⟨1,_⟩, ⟨0,_⟩, h => False.elim (Nat.not_succ_le_zero _ h)
  edge_id := by rintro ⟨_|_|u,hu⟩ <;> first | rfl | omega
  edge_comp := by
    rintro ⟨_|_|u,hu⟩ ⟨_|_|v,hv⟩ ⟨_|_|w,hw⟩ h e <;> dsimp only at h e <;>
      first | exact A.id_comp _ | exact A.comp_id _ | omega

private def composable {a b c : A.Obj} (f : A.Hom a b) (g : A.Hom b c) :
    NerveSimplex A 2 where
  verts
    | ⟨0,_⟩ => a
    | ⟨1,_⟩ => b
    | ⟨2,_⟩ => c
  edge
    | ⟨0,_⟩, ⟨0,_⟩, _ => A.id a
    | ⟨0,_⟩, ⟨1,_⟩, _ => f
    | ⟨0,_⟩, ⟨2,_⟩, _ => A.comp f g
    | ⟨1,_⟩, ⟨1,_⟩, _ => A.id b
    | ⟨1,_⟩, ⟨2,_⟩, _ => g
    | ⟨2,_⟩, ⟨2,_⟩, _ => A.id c
    | ⟨1,_⟩, ⟨0,_⟩, h => False.elim (Nat.not_succ_le_zero _ h)
    | ⟨2,_⟩, ⟨0,_⟩, h => False.elim (Nat.not_succ_le_zero _ h)
    | ⟨2,_⟩, ⟨1,_⟩, h => False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
  edge_id := by rintro ⟨_|_|_|u,hu⟩ <;> first | rfl | omega
  edge_comp := by
    rintro ⟨_|_|_|u,hu⟩ ⟨_|_|_|v,hv⟩ ⟨_|_|_|w,hw⟩ h e <;> dsimp only at h e <;>
      first | rfl | exact A.id_comp _ | exact A.comp_id _ | omega

private def vertex (i : Fin (k+1)) : SimplexHom 0 k :=
  ⟨fun _ => i, fun _ _ _ => Nat.le_refl _⟩

private theorem restrictLine (σ : SimplexHom n k) (u v : Fin (n+1)) (h : u.val ≤ v.val) :
    simplexComp σ (line u v h) = line (σ.toFun u) (σ.toFun v) (σ.mono u v h) := by
  have ext : ∀ f g : SimplexHom 1 k, f.toFun = g.toFun → f = g := by
    rintro ⟨f,_⟩ ⟨g,_⟩ e
    dsimp only at e
    cases e
    rfl
  apply ext
  funext i
  match i with
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl

private theorem restrictArrow (s : NerveSimplex A n) (u v : Fin (n+1)) (h : u.val ≤ v.val) :
    (nerveGrpd A).map (line u v h) s = arrow (s.edge u v h) := by
  apply nerveExt
  · rintro ⟨_|_|i,hi⟩ <;> first | rfl | omega
  rintro ⟨_|_|i,hi⟩ ⟨_|_|j,hj⟩ e <;> dsimp only at e <;>
    first | rfl | exact heq_of_eq (s.edge_id u) | exact heq_of_eq (s.edge_id v) | omega

private abbrev Maps (A M : Grpd) (k : Nat) :=
  SSetHom (prodSSet (stdSimplex k) (nerveGrpd A)) (nerveGrpd M)

private def obj (P : Maps A M k) (i : Fin (k+1)) (a : A.Obj) : M.Obj :=
  (P.app 0 (vertex i, point a)).verts 0

private theorem onVertex (P : Maps A M k) (σ : SimplexHom n k) (s : NerveSimplex A n)
    (u : Fin (n+1)) :
    obj P (σ.toFun u) (s.verts u) = (P.app n (σ,s)).verts u := by
  have e : (nerveGrpd A).map (vertex u) s = point (s.verts u) := by
    apply nerveExt
    · intro i
      rfl
    intro i j h
    exact heq_of_eq (s.edge_id u)
  have h := P.nat (vertex u) (σ,s)
  change P.app 0 (vertex (σ.toFun u), (nerveGrpd A).map (vertex u) s) = _ at h
  rw [e] at h
  exact congrArg (fun t : NerveSimplex M 0 => t.verts 0) h

private def transport {a b c d : M.Obj} (h : a = c) (e : b = d) (f : M.Hom a b) :
    M.Hom c d := h ▸ e ▸ f

private theorem transportHEq {a b c d : M.Obj} (h : a = c) (e : b = d) (f : M.Hom a b) :
    HEq (transport h e f) f := by
  cases h
  cases e
  rfl

private def mor (P : Maps A M k) (i j : Fin (k+1)) (h : i.val ≤ j.val)
    {a b : A.Obj} (f : A.Hom a b) : M.Hom (obj P i a) (obj P j b) :=
  transport (onVertex P (line i j h) (arrow f) 0).symm (onVertex P (line i j h) (arrow f) 1).symm
    ((P.app 1 (line i j h, arrow f)).edge 0 1 (by decide))

private theorem edgeHEq {s t : NerveSimplex M 1} (h : s = t) :
    HEq (s.edge 0 1 (by decide)) (t.edge 0 1 (by decide)) := by
  cases h
  rfl

private theorem onEdge (P : Maps A M k) (σ : SimplexHom n k) (s : NerveSimplex A n)
    (u v : Fin (n+1)) (h : u.val ≤ v.val) :
    HEq (mor P (σ.toFun u) (σ.toFun v) (σ.mono u v h) (s.edge u v h))
      ((P.app n (σ,s)).edge u v h) := by
  have e := P.nat (line u v h) (σ,s)
  change P.app 1 (simplexComp σ (line u v h), (nerveGrpd A).map (line u v h) s) = _ at e
  rw [restrictLine σ u v h, restrictArrow s u v h] at e
  unfold mor
  exact (transportHEq _ _ _).trans (edgeHEq (M := M) e)

private theorem morId (P : Maps A M k) (i : Fin (k+1)) (a : A.Obj) :
    mor P i i (Nat.le_refl _) (A.id a) = M.id (obj P i a) := by
  have e := onEdge P (vertex i) (point a) 0 0 (Nat.le_refl _)
  exact (eq_of_heq e).trans ((P.app 0 (vertex i,point a)).edge_id 0)

private theorem compHEq {a b c x y z : M.Obj}
    {f : M.Hom a b} {g : M.Hom b c} {u : M.Hom x y} {v : M.Hom y z}
    (ha : a = x) (hb : b = y) (hc : c = z) (hf : HEq f u) (hg : HEq g v) :
    HEq (M.comp f g) (M.comp u v) := by
  cases ha
  cases hb
  cases hc
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem morComp (P : Maps A M k) (i j l : Fin (k+1))
    (h : i.val ≤ j.val) (e : j.val ≤ l.val) {a b c : A.Obj} (f : A.Hom a b) (g : A.Hom b c) :
    M.comp (mor P i j h f) (mor P j l e g) = mor P i l (Nat.le_trans h e) (A.comp f g) := by
  let σ := triangle i j l h e
  let s := composable f g
  have hv := onVertex P σ s
  have he := onEdge P σ s
  have d := compHEq (M := M) (hv 0) (hv 1) (hv 2)
    (he 0 1 (by decide)) (he 1 2 (by decide))
  have t := (P.app 2 (σ,s)).edge_comp 0 1 2 (by decide) (by decide)
  exact eq_of_heq ((d.trans (heq_of_eq t)).trans (he 0 2 (by decide)).symm)

private def evaluate (s : NerveSimplex (mapGrpd A M) k) : Maps A M k where
  app n p := {
    verts := fun u => (s.verts (p.1.toFun u)).onObj (p.2.verts u)
    edge := fun u v h =>
      M.comp ((s.edge (p.1.toFun u) (p.1.toFun v) (p.1.mono u v h)).app (p.2.verts u))
        ((s.verts (p.1.toFun v)).onHom (p.2.edge u v h))
    edge_id := fun u => by
      rw [s.edge_id (p.1.toFun u), p.2.edge_id u, (s.verts (p.1.toFun u)).map_id]
      exact M.id_comp _
    edge_comp := fun u v w h e => by
      refine (square (s.edge _ _ (p.1.mono u v h)) (s.edge _ _ (p.1.mono v w e))
        (p.2.edge u v h) (p.2.edge v w e)).trans ?_
      rw [p.2.edge_comp u v w h e]
      exact congrArg (fun α : GrpdNatIso (s.verts (p.1.toFun u)) (s.verts (p.1.toFun w)) =>
        M.comp (α.app (p.2.verts u)) ((s.verts (p.1.toFun w)).onHom (p.2.edge u w (Nat.le_trans h e))))
        (s.edge_comp _ _ _ (p.1.mono u v h) (p.1.mono v w e))
  }
  nat _ _ := rfl

private def recover (P : Maps A M k) : NerveSimplex (mapGrpd A M) k where
  verts i := {
    onObj := obj P i
    onHom := fun f => mor P i i (Nat.le_refl _) f
    map_id := morId P i
    map_comp := fun f g => (morComp P i i i (Nat.le_refl _) (Nat.le_refl _) f g).symm
  }
  edge i j h := {
    app := fun a => mor P i j h (A.id a)
    nat := fun {a b} f => by
      change M.comp (mor P i i (Nat.le_refl _) f) (mor P i j h (A.id b)) =
        M.comp (mor P i j h (A.id a)) (mor P j j (Nat.le_refl _) f)
      rw [morComp, morComp, A.comp_id, A.id_comp]
  }
  edge_id i := by
    apply isoExt
    exact morId P i
  edge_comp i j l h e := by
    apply isoExt
    intro a
    change M.comp (mor P i j h (A.id a)) (mor P j l e (A.id a)) =
      mor P i l (Nat.le_trans h e) (A.id a)
    rw [morComp, A.id_comp]

private theorem leftN (s : NerveSimplex (mapGrpd A M) k) : recover (evaluate s) = s := by
  have hv : ∀ i, (recover (evaluate s)).verts i = s.verts i := by
    intro i
    apply funExtG
    · rfl
    intro a b f
    apply heq_of_eq
    change M.comp ((s.edge i i (Nat.le_refl _)).app a) ((s.verts i).onHom f) = _
    rw [s.edge_id]
    exact M.id_comp _
  apply nerveExt hv
  intro i j h
  apply isoHEq (hv i) (hv j)
  intro a
  apply heq_of_eq
  change M.comp ((s.edge i j h).app a) ((s.verts j).onHom (A.id a)) = _
  rw [(s.verts j).map_id]
  exact M.comp_id _

private theorem rightN (P : Maps A M k) : evaluate (recover P) = P := by
  apply ssExt
  intro n p
  change SimplexHom n k × NerveSimplex A n at p
  obtain ⟨σ,s⟩ := p
  apply nerveExt
  · exact onVertex P σ s
  intro u v h
  change HEq (M.comp (mor P (σ.toFun u) (σ.toFun v) (σ.mono u v h) (A.id (s.verts u)))
    (mor P (σ.toFun v) (σ.toFun v) (Nat.le_refl _) (s.edge u v h))) _
  rw [morComp, A.id_comp]
  exact onEdge P σ s u v h

private def mappingIso (A M : Grpd) :
    SSetIso (nerveGrpd (mapGrpd A M)) (mapSSet (nerveGrpd A) (nerveGrpd M)) :=
  makeIso ⟨fun _ s => evaluate s, fun _ _ => rfl⟩
    (fun _ P => recover P) (fun _ s => leftN s) (fun _ P => rightN P)

end OMA.S_mo_233774.Sol

open OMA.S_mo_233774.Sol

theorem OMA.solution : type_of% @OMA.S_mo_233774.main :=
  ⟨fun _ _ _ => ⟨uncG, curG, leftG, rightG⟩,
   refineEquiv,
   fun G => ⟨⟨loops G⟩, mon G⟩,
   mobius,
   fun _ _ _ => ⟨uncS, curS, leftS, rightS⟩,
   fun _ _ p => ⟨cechIso p⟩,
   fun A M => ⟨mappingIso A M⟩⟩
