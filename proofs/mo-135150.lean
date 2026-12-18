import OMAStatements.S_mo_135150

open OMA.S_mo_135150

namespace OMA.Mo135150

variable {D : Grpd}

private abbrev edge {a b : D.Obj} (f : D.Hom a b) : Nerve1 D := ⟨a, b, f⟩

private lemma edge_inj {a b : D.Obj} {f g : D.Hom a b}
    (h : edge f = edge g) : f = g := by
  cases h
  rfl

private lemma edge_cast {a b a' b' : D.Obj} (ha : a = a') (hb : b = b')
    (f : D.Hom a b) : edge (D.castHom ha hb f) = edge f := by
  subst a' b'
  rfl

private inductive Tri (D : Grpd) : Nerve1 D → Nerve1 D → Nerve1 D → Prop
  | mk {a b c : D.Obj} (g : D.Hom b c) (f : D.Hom a b) :
      Tri D (edge g) (edge (D.comp g f)) (edge f)

private lemma tri_iff {a b c a' b' c' : D.Obj}
    {g : D.Hom b c} {l : D.Hom a' c'} {f : D.Hom a b'}
    (ha : a' = a) (hc : c' = c) (hb : b' = b) :
    Tri D (edge g) (edge l) (edge f) ↔
      D.castHom ha hc l = D.comp g (D.castHom rfl hb f) := by
  subst a' b' c'
  constructor
  · intro h
    cases h
    rfl
  · intro h
    change l = D.comp g f at h
    subst l
    exact .mk g f

private lemma tri_unique {g l l' f : Nerve1 D}
    (h : Tri D g l f) (h' : Tri D g l' f) : l = l' := by
  cases h
  cases h'
  rfl

private lemma square {a a' b c : D.Obj} (ha : a = a')
    (l : D.Hom a' c) (g : D.Hom b c) (f : D.Hom a b) :
    D.comp l (D.castHom rfl ha (D.id a)) = D.comp g f ↔
      Tri D (edge g) (edge l) (edge f) := by
  subst a'
  rw [tri_iff rfl rfl rfl]
  change D.comp l (D.id a) = D.comp g f ↔ l = D.comp g f
  rw [D.comp_id]

private lemma canonical {a a' b b' : D.Obj} (ha : a = a') (hb : b = b')
    (l : D.Hom a' b') (f : D.Hom a b) :
    D.comp l (D.castHom rfl ha (D.id a)) =
      D.comp (D.castHom rfl hb (D.id b)) f ↔ edge l = edge f := by
  subst a' b'
  change D.comp l (D.id a) = D.comp (D.id b) f ↔ _
  rw [D.comp_id, D.id_comp]
  exact ⟨congrArg edge, edge_inj⟩

variable {S : PullbackSite} {G : GrpdPresheaf S.C}
  {X U V : S.C.Obj}

private def pull {C : Cat} (F : GrpdPresheaf C) {A B : C.Obj}
    (p : C.Hom A B) (e : Nerve1 (F.val B)) : Nerve1 (F.val A) :=
  edge ((F.res p).map e.e01)

private lemma pull_comp {C : Cat} (F : GrpdPresheaf C) {A B E : C.Obj}
    (p : C.Hom A B) (q : C.Hom B E) (e : Nerve1 (F.val E)) :
    pull F p (pull F q e) = pull F (C.comp q p) e := by
  change edge ((F.res p).map ((F.res q).map e.e01)) = _
  rw [← F.res_comp_map]
  exact edge_cast _ _ _

private lemma pull_tri {C : Cat} (F : GrpdPresheaf C) {A B : C.Obj}
    (p : C.Hom A B) {g l f : Nerve1 (F.val B)} (h : Tri _ g l f) :
    Tri _ (pull F p g) (pull F p l) (pull F p f) := by
  cases h with
  | mk g f =>
    change Tri _ (edge ((F.res p).map g)) (edge ((F.res p).map ((F.val B).comp g f)))
      (edge ((F.res p).map f))
    rw [(F.res p).map_comp]
    exact .mk _ _

private lemma mor_ext {H : Hypercover S X} {a b : HyperDescObj G H}
    {m n : HyperDescHom G H a b} (h : m.mor = n.mor) : m = n := by
  rcases m with ⟨m, hm⟩
  rcases n with ⟨n, hn⟩
  change m = n at h
  subst n
  rfl

private lemma sep (hc : IsCechStack S G) (p : S.C.Hom U X) (hp : S.isCover p)
    {x y : (G.val X).Obj} {m n : (G.val X).Hom x y}
    (h : (G.res p).map m = (G.res p).map n) : m = n :=
  (hc p hp).1 m n (mor_ext h)

private lemma local_tri (hc : IsCechStack S G) (p : S.C.Hom U X) (hp : S.isCover p)
    {g l f : Nerve1 (G.val X)}
    (ha : l.v0 = f.v0) (hb : f.v1 = g.v0) (hd : l.v1 = g.v1)
    (h : Tri _ (pull G p g) (pull G p l) (pull G p f)) : Tri _ g l f := by
  rcases g with ⟨b, c, g⟩
  rcases l with ⟨a', c', l⟩
  rcases f with ⟨a, b', f⟩
  change a' = a at ha
  change b' = b at hb
  change c' = c at hd
  subst a' b' c'
  have e : (G.res p).map l = (G.val U).comp ((G.res p).map g) ((G.res p).map f) :=
    (tri_iff (g := (G.res p).map g) (l := (G.res p).map l)
      (f := (G.res p).map f) rfl rfl rfl).mp h
  rw [← (G.res p).map_comp] at e
  have he := sep hc p hp e
  subst l
  exact .mk _ _

private lemma align {C : Cat} (F : GrpdPresheaf C) {A B E : C.Obj}
    {p q : C.Hom A B} {r s : C.Hom B E}
    (h : C.comp r p = C.comp s q) (x : (F.val E).Obj) :
    (F.res p).obj ((F.res r).obj x) = (F.res q).obj ((F.res s).obj x) := by
  rw [← F.res_comp_obj, ← F.res_comp_obj, h]

private lemma glue (hc : IsCechStack S G) (p : S.C.Hom U X) (hp : S.isCover p)
    {x y : (G.val X).Obj} (m : (G.val U).Hom ((G.res p).obj x) ((G.res p).obj y))
    (h : pull G (S.pb p p).p1 (edge m) = pull G (S.pb p p).p2 (edge m)) :
    ∃ n : (G.val X).Hom x y, (G.res p).map n = m := by
  let P := S.pb p p
  have he := (canonical (align G P.comm.symm x) (align G P.comm.symm y)
    ((G.res P.p1).map m) ((G.res P.p2).map m)).mpr h
  obtain ⟨n, hn⟩ := (hc p hp).2.1 (x := x) (y := y) ⟨m, he⟩
  exact ⟨n, congrArg HyperDescHom.mor hn⟩

private lemma hyper_tri (hc : IsCechStack S G) {H : Hypercover S X}
    (a : HyperDescObj G H) (u v t : S.C.Hom U H.U1)
    (h₀ : S.C.comp H.d0 u = S.C.comp H.d0 v)
    (h₁ : S.C.comp H.d1 v = S.C.comp H.d1 t)
    (h₂ : S.C.comp H.d0 t = S.C.comp H.d1 u) :
    Tri _ (pull G u (edge a.phi)) (pull G v (edge a.phi)) (pull G t (edge a.phi)) := by
  obtain ⟨W, w, k, hw, e₀, e₁, e₂⟩ := H.level2 u v t h₀ h₁ h₂
  apply local_tri hc w hw (align G h₁ a.obj) (align G h₂ a.obj) (align G h₀.symm a.obj)
  have h : Tri _ (pull G H.δ0 (edge a.phi)) (pull G H.δ1 (edge a.phi))
      (pull G H.δ2 (edge a.phi)) :=
    (tri_iff (g := (G.res H.δ0).map a.phi) (l := (G.res H.δ1).map a.phi)
      (f := (G.res H.δ2).map a.phi) (align G H.face12 a.obj) (align G H.face01.symm a.obj)
      (align G H.face20 a.obj)).mpr a.cocycle
  have hk := pull_tri G k h
  simp only [pull_comp, e₀, e₁, e₂] at hk ⊢
  exact hk

private lemma parallel (hc : IsCechStack S G) {H : Hypercover S X}
    (a : HyperDescObj G H) (u v : S.C.Hom U H.U1)
    (h₀ : S.C.comp H.d0 u = S.C.comp H.d0 v)
    (h₁ : S.C.comp H.d1 u = S.C.comp H.d1 v) :
    pull G u (edge a.phi) = pull G v (edge a.phi) := by
  let t := S.C.comp H.s0 (S.C.comp H.d1 u)
  have ht : S.C.comp H.d0 t = S.C.comp H.d1 u := by
    dsimp only [t]
    rw [← S.C.comp_assoc, H.d0_s0, S.C.id_comp]
  have hs : S.C.comp H.d1 u = S.C.comp H.d1 t := by
    dsimp only [t]
    rw [← S.C.comp_assoc, H.d1_s0, S.C.id_comp]
  exact tri_unique (hyper_tri hc a u u t rfl hs ht)
    (hyper_tri hc a u v t h₀ (h₁.symm.trans hs) ht)

private abbrev pair (H : Hypercover S X) :=
  (S.pb H.aug H.aug).lift H.d0 H.d1 H.aug_comm

private lemma descend (hc : IsCechStack S G) {H : Hypercover S X}
    (a : HyperDescObj G H) :
    ∃ ψ : (G.val (S.pb H.aug H.aug).P).Hom
        ((G.res (S.pb H.aug H.aug).p2).obj a.obj)
        ((G.res (S.pb H.aug H.aug).p1).obj a.obj),
      pull G (pair H) (edge ψ) = edge a.phi := by
  let P := S.pb H.aug H.aug
  let q := pair H
  let R := S.pb q q
  have e₀ : S.C.comp P.p1 q = H.d0 := P.lift_p1 H.d0 H.d1 H.aug_comm
  have e₁ : S.C.comp P.p2 q = H.d1 := P.lift_p2 H.d0 H.d1 H.aug_comm
  have h₀ : (G.res H.d0).obj a.obj = (G.res q).obj ((G.res P.p1).obj a.obj) := by
    rw [← G.res_comp_obj, e₀]
  have h₁ : (G.res H.d1).obj a.obj = (G.res q).obj ((G.res P.p2).obj a.obj) := by
    rw [← G.res_comp_obj, e₁]
  let m := (G.val H.U1).castHom h₁ h₀ a.phi
  have hm : edge m = edge a.phi := edge_cast _ _ _
  have he : pull G R.p1 (edge m) = pull G R.p2 (edge m) := by
    rw [hm]
    apply parallel hc a
    · rw [← e₀, S.C.comp_assoc, R.comm, S.C.comp_assoc]
    · rw [← e₁, S.C.comp_assoc, R.comm, S.C.comp_assoc]
  obtain ⟨ψ, hψ⟩ := glue hc q H.pair_cover m he
  exact ⟨ψ, (congrArg edge hψ).trans hm⟩

private lemma lift_three (q : S.C.Hom U V) (hq : S.isCover q)
    (r s t : S.C.Hom X V) :
    ∃ (T : S.C.Obj) (w : S.C.Hom T X) (u v z : S.C.Hom T U),
      S.isCover w ∧ S.C.comp q u = S.C.comp r w ∧
        S.C.comp q v = S.C.comp s w ∧ S.C.comp q z = S.C.comp t w := by
  let A := S.pb q r
  let B := S.pb q (S.C.comp s A.p2)
  let E := S.pb q (S.C.comp t (S.C.comp A.p2 B.p2))
  refine ⟨E.P, S.C.comp (S.C.comp A.p2 B.p2) E.p2,
    S.C.comp A.p1 (S.C.comp B.p2 E.p2), S.C.comp B.p1 E.p2, E.p1,
    S.comp_cover (S.base_change_cover q _ hq)
      (S.comp_cover (S.base_change_cover q _ hq) (S.base_change_cover q r hq)), ?_, ?_, ?_⟩
  · rw [← S.C.comp_assoc q, A.comm, S.C.comp_assoc, S.C.comp_assoc A.p2]
  · rw [← S.C.comp_assoc q, B.comm, S.C.comp_assoc s A.p2 B.p2, S.C.comp_assoc s]
  · exact E.comm.trans (S.C.comp_assoc _ _ _)

private lemma transfer (hc : IsCechStack S G) {H : Hypercover S X}
    (a : HyperDescObj G H)
    (e : Nerve1 (G.val (S.pb H.aug H.aug).P))
    (he : pull G (pair H) e = edge a.phi)
    (r s t : S.C.Hom U (S.pb H.aug H.aug).P)
    (h₀ : S.C.comp (S.pb H.aug H.aug).p1 r = S.C.comp (S.pb H.aug H.aug).p1 s)
    (h₁ : S.C.comp (S.pb H.aug H.aug).p2 s = S.C.comp (S.pb H.aug H.aug).p2 t)
    (h₂ : S.C.comp (S.pb H.aug H.aug).p1 t = S.C.comp (S.pb H.aug H.aug).p2 r)
    (ha : (pull G s e).v0 = (pull G t e).v0)
    (hb : (pull G t e).v1 = (pull G r e).v0)
    (hd : (pull G s e).v1 = (pull G r e).v1) :
    Tri _ (pull G r e) (pull G s e) (pull G t e) := by
  let P := S.pb H.aug H.aug
  let q := pair H
  obtain ⟨T, w, u, v, z, hw, er, es, et⟩ := lift_three q H.pair_cover r s t
  apply local_tri hc w hw ha hb hd
  have e₀ : S.C.comp P.p1 q = H.d0 := P.lift_p1 H.d0 H.d1 H.aug_comm
  have e₁ : S.C.comp P.p2 q = H.d1 := P.lift_p2 H.d0 H.d1 H.aug_comm
  have hu : S.C.comp H.d0 u = S.C.comp H.d0 v := by
    rw [← e₀, S.C.comp_assoc, er, ← S.C.comp_assoc, h₀,
      S.C.comp_assoc, ← es, S.C.comp_assoc]
  have hv : S.C.comp H.d1 v = S.C.comp H.d1 z := by
    rw [← e₁, S.C.comp_assoc, es, ← S.C.comp_assoc, h₁,
      S.C.comp_assoc, ← et, S.C.comp_assoc]
  have hz : S.C.comp H.d0 z = S.C.comp H.d1 u := by
    rw [← e₀, ← e₁, S.C.comp_assoc, et, ← S.C.comp_assoc, h₂,
      S.C.comp_assoc, ← er, S.C.comp_assoc]
  have h := hyper_tri hc a u v z hu hv hz
  change pull G q e = edge a.phi at he
  rw [← he, pull_comp, pull_comp, pull_comp, er, es, et] at h
  simp only [pull_comp]
  exact h

private lemma hyper (hc : IsCechStack S G) : IsHyperStack S G := by
  intro X H
  let P := S.pb H.aug H.aug
  let q := pair H
  have e₀ : S.C.comp P.p1 q = H.d0 := P.lift_p1 H.d0 H.d1 H.aug_comm
  have e₁ : S.C.comp P.p2 q = H.d1 := P.lift_p2 H.d0 H.d1 H.aug_comm
  refine ⟨?_, ?_, ?_⟩
  · intro x y m n h
    exact sep hc H.aug H.aug_cover (congrArg HyperDescHom.mor h)
  · intro x y m
    let l : (G.val H.U0).Hom ((G.res H.aug).obj x) ((G.res H.aug).obj y) := m.mor
    have hm : pull G H.d0 (edge l) = pull G H.d1 (edge l) :=
      (canonical (align G H.aug_comm.symm x) (align G H.aug_comm.symm y)
        ((G.res H.d0).map l) ((G.res H.d1).map l)).mp m.compat
    have he : pull G P.p1 (edge l) = pull G P.p2 (edge l) := by
      have hq : pull G q (pull G P.p1 (edge l)) = pull G q (pull G P.p2 (edge l)) := by
        rw [pull_comp, pull_comp, e₀, e₁]
        exact hm
      have hx := align G P.comm x
      have hy := align G P.comm y
      let f := (G.val P.P).castHom hx hy ((G.res P.p1).map l)
      have hf : edge f = pull G P.p1 (edge l) := edge_cast _ _ _
      rw [← hf] at hq ⊢
      exact congrArg edge (sep hc q H.pair_cover
        (m := f) (n := (G.res P.p2).map l) (edge_inj hq))
    obtain ⟨n, hn⟩ := glue hc H.aug H.aug_cover l he
    exact ⟨n, mor_ext hn⟩
  · intro a
    obtain ⟨ψ, hψ⟩ := descend hc a
    let K := cechHypercover S H.aug H.aug_cover
    let r : S.C.Hom K.U2 P.P := K.δ0
    let s : S.C.Hom K.U2 P.P := K.δ1
    let t : S.C.Hom K.U2 P.P := K.δ2
    have hr : S.C.comp P.p1 r = S.C.comp P.p1 s := K.face01
    have hs : S.C.comp P.p2 s = S.C.comp P.p2 t := K.face12
    have ht : S.C.comp P.p1 t = S.C.comp P.p2 r := K.face20
    have h := transfer hc a (edge ψ) hψ r s t hr hs ht
      (align G hs a.obj) (align G ht a.obj) (align G hr.symm a.obj)
    let b : HyperDescObj G K := ⟨a.obj, ψ,
      (tri_iff (g := (G.res r).map ψ) (l := (G.res s).map ψ) (f := (G.res t).map ψ)
        (align G hs a.obj) (align G hr.symm a.obj) (align G ht a.obj)).mp h⟩
    obtain ⟨x, ⟨k⟩⟩ := (hc H.aug H.aug_cover).2.2 b
    let l : (G.val H.U0).Hom ((G.res H.aug).obj x) a.obj := k.mor
    have hk : Tri _ (edge ψ) (pull G P.p1 (edge l)) (pull G P.p2 (edge l)) :=
      (square (align G P.comm.symm x) ((G.res P.p1).map l) ψ
        ((G.res P.p2).map l)).mp k.compat
    have hh := pull_tri G q hk
    change pull G q (edge ψ) = edge a.phi at hψ
    rw [hψ, pull_comp, pull_comp, e₀, e₁] at hh
    exact ⟨x, ⟨⟨l, (square (align G H.aug_comm.symm x) ((G.res H.d0).map l)
      a.phi ((G.res H.d1).map l)).mpr hh⟩⟩⟩

private lemma stacks (S : PullbackSite) (G : GrpdPresheaf S.C) :
    IsCechStack S G ↔ IsHyperStack S G :=
  ⟨hyper, fun h _ _ f hf => h (cechHypercover S f hf)⟩

private lemma nerve (G : Grpd) : Is2Coskeletal3 (nerve3 G) := by
  intro b
  rcases b with ⟨⟨v1, v2, v3, e12, e23, e13, t123⟩,
    ⟨v0, _, _, e02, _, e03, t023⟩,
    ⟨_, _, _, e01, _, _, t013⟩,
    ⟨_, _, _, _, _, _, t012⟩, h01, h02, h03, h12, h13, h23⟩
  simp only [nerve3] at h01 h02 h03 h12 h13 h23
  cases h01
  cases h02
  cases h03
  cases h12
  cases h13
  cases h23
  refine ⟨⟨v0, v1, v2, v3, e01, e12, e23, e02, e13, e03, t012, t123, t023, t013⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro s h0 h1 h2 h3
  cases s
  simp only [nerve3] at h0 h1 h2 h3
  cases h3
  cases h0
  cases h1
  rfl

private lemma sphere : ¬ Is2Coskeletal3 sphere2Bdry := by
  intro h
  let z : sphere2Bdry.S2 := ⟨(0, 0, 0), Nat.le_refl 0, Nat.le_refl 0⟩
  obtain ⟨s, _⟩ := h ⟨z, z, z, z, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Empty.elim s

end OMA.Mo135150

theorem OMA.solution : type_of% @OMA.S_mo_135150.main :=
  ⟨OMA.Mo135150.stacks, OMA.Mo135150.nerve, OMA.Mo135150.sphere⟩
