import OMAStatements.S_mo_389628

open OMA.S_mo_389628
open CategoryTheory

universe u v w

lemma mo389628_pre {X : Type w} (M : Two.{u,v,w} X)
    {P : Cat.{v,u}} {x y z : X} (a : M.H x y) (f : P ⥤ M.H y z) :
    f ⋙ pre M a = m M (K a) f := by
  rfl

lemma mo389628_post {X : Type w} (M : Two.{u,v,w} X)
    {P : Cat.{v,u}} {x y z : X} (b : M.H y z) (f : P ⥤ M.H x y) :
    f ⋙ post M b = m M f (K b) := by
  rfl

lemma mo389628_iso {P A B : Cat.{v,u}} (e : A ≅ B) (f : P ⥤ B) :
    (f ⋙ e.inv.toFunctor) ⋙ e.hom.toFunctor = f := by
  have h : e.inv.toFunctor ⋙ e.hom.toFunctor = 𝟭 B :=
    congrArg (fun g : B ⟶ B => g.toFunctor) e.inv_hom_id
  rw [Functor.assoc, h, Functor.comp_id]

lemma mo389628_cancel {P A B : Cat.{v,u}} (e : A ≅ B) {f g : P ⥤ A}
    (h : f ⋙ e.hom.toFunctor = g ⋙ e.hom.toFunctor) : f = g := by
  have hf := mo389628_iso e.symm f
  have hg := mo389628_iso e.symm g
  change (f ⋙ e.hom.toFunctor) ⋙ e.inv.toFunctor = f at hf
  change (g ⋙ e.hom.toFunctor) ⋙ e.inv.toFunctor = g at hg
  rw [h, hg] at hf
  exact hf.symm

set_option maxHeartbeats 2000000 in
theorem mo389628_adj {X C D : Type w} (M : Two.{u,v,w} X) (laws : Laws M)
    (i : C → X) (j : D → X) (L : C → D) (R : D → C)
    (a : ∀ c, M.H (i c) (j (L c))) (b : ∀ d, M.H (i (R d)) (j d))
    (ha : ∀ c d, IsIso (pre M (z := j d) (a c)).toCatHom)
    (hb : ∀ c d, IsIso (post M (x := i c) (b d)).toCatHom) :
    Nonempty (Adj M i j L R) := by
  let A (c : C) (d : D) : M.H (j (L c)) (j d) ≅ M.H (i c) (j d) :=
    @asIso _ _ _ _ _ (ha c d)
  let B (c : C) (d : D) : M.H (i c) (i (R d)) ≅ M.H (i c) (j d) :=
    @asIso _ _ _ _ _ (hb c d)
  let Fmap (c c' : C) : M.H (i c) (i c') ⥤ M.H (j (L c)) (j (L c')) :=
    post M (a c') ⋙ (A c (L c')).inv.toFunctor
  let Gmap (d d' : D) : M.H (j d) (j d') ⥤ M.H (i (R d)) (i (R d')) :=
    pre M (b d) ⋙ (B (R d) d').inv.toFunctor
  let E (c : C) (d : D) := A c d ≪≫ (B c d).symm
  have cancelA (c : C) (d : D) {P : Cat.{v,u}} {f g : P ⥤ M.H (j (L c)) (j d)}
      (h : m M (K (a c)) f = m M (K (a c)) g) : f = g := by
    apply mo389628_cancel (A c d)
    change f ⋙ pre M (a c) = g ⋙ pre M (a c)
    simpa only [mo389628_pre] using h
  have cancelB (c : C) (d : D) {P : Cat.{v,u}} {f g : P ⥤ M.H (i c) (i (R d))}
      (h : m M f (K (b d)) = m M g (K (b d))) : f = g := by
    apply mo389628_cancel (B c d)
    change f ⋙ post M (b d) = g ⋙ post M (b d)
    simpa only [mo389628_post] using h
  have factorF (c c' : C) {P : Cat.{v,u}} (f : P ⥤ M.H (i c) (i c')) :
      m M (K (a c)) (f ⋙ Fmap c c') = m M f (K (a c')) := by
    rw [← mo389628_pre]
    change ((f ⋙ post M (a c')) ⋙ (A c (L c')).inv.toFunctor) ⋙
      (A c (L c')).hom.toFunctor = _
    rw [mo389628_iso, mo389628_post]
  have factorG (d d' : D) {P : Cat.{v,u}} (g : P ⥤ M.H (j d) (j d')) :
      m M (g ⋙ Gmap d d') (K (b d')) = m M (K (b d)) g := by
    rw [← mo389628_post]
    change ((g ⋙ pre M (b d)) ⋙ (B (R d) d').inv.toFunctor) ⋙
      (B (R d) d').hom.toFunctor = _
    rw [mo389628_iso, mo389628_pre]
  have factorE (c : C) (d : D) {P : Cat.{v,u}} (h : P ⥤ M.H (j (L c)) (j d)) :
      m M (h ⋙ (E c d).hom.toFunctor) (K (b d)) = m M (K (a c)) h := by
    rw [← mo389628_post]
    change ((h ⋙ (A c d).hom.toFunctor) ⋙ (B c d).inv.toFunctor) ⋙
      (B c d).hom.toFunctor = _
    rw [mo389628_iso]
    exact mo389628_pre M (a c) h
  refine ⟨{ F := { map := Fmap, ids := ?_, cmp := ?_ },
            G := { map := Gmap, ids := ?_, cmp := ?_ },
            e := E, left := ?_, right := ?_ }⟩
  · intro P c
    apply cancelA c (L c)
    rw [factorF, laws.l, laws.r]
  · intro P c c' c'' f g
    apply cancelA c (L c'')
    rw [factorF, laws.assoc f g, ← laws.assoc (K (a c)), factorF,
      laws.assoc f (K (a c')), factorF]
  · intro P d
    apply cancelB (R d) d
    rw [factorG, laws.r, laws.l]
  · intro P d d' d'' f g
    apply cancelB (R d) d''
    rw [factorG, laws.assoc (f ⋙ Gmap d d'), factorG,
      ← laws.assoc (f ⋙ Gmap d d'), factorG, laws.assoc (K (b d))]
  · intro P c c' d f h
    apply cancelB c d
    rw [factorE, ← laws.assoc (K (a c)), factorF,
      laws.assoc f (K (a c')), laws.assoc f (h ⋙ (E c' d).hom.toFunctor), factorE]
  · intro P c d d' h g
    apply cancelB c d'
    rw [factorE, laws.assoc (h ⋙ (E c d).hom.toFunctor), factorG,
      ← laws.assoc (h ⋙ (E c d).hom.toFunctor), factorE, laws.assoc (K (a c))]

theorem OMA.solution : type_of% @OMA.S_mo_389628.main := by
  intro X M q laws _
  exact mo389628_adj M laws Subtype.val Subtype.val
