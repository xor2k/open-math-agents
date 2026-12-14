import OMAStatements.S_mo_178429
import Mathlib.Tactic

open OMA.S_mo_178429
namespace M178429

def P : SmallCat where
  Obj := Prop
  Hom a b := PLift (a → b)
  id _ := ⟨fun x => x⟩
  comp g f := ⟨fun x => g.down (f.down x)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def infCone {J : SmallCat} (G : CatFunctor J P) : LimitCone G where
  apex := ∀ j, G.obj j
  proj j := ⟨fun h => h j⟩
  comm _ := rfl
  lift _ l _ := ⟨fun x j => (l j).down x⟩
  lift_proj _ _ _ _ := rfl
  lift_uniq _ _ _ _ _ := rfl

def supCone {J : SmallCat} (G : CatFunctor J P) : ColimitCocone G where
  apex := ∃ j, G.obj j
  inj j := ⟨fun h => ⟨j,h⟩⟩
  comm _ := rfl
  desc _ l _ := ⟨fun h => h.elim fun j x => (l j).down x⟩
  desc_inj _ _ _ _ := rfl
  desc_uniq _ _ _ _ _ := rfl

open SpanObj

def cell (d : Bool) : SpanObj → Prop
  | mid => False
  | left => d = true
  | right => d = false

def grid : CatFunctor (prodCat discBoolCat spanCat) P where
  obj p := cell p.1 p.2
  map := by
    rintro ⟨a,i⟩ ⟨b,j⟩ ⟨⟨h⟩,u⟩
    change a = b at h
    subst b
    change SpanHom i j at u
    cases u
    · exact ⟨fun x => x⟩
    · exact ⟨False.elim⟩
    · exact ⟨False.elim⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma gap : ¬ ((∀ d : Bool, ∃ e, cell d e) → ∃ e, ∀ d, cell d e) := by
  intro f
  have h : ∀ d : Bool, ∃ e, cell d e := by
    rintro (_|_)
    · exact ⟨right,rfl⟩
    · exact ⟨left,rfl⟩
  obtain ⟨e,he⟩ := f h
  cases e with
  | mid => exact he false
  | left => exact Bool.false_ne_true (he false)
  | right => exact Bool.false_ne_true (Eq.symm (he true))

variable {E : DirectedPoset}

lemma later (X : DirDiagram E) {i j k : E.Elem} {x : X.obj i} {y : X.obj j}
    {a : E.le i k} {b : E.le j k} (h : X.map a x = X.map b y)
    {l : E.Elem} (c : E.le k l) :
    X.map (E.le_trans a c) x = X.map (E.le_trans b c) y := by
  exact (X.map_comp a c x).trans ((congrArg (X.map c) h).trans (X.map_comp b c y).symm)

lemma eventual (X : DirDiagram E) {i j : E.Elem} {x : X.obj i} {y : X.obj j}
    (h : dirInj X i x = dirInj X j y) : DirRel X ⟨i,x⟩ ⟨j,y⟩ := by
  let s : Setoid (Sigma X.obj) := {
    r := DirRel X
    iseqv := by
      constructor
      · intro p
        exact ⟨_, E.le_refl p.1, E.le_refl p.1, rfl⟩
      · rintro p q ⟨k,a,b,t⟩
        exact ⟨k,b,a,t.symm⟩
      · rintro p q r ⟨k,a,b,t⟩ ⟨l,c,d,u⟩
        obtain ⟨m,v,w⟩ := E.directed k l
        exact ⟨m, E.le_trans a v, E.le_trans d w, (later X t v).trans (later X u w)⟩ }
  exact @Quotient.exact _ s ⟨i,x⟩ ⟨j,y⟩ h

lemma move (X : DirDiagram E) {i j : E.Elem} (a : E.le i j) (x : X.obj i) :
    dirInj X j (X.map a x) = dirInj X i x :=
  Quot.sound ⟨j, E.le_refl j, a, X.map_id j _⟩

section
variable {J K : SmallCat} {A B : CatFunctor J K}

lemma extLim (L : LimitCone A) {W : K.Obj} {f g : K.Hom W L.apex}
    (h : ∀ i, K.comp (L.proj i) f = K.comp (L.proj i) g) : f = g := by
  have t : ∀ {i j} (u : J.Hom i j),
      K.comp (A.map u) (K.comp (L.proj i) g) = K.comp (L.proj j) g := by
    intro i j u
    rw [← K.comp_assoc, L.comm]
  exact (L.lift_uniq W _ t f h).trans (L.lift_uniq W _ t g (fun _ => rfl)).symm

lemma composeIso {X Y Z : K.Obj} {f : K.Hom X Y} {g : K.Hom Y Z}
    (a : IsIso K f) (b : IsIso K g) : IsIso K (K.comp g f) := by
  obtain ⟨i,hi,hi'⟩ := a
  obtain ⟨j,hj,hj'⟩ := b
  refine ⟨K.comp i j, ?_, ?_⟩
  · rw [K.comp_assoc, ← K.comp_assoc j, hj, K.id_comp, hi]
  · rw [K.comp_assoc, ← K.comp_assoc f, hi', K.id_comp, hj']

lemma transport (L : LimitCone A) (R : LimitCone B) (n : NatIso A B) :
    ∃ f : K.Hom R.apex L.apex, IsIso K f := by
  have hf : ∀ {i j} (u : J.Hom i j),
      K.comp (A.map u) (K.comp (n.inv i) (R.proj i)) = K.comp (n.inv j) (R.proj j) := by
    intro i j u
    have e : K.comp (A.map u) (n.inv i) = K.comp (n.inv j) (B.map u) := by
      calc
        _ = K.comp (K.comp (n.inv j) (n.hom j)) (K.comp (A.map u) (n.inv i)) := by
          rw [n.inv_hom, K.id_comp]
        _ = _ := by
          rw [K.comp_assoc, ← K.comp_assoc (n.hom j), ← n.nat, K.comp_assoc (B.map u),
            n.hom_inv, K.comp_id]
    rw [← K.comp_assoc, e, K.comp_assoc, R.comm]
  have hg : ∀ {i j} (u : J.Hom i j),
      K.comp (B.map u) (K.comp (n.hom i) (L.proj i)) = K.comp (n.hom j) (L.proj j) := by
    intro i j u
    rw [← K.comp_assoc, n.nat, K.comp_assoc, L.comm]
  refine ⟨L.lift _ _ hf, R.lift _ _ hg, ?_, ?_⟩
  · apply extLim R
    intro i
    rw [← K.comp_assoc, R.lift_proj, K.comp_assoc, L.lift_proj,
      ← K.comp_assoc, n.hom_inv, K.id_comp, K.comp_id]
  · apply extLim L
    intro i
    rw [← K.comp_assoc, L.lift_proj, K.comp_assoc, R.lift_proj,
      ← K.comp_assoc, n.inv_hom, K.id_comp, K.comp_id]
end

lemma swap (D E K : SmallCat) (G : CatFunctor (prodCat D E) K)
    (L : (e : E.Obj) → LimitCone (sliceLeft G e))
    (LL : LimitCone (limFunctor G L))
    (R : (d : D.Obj) → LimitCone (sliceRight G d))
    (RR : LimitCone (limRightFunctor G R)) :
    ∃ φ : K.Hom RR.apex LL.apex,
      IsIso K φ ∧ ∀ d e, K.comp ((L e).proj d) (K.comp (LL.proj e) φ) =
        K.comp ((R d).proj e) (RR.proj d) := by
  have a (e : E.Obj) : ∀ {i j} (u : D.Hom i j),
      K.comp ((sliceLeft G e).map u) (K.comp ((R i).proj e) (RR.proj i)) =
        K.comp ((R j).proj e) (RR.proj j) := by
    intro i j u
    erw [← RR.comm u, ← K.comp_assoc ((R j).proj e)]
    dsimp [limRightFunctor]
    generalize_proofs
    erw [(R j).lift_proj] <;> try assumption
    erw [K.comp_assoc]
  have b (d : D.Obj) : ∀ {i j} (u : E.Hom i j),
      K.comp ((sliceRight G d).map u) (K.comp ((L i).proj d) (LL.proj i)) =
        K.comp ((L j).proj d) (LL.proj j) := by
    intro i j u
    erw [← LL.comm u, ← K.comp_assoc ((L j).proj d)]
    dsimp [limFunctor]
    generalize_proofs
    erw [(L j).lift_proj] <;> try assumption
    erw [K.comp_assoc]
  let p := fun e => (L e).lift RR.apex _ (a e)
  let q := fun d => (R d).lift LL.apex _ (b d)
  have hp : ∀ {i j} (u : E.Hom i j), K.comp ((limFunctor G L).map u) (p i) = p j := by
    intro i j u
    apply extLim (L j)
    intro d
    dsimp [limFunctor, p]
    erw [← K.comp_assoc]
    generalize_proofs
    erw [(L j).lift_proj, K.comp_assoc, (L i).lift_proj,
      (L j).lift_proj] <;> try assumption
    erw [← K.comp_assoc, (R d).comm u]
  have hq : ∀ {i j} (u : D.Hom i j), K.comp ((limRightFunctor G R).map u) (q i) = q j := by
    intro i j u
    apply extLim (R j)
    intro e
    dsimp [limRightFunctor, q]
    erw [← K.comp_assoc]
    generalize_proofs
    erw [(R j).lift_proj, K.comp_assoc, (R i).lift_proj,
      (R j).lift_proj] <;> try assumption
    erw [← K.comp_assoc, (L e).comm u]
  refine ⟨LL.lift _ p hp, ⟨RR.lift _ q hq, ?_, ?_⟩, ?_⟩
  · apply extLim RR
    intro d
    apply extLim (R d)
    intro e
    erw [← K.comp_assoc (RR.proj d), RR.lift_proj, K.comp_id, ← K.comp_assoc]
    unfold q
    erw [(R d).lift_proj, K.comp_assoc, LL.lift_proj]
    exact (L e).lift_proj _ _ _ _
  · apply extLim LL
    intro e
    apply extLim (L e)
    intro d
    erw [← K.comp_assoc (LL.proj e), LL.lift_proj, K.comp_id, ← K.comp_assoc]
    unfold p
    erw [(L e).lift_proj, K.comp_assoc, RR.lift_proj]
    exact (R d).lift_proj _ _ _ _
  · intro d e
    erw [LL.lift_proj]
    exact (L e).lift_proj _ _ _ _

end M178429
open M178429

theorem OMA.solution : type_of% @OMA.S_mo_178429.main := by
  refine ⟨?_, M178429.swap, ?_, ?_, ?_⟩
  · intro D E K F L CL C LC
    have a (e : E.Obj) : ∀ {i j} (u : D.Hom i j),
        K.comp ((colimFunctor F C).map u) (K.comp ((C i).inj e) ((L e).proj i)) =
          K.comp ((C j).inj e) ((L e).proj j) := by
      intro i j u
      dsimp [colimFunctor]
      generalize_proofs
      erw [← K.comp_assoc, (C i).desc_inj, K.comp_assoc, (L e).comm u] <;> assumption
    let p := fun e => LC.lift _ _ (a e)
    have hp : ∀ {i j} (u : E.Hom i j), K.comp (p j) ((limFunctor F L).map u) = p i := by
      intro i j u
      apply extLim LC
      intro d
      unfold p
      erw [← K.comp_assoc, LC.lift_proj, LC.lift_proj, K.comp_assoc]
      dsimp [limFunctor]
      generalize_proofs
      erw [(L j).lift_proj, ← K.comp_assoc, (C d).comm u] <;> assumption
    refine ⟨CL.desc _ p hp, ?_, ?_⟩
    · intro d e
      erw [CL.desc_inj]
      exact LC.lift_proj _ _ _ _
    · intro β h
      apply CL.desc_uniq
      intro e
      apply extLim LC
      intro d
      exact (h d e).trans (LC.lift_proj _ _ (a e) d).symm
  · intro D E K F FR L CL C LC LR LLR RR RRR n h
    obtain ⟨ψ,hψ⟩ := h
    obtain ⟨φ,⟨i,hi,hi'⟩,_⟩ := M178429.swap D (opCat E) K FR LR LLR RR RRR
    obtain ⟨t,ht⟩ := M178429.transport LC RRR n
    have hι : IsIso K i := ⟨φ,hi',hi⟩
    exact ⟨_, composeIso (composeIso hψ hι) ht⟩
  · intro E
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y
      induction x using Quot.inductionOn with
      | _ p =>
        induction y using Quot.inductionOn with
        | _ q =>
          intro _
          obtain ⟨k,a,b⟩ := E.directed p.1 q.1
          exact Quot.sound ⟨k,a,b,rfl⟩
    · intro u
      exact ⟨dirInj (dirUnit E) E.nonempty (), rfl⟩
    · intro X Y
      constructor
      · intro x y
        induction x using Quot.inductionOn with
        | _ p =>
          induction y using Quot.inductionOn with
          | _ q =>
            intro h
            have hx : dirInj X p.1 p.2.1 = dirInj X q.1 q.2.1 := congrArg Prod.fst h
            have hy : dirInj Y p.1 p.2.2 = dirInj Y q.1 q.2.2 := congrArg Prod.snd h
            obtain ⟨i,a,b,s⟩ := eventual X hx
            obtain ⟨j,c,d,t⟩ := eventual Y hy
            obtain ⟨k,u,v⟩ := E.directed i j
            exact Quot.sound ⟨k,E.le_trans a u,E.le_trans b u,
              Prod.ext (later X s u) (later Y t v)⟩
      · rintro ⟨x,y⟩
        induction x using Quot.inductionOn with
        | _ p =>
          induction y using Quot.inductionOn with
          | _ q =>
            obtain ⟨k,a,b⟩ := E.directed p.1 q.1
            exact ⟨dirInj (dirProd X Y) k (X.map a p.2, Y.map b q.2),
              Prod.ext (move X a p.2) (move Y b q.2)⟩
    · intro X Y f g
      constructor
      · intro x y
        induction x using Quot.inductionOn with
        | _ p =>
          induction y using Quot.inductionOn with
          | _ q =>
            intro h
            have t : dirInj X p.1 p.2.val = dirInj X q.1 q.2.val := congrArg Subtype.val h
            obtain ⟨k,a,b,s⟩ := eventual X t
            exact Quot.sound ⟨k,a,b,Subtype.ext s⟩
      · rintro ⟨x,h⟩
        induction x using Quot.inductionOn with
        | _ p =>
          change dirInj Y p.1 (f.app p.1 p.2) = dirInj Y p.1 (g.app p.1 p.2) at h
          obtain ⟨k,a,b,s⟩ := eventual Y h
          have t : f.app k (X.map a p.2) = g.app k (X.map a p.2) := by
            rw [f.nat, g.nat]
            exact s
          exact ⟨dirInj (dirEqDiag f g) k ⟨_,t⟩, Subtype.ext (move X a p.2)⟩
  · refine ⟨P, grid, fun e => infCone (sliceLeft grid e), supCone _,
      fun d => supCone (sliceRight grid d), infCone _, fun _ _ => rfl, ?_⟩
    rintro α _ ⟨i,_,_⟩
    exact gap i.down
