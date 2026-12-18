import OMAStatements.S_mo_441030
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

open OMA.S_mo_441030

namespace Helper

lemma homExt {K X : SSet} {u v : SSetHom K X}
    (h : ∀ n x, u.onSimplex n x = v.onSimplex n x) : u = v := by
  cases u
  cases v
  congr 1
  funext n x
  exact h n x

lemma ev {K X : SSet} {u v : SSetHom K X} (h : u = v) (n : Nat) (x : K.simplex n) :
    u.onSimplex n x = v.onSimplex n x := by rw [h]

lemma mmExt {m n} {f g : MonoMap m n} (h : ∀ t, (f.toFun t).val = (g.toFun t).val) :
    f = g := by
  cases f
  cases g
  congr 1
  funext t
  exact Fin.ext (h t)

def pt (n : Nat) : MonoMap n 0 := ⟨fun _ => 0, fun _ => Nat.le_refl _⟩

lemma uniq {n} (x : ptSSet.simplex n) : x = pt n := by
  apply mmExt
  intro t
  omega

def flat {n} (f : MonoMap 3 n) : Prop :=
  f.toFun 0 = f.toFun 1 ∨ f.toFun 1 = f.toFun 2 ∨ f.toFun 2 = f.toFun 3

lemma flatComp {n m} (g : MonoMap n m) {f : MonoMap 3 n} (hf : flat f) :
    flat (monoComp g f) := by
  unfold flat monoComp
  rcases hf with h|h|h
  · exact .inl (congrArg g.toFun h)
  · exact .inr (.inl (congrArg g.toFun h))
  · exact .inr (.inr (congrArg g.toFun h))

def Lab : SSet where
  simplex n := { c : MonoMap 3 n → Bool // ∀ f, flat f → c f = false }
  map g c := ⟨fun f => c.val (monoComp g f), fun _ hf => c.property _ (flatComp g hf)⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

def read {K : SSet} (u : SSetHom K Lab) (x : K.simplex 3) : Bool :=
  (u.onSimplex 3 x).val (monoId 3)

lemma readMap {K : SSet} (u : SSetHom K Lab) {n} (x : K.simplex n) (f : MonoMap 3 n) :
    read u (K.map f x) = (u.onSimplex n x).val f := by
  unfold read
  rw [u.natural]
  rfl

lemma labExt {K : SSet} {u v : SSetHom K Lab} (h : ∀ x, read u x = read v x) : u = v := by
  apply homExt
  intro n x
  apply Subtype.ext
  funext f
  exact (readMap u x f).symm.trans ((h _).trans (readMap v x f))

def paint (K : SSet) (c : K.simplex 3 → Bool)
    (hc : ∀ {n} (x : K.simplex n) (f : MonoMap 3 n), flat f → c (K.map f x) = false) :
    SSetHom K Lab where
  onSimplex _ x := ⟨fun f => c (K.map f x), hc x⟩
  natural g x := by
    apply Subtype.ext
    funext f
    exact congrArg c (K.map_comp f g x).symm

def blank (K : SSet) := paint K (fun _ => false) (by intros; rfl)

def q : SSetHom Lab ptSSet where
  onSimplex n _ := pt n
  natural _ _ := rfl

def crush (i : Fin 4) : MonoMap 3 3 where
  toFun t := ⟨if t.val = i.val + 1 then i.val else t.val, by split <;> omega⟩
  monotone := by
    intro x y h
    dsimp only
    split <;> split <;> omega

lemma fixed {K : SSet} (u : SSetHom K Lab) {x : K.simplex 3}
    (d : MonoMap 3 3) (hd : flat d) (hx : K.map d x = x) : read u x = false :=
  (congrArg (read u) hx.symm).trans ((readMap u x d).trans ((u.onSimplex 3 x).property d hd))

lemma flatFix {n} (g : MonoMap 3 n) (hg : flat g) :
    ∃ d : MonoMap 3 3, flat d ∧ monoComp g d = g := by
  rcases hg with h|h|h
  · refine ⟨crush 0, Or.inl rfl, mmExt ?_⟩
    intro t
    fin_cases t <;> first | rfl | exact congrArg Fin.val h
  · refine ⟨crush 1, Or.inr (.inl rfl), mmExt ?_⟩
    intro t
    fin_cases t <;> first | rfl | exact congrArg Fin.val h
  · refine ⟨crush 2, Or.inr (.inr rfl), mmExt ?_⟩
    intro t
    fin_cases t <;> first | rfl | exact congrArg Fin.val h

lemma fib : IsInnerFibration q := by
  classical
  intro n i _ _ u v _
  let H := hornSub n i
  let c : (stdSimplex n).simplex 3 → Bool := fun x =>
    if h : H.mem x then read u ⟨x, h⟩ else false
  have hc : ∀ {k} (x : (stdSimplex n).simplex k) (f : MonoMap 3 k),
      flat f → c ((stdSimplex n).map f x) = false := by
    intro k x f hf
    dsimp only [c]
    split
    next h =>
      obtain ⟨d, hd, he⟩ := flatFix (monoComp x f) (flatComp x hf)
      exact fixed u d hd (Subtype.ext he)
    next => rfl
  refine ⟨paint _ c hc, ?_, ?_⟩
  · apply labExt
    intro x
    change c ((stdSimplex n).map (monoId 3) x.val) = _
    rw [(stdSimplex n).map_id]
    exact dif_pos x.property
  · apply homExt
    intro k x
    exact (uniq (v.onSimplex k x)).symm

abbrev P := ssetProd (stdSimplex 1) (rightCone ptSSet)
abbrev A := joinInProdSub 1 ptSSet
abbrev B := cylBoundarySub 1 ptSSet

def stepMap (i : Nat) : MonoMap 2 1 where
  toFun t := if t.val ≤ i then 0 else 1
  monotone := by
    intro x y h
    split <;> split <;> first | decide | omega

def low : P.simplex 2 := (stepMap 0, .mid 1 0 rfl (pt 1) (pt 0))
def high : P.simplex 2 := (stepMap 1, .mid 0 1 rfl (pt 0) (pt 1))

lemma outside : ¬ A.mem low := by
  intro h
  have e : 1 = (0 : Nat) := h 1 ⟨pt 0, rfl⟩
  contradiction

lemma offB : ¬ B.mem low ∧ ¬ B.mem high := by
  constructor <;> intro h <;> rcases h with ⟨y,e⟩|⟨j,hj⟩
  · cases e
  · fin_cases j
    · exact hj 0 rfl
    · exact hj 2 rfl
  · cases e
  · fin_cases j
    · exact hj 0 rfl
    · exact hj 2 rfl

def tip {K : SSet} (a : K.simplex 2) : (rightCone K).simplex 3 :=
  .mid 2 0 rfl a (pt 0)

def vertex (i : Fin 4) : MonoMap 0 3 := ⟨fun _ => i, fun _ => Nat.le_refl _⟩

def col : (rightCone P).simplex 0 → Nat
  | .inl x => match x.2 with
    | .inl _ => (x.1.toFun 0).val
    | .inr _ => 2 + (x.1.toFun 0).val
    | .mid _ _ e _ _ => by omega
  | .inr _ => 4
  | .mid _ _ e _ _ => by omega

def regular (x : (rightCone P).simplex 3) : Prop :=
  let v := fun i => col ((rightCone P).map (vertex i) x)
  v 0 ≠ v 1 ∧ v 1 ≠ v 2 ∧ v 2 ≠ v 3

lemma regs : regular (tip (K := P) low) ∧ regular (tip (K := P) high) := by
  change (0 ≠ (1 : Nat) ∧ 1 ≠ (3 : Nat) ∧ 3 ≠ (4 : Nat)) ∧
    (0 ≠ (2 : Nat) ∧ 2 ≠ (3 : Nat) ∧ 3 ≠ (4 : Nat))
  decide

lemma irregular {n} (x : (rightCone P).simplex n) (f : MonoMap 3 n) (hf : flat f) :
    ¬ regular ((rightCone P).map f x) := by
  intro h
  have eqv (i j) (e : f.toFun i = f.toFun j) :
      col ((rightCone P).map (vertex i) ((rightCone P).map f x)) =
      col ((rightCone P).map (vertex j) ((rightCone P).map f x)) := by
    rw [← SSet.map_comp, ← SSet.map_comp,
      show monoComp f (vertex i) = monoComp f (vertex j) from
        mmExt (fun _ => congrArg Fin.val e)]
  rcases hf with e|e|e
  · exact h.1 (eqv _ _ e)
  · exact h.2.1 (eqv _ _ e)
  · exact h.2.2 (eqv _ _ e)

open Classical in
noncomputable def ink (b c : Bool) (x : (rightCone P).simplex 3) :=
  if x = tip (K := P) low then b else if x = tip (K := P) high then c else false

noncomputable def cone (b c : Bool) := paint (rightCone P) (ink b c) (by
  intro n x f hf
  have h := irregular x f hf
  unfold ink
  split
  next e => exact False.elim (h (e.symm ▸ regs.1))
  split
  next e => exact False.elim (h (e.symm ▸ regs.2))
  rfl)

noncomputable def lift (b c : Bool) : (sliceSSet (blank P)).simplex 0 :=
  ⟨cone b c, by
    apply labExt
    intro x
    change ink b c ((rightCone P).map (monoId 3) (.inl x)) = false
    erw [(rightCone P).map_id]
    unfold ink
    split
    next e => cases e
    split
    next e => cases e
    rfl⟩

lemma miss (x : (rightCone B.toSSet).simplex 3) (y : P.simplex 2) (hy : ¬ B.mem y) :
    (joinMapHom B.incl (ssetId ptSSet)).onSimplex 3 x ≠ tip (K := P) y := by
  intro h
  cases x with
  | inl a => cases h
  | inr b => cases h
  | mid i j e a b =>
    change JoinSimplex.mid i j e a.val b = JoinSimplex.mid 2 0 rfl y (pt 0) at h
    cases h
    exact hy a.property

lemma same (b c : Bool) :
    (sliceRelMap B q (blank P)).onSimplex 0 (lift b c) =
    (sliceRelMap B q (blank P)).onSimplex 0 (lift false false) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply labExt
    intro x
    let z := (joinMapHom B.incl (ssetId ptSSet)).onSimplex 3 x
    change ink b c ((rightCone P).map (monoId 3) z) =
      ink false false ((rightCone P).map (monoId 3) z)
    erw [(rightCone P).map_id]
    unfold ink
    erw [if_neg (miss x low offB.1), if_neg (miss x high offB.2)]
    simp
  · rfl

lemma distinct {b c d e : Bool} (h : lift b c = lift d e) : b = d ∧ c = e := by
  have H (z : (rightCone P).simplex 3) := congrArg (fun u : SSetHom (rightCone P) Lab =>
    read u z) (show cone b c = cone d e from congrArg Subtype.val h)
  have hh (z : (rightCone P).simplex 3) : ink b c z = ink d e z := by
    have hz := H z
    change ink b c ((rightCone P).map (monoId 3) z) = ink d e ((rightCone P).map (monoId 3) z) at hz
    rwa [SSet.map_id] at hz
  have ne : tip (K := P) high ≠ tip (K := P) low := by
    intro he
    have hn : (2 : Nat) = 1 := congrArg (fun x => col ((rightCone P).map (vertex 1) x)) he
    contradiction
  constructor
  · simpa only [ink, if_true] using hh (tip (K := P) low)
  · simpa only [ink, if_neg ne, if_true] using hh (tip (K := P) high)

def face : A.toSSet.simplex 2 :=
  ⟨high, by
    intro t ht
    fin_cases t
    · rfl
    · rfl
    · rcases ht with ⟨y,h⟩
      cases h⟩

def twin (i : Fin 3) : MonoMap 2 2 where
  toFun t := ⟨if t.val = i.val + 1 then i.val else t.val, by split <;> omega⟩
  monotone := by
    intro x y h
    dsimp only
    split <;> split <;> omega

lemma twin0 (f : MonoMap 2 1) (h : f.toFun 0 = f.toFun 1) : monoComp f (twin 0) = f := by
  apply mmExt
  intro t
  fin_cases t <;> first | rfl | exact congrArg Fin.val h

lemma twin1 (f : MonoMap 2 1) (h : f.toFun 1 = f.toFun 2) : monoComp f (twin 1) = f := by
  apply mmExt
  intro t
  fin_cases t <;> first | rfl | exact congrArg Fin.val h

lemma tri (a : A.toSSet.simplex 2) :
    A.toSSet.map (twin 0) a = a ∨ A.toSSet.map (twin 1) a = a ∨ a = face := by
  rcases a with ⟨⟨f,y⟩,h⟩
  change MonoMap 2 1 at f
  have hm := f.monotone (i := 1) (j := 2) (by decide)
  have hl := f.monotone (i := 0) (j := 1) (by decide)
  cases y with
  | inl x =>
    have hx := uniq x
    subst x
    have h0 : (f.toFun 0).val = 0 := h 0 ⟨pt 0,rfl⟩
    have h1 : (f.toFun 1).val = 0 := h 1 ⟨pt 0,rfl⟩
    exact .inl (Subtype.ext (Prod.ext (twin0 f (Fin.ext (h0.trans h1.symm))) rfl))
  | inr x =>
    have hx := uniq x
    subst x
    by_cases e : (f.toFun 0).val = (f.toFun 1).val
    · exact .inl (Subtype.ext (Prod.ext (twin0 f (Fin.ext e)) rfl))
    exact .inr (.inl (Subtype.ext (Prod.ext (twin1 f (Fin.ext (by omega))) rfl)))
  | mid i j e x y =>
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    · have hx := uniq x
      have hy := uniq y
      subst x y
      have h0 : (f.toFun 0).val = 0 := h 0 ⟨pt 0,rfl⟩
      right
      by_cases he : (f.toFun 1).val = (f.toFun 2).val
      · exact .inl (Subtype.ext (Prod.ext (twin1 f (Fin.ext he)) rfl))
      right
      have hf : f = stepMap 1 := by
        apply mmExt
        intro t
        fin_cases t
        · exact h0
        · change (f.toFun 1).val = 0
          omega
        · change (f.toFun 2).val = 1
          omega
      exact Subtype.ext (Prod.ext hf rfl)
    · have hx := uniq x
      have hy := uniq y
      subst x y
      have h0 : (f.toFun 0).val = 0 := h 0 ⟨pt 0,rfl⟩
      have h1 : (f.toFun 1).val = 0 := h 1 ⟨pt 0,rfl⟩
      exact .inl (Subtype.ext (Prod.ext (twin0 f (Fin.ext (h0.trans h1.symm))) rfl))

abbrev small := sliceSSet (ssetComp A.incl (blank P))

def bit (u : small.simplex 0) := read u.val (tip (K := A.toSSet) face)

lemma zeroTip (u : small.simplex 0) (a : A.toSSet.simplex 2) (ha : a ≠ face) :
    read u.val (tip (K := A.toSSet) a) = false := by
  rcases tri a with h|h|h
  · apply fixed u.val (crush 0) (.inl rfl)
    exact congrArg (tip (K := A.toSSet)) h
  · apply fixed u.val (crush 1) (.inr (.inl rfl))
    exact congrArg (tip (K := A.toSSet)) h
  · contradiction

lemma mapShort {K : SSet} {i j : Nat} {x : K.simplex i} {f : MonoMap i i}
    (h : ∀ t, (f.toFun t).val = t.val) :
    JoinSimplex.mid (A := K) (B := ptSSet) i j rfl (K.map f x) (pt j) =
      JoinSimplex.mid i j rfl x (pt j) := by
  rw [show f = monoId i from mmExt h, K.map_id]

lemma bitInj (u v : small.simplex 0) (hb : bit u = bit v) : u = v := by
  apply Subtype.ext
  apply labExt
  intro z
  cases z with
  | inl x =>
    exact congrArg (fun w : SSetHom A.toSSet Lab => read w x) (u.property.trans v.property.symm)
  | inr y =>
    erw [uniq y]
    exact (fixed u.val (crush 0) (.inl rfl) rfl).trans
      (fixed v.val (crush 0) (.inl rfl) rfl).symm
  | mid i j e x y =>
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ :
        (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by omega
    · erw [uniq y]
      have h : (rightCone A.toSSet).map (crush 1) (.mid 0 2 rfl x (pt 2)) =
          .mid 0 2 rfl x (pt 2) := by
        apply mapShort
        intro t
        fin_cases t
        rfl
      exact (fixed u.val (crush 1) (.inr (.inl rfl)) h).trans
        (fixed v.val (crush 1) (.inr (.inl rfl)) h).symm
    · erw [uniq y]
      have h : (rightCone A.toSSet).map (crush 2) (.mid 1 1 rfl x (pt 1)) =
          .mid 1 1 rfl x (pt 1) := by
        apply mapShort
        intro t
        fin_cases t <;> rfl
      exact (fixed u.val (crush 2) (.inr (.inr rfl)) h).trans
        (fixed v.val (crush 2) (.inr (.inr rfl)) h).symm
    · erw [uniq y]
      by_cases ha : x = face
      · subst x
        exact hb
      exact (zeroTip u x ha).trans (zeroTip v x ha).symm

lemma collision (a b c : small.simplex 0) : a = b ∨ a = c ∨ b = c := by
  have H (x y z : Bool) : x = y ∨ x = z ∨ y = z := by
    cases x <;> cases y <;> cases z <;> simp
  exact (H (bit a) (bit b) (bit c)).imp (bitInj a b) (Or.imp (bitInj a c) (bitInj b c))

section Gluing

variable {D X S T : SSet} {M N : SSetSub D}

abbrev jmap (M : SSetSub D) (T : SSet) := joinMapHom M.incl (ssetId T)

lemma covered (cov : ∀ n (x : D.simplex n), M.mem x ∨ N.mem x)
    {n} (R : (ssetJoin D T).simplex n → Prop)
    (l : ∀ a, R ((jmap M T).onSimplex n a))
    (r : ∀ b, R ((jmap N T).onSimplex n b)) (x) : R x := by
  cases x with
  | inl a =>
    rcases cov _ a with h|h
    · exact l (.inl ⟨a,h⟩)
    · exact r (.inl ⟨a,h⟩)
  | inr b => exact l (.inr b)
  | mid i j e a b =>
    rcases cov _ a with h|h
    · exact l (.mid i j e ⟨a,h⟩ b)
    · exact r (.mid i j e ⟨a,h⟩ b)

lemma joint (cov : ∀ n (x : D.simplex n), M.mem x ∨ N.mem x)
    {u v : SSetHom (ssetJoin D T) X} (l : ssetComp (jmap M T) u = ssetComp (jmap M T) v)
    (r : ssetComp (jmap N T) u = ssetComp (jmap N T) v) : u = v := by
  apply homExt
  intro n
  exact covered cov (fun x => u.onSimplex n x = v.onSimplex n x) (ev l n) (ev r n)

open Classical in
noncomputable def pick {p q : Prop} {Y : Type} (h : p ∨ q) (f : p → Y) (g : q → Y) : Y :=
  if hp : p then f hp else g (h.resolve_left hp)

lemma pickL {p q : Prop} {Y : Type} (h : p ∨ q) (f : p → Y) (g : q → Y) (hp : p) :
    pick h f g = f hp := dif_pos hp

lemma pickR {p q : Prop} {Y : Type} (h : p ∨ q) (f : p → Y) (g : q → Y) (hq : q)
    (he : ∀ hp, f hp = g hq) : pick h f g = g hq := by
  by_cases hp : p
  · exact (pickL h f g hp).trans (he hp)
  · exact dif_neg hp

variable (cov : ∀ n (x : D.simplex n), M.mem x ∨ N.mem x)
    (u : SSetHom (ssetJoin M.toSSet T) X) (v : SSetHom (ssetJoin N.toSSet T) X)

noncomputable def paste (n : Nat) : (ssetJoin D T).simplex n → X.simplex n
  | .inl a => pick (cov n a) (fun h => u.onSimplex n (.inl ⟨a,h⟩))
      (fun h => v.onSimplex n (.inl ⟨a,h⟩))
  | .inr b => u.onSimplex n (.inr b)
  | .mid i j e a b => pick (cov i a) (fun h => u.onSimplex n (.mid i j e ⟨a,h⟩ b))
      (fun h => v.onSimplex n (.mid i j e ⟨a,h⟩ b))

lemma glue (cov : ∀ n (x : D.simplex n), M.mem x ∨ N.mem x)
    (he : ssetComp (jmap (M.restrict N) T) u =
      ssetComp (joinMapHom (M.restrictToRight N) (ssetId T)) v) :
    ∃ w : SSetHom (ssetJoin D T) X, ssetComp (jmap M T) w = u ∧ ssetComp (jmap N T) w = v := by
  have l (n) (x) : paste cov u v n ((jmap M T).onSimplex n x) = u.onSimplex n x := by
    cases x with
    | inl a =>
      dsimp only [jmap, joinMapHom, SSetSub.incl, ssetId, paste]
      exact pickL _ _ _ a.property
    | inr b => rfl
    | mid i j e a b =>
      dsimp only [jmap, joinMapHom, SSetSub.incl, ssetId, paste]
      exact pickL _ _ _ a.property
  have r (n) (x) : paste cov u v n ((jmap N T).onSimplex n x) = v.onSimplex n x := by
    cases x with
    | inl a =>
      dsimp only [jmap, joinMapHom, SSetSub.incl, ssetId, paste]
      exact pickR _ _ _ a.property (fun ha => ev he n (.inl ⟨⟨a.val,ha⟩,a.property⟩))
    | inr b => exact ev he n (.inr b)
    | mid i j e a b =>
      dsimp only [jmap, joinMapHom, SSetSub.incl, ssetId, paste]
      exact pickR _ _ _ a.property (fun ha => ev he n (.mid i j e ⟨⟨a.val,ha⟩,a.property⟩ b))
  refine ⟨⟨paste cov u v, ?_⟩, homExt l, homExt r⟩
  intro m n f x
  refine covered cov (fun y => paste cov u v m ((ssetJoin D T).map f y) =
    X.map f (paste cov u v n y)) ?_ ?_ x
  · intro a
    rw [← (jmap M T).natural, l, l, u.natural]
  · intro b
    rw [← (jmap N T).natural, r, r, v.natural]

lemma square (M N : SSetSub D) (p : SSetHom X S) (h : SSetHom D X)
    (hc : ∀ n (x : D.simplex n), M.mem x ∨ N.mem x) :
    IsPullbackSquare
      (sliceRelMap N p h)
      (sliceRelMap (M.restrict N) p (ssetComp M.incl h))
      (slicePre M.incl h)
      (sliceRelBaseMap M N p h) := by
  constructor
  · apply homExt
    intro k a
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply homExt
      intro n x
      cases x <;> rfl
    · rfl
  intro k
  constructor
  · intro a b he hf
    apply Subtype.ext
    apply joint hc
    · exact congrArg Subtype.val hf
    · exact congrArg Subtype.val (congrArg Prod.fst (congrArg Subtype.val he))
  intro y z hy
  have h₁ := congrArg Subtype.val (congrArg Prod.fst (congrArg Subtype.val hy))
  have h₂ := congrArg Subtype.val (congrArg Prod.snd (congrArg Subtype.val hy))
  obtain ⟨w, hwM, hwN⟩ := glue z.val y.val.1.val hc h₁.symm
  have hw : ssetComp (joinInl D (stdSimplex k)) w = h := by
    apply homExt
    intro n x
    rcases hc n x with hx|hx
    · exact (ev hwM n (.inl ⟨x,hx⟩)).trans (ev z.property n ⟨x,hx⟩)
    · exact (ev hwN n (.inl ⟨x,hx⟩)).trans (ev y.val.1.property n ⟨x,hx⟩)
  refine ⟨⟨w,hw⟩, ?_, Subtype.ext hwM⟩
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext hwN
  apply Subtype.ext
  change ssetComp w p = y.val.2.val
  apply joint hc
  · exact (congrArg (fun t => ssetComp t p) hwM).trans h₂.symm
  · exact (congrArg (fun t => ssetComp t p) hwN).trans (congrArg Subtype.val y.property)

end Gluing

end Helper

open Helper

theorem OMA.solution : type_of% @OMA.S_mo_441030.main := by
  refine ⟨⟨low, outside, offB.1⟩, ⟨Lab, ptSSet, q, blank P, fib, ?_⟩,
    fun _ _ _ M N p h => square M N p h⟩
  dsimp only
  intro u v hp
  have inj := (hp.2 0).1
  let g := fun b c => u.onSimplex 0 (lift b c)
  have aux {b c d e : Bool} (he : g b c = g d e) : b = d ∧ c = e :=
    distinct (inj _ _ ((same b c).trans (same d e).symm) he)
  rcases collision (g false false) (g false true) (g true false) with h|h|h
  · exact Bool.false_ne_true (aux h).2
  · exact Bool.false_ne_true (aux h).1
  · exact Bool.false_ne_true (aux h).1
